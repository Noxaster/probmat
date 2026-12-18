#!/usr/bin/env python3
"""Generates a LUBM input with the UBA 1.7 generator and gives every generated triple a probability.

Downloads uba1.7.zip and univ-bench.owl into --upstream unless they are there, and checks their sha256. Writes
OUTPUT/generator/ (the generator and its RDF/XML files), OUTPUT/generator.log and OUTPUT/input/, the engine input:

  tbox.ttl                the OWL 2 RL part of univ-bench.owl (rl_approximation)
  rl-approximation.json   the axioms that the OWL 2 RL part leaves out
  abox.ttl                every generated triple, and its probability as an rdf:reifies annotation (input form A)
  events.jsonl            every generated triple with its probability (input form B)
  input.json              counts and the sha256 of these files

The probability of a triple is 1 - v, where v in [0, 1) is read from bits of sha256(probability seed, triple), so
it lies in (0, 1]. Declarations of named individuals and triples that univ-bench.owl itself asserts are certain.

  python3 prepare.py --upstream DIR --universities 1 --output OUTPUT
"""
import argparse
import hashlib
import json
import shutil
import subprocess
import sys
import urllib.request
import zipfile
from pathlib import Path

import rdflib
from rdflib import BNode, Graph, URIRef
from rdflib.collection import Collection
from rdflib.compare import to_canonical_graph
from rdflib.namespace import OWL, RDF, RDFS

GENERATOR = ('uba1.7.zip', 'http://swat.cse.lehigh.edu/projects/lubm/uba1.7.zip',
             '3d44f468e36b7f3cd532f0f5693a019d020877846397b1fa657367cbd53f380a')
ONTOLOGY = ('univ-bench.owl', 'http://swat.cse.lehigh.edu/onto/univ-bench.owl',
            'e6eca926fcb7d6c7925ea0c48f7c5d79abc2818f89e7432fd16561aafeb3f67a')
GENERATOR_CLASS = 'edu.lehigh.swat.bench.uba.Generator'
ONTOLOGY_IRI = 'http://swat.cse.lehigh.edu/onto/univ-bench.owl'
NS = ONTOLOGY_IRI + '#'
PM = 'http://ex.org/probmat#prob'
REIFIES = 'http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies'


def sha256(path):
    digest = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1 << 20), b''):
            digest.update(block)
    return digest.hexdigest()


def fetch(directory, name, source, expected):
    """The path of an upstream file in `directory`, downloaded if it is not there, with the expected sha256."""
    path = directory / name
    if not path.is_file():
        directory.mkdir(parents=True, exist_ok=True)
        partial = path.with_name(name + '.part')
        request = urllib.request.Request(source, headers={'User-Agent': 'python-urllib'})
        with urllib.request.urlopen(request, timeout=600) as response, partial.open('wb') as out:
            shutil.copyfileobj(response, out)
        partial.rename(path)
    if sha256(path) != expected:
        raise ValueError('%s differs from the expected file (sha256 %s)' % (path, expected))
    return path


def write_json(path, value):
    with Path(path).open('x', encoding='utf-8', newline='\n') as stream:
        json.dump(value, stream, indent=2, ensure_ascii=False, allow_nan=False, sort_keys=True)
        stream.write('\n')


def nt_term(value):
    if isinstance(value, rdflib.Literal):
        text = json.dumps(str(value), ensure_ascii=False)
        if value.language:
            return text + '@' + value.language
        if value.datatype:
            return text + '^^' + value.datatype.n3()
        return text
    return value.n3()


def nt(triple):
    return ' '.join(nt_term(value) for value in triple) + ' .'


def load(paths):
    """The triples of RDF/XML files, with typed literals in their original lexical form."""
    rdflib.NORMALIZE_LITERALS = False
    graph = Graph()
    for path in paths:
        graph.parse(path, format='xml')
    return graph


def write_graph(graph, path):
    with path.open('x', encoding='utf-8', newline='\n') as stream:
        stream.write('@prefix : <%s> .\n' % NS)
        for row in sorted(nt(triple) for triple in to_canonical_graph(graph)):
            stream.write(row + '\n')


def split_facts(graph, classes, properties):
    """(the assertions about named individuals, everything else) of a graph."""
    facts, schema = Graph(), Graph()
    for s, p, o in graph:
        if (p == RDF.type and o in classes | {OWL.NamedIndividual, OWL.Thing}) or p in properties | {OWL.sameAs, OWL.differentFrom}:
            if not isinstance(s, URIRef) or (not isinstance(o, URIRef) and not isinstance(o, rdflib.Literal)):
                raise ValueError('an assertion with a blank node: ' + nt((s, p, o)))
            facts.add((s, p, o))
        elif str(p).startswith(NS) or (p == RDF.type and str(o).startswith(NS)):
            raise ValueError('an undeclared relation: ' + nt((s, p, o)))
        else:
            schema.add((s, p, o))
    return facts, schema


def rl_superclass(graph, node):
    """Whether a class expression may appear on the superclass side of an OWL 2 RL axiom."""
    if isinstance(node, URIRef):
        return True
    members = graph.value(node, OWL.intersectionOf)
    if members is not None:
        return all(rl_superclass(graph, member) for member in Collection(graph, members))
    if graph.value(node, OWL.unionOf) is not None or graph.value(node, OWL.oneOf) is not None:
        return False
    return graph.value(node, OWL.someValuesFrom) is None and graph.value(node, OWL.minCardinality) is None


def describe(graph, node):
    return sorted(nt(triple) for triple in graph.triples((node, None, None)))


def rl_approximation(ontology):
    """The OWL 2 RL part of univ-bench.owl.

    Six classes are defined as intersections with an existential restriction, and two classes have an existential
    superclass. OWL 2 RL allows an existential only on the subclass side, so each definition keeps its subclass
    direction (the intersection implies the class) and its named superclasses, and the direction from the class to
    the restriction and the two existential superclass axioms are left out. Returns the TBox and the axioms left out.
    """
    graph = Graph()
    for triple in ontology:
        graph.add(triple)
    dropped, split = [], []
    for named, members in list(graph.subject_objects(OWL.intersectionOf)):
        if not isinstance(named, URIRef):
            continue
        graph.remove((named, OWL.intersectionOf, members))
        expression = BNode()
        graph.add((expression, RDF.type, OWL.Class))
        graph.add((expression, OWL.intersectionOf, members))
        graph.add((expression, RDFS.subClassOf, named))
        kept = []
        for member in Collection(graph, members):
            if rl_superclass(graph, member):
                graph.add((named, RDFS.subClassOf, member))
                kept.append(nt_term(member))
            else:
                dropped.append({'class': str(named), 'axiom': 'definition, class-to-expression direction',
                                'superclass': describe(graph, member)})
        split.append({'class': str(named), 'kept_superclasses': kept})
    for named, superclass in list(graph.subject_objects(RDFS.subClassOf)):
        if rl_superclass(graph, superclass):
            continue
        dropped.append({'class': str(named), 'axiom': 'rdfs:subClassOf', 'superclass': describe(graph, superclass)})
        graph.remove((named, RDFS.subClassOf, superclass))
        if isinstance(superclass, BNode) and not list(graph.subject_predicates(superclass)):
            graph.remove((superclass, None, None))
    return graph, {'definitions_split': split, 'dropped_axioms': dropped}


def annotate(ontology_path, data_files, output, seed, meta):
    """Writes the engine input into the new directory `output` and returns the report stored as input.json."""
    ontology, generated = load([ontology_path]), load(data_files)
    classes = {n for n in set(ontology.subjects(RDF.type, OWL.Class)) | set(ontology.subjects(RDF.type, RDFS.Class))
               if isinstance(n, URIRef)}
    properties = (set(ontology.subjects(RDF.type, OWL.ObjectProperty)) | set(ontology.subjects(RDF.type, OWL.DatatypeProperty))
                  | set(ontology.subjects(RDF.type, OWL.TransitiveProperty)))
    stated, _ = split_facts(ontology, classes, properties)
    facts, _ = split_facts(generated, classes, properties)
    if len(facts) == 0:
        raise ValueError('the generator produced no assertions')
    facts += stated
    tbox, approximation = rl_approximation(ontology)
    output.mkdir()
    write_graph(tbox, output / 'tbox.ttl')
    write_json(output / 'rl-approximation.json', approximation)
    uncertain = 0
    with (output / 'abox.ttl').open('x', encoding='utf-8', newline='\n') as annotated, \
            (output / 'events.jsonl').open('x', encoding='utf-8', newline='\n') as events:
        for triple in sorted(facts, key=nt):
            statement = nt(triple)
            digest = hashlib.sha256((str(seed) + '\n' + statement).encode('utf-8')).hexdigest()
            certain = triple in stated or triple[1:] == (RDF.type, OWL.NamedIndividual)
            p = 1.0 if certain else 1.0 - int(digest[13:26], 16) / float(16 ** 13)
            uncertain += p < 1.0
            annotated.write(statement + '\n')
            annotated.write('_:pm%s <%s> <<( %s )>> ; <%s> %r .\n' % (digest, REIFIES, statement[:-2], PM, p))
            events.write(json.dumps({'terms': [nt_term(value) for value in triple], 'probability': p},
                                    ensure_ascii=False) + '\n')
    report = dict(meta, asserted_triples=len(facts), uncertain_triples=uncertain,
                  files_sha256={p.name: sha256(p) for p in sorted(output.iterdir()) if p.is_file()})
    write_json(output / 'input.json', report)
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--upstream', type=Path, required=True, help='directory for uba1.7.zip and univ-bench.owl')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--universities', type=int, required=True)
    parser.add_argument('--seed', type=int, default=42, help='seed of the generator')
    parser.add_argument('--probability-seed', type=int, default=1)
    parser.add_argument('--java', default='java')
    args = parser.parse_args(argv)
    if args.universities < 1:
        parser.error('--universities must be positive')
    upstream, output = args.upstream.resolve(), args.output.resolve()
    archive = fetch(upstream, *GENERATOR)
    ontology = fetch(upstream, *ONTOLOGY)
    output.mkdir(parents=True)
    generator = output / 'generator'
    program, data = generator / 'uba', generator / 'data'
    program.mkdir(parents=True)
    data.mkdir()
    with zipfile.ZipFile(archive) as archive_file:
        archive_file.extractall(program)
    command = [args.java, '-Xmx4g', '-cp', str(program / 'classes'), GENERATOR_CLASS,
               '-univ', str(args.universities), '-index', '0', '-seed', str(args.seed), '-onto', ONTOLOGY_IRI]
    with (output / 'generator.log').open('x', encoding='utf-8') as log:
        subprocess.run(command, cwd=data, stdout=log, stderr=subprocess.STDOUT, check=True)
    # UBA 1.7 joins the working directory and the file name with a backslash, so on Linux its files land in the
    # parent directory under names such as "data\University0_0.owl".
    for path in sorted(generator.iterdir()):
        if path.is_file() and path.name.startswith(data.name + '\\'):
            path.rename(data / path.name.split('\\', 1)[1])
    files = sorted(data.glob('*.owl'))
    if not files:
        raise RuntimeError('the generator wrote no OWL files; see generator.log')
    meta = {'universities': args.universities, 'generator_seed': args.seed, 'probability_seed': args.probability_seed,
            'generated_files': len(files)}
    report = annotate(ontology, files, output / 'input', args.probability_seed, meta)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == '__main__':
    sys.exit(main())
