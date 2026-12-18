"""The uncertain triples of one release and the hierarchy of its ontology as an engine input directory.

  hasEntry o mapsTo  ⊑ directAnn        inNode o mapsTo ⊑ directAnn        assertedTo ⊑ directAnn
  isA ⊑ up     partOf ⊑ up     up is transitive
  directAnn ⊑ annotatedTo     directAnn o up ⊑ annotatedTo

The hierarchy edges (isA, partOf) are certain; every other asserted triple is uncertain.
Files: tbox.ttl, abox.ttl (input form A), events.jsonl (input form B) and input.json.
"""
import hashlib
import json
import urllib.parse
from pathlib import Path

NS = 'https://probmat.example/go#'
OBO = 'http://purl.obolibrary.org/obo/'
REIFIES = 'http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies'
PM = 'http://ex.org/probmat#prob'
PROPERTY = {'E': 'hasEntry', 'L': 'mapsTo', 'I': 'inNode', 'N': 'mapsTo', 'A': 'assertedTo'}
#: the kinds of the subject and the object of each event kind
SHAPE = {'E': ('gene', 'entry'), 'L': ('entry', 'term'), 'I': ('gene', 'node'), 'N': ('node', 'term'),
         'A': ('gene', 'term')}

TBOX = """@prefix : <%s> .
@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .

:hasEntry a owl:ObjectProperty .
:inNode a owl:ObjectProperty .
:mapsTo a owl:ObjectProperty .
:assertedTo a owl:ObjectProperty ; rdfs:subPropertyOf :directAnn .
:directAnn a owl:ObjectProperty ; rdfs:subPropertyOf :annotatedTo ;
    owl:propertyChainAxiom ( :hasEntry :mapsTo ) , ( :inNode :mapsTo ) .
:isA a owl:ObjectProperty ; rdfs:subPropertyOf :up .
:partOf a owl:ObjectProperty ; rdfs:subPropertyOf :up .
:up a owl:ObjectProperty , owl:TransitiveProperty .
:annotatedTo a owl:ObjectProperty ; owl:propertyChainAxiom ( :directAnn :up ) .
""" % NS


def iri(kind, name):
    """The IRI of a gene, entry, node or term, in angle brackets."""
    if kind == 'term':
        return '<%s%s>' % (OBO, name.replace(':', '_'))
    return '<%s%s/%s>' % (NS, kind, urllib.parse.quote(name, safe=''))


def name_of(term):
    """(kind, name) of an IRI written by `iri`, with or without angle brackets."""
    text = term.strip('<>')
    if text.startswith(OBO):
        return 'term', text[len(OBO):].replace('_', ':', 1)
    if not text.startswith(NS):
        raise ValueError('not an individual of the model: ' + term)
    kind, _, quoted = text[len(NS):].partition('/')
    return kind, urllib.parse.unquote(quoted)


def triple(event):
    """(subject, property, object) of an event as N-Triples terms."""
    subject, obj = SHAPE[event[0]]
    return iri(subject, event[1]), '<%s%s>' % (NS, PROPERTY[event[0]]), iri(obj, event[2])


def statements(abox, onto, prob):
    """N-Triples statement -> probability: the hierarchy edges with 1.0 and every uncertain triple."""
    result = {}
    for child, relation, parent in onto.edges():
        result['%s <%s%s> %s .' % (iri('term', child), NS, relation, iri('term', parent))] = 1.0
    for event in abox.events():
        p = prob[event]
        if not 0.0 < p < 1.0:
            raise ValueError('the probability of %r is %r; uncertain triples need a probability inside (0, 1)' % (event, p))
        result['%s %s %s .' % triple(event)] = p
    return result


def sha256(path):
    digest = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1 << 20), b''):
            digest.update(block)
    return digest.hexdigest()


def write(output, abox, onto, prob, meta):
    """Writes the engine input into the new directory `output` and returns the report stored as input.json."""
    output = Path(output)
    output.mkdir(parents=True)
    (output / 'tbox.ttl').write_text(TBOX, encoding='utf-8')
    facts = statements(abox, onto, prob)
    uncertain = 0
    with (output / 'abox.ttl').open('x', encoding='utf-8') as annotated, \
            (output / 'events.jsonl').open('x', encoding='utf-8') as events:
        for statement in sorted(facts):
            p = facts[statement]
            uncertain += p < 1.0
            annotated.write(statement + '\n')
            digest = hashlib.sha256(statement.encode('utf-8')).hexdigest()
            annotated.write('_:pm%s <%s> <<( %s )>> ; <%s> %r .\n' % (digest, REIFIES, statement[:-2], PM, p))
            s, pr, o = statement[:-2].split(' ')
            events.write(json.dumps({'terms': [s, pr, o], 'probability': p}) + '\n')
    report = dict(meta, asserted_triples=len(facts), uncertain_triples=uncertain,
                  hierarchy_edges=len(facts) - uncertain, genes=len(abox.genes),
                  files_sha256={p.name: sha256(p) for p in sorted(output.iterdir()) if p.is_file()})
    (output / 'input.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8')
    return report
