"""Annotation files (GAF) of one GO release."""
import collections
import gzip
import re

#: evidence code -> evidence group
EVIDENCE_GROUP = {}
for _group, _codes in (('experimental', 'EXP IDA IPI IMP IGI IEP HTP HDA HMP HGI HEP'),
                       ('phylogenetic', 'IBA IBD IKR IRD'), ('similarity', 'ISS ISO ISA ISM IGC RCA'),
                       ('author', 'TAS NAS IC'), ('electronic', 'IEA')):
    for _code in _codes.split():
        EVIDENCE_GROUP[_code] = _group
#: the evidence groups from the strongest to the weakest
GROUP_ORDER = ('experimental', 'author', 'phylogenetic', 'similarity', 'electronic', 'other')
AGI = re.compile(r'\bAT[1-5MC]G\d{5}\b', re.I)

Row = collections.namedtuple('Row', 'gene term code reference with_from assigned_by')


def evidence_group(code):
    return EVIDENCE_GROUP.get(code, 'other')


def gaf(path):
    """The data lines of a GAF 2.x file as lists of at least 15 fields."""
    with gzip.open(path, 'rt', encoding='utf-8', errors='replace') as stream:
        for line in stream:
            if line[0] != '!':
                fields = line.rstrip('\n').split('\t')
                if len(fields) >= 15:
                    yield fields


def tair_locus_map(paths):
    """locus:N -> AGI code, from the rows of the given TAIR files that carry both identifiers. TAIR writes some rows
    with locus ids, which map to the AGI codes used by its other rows."""
    mapping = {}
    for path in paths:
        for f in gaf(path):
            if f[0] == 'AGI_LocusCode':
                found = re.search(r'TAIR:locus:(\d+)', f[16]) if len(f) > 16 else None
                if found:
                    mapping['locus:' + found.group(1)] = f[1].upper()
            elif f[1].startswith('locus:'):
                code = AGI.search(f[9]) or AGI.search(f[10])
                if code:
                    mapping.setdefault(f[1], code.group(0).upper())
    return mapping


class Release:
    """The kept rows of one annotation file: positive, not ND, with a term known to the release's own ontology.
    `genes` has every gene with a row of any kind."""

    def __init__(self, path, onto, gene_map=None):
        self.rows, self.genes = [], set()
        for f in gaf(path):
            gene, code = f[1], f[6]
            if gene_map is not None:
                if gene in gene_map:
                    gene = gene_map[gene]
                elif not (gene.startswith('locus:') or gene.startswith('gene:')):
                    gene = gene.upper()
            self.genes.add(gene)
            if 'NOT' in f[3].split('|') or code == 'ND':
                continue
            term = onto.current(f[4])
            if term is not None:
                self.rows.append(Row(gene, term, code, f[5], f[7], f[14]))


def ids_of(with_from):
    """The identifiers of a With/From value; `|` and `,` both separate identifiers."""
    return [x for x in re.split(r'[|,]', with_from) if x]


def retention(genes_in, genes_out):
    """Share of the input genes that still have a row in the later release."""
    return len(genes_in & genes_out) / len(genes_in) if genes_in else 0.0
