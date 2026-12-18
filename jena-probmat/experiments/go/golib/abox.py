"""The uncertain triples of one annotation release, and the direct annotations that the ontology derives from them.

Five kinds of uncertain triples, each an independent event:
  E  gene  hasEntry    entry    the gene matches an external entry (an InterPro signature, an EC number, a keyword, ...)
  L  entry mapsTo      term     one line of the mapping from entries to terms
  I  gene  inNode      node     the gene belongs to a phylogenetic (PAINT) node
  N  node  mapsTo      term     the annotation of a phylogenetic node
  A  gene  assertedTo  term     any other direct annotation

Where the rows of an annotation file go:
  an IEA row whose With/From names entries of a known scheme: one support {E(gene, x), L(x, term)} per entry x
  an IBA row whose With/From names phylogenetic nodes:          one support {I(gene, n), N(n, term)} per node n
  every other row:                                             A(gene, term)
Several rows of the third kind with the same gene and term give one triple, and the triple is one event in the
stratum of its strongest row (stratum_of_triple).

The ontology derives directAnn(gene, term) from hasEntry and mapsTo, from inNode and mapsTo, and from assertedTo,
and annotatedTo(gene, t) for every t at or above a directly annotated term.
"""
import collections

from .release import GROUP_ORDER, evidence_group, ids_of

#: schemes of external entries that a pipeline maps to terms, by lower-case name
ENTRY_SCHEMES = {name.lower(): name for name in (
    'InterPro', 'EC', 'UniProtKB-KW', 'UniProtKB-SubCell', 'UniRule', 'HAMAP', 'RHEA', 'ARBA', 'UniPathway', 'Rfam')}
NODE_PREFIX = 'PANTHER:PTN'
STRATUM_IN_NODE = ('I',)
STRATUM_NODE_LINE = ('N',)


def scheme(entry):
    return entry.split(':', 1)[0]


def entry_ids(row):
    """The entries of known schemes named by an IEA row, with the scheme in its usual spelling."""
    if row.code != 'IEA':
        return []
    found = []
    for identifier in ids_of(row.with_from):
        name, _, local = identifier.partition(':')
        usual = ENTRY_SCHEMES.get(name.lower())
        if usual and local:
            entry = usual + ':' + local
            if entry not in found:
                found.append(entry)
    return found


def node_ids(row):
    """The phylogenetic nodes named by an IBA row."""
    if row.code != 'IBA':
        return []
    found = []
    for identifier in ids_of(row.with_from):
        if identifier.startswith(NODE_PREFIX) and identifier not in found:
            found.append(identifier)
    return found


def stratum_of_triple(strata):
    """The stratum of an assertedTo triple whose rows have these strata: the one of its strongest row. Evidence
    groups are ranked as in GROUP_ORDER; among the rows of the strongest group the source that sorts first decides."""
    return min(strata, key=lambda s: (GROUP_ORDER.index(s[1]), s[2]))


def stratum(event):
    """The stratum whose rate gives the probability of an E, L, I or N event."""
    kind = event[0]
    if kind == 'E':
        return ('E', scheme(event[2]))
    if kind == 'L':
        return ('L', scheme(event[1]))
    if kind == 'I':
        return STRATUM_IN_NODE
    if kind == 'N':
        return STRATUM_NODE_LINE
    raise ValueError('the probability of %r comes from its rows' % (event,))


class Abox:
    """The uncertain triples of the rows of one release."""

    def __init__(self, rows):
        self.entries = collections.defaultdict(set)      # gene -> entries          E
        self.lines = collections.defaultdict(set)        # entry -> terms           L
        self.nodes = collections.defaultdict(set)        # gene -> nodes            I
        self.node_lines = collections.defaultdict(set)   # node -> terms            N
        self.asserted = {}                               # (gene, term) -> sorted strata of its rows    A
        sources = collections.defaultdict(set)
        for row in rows:
            entries, nodes = entry_ids(row), node_ids(row)
            if entries:
                for x in entries:
                    self.entries[row.gene].add(x)
                    self.lines[x].add(row.term)
            elif nodes:
                for n in nodes:
                    self.nodes[row.gene].add(n)
                    self.node_lines[n].add(row.term)
            else:
                sources[(row.gene, row.term)].add(('A', evidence_group(row.code), row.assigned_by))
        for key in sorted(sources):
            self.asserted[key] = sorted(sources[key])
        self.genes = sorted(set(self.entries) | set(self.nodes) | {g for g, _ in self.asserted})
        self._asserted_of = collections.defaultdict(list)
        for g, u in self.asserted:
            self._asserted_of[g].append(u)

    def events(self):
        """Every uncertain triple, sorted."""
        found = [('E', g, x) for g, xs in self.entries.items() for x in xs]
        found += [('L', x, u) for x, us in self.lines.items() for u in us]
        found += [('I', g, n) for g, ns in self.nodes.items() for n in ns]
        found += [('N', n, u) for n, us in self.node_lines.items() for u in us]
        found += [('A', g, u) for g, u in self.asserted]
        return sorted(found)

    def supports(self, gene):
        """term -> the supports of directAnn(gene, term), each a tuple of events."""
        found = collections.defaultdict(list)
        for x in sorted(self.entries.get(gene, ())):
            for u in sorted(self.lines[x]):
                found[u].append((('E', gene, x), ('L', x, u)))
        for n in sorted(self.nodes.get(gene, ())):
            for u in sorted(self.node_lines[n]):
                found[u].append((('I', gene, n), ('N', n, u)))
        for u in sorted(self._asserted_of.get(gene, ())):
            found[u].append((('A', gene, u),))
        return dict(found)

    def stratum(self, event):
        """The stratum of any uncertain triple of this ABox."""
        if event[0] == 'A':
            return stratum_of_triple(self.asserted[(event[1], event[2])])
        return stratum(event)
