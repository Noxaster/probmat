"""Retention rates: how often the uncertain triples of one release are still there in a later one.

A later release is read in the ontology of the earlier release (Outcome). A triple of the earlier release is
retained if the later release, turned into triples by the same rules, still has it:
  E  gene hasEntry x     a row of the gene names x
  L  x mapsTo u          a row naming x has a term that is u or lies below u
  I, N                   the same for phylogenetic nodes
  A  gene assertedTo u   a row of the gene in one of the evidence groups of the triple's rows has a term that is u
     or lies below u. All rows of these groups count, also those that name an entry or a node. The triple is one
     trial, in the stratum of its strongest row.
A triple whose term the later ontology has withdrawn (obsolete without replacement) is lost. Trials that cannot be
observed are left out: the later release has no row for the gene (E, I, A), none of the genes that carried the entry
or node has a row (L, N), the later file names no entry of the scheme or no node at all (E, L, I, N), or it does not
name the entry or node (E, I).

From k retained triples in n trials a stratum gets the rate ((k + 0.5) / (n + 1)) ** power. A stratum with fewer
than `min_trials` trials backs off: the stratum in its own species, the stratum over all fitting species, the kind
of triple (for A: the evidence group, then all A triples) over all fitting species, every trial.
"""
import collections

from .abox import STRATUM_IN_NODE, STRATUM_NODE_LINE, entry_ids, node_ids, scheme, stratum_of_triple
from .release import evidence_group


class Outcome:
    """A later release read in the ontology of an earlier release (ontology.Projection)."""

    def __init__(self, release, projection):
        self.projection = projection
        self.genes = set(release.genes)                      # every gene with at least one row of any kind
        self.by_group = collections.defaultdict(set)         # (gene, evidence group) -> earlier terms implied
        self.entry_genes = collections.defaultdict(set)      # entry -> genes with a row naming it
        self.entry_terms = collections.defaultdict(set)      # entry -> earlier terms implied by its rows
        self.node_genes = collections.defaultdict(set)
        self.node_terms = collections.defaultdict(set)
        for row in release.rows:
            implied = projection.implied(row.term)
            self.by_group[(row.gene, evidence_group(row.code))] |= implied
            for x in entry_ids(row):
                self.entry_genes[x].add(row.gene)
                self.entry_terms[x] |= implied
            for n in node_ids(row):
                self.node_genes[n].add(row.gene)
                self.node_terms[n] |= implied
        self.schemes = {scheme(x) for x in self.entry_genes}


def trials(abox, outcome):
    """Yields (event, stratum, fate) for every uncertain triple of `abox`. `fate` is True (retained), False (lost),
    or None when it cannot be observed."""
    withdrawn = outcome.projection.withdrawn

    def joined(first, lines, kind, later_genes, later_terms, family_present, strata):
        carriers = collections.defaultdict(set)
        for gene, names in first.items():
            for name in names:
                carriers[name].add(gene)
        for gene, names in first.items():
            for name in names:
                if gene not in outcome.genes or not family_present(name) or name not in later_genes:
                    fate = None
                else:
                    fate = gene in later_genes[name]
                yield (kind[0], gene, name), strata[0](name), fate
        for name, terms in lines.items():
            for term in terms:
                if not carriers[name] & outcome.genes or not family_present(name):
                    fate = None
                elif withdrawn(term):
                    fate = False
                else:
                    fate = term in later_terms.get(name, ())
                yield (kind[1], name, term), strata[1](name), fate

    yield from joined(abox.entries, abox.lines, 'EL', outcome.entry_genes, outcome.entry_terms,
                      lambda x: scheme(x) in outcome.schemes,
                      (lambda x: ('E', scheme(x)), lambda x: ('L', scheme(x))))
    yield from joined(abox.nodes, abox.node_lines, 'IN', outcome.node_genes, outcome.node_terms,
                      lambda n: bool(outcome.node_genes), (lambda n: STRATUM_IN_NODE, lambda n: STRATUM_NODE_LINE))
    for (gene, term), strata in abox.asserted.items():
        if gene not in outcome.genes:
            fate = None
        elif withdrawn(term):
            fate = False
        else:
            fate = any(term in outcome.by_group.get((gene, group), ()) for group in sorted({s[1] for s in strata}))
        yield ('A', gene, term), stratum_of_triple(strata), fate


def survival(abox, outcome):
    """stratum -> (retained, trials) for the observed triples of `abox` against `outcome`."""
    counts = collections.defaultdict(lambda: [0, 0])
    for _, stratum, fate in trials(abox, outcome):
        if fate is not None:
            counts[stratum][1] += 1
            counts[stratum][0] += fate
    return {s: tuple(c) for s, c in counts.items()}


def levels(stratum):
    """The pooled levels a stratum backs off to, most specific first, each level once."""
    if stratum[0] == 'A':
        chain = [stratum, ('A', stratum[1]), ('A',), ()]
    else:
        chain = [stratum, (stratum[0],), ()]
    return list(dict.fromkeys(chain))


class Rates:
    """Retention rates per stratum from the counts of one or more species, with back-off."""

    def __init__(self, counts_by_species, min_trials, power):
        """`counts_by_species`: species -> stratum -> (retained, trials). `power` rescales a rate r to r ** power,
        the retention over a period `power` times as long as the one the counts come from."""
        self.min_trials, self.power = min_trials, power
        self.own = {species: dict(counts) for species, counts in counts_by_species.items()}
        self.pooled = collections.defaultdict(lambda: [0, 0])
        for counts in self.own.values():
            for stratum, (k, n) in counts.items():
                for level in levels(stratum):
                    self.pooled[level][0] += k
                    self.pooled[level][1] += n
        self.used = {}

    def rate(self, species, stratum):
        """The rate of a stratum in a species; `used` records the level it came from and its counts."""
        k, n = self.own.get(species, {}).get(stratum, (0, 0))
        level = 'species'
        if n < self.min_trials:
            for level in levels(stratum):
                k, n = self.pooled.get(level, (0, 0))
                if n >= self.min_trials or level == ():
                    break
        value = ((k + 0.5) / (n + 1.0)) ** self.power
        self.used[(species, stratum)] = (level, k, n, value)
        return value
