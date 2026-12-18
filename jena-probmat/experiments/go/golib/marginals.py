"""Exact marginals of annotatedTo(gene, term) and the scores of three combination rules, computed without the engine.

The supports of one gene use distinct events, except that the lines of one entry share its hasEntry event and the
lines of one node its inNode event. So, with t the term and "below t" meaning t or a descendant of t,

  Pr = 1 - prod over the entries x of the gene of (1 - e(g, x) * (1 - prod over the lines u of x below t of (1 - l(x, u))))
         * prod over the nodes n of the gene   of (1 - i(g, n) * (1 - prod over the lines u of n below t of (1 - n(n, u))))
         * prod over the asserted terms u of the gene below t of (1 - a(g, u)).

A derivation of annotatedTo(g, t) is a support of a direct annotation of g at a term u below t together with a path
from u up to t. The score s of a support is the product of the probabilities of its events, and paths(u, t) is the
number of paths from u up to t (an is_a and a part_of edge to the same parent are two edges):

  max                max_r s_r
  path noisy-or      1 - prod_r (1 - s_r) ** paths(u_r, t)      noisy-or over every derivation
  support noisy-or   1 - prod_r (1 - s_r)                       noisy-or over the distinct supports

Every annotation falls into one category: one support and one path, one support and several paths, several
supports of which no two share an event (disjoint), or several supports of which two share an event (overlapping).
"""
import math

from .ontology import ROOTS

RULES = ('max', 'path_noisy_or', 'support_noisy_or')
CATEGORIES = ('one_support_one_path', 'one_support_several_paths', 'disjoint_supports', 'overlapping_supports')


def gene_marginals(abox, onto, prob, gene):
    """term -> Pr(annotatedTo(gene, term)), for every derived term including the roots."""
    none = {}

    def joined(first, lines, kind_first, kind_line):
        for x in sorted(first.get(gene, ())):
            miss = {}
            for u in sorted(lines[x]):
                q = 1.0 - prob[(kind_line, x, u)]
                for t in onto.up(u):
                    miss[t] = miss.get(t, 1.0) * q
            p = prob[(kind_first, gene, x)]
            for t, m in miss.items():
                none[t] = none.get(t, 1.0) * (1.0 - p * (1.0 - m))

    joined(abox.entries, abox.lines, 'E', 'L')
    joined(abox.nodes, abox.node_lines, 'I', 'N')
    for u, alternatives in abox.supports(gene).items():
        for s in alternatives:
            if s[0][0] == 'A':
                q = 1.0 - prob[s[0]]
                for t in onto.up(u):
                    none[t] = none.get(t, 1.0) * q
    return {t: 1.0 - v for t, v in none.items()}


class Paths:
    """The number of paths from a term up to each of its ancestors."""

    def __init__(self, onto):
        self.onto, self._up = onto, {}

    def up(self, term):
        """ancestor -> number of paths from `term`; the term itself has one, the empty path."""
        found = self._up.get(term)
        if found is None:
            found = {term: 1}
            for parent in self.onto.parents[term]:
                edges = (parent in self.onto.is_a[term]) + (parent in self.onto.part_of[term])
                for ancestor, n in self.up(parent).items():
                    found[ancestor] = found.get(ancestor, 0) + edges * n
            self._up[term] = found
        return found


def gene_scores(abox, paths, prob, gene):
    """term -> (category, max, path noisy-or, support noisy-or) for every derived term below the roots."""
    acc = {}
    for u, alternatives in abox.supports(gene).items():
        scores = []
        for clause in alternatives:
            s = 1.0
            for event in clause:
                s *= prob[event]
            scores.append(s)
        log_none = sum(math.log1p(-s) for s in scores)
        top = max(scores)
        for t, n in paths.up(u).items():
            a = acc.get(t)
            if a is None:
                a = acc[t] = [0.0, 0.0, 0.0, 0, 0]
            a[0] = max(a[0], top)
            a[1] += n * log_none
            a[2] += log_none
            a[3] += len(scores)
            a[4] += n * len(scores)
    shared = set()
    for first, lines in ((abox.entries, abox.lines), (abox.nodes, abox.node_lines)):
        for name in first.get(gene, ()):
            seen = set()
            for u in lines[name]:
                for t in paths.up(u):
                    (shared if t in seen else seen).add(t)
    found = {}
    for t, (top, log_paths, log_supports, supports, derivations) in acc.items():
        if t in ROOTS:
            continue
        if supports == 1:
            category = CATEGORIES[0] if derivations == 1 else CATEGORIES[1]
        else:
            category = CATEGORIES[3] if t in shared else CATEGORIES[2]
        found[t] = (category, top, -math.expm1(log_paths), -math.expm1(log_supports))
    return found


class Errors:
    """Mean absolute difference between each rule and the exact marginal, per category and over all annotations."""

    def __init__(self):
        self.count = {c: 0 for c in ('all',) + CATEGORIES}
        self.total = {c: [0.0] * len(RULES) for c in ('all',) + CATEGORIES}

    def add(self, category, exact, scores):
        for where in (category, 'all'):
            self.count[where] += 1
            total = self.total[where]
            for i, score in enumerate(scores):
                total[i] += abs(score - exact)

    def report(self):
        return {where: dict(annotations=n, **{rule: (self.total[where][i] / n if n else None)
                                              for i, rule in enumerate(RULES)})
                for where, n in self.count.items()}
