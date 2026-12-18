"""GO ontology releases: term normalization, ancestors, and the reading of a later release in an earlier one."""
import collections
import sys

sys.setrecursionlimit(1_000_000)

ROOTS = frozenset({'GO:0008150', 'GO:0003674', 'GO:0005575'})


class Ontology:
    """The is_a and part_of edges of one go-basic.obo, with obsolete terms, replacements and alternative ids."""

    def __init__(self, path):
        self.is_a, self.part_of = {}, {}
        self.obsolete, self.replaced, self.alt = set(), {}, {}
        term, block = None, False
        with open(path, encoding='utf-8') as stream:
            for line in stream:
                if line.startswith('['):
                    block, term = line.startswith('[Term]'), None
                elif not block:
                    continue
                elif line.startswith('id: '):
                    term = line[4:].strip()
                    self.is_a[term], self.part_of[term] = set(), set()
                elif term is None:
                    continue
                elif line.startswith('alt_id: '):
                    self.alt[line[8:18]] = term
                elif line.startswith('is_obsolete: true'):
                    self.obsolete.add(term)
                elif line.startswith('replaced_by: GO:'):
                    self.replaced[term] = line[13:23]
                elif line.startswith('is_a: GO:'):
                    self.is_a[term].add(line[6:16])
                elif line.startswith('relationship: part_of GO:'):
                    self.part_of[term].add(line[22:32])
        #: the terms that are defined and not obsolete
        self.terms = frozenset(t for t in self.is_a if t not in self.obsolete)
        #: term -> sorted parents (is_a and part_of) that are terms of this release
        self.parents = {t: sorted(p for p in self.is_a[t] | self.part_of[t] if p in self.terms) for t in self.terms}
        self._up = {}

    def current(self, term):
        """The id under which this release knows `term`: itself, the term it is an alternative id of, or the
        replacement of an obsolete term. None if the release has no such term."""
        term = self.alt.get(term, term)
        for _ in range(10):
            if term not in self.obsolete:
                return term if term in self.terms else None
            term = self.replaced.get(term)
            if term is None:
                return None
            term = self.alt.get(term, term)
        return None

    def up(self, term):
        """`term` and all its ancestors along is_a and part_of."""
        result = self._up.get(term)
        if result is None:
            members = {term}
            for parent in self.parents[term]:
                members |= self.up(parent)
            result = self._up[term] = frozenset(members)
        return result

    def edges(self):
        """(child, 'isA' or 'partOf', parent) for the edges between terms of this release, sorted."""
        out = []
        for child in self.terms:
            out += [(child, 'isA', p) for p in self.is_a[child] if p in self.terms]
            out += [(child, 'partOf', p) for p in self.part_of[child] if p in self.terms]
        return sorted(out)


class Projection:
    """Reads the terms of a later release in the ontology of an earlier release.

    An annotation to the term u of the later release supports, in the earlier ontology, u itself if the earlier
    ontology has it, otherwise the nearest ancestors of u (in the later ontology) that the earlier ontology has, and
    the earlier terms that the later release folded into u (alternative ids and replacements). `implied(u)` adds the
    ancestors of these terms in the earlier ontology, so that a change of the ontology alone is never a loss.
    """

    def __init__(self, earlier, later):
        self.earlier, self.later = earlier, later
        self.merged = collections.defaultdict(set)
        for term in earlier.terms:
            now = later.current(term)
            if now is not None and now != term:
                self.merged[now].add(term)
        self._targets, self._implied = {}, {}

    def withdrawn(self, term):
        """True if the later release has no term for the earlier `term` (obsolete without replacement)."""
        return self.later.current(term) is None

    def targets(self, term):
        """Earlier terms that an annotation to the later `term` supports directly."""
        result = self._targets.get(term)
        if result is None:
            found = set(self.merged.get(term, ()))
            if term in self.earlier.terms:
                found.add(term)
            else:
                found |= self._nearest_known(term)
            result = self._targets[term] = frozenset(found)
        return result

    def implied(self, term):
        """Earlier terms that an annotation to the later `term` implies (targets and their earlier ancestors)."""
        result = self._implied.get(term)
        if result is None:
            members = set()
            for target in self.targets(term):
                members |= self.earlier.up(target)
            result = self._implied[term] = frozenset(members)
        return result

    def _nearest_known(self, term):
        found, seen, frontier = set(), {term}, [term]
        while frontier:
            node = frontier.pop()
            for parent in self.later.parents.get(node, ()):
                if parent in seen:
                    continue
                seen.add(parent)
                if parent in self.earlier.terms:
                    found.add(parent)
                else:
                    frontier.append(parent)
        return found
