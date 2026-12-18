#!/usr/bin/env python3
"""Builds the GO inputs of the evaluation: one engine input per species, its exact marginals and the errors of the
combination rules.

The probability of an uncertain triple of the input release is the rate at which the triples of its stratum were
retained from the release --fit-from to the input release, pooled over the ten species (golib/rates.py), raised to
the power r = days(input release, --until) / days(--fit-from, input release). A species that keeps fewer than 70% of
its genes between the two fitting releases contributes only its entry and node lines to the rates.

For every species S it writes OUTPUT/S/:
  engine/       the engine input (tbox.ttl, abox.ttl, events.jsonl, input.json)
  exact.tsv     gene, term and Pr(annotatedTo(gene, term)) for every derived annotation, roots included
  errors.json   per category of annotations below the roots, their number and the mean absolute difference between
                max, path noisy-or and support noisy-or and the exact marginal (golib/marginals.py)
  rates.json    the rate of every stratum that the species uses, and the level of pooling it comes from

DATA holds DATA/<date>/go-basic.obo and DATA/<date>/<species>.gaf.gz for both releases (fetch.py).

  python3 prepare.py --data DATA --output OUTPUT
  python3 prepare.py --data DATA --output OUTPUT --species pombase sgd
"""
import argparse
import datetime
import json
from pathlib import Path

from golib import engine
from golib.abox import Abox
from golib.marginals import Errors, Paths, gene_marginals, gene_scores
from golib.ontology import Ontology, Projection
from golib.rates import Outcome, Rates, survival
from golib.release import Release, retention, tair_locus_map

SPECIES = ('sgd', 'dictybase', 'tair', 'pombase', 'fb', 'wb', 'zfin', 'mgi', 'goa_human', 'goa_chicken')
#: a species that keeps fewer of its genes between the fitting releases gives no rates for gene-side triples
MIN_RETENTION = 0.7
#: probabilities of uncertain triples stay below this
CEILING = 1.0 - 1e-12


class Data:
    """The releases under one directory, read with the TAIR locus map of the TAIR files of `dates`."""

    def __init__(self, root, dates):
        self.root, self.dates = Path(root), tuple(sorted(set(dates)))
        self._ontology, self._release, self._gene_map = {}, {}, None

    def ontology(self, date):
        if date not in self._ontology:
            self._ontology[date] = Ontology(self.root / date / 'go-basic.obo')
        return self._ontology[date]

    def gene_map(self, species):
        if species != 'tair':
            return None
        if self._gene_map is None:
            self._gene_map = tair_locus_map([self.root / date / 'tair.gaf.gz' for date in self.dates
                                             if (self.root / date / 'tair.gaf.gz').exists()])
        return self._gene_map

    def release(self, species, date):
        key = (species, date)
        if key not in self._release:
            self._release[key] = Release(self.root / date / (species + '.gaf.gz'), self.ontology(date),
                                         self.gene_map(species))
        return self._release[key]

    def abox(self, species, date):
        return Abox(self.release(species, date).rows)


def days(start, end):
    return (datetime.date.fromisoformat(end) - datetime.date.fromisoformat(start)).days


def fit(data, fit_from, input_release):
    """species -> stratum -> (retained, trials) from fit_from to input_release, and the gene retention per species."""
    projection = Projection(data.ontology(fit_from), data.ontology(input_release))
    counts, kept = {}, {}
    for species in SPECIES:
        outcome = Outcome(data.release(species, input_release), projection)
        kept[species] = retention(data.release(species, fit_from).genes, outcome.genes)
        found = survival(data.abox(species, fit_from), outcome)
        if kept[species] < MIN_RETENTION:
            found = {key: c for key, c in found.items() if key[0] in ('L', 'N')}
        counts[species] = found
    return counts, kept


def prepare(data, species, input_release, rates, paths, output, meta):
    """Writes OUTPUT for one species and returns a summary."""
    onto, abox = data.ontology(input_release), data.abox(species, input_release)
    prob = {event: min(rates.rate(species, abox.stratum(event)), CEILING) for event in abox.events()}
    output.mkdir(parents=True)
    report = engine.write(output / 'engine', abox, onto, prob, dict(meta, species=species))
    errors = Errors()
    with (output / 'exact.tsv').open('x', encoding='utf-8') as stream:
        for gene in abox.genes:
            values = gene_marginals(abox, onto, prob, gene)
            for term in sorted(values):
                stream.write('%s\t%s\t%r\n' % (gene, term, values[term]))
            scores = gene_scores(abox, paths, prob, gene)
            for term in sorted(scores):
                category, *rules = scores[term]
                errors.add(category, values[term], rules)
    (output / 'errors.json').write_text(json.dumps(dict(meta, species=species, **errors.report()), indent=1,
                                                   sort_keys=True) + '\n', encoding='utf-8')
    used = {json.dumps(list(stratum)): {'level': level if level == 'species' else list(level), 'retained': k,
                                        'trials': n, 'rate': value}
            for (s, stratum), (level, k, n, value) in sorted(rates.used.items()) if s == species}
    (output / 'rates.json').write_text(json.dumps(dict(meta, species=species, strata=used), indent=1,
                                                  sort_keys=True) + '\n', encoding='utf-8')
    return {'species': species, 'uncertain_triples': report['uncertain_triples'],
            'asserted_triples': report['asserted_triples'], 'annotations': errors.count['all']}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--data', type=Path, required=True, help='directory with one subdirectory per release date')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--species', nargs='+', choices=SPECIES, default=list(SPECIES))
    parser.add_argument('--input-release', default='2017-01-01', help='the release that becomes the input graph')
    parser.add_argument('--fit-from', default='2014-01-01', help='the earlier release of the fitting period')
    parser.add_argument('--until', default='2020-01-01', help='the end of the period that the probabilities cover')
    parser.add_argument('--min-trials', type=int, default=30, help='fewer trials make a stratum back off')
    args = parser.parse_args(argv)
    data = Data(args.data, (args.fit_from, args.input_release))
    counts, kept = fit(data, args.fit_from, args.input_release)
    power = days(args.input_release, args.until) / days(args.fit_from, args.input_release)
    rates = Rates(counts, args.min_trials, power)
    meta = {'input_release': args.input_release, 'fit_from': args.fit_from, 'until': args.until, 'power': power,
            'min_trials': args.min_trials}
    paths = Paths(data.ontology(args.input_release))
    for species in args.species:
        summary = prepare(data, species, args.input_release, rates, paths, args.output / species, meta)
        summary['gene_retention_in_fitting_period'] = kept[species]
        print(json.dumps(summary, sort_keys=True), flush=True)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
