#!/usr/bin/env python3
"""Downloads the GO releases that prepare.py reads and checks their sha256.

  DATA/<date>/go-basic.obo         the ontology of the release
  DATA/<date>/<species>.gaf.gz     the annotations of a species in the release

Files come from https://release.geneontology.org/<date>/. A file that is already there with the expected digest is
kept.

  python3 fetch.py --data DATA
"""
import argparse
import hashlib
import os
import sys
import urllib.request
from pathlib import Path

RELEASE = 'https://release.geneontology.org/{date}/{path}'
SHA256 = {
    '2014-01-01/dictybase.gaf.gz': '28dfdfdcd1155a4788ca6a941e150cbd146cf1427e4ab743b7c7af8011b2fbfb',
    '2014-01-01/fb.gaf.gz': '362b0d6098f0df8034f7475c90f362084fd686fd13f92db3d001069cc4b7c03b',
    '2014-01-01/goa_chicken.gaf.gz': 'd0b4c67c1409c489d41d9e9d6b7d40a67021aa2b30ac41344ba421c75d91e786',
    '2014-01-01/goa_human.gaf.gz': '337d7e7ae0d8d2dc8329cc62d7b9c10d4a9a613aa081032b65fa66b8c9f20ae9',
    '2014-01-01/go-basic.obo': 'dbd97d9c59009d4eb30f02c9b75747978785aa60b18a9e52eee9913f9e528a8b',
    '2014-01-01/mgi.gaf.gz': 'f582f405b587dc2f5b159948b9fbcd6afc4d7f9ad6c48cb8fc84316f36b65c6d',
    '2014-01-01/pombase.gaf.gz': '2ad6307eb0314753eccfdf8998cb4071029350961173e46f4f206cc810176f78',
    '2014-01-01/sgd.gaf.gz': '6f07115f77d4d501db6c77dbfff50cd1002cd342d3be1f13f49a52efa352c4f2',
    '2014-01-01/tair.gaf.gz': 'f2ca1e3c308758af5a41dc776b8344e36ec9cabedc2924a342f8f91c8be554c6',
    '2014-01-01/wb.gaf.gz': '922de5221016b45c51f68199938dc823dd6d77ed8a67d40f90f76291e3f24555',
    '2014-01-01/zfin.gaf.gz': '02356e44a193a5272c3046fc6acc0730803e282039e153460e765099ef534206',
    '2017-01-01/dictybase.gaf.gz': 'ae9c2530a8521c33c99ebad864bf0afeaad0e6bd6b31ec701dc340897bb20685',
    '2017-01-01/fb.gaf.gz': '0c241e1e824335edc5483b6f674200c2ebdd4983e1f5a7f924471ef13d3579f2',
    '2017-01-01/goa_chicken.gaf.gz': '6f5f2a6d2734567119a22ed1f47ae5700e09401ff824271edeb023bef4656a5a',
    '2017-01-01/goa_human.gaf.gz': '2cd3d2a993189d372d1f1a8a21588ffefcd51efaf8307be98b5c286539e8ded2',
    '2017-01-01/go-basic.obo': 'd1b2497a808f61853c64a349f547769d6623ec299f4bc9f4e2a6a16e52a71724',
    '2017-01-01/mgi.gaf.gz': '9623e87402a54aee7715135eb28bd0a75c8b34713cb9e71171d766147b04565c',
    '2017-01-01/pombase.gaf.gz': 'ee62df00a7cd100ba5628f712a967db7c29aab5159a9c3858b802e9d2315e3c5',
    '2017-01-01/sgd.gaf.gz': 'ec66122fce3b90681171a3f0466a8b42b60cb0b2d2703a5268ad3b9a205da3d3',
    '2017-01-01/tair.gaf.gz': '01531ae4f45270394432419441d4225279bce3804424d6d2aa1dd1cde390e503',
    '2017-01-01/wb.gaf.gz': 'feabb99c32f923aef085007bf36c8902b19536e991e37392f72ce4e8cae6008c',
    '2017-01-01/zfin.gaf.gz': '5b6077025e17f657a8d0296ca3dc8b9c865c673a5923cd208f3071555d114899',
}


def sha256(path):
    digest = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1 << 20), b''):
            digest.update(block)
    return digest.hexdigest()


def url(name):
    date, file = name.split('/')
    path = 'ontology/go-basic.obo' if file == 'go-basic.obo' else 'annotations/' + file
    return RELEASE.format(date=date, path=path)


def download(source, target):
    target.parent.mkdir(parents=True, exist_ok=True)
    partial = target.with_name(target.name + '.part')
    request = urllib.request.Request(source, headers={'User-Agent': 'python-urllib'})
    with urllib.request.urlopen(request, timeout=600) as response, partial.open('wb') as out:
        for block in iter(lambda: response.read(1 << 20), b''):
            out.write(block)
    os.replace(partial, target)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--data', type=Path, required=True)
    args = parser.parse_args(argv)
    wrong = []
    for name, expected in sorted(SHA256.items()):
        target = args.data / name
        if not (target.exists() and sha256(target) == expected):
            download(url(name), target)
        found = sha256(target)
        print('%s %s %s' % ('ok' if found == expected else 'DIFFERS', found, name), flush=True)
        if found != expected:
            wrong.append(name)
    return 1 if wrong else 0


if __name__ == '__main__':
    sys.exit(main())
