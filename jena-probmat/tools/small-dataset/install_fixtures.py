"""Build disposable test data and install Java-generated plans by default."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
MODULE = HERE.parent.parent
REPO = MODULE.parent


def run(*args):
    subprocess.run([str(arg) for arg in args], cwd=REPO, check=True,
                   env={**os.environ, 'PYTHONUTF8': '1'})


def install(resources, planner):
    resources = resources.resolve()
    resources.mkdir(parents=True, exist_ok=True)
    names = ('probmat-small', 'probmat-small-plans', 'probmat-plan-regressions')
    for name in names:
        target = resources / name
        if target.is_symlink() or target.resolve().parent != resources:
            raise ValueError(f'Fixture target must be directly inside {resources}: {target}')

    if planner == 'java':
        mvn = shutil.which('mvn')
        if mvn is None:
            raise RuntimeError('Maven is required to build the Java planner')
        run(mvn, '-q', '-pl', 'jena-probmat', 'compile', 'dependency:copy-dependencies',
            '-Drat.skip=true', '-DincludeScope=runtime')
        java_home = os.environ.get('JAVA_HOME')
        java = Path(java_home) / 'bin' / 'java' if java_home else 'java'
        classpath = os.pathsep.join(str(MODULE / part) for part in ('target/classes', 'target/dependency/*'))

    run(sys.executable, HERE / 'build.py')
    with tempfile.TemporaryDirectory(prefix='.probmat-fixtures-', dir=resources) as temporary:
        staged = Path(temporary)
        data = staged / 'probmat-small'
        plans = staged / 'probmat-small-plans'
        shutil.copytree(HERE / 'data', data)
        if planner == 'java':
            for tbox in sorted(data.glob('*/tbox.ttl')):
                run(java, '-cp', classpath, 'org.probmat.planner.PlanGenerator', tbox, plans / tbox.parent.name)
        else:
            run(sys.executable, HERE.parent / 'plangen/plangen.py', data, plans)

        regressions = staged / names[2]
        run(sys.executable, HERE.parent / 'plangen/regression_fixtures.py', regressions,
            *(['--defer-tbox-plans'] if planner == 'java' else []))
        if planner == 'java':
            for tbox in sorted(regressions.glob('*/tbox.ttl')):
                bundle = tbox.parent / 'plans'
                run(java, '-cp', classpath, 'org.probmat.planner.PlanGenerator', tbox, bundle)
                for filename in ('rules.json', 'rules.jena'):
                    shutil.copy2(bundle / filename, tbox.parent / filename)
        for name in names:
            target = resources / name
            if target.exists():
                shutil.rmtree(target)
            (staged / name).rename(target)
    print(f'Installed test fixtures in {resources} (planner: {planner})')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--planner', choices=('java', 'python'), default='java',
                        help='planner for TBox families and regressions (default: java)')
    parser.add_argument('--resources', type=Path, default=MODULE / 'src/test/resources',
                        help='destination for disposable fixtures; existing fixture directories are replaced')
    args = parser.parse_args()
    install(args.resources, args.planner)


if __name__ == '__main__':
    main()
