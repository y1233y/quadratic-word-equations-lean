#!/usr/bin/env python3
"""Rebuild generated Lean tables in isolation and compare the source files."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
GENERATORS = (
    'paper_exchange', 'paper_eight_states', 'fixed_seven', 'paper_seven',
    'paper_exchange_routes', 'paper_entry', 'paper_six', 'paper_tail_six',
    'seven', 'five_six', 'reversible_five', 'reversible_six', 'near', 'positive',
)


def main():
    with TemporaryDirectory(prefix='qwe-tables-') as temporary:
        copy = Path(temporary)
        (copy / 'Qwe').mkdir()
        (copy / 'tools').mkdir()
        for script in (ROOT / 'tools').glob('*.py'):
            shutil.copyfile(script, copy / 'tools' / script.name)
        env = dict(os.environ, PYTHONHASHSEED='0', PYTHONUTF8='1', PYTHONOPTIMIZE='0')
        for name in GENERATORS:
            print('Running', name, flush=True)
            run = subprocess.run([sys.executable, '-B', 'tools/gen_' + name + '.py'],
                                 cwd=copy, env=env, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, text=True)
            if run.returncode:
                sys.exit(run.stdout or 'Generation failed in ' + name)
        actual = sorted(p.relative_to(copy) for p in (copy / 'Qwe').glob('*.lean'))
        expected = (ROOT / 'tools' / 'generated.txt').read_text(encoding='utf-8').splitlines()
        if [p.as_posix() for p in actual] != expected:
            sys.exit('Unexpected set of generated files')
        differing = [str(p) for p in actual if (copy/p).read_bytes() != (ROOT/p).read_bytes()]
        if differing:
            sys.exit('Differences in ' + ', '.join(differing))
        print('Matched', len(actual), 'generated Lean files byte for byte.')


if __name__ == '__main__':
    main()
