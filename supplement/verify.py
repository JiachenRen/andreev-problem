"""Clean build, inspection of theorem types, and Lean kernel replay. No downloads."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import os
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
SRC = ROOT / 'formal'
FILES = 'Reflect Geometry Grid Clauses Pack Fields Padding Projection Construction Rate'.split()

TYPES = """import Rate
import Projection

open Andreev
#print Andreev.Idx
#print Andreev.Input
#print Andreev.Table
#print Andreev.Formula
#print Andreev.trueAt
#print Andreev.sat
#print Andreev.Models
#print Andreev.Word
#print Andreev.ev
#print Andreev.fits
#print Andreev.Answers
#print Andreev.dropPoint
#print Andreev.Isolated
#print Andreev.Realizes
#print Andreev.cost
#check Andreev.ev_poly
#check Andreev.Mirror.reflect
#check Andreev.Mirror.Pad.extend
#check Andreev.Mirror.Pad.unique
#check Andreev.gridIso
#check Andreev.site_size
#check Andreev.at_site_intro
#check Andreev.corner_option
#check Andreev.nonempty_lists
#check Andreev.base
#check Andreev.active_bound
#check Andreev.untouched
#check Andreev.lift_many
#check Andreev.prescribed
#check Andreev.main_reduction
#check Andreev.fixed_rate
#check Andreev.counts
#check Andreev.model_iff
#print Andreev.masked
#check Andreev.anchor_entry
#check Andreev.mask_iff
#print axioms Andreev.prescribed
#print axioms Andreev.main_reduction
#print axioms Andreev.fixed_rate
#print axioms Andreev.counts
#print axioms Andreev.mask_iff
"""

def run(lean, ml, build):
    lib = ml / '.lake'
    deps = [build, lib / 'build/lib']
    deps.extend(p / 'build/lib' for p in sorted((lib / 'packages').glob('*/.lake')))
    if not (deps[1] / 'Mathlib/FieldTheory/Finite/GaloisField.olean').is_file():
        raise SystemExit('First build Mathlib v4.12.0, or obtain its matching cache.')
    if (ml / 'lean-toolchain').read_text().strip() != 'leanprover/lean4:v4.12.0':
        raise SystemExit('Use Mathlib v4.12.0.')
    if sorted(p.stem for p in SRC.glob('*.lean')) != sorted(FILES):
        raise SystemExit('Unexpected or missing local modules.')
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, deps)), LEAN_NUM_THREADS='3')

    def call(*args):
        p = subprocess.run([lean, *args], cwd=build, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
        s = p.stdout.decode('utf-8', 'replace').replace('\r\n', '\n').rstrip()
        if s:
            print(s, flush=True)
        if p.returncode or 'warning:' in s:
            raise SystemExit('Verification failed.')
        return s

    if 'version 4.12.0,' not in call('--version'):
        raise SystemExit('Use Lean 4.12.0.')
    print('Mathlib lake-manifest.json SHA256', sha256((ml/'lake-manifest.json').read_bytes()).hexdigest())
    for name in FILES:
        p = SRC / (name + '.lean')
        if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|partial|implemented_by)\b',
                     p.read_text(encoding='utf-8')):
            raise SystemExit(f'Inspect proof source {name}.')
        shutil.copyfile(p, build / p.name)
        print('Compile', p.name, flush=True)
        call('-s', '65536', '-o', name + '.olean', p.name)
    (build / 'Statements.lean').write_bytes(TYPES.encode('utf-8'))
    call('-s', '65536', 'Statements.lean')
    print('Local theorem declarations including compiler-generated lemmas', flush=True)
    call('-s', '65536', '--run', ROOT / 'Replay.lean', *FILES)

if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--lean', type=Path, required=True, help='Path to Lean 4.12.0 executable')
    parser.add_argument('--mathlib', type=Path, required=True, help='Built Mathlib root, version 4.12.0')
    args = parser.parse_args()
    with TemporaryDirectory(prefix='andreev-') as td:
        run(args.lean.resolve(), args.mathlib.resolve(), Path(td).resolve())
