#!/usr/bin/env python3
"""Hypothesis inventory of the theorems cited in PROOF_MAP.md (audit tool).

Writes audit/hypotheses.tsv: theorem, hypothesis name, binder kind (expl/impl/inst), type.
Runs Lean against the built project given by --built (as check.py, default mode: the vendored
sources must be identical to the built ones; check.py verifies this)."""
import json, os, re, subprocess, sys, tempfile
from pathlib import Path

root = Path(__file__).resolve().parents[1]
built = Path(sys.argv[sys.argv.index('--built') + 1]) if '--built' in sys.argv else \
    Path('../paper/Lean')
toolchain = (built / 'lean-toolchain').read_text().strip()
tc = Path.home() / '.elan' / 'toolchains' / toolchain.replace('/', '--').replace(':', '---')
manifest = json.loads((built / 'lake-manifest.json').read_text())
paths = [built / '.lake' / 'packages' / p['name'] / '.lake' / 'build' / 'lib' / 'lean' for p in manifest['packages']]
base = sorted(p.stem for p in (root / 'ResidualProcesses').glob('*.lean'))
ext = sorted(p.stem for p in (root / 'Paper0').glob('*.lean'))
names = sorted(set(re.findall(r"`((?:ResidualProcesses|P0)(?:\.[A-Za-z0-9_'!?₀-₉]+)+)`",
                              (root / 'PROOF_MAP.md').read_text())))
tool = (root / 'tools' / 'Inventory.lean').read_text().replace('import Lean\n', '')
with tempfile.TemporaryDirectory() as tmp:
    tmp = Path(tmp)
    env = os.environ.copy()
    lp = [tmp] + [p for p in paths if p.is_dir()] + [built / '.lake' / 'build' / 'lib' / 'lean', tc / 'lib' / 'lean']
    env['LEAN_PATH'] = os.pathsep.join(map(str, lp))
    deps = {m: re.findall(r'^import Paper0\.(\w+)', (root / 'Paper0' / f'{m}.lean').read_text(), re.M)
            for m in ext}
    order, seen = [], set()
    def visit(m):
        if m not in seen:
            seen.add(m)
            for d in deps[m]:
                visit(d)
            order.append(m)
    for m in ext:
        visit(m)
    for m in order:   # extension modules in dependency order
        (tmp / 'Paper0').mkdir(exist_ok=True)
        r = subprocess.run([str(tc / 'bin' / 'lean'), '-R', str(root), '-o', str(tmp / 'Paper0' / f'{m}.olean'),
                            str(root / 'Paper0' / f'{m}.lean')], cwd=root, env=env, text=True, capture_output=True)
        if r.returncode:
            sys.exit(r.stdout + r.stderr)
    src = ('import Lean\n' + ''.join(f'import ResidualProcesses.{m}\n' for m in base)
           + ''.join(f'import Paper0.{m}\n' for m in ext) + tool + '\n'
           + ''.join(f'#hyps {n}\n' for n in names))
    (tmp / 'Inv.lean').write_text(src)
    r = subprocess.run([str(tc / 'bin' / 'lean'), str(tmp / 'Inv.lean')], cwd=root, env=env, text=True,
                       capture_output=True)
out = r.stdout + r.stderr
rows = [l.split('\t', 1)[1] for l in out.splitlines() if l.startswith('HYP\t')]
done = re.findall(r'HYPS-BEGIN (\S+) (\d+)', out)
(root / 'audit').mkdir(exist_ok=True)
(root / 'audit' / 'hypotheses.tsv').write_text('theorem\thypothesis\tkind\ttype\n' + '\n'.join(rows) + '\n')
print(f'{len(done)} of {len(names)} theorems, {len(rows)} hypotheses; errors: {out.count("error:")}')
if 'error:' in out:
    print('\n'.join(l for l in out.splitlines() if 'error:' in l)[:3000])
