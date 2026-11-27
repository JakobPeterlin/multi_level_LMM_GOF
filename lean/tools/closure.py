#!/usr/bin/env python3
"""Compute the base modules that paper 0 needs: the modules declaring the theorems of
tools/label_names.json, direct imports of Paper0 sources, tools/extra_modules.txt and their transitive import closure in the
built project (default ../paper/Lean).
Writes tools/modules.txt (one module per line).  With --vendor, copies exactly these sources
(byte for byte) into ResidualProcesses/ of this folder and writes the root ResidualProcesses.lean;
modules no longer needed are removed from ResidualProcesses/."""
import json, re, shutil, sys
from pathlib import Path

here = Path(__file__).resolve().parent
lean = here.parent
built = Path(sys.argv[sys.argv.index('--built') + 1]) if '--built' in sys.argv else \
    Path('../paper/Lean')
src = built / 'ResidualProcesses'
mods = {p.stem for p in src.glob('*.lean')}
text = {m: (src / f'{m}.lean').read_text(encoding='utf-8') for m in mods}
imports = {m: set(re.findall(r'^import ResidualProcesses\.(\w+)', text[m], re.M)) for m in mods}

names = sorted({n for v in json.load(open(here / 'label_names.json')).values() for n in v})
needed, unresolved = set(), []
for n in names:
    head = n.split('.')[0]
    if head in mods:
        needed.add(head)
        continue
    last = n.split('.')[-1]
    hits = [m for m in mods if re.search(rf"^(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:theorem|lemma)\s+{re.escape(last)}\b",
                                         text[m], re.M)]
    if len(hits) == 1:
        needed.add(hits[0])
    else:
        unresolved.append((n, hits))
extra = here / 'extra_modules.txt'
if extra.exists():
    needed |= set(extra.read_text().split())
for source in (lean / 'Paper0').glob('*.lean'):
    needed.update(re.findall(r'^import ResidualProcesses\.(\w+)', source.read_text(), re.M))
if unresolved:
    sys.exit(f'unresolved names: {unresolved}')
closure, stack = set(), list(needed)
while stack:
    m = stack.pop()
    if m not in closure:
        closure.add(m)
        stack.extend(imports[m])
lines = sum(text[m].count('\n') for m in closure)
(here / 'modules.txt').write_text(''.join(f'{m}\n' for m in sorted(closure)))
print(f'{len(names)} mapped theorems in {len(needed)} modules; closure {len(closure)} modules, {lines} lines')
if '--vendor' in sys.argv:
    dst = lean / 'ResidualProcesses'
    dst.mkdir(exist_ok=True)
    for p in dst.glob('*.lean'):
        if p.stem not in closure:
            p.unlink()
    for m in closure:
        shutil.copyfile(src / f'{m}.lean', dst / f'{m}.lean')
    (lean / 'ResidualProcesses.lean').write_text(''.join(f'import ResidualProcesses.{m}\n' for m in sorted(closure)))
    print(f'vendored {len(closure)} modules into {dst}')
