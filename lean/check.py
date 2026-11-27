#!/usr/bin/env python3
"""Check the Lean development of paper 0 against a built copy of the base library.

Usage (from any directory):

    python3 check.py [--built PATH] [--full] [--log FILE]

--built names a Lean project that has the pinned toolchain (lean-toolchain), a built Mathlib at the
revision pinned in lake-manifest.json and built base modules ResidualProcesses.* (by default this local project after lake build).  Nothing is written there; all
compiler output goes to a temporary directory.  The script

 1. checks that ResidualProcesses/ holds exactly the modules imported by ResidualProcesses.lean and
    that their imports stay inside this folder (a closed import closure);
 2. checks that every vendored module is byte-identical to the module of the same name in --built;
 3. rejects `sorry`, `admit` and `axiom` declarations in every source of the bundle (comments
    removed);
 4. confirms that the built .olean files of --built belong to these sources: for every vendored
    module the source hash recorded by Lake in its .trace equals the hash of the source, and the
    .olean equals the hash recorded in .olean.hash (with --full the vendored modules are instead
    recompiled from source, in dependency order, into the temporary directory, and those .olean
    files are used below);
 5. compiles the extension modules Paper0/*.lean (namespace P0: the audit witnesses and the
    statements added for paper 0) in dependency order;
 6. runs an environment audit: every declaration of the modules ResidualProcesses.* and Paper0.*
    may depend only on the axioms propext, Classical.choice and Quot.sound; every Lean name cited
    in PROOF_MAP.md must exist; and every LaTeX label of tools/labels.txt must occur in PROOF_MAP.md.
It prints the counts of modules, lines and declarations and exits with status 0 only if every step
passes.
"""
import argparse, datetime, hashlib, json, os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
parser.add_argument('--built', type=Path, default=root)
parser.add_argument('--full', action='store_true', help='recompile the vendored base modules too')
parser.add_argument('--log', type=Path, help='also write the output to this file')
parser.add_argument('--jobs', type=int, default=max(1, (os.cpu_count() or 2) // 2))
args = parser.parse_args()
built = args.built.resolve()
out_lines = []


def say(msg=''):
    print(msg, flush=True)
    out_lines.append(msg)


def fail(msg):
    say(f'FAILED: {msg}')
    finish(1)


def finish(code):
    if args.log:
        args.log.parent.mkdir(parents=True, exist_ok=True)
        args.log.write_text('\n'.join(out_lines) + '\n')
    sys.exit(code)


def strip_comments(text):
    text = re.sub(r'/-.*?-/', '', text, flags=re.S)
    return re.sub(r'--[^\n]*', '', text)


say(f'paper 0 Lean check, {datetime.datetime.now().strftime("%Y-%m-%d %H:%M")}')
say(f'command: python3 check.py --built {built}' + (' --full' if args.full else ''))

# 1. module list and closed import closure
base_dir = root / 'ResidualProcesses'
base = sorted(p.stem for p in base_dir.glob('*.lean'))
listed = re.findall(r'^import ResidualProcesses\.(\w+)\s*$', (root / 'ResidualProcesses.lean').read_text(), re.M)
if sorted(listed) != base:
    fail(f'ResidualProcesses.lean and ResidualProcesses/ differ: {sorted(set(listed) ^ set(base))}')
imports = {}
for m in base:
    imports[m] = re.findall(r'^import ResidualProcesses\.(\w+)', (base_dir / f'{m}.lean').read_text(), re.M)
    missing = set(imports[m]) - set(base)
    if missing:
        fail(f'{m} imports modules outside the bundle: {sorted(missing)}')
ext_dir = root / 'Paper0'
ext = sorted(p.stem for p in ext_dir.glob('*.lean'))
ext_imports = {}
for m in ext:
    text = (ext_dir / f'{m}.lean').read_text()
    ext_imports[m] = re.findall(r'^import Paper0\.(\w+)', text, re.M)
    bad = set(re.findall(r'^import ResidualProcesses\.(\w+)', text, re.M)) - set(base)
    bad |= set(ext_imports[m]) - set(ext)
    if bad:
        fail(f'Paper0.{m} imports modules outside the bundle: {sorted(bad)}')
say(f'PASS module list: {len(base)} base modules (closed under import), {len(ext)} extension modules')

# 2. identical to the built project
for m in base:
    other = built / 'ResidualProcesses' / f'{m}.lean'
    if not other.exists() or other.read_bytes() != (base_dir / f'{m}.lean').read_bytes():
        fail(f'ResidualProcesses.{m} differs from {other}')
say(f'PASS sources: all {len(base)} vendored modules byte-identical to {built}/ResidualProcesses')

# 3. no sorry, admit or axiom
sources = [base_dir / f'{m}.lean' for m in base] + [ext_dir / f'{m}.lean' for m in ext]
for path in sources:
    code = strip_comments(path.read_text())
    if re.search(r'\b(sorry|admit)\b', code) or re.search(r'^\s*(private\s+)?axiom\s', code, re.M):
        fail(f'{path.name} contains sorry, admit or an axiom declaration')
lines_base = sum((base_dir / f'{m}.lean').read_text().count('\n') for m in base)
lines_ext = sum((ext_dir / f'{m}.lean').read_text().count('\n') for m in ext)
say(f'PASS no sorry/admit/axiom in {len(sources)} sources ({lines_base} + {lines_ext} = '
    f'{lines_base + lines_ext} lines)')

# toolchain and search path of the built project (constructed directly; nothing runs in --built)
toolchain = (built / 'lean-toolchain').read_text().strip()
if toolchain != (root / 'lean-toolchain').read_text().strip():
    fail('lean-toolchain differs from the built project')
manifest = json.loads((built / 'lake-manifest.json').read_text())
own_manifest = json.loads((root / 'lake-manifest.json').read_text())
if [(p['name'], p['rev']) for p in manifest['packages']] != [(p['name'], p['rev']) for p in own_manifest['packages']]:
    fail('lake-manifest.json pins differ from the built project')
tc_dir = Path.home() / '.elan' / 'toolchains' / toolchain.replace('/', '--').replace(':', '---')
lean = tc_dir / 'bin' / 'lean'
pkg_paths = [built / '.lake' / 'packages' / p['name'] / '.lake' / 'build' / 'lib' / 'lean' for p in manifest['packages']]
built_lib = built / '.lake' / 'build' / 'lib' / 'lean'
pkg_paths = [p for p in pkg_paths if p.is_dir()]   # packages without build output are not imported
if not any(p.parts[-5] == 'mathlib' for p in pkg_paths):
    fail('the built project has no built Mathlib')


def topo(mods, deps):
    order, seen = [], set()
    def visit(m):
        if m in seen:
            return
        seen.add(m)
        for d in deps[m]:
            visit(d)
        order.append(m)
    for m in mods:
        visit(m)
    return order


with tempfile.TemporaryDirectory(prefix='paper0-lean-') as tmp:
    tmp = Path(tmp)
    # 4. freshness of the built .olean files, or full recompilation
    if not args.full:
        hash_args = []
        for m in base:
            hash_args += [str(base_dir / f'{m}.lean'), str(built_lib / 'ResidualProcesses' / f'{m}.olean')]
        proc = subprocess.run([str(lean), '--run', str(root / 'tools' / 'hashes.lean')] + hash_args,
                              text=True, capture_output=True)
        if proc.returncode:
            fail('hash computation: ' + proc.stdout + proc.stderr)
        hashes = {}
        for line in proc.stdout.splitlines():
            h, path = line.split(' ', 1)
            hashes[path] = h
        for m in base:
            trace = json.loads((built_lib / 'ResidualProcesses' / f'{m}.trace').read_text())
            flat = json.dumps(trace['inputs'])
            recorded = re.findall(r'"[^"]*/ResidualProcesses/' + m + r'\.lean", "([0-9a-f]{16})"', flat)
            if recorded != [hashes[str(base_dir / f'{m}.lean')]]:
                fail(f'built ResidualProcesses.{m} was compiled from a different source (trace {recorded})')
            olean_hash = (built_lib / 'ResidualProcesses' / f'{m}.olean.hash').read_text().strip()
            if olean_hash != hashes[str(built_lib / 'ResidualProcesses' / f'{m}.olean')] or \
                    not trace['outputs']['o'][0].startswith(olean_hash):
                fail(f'built ResidualProcesses.{m}.olean does not match its recorded hash')
        say(f'PASS built project: the {len(base)} .olean files were compiled from these sources '
            f'(Lake source hashes and .olean hashes agree)')
        lean_path = [tmp] + pkg_paths + [built_lib, tc_dir / 'lib' / 'lean']
    else:
        lean_path = [tmp] + pkg_paths + [tc_dir / 'lib' / 'lean']
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join(str(p) for p in lean_path)

    def compile_module(path, olean):
        olean.parent.mkdir(parents=True, exist_ok=True)
        proc = subprocess.run([str(lean), '-R', str(root), '-o', str(olean), str(path)], cwd=root, env=env,
                              text=True, capture_output=True)
        log = proc.stdout + proc.stderr
        if proc.returncode or 'error:' in log or "declaration uses 'sorry'" in log:
            return log or f'exit status {proc.returncode}'
        return None

    if args.full:
        order = topo(base, imports)
        futures, done = {}, {}
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            def submit(m):
                for d in imports[m]:
                    done[d].result() if d in done else None
                err = compile_module(base_dir / f'{m}.lean', tmp / 'ResidualProcesses' / f'{m}.olean')
                if err:
                    raise RuntimeError(f'ResidualProcesses.{m}:\n{err}')
                return m
            # submit in topological order; a task waits for its imports, which were submitted earlier
            for m in order:
                done[m] = pool.submit(submit, m)
            for m in order:
                try:
                    done[m].result()
                except RuntimeError as e:
                    fail(str(e))
        root_err = compile_module(root / 'ResidualProcesses.lean', tmp / 'ResidualProcesses.olean')
        if root_err:
            fail('ResidualProcesses.lean:\n' + root_err)
        say(f'PASS full recompilation: {len(base)} base modules compiled from source')

    # 5. extension modules
    for m in topo(ext, ext_imports):
        err = compile_module(ext_dir / f'{m}.lean', tmp / 'Paper0' / f'{m}.olean')
        if err:
            fail(f'Paper0.{m}:\n{err}')
        say(f'PASS Paper0.{m}')

    # 6. environment audit and proof-map names
    proof_map = (root / 'PROOF_MAP.md').read_text()
    cited = sorted(set(re.findall(r"`((?:ResidualProcesses|P0)(?:\.[A-Za-z0-9_'!?₀-₉]+)+)`", proof_map)))
    (tmp / 'cited.txt').write_text('\n'.join(cited))
    labels = (root / 'tools' / 'labels.txt').read_text().split()
    # the theorem-like labels of the manuscript (main text and supplement), when it is present
    paper = root.parent
    docs = [d for d in [paper / 'main.tex', paper / 'supplement.tex'] if d.exists()]
    docs += sorted((paper / 'sections').glob('*.tex')) if (paper / 'sections').is_dir() else []
    for doc in docs:
        labels += re.findall(r'\\begin\{(?:theorem|lemma|proposition|corollary)\}(?:\[[^\]]*\])?\s*'
                             r'(?:%[^\n]*\n\s*)*\\label\{([^}]+)\}', doc.read_text())
    labels = sorted(set(labels))
    missing = [l for l in labels if f'`{l}`' not in proof_map]
    if missing:
        fail(f'PROOF_MAP.md lacks the labels {missing}')
    audit = tmp / 'EnvAudit.lean'
    audit.write_text('import Lean\n' + ''.join(f'import ResidualProcesses.{m}\n' for m in base) + ''.join(f'import Paper0.{m}\n' for m in ext) + r'''
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut total := 0
  let mut named := 0
  let mut theorems := 0
  let mut mods : Std.HashSet Name := {}
  for (n, info) in env.constants.toList do
    let some m := env.getModuleIdxFor? n | continue
    let mn := env.header.moduleNames[m.toNat]!
    unless (`ResidualProcesses).isPrefixOf mn || (`Paper0).isPrefixOf mn do continue
    mods := mods.insert mn
    total := total + 1
    let axioms ← Lean.collectAxioms n
    let bad := axioms.filter fun a => a != ``propext && a != ``Classical.choice && a != ``Quot.sound
    unless bad.isEmpty do throwError "Unapproved axioms in {n}: {bad}"
    unless n.isInternal do
      named := named + 1
      if info matches .thmInfo _ then theorems := theorems + 1
  let cited ← IO.FS.lines "''' + str(tmp / 'cited.txt') + r'''"
  let mut unknown := #[]
  for c in cited do
    if c.isEmpty then continue
    let n := c.toName
    unless env.contains n do unknown := unknown.push c
  unless unknown.isEmpty do throwError "PROOF_MAP.md cites unknown names: {unknown}"
  logInfo m!"AUDIT modules={mods.size} declarations={total} named={named} theorems={theorems} cited={cited.size}"
''')
    proc = subprocess.run([str(lean), str(audit)], cwd=root, env=env, text=True, capture_output=True)
    log = proc.stdout + proc.stderr
    match = re.search(r'AUDIT modules=(\d+) declarations=(\d+) named=(\d+) theorems=(\d+) cited=(\d+)', log)
    if proc.returncode or not match:
        fail('environment audit:\n' + log)
    mods_n, total, named, theorems, cited_n = match.groups()
    say(f'PASS axiom audit: {total} declarations in {mods_n} modules ({named} named, of which {theorems} '
        f'theorems) depend only on propext, Classical.choice, Quot.sound')
    say(f'PASS PROOF_MAP.md: {cited_n} cited Lean names exist; all {len(labels)} labels present '
        f'(tools/labels.txt and the theorem-like labels of the manuscript in {paper})')
    say(subprocess.run([str(lean), '--version'], text=True, capture_output=True).stdout.strip())
    say(f'Mathlib {[p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"][0]}')
    digest = hashlib.sha256(b''.join(p.read_bytes() for p in sorted(sources))).hexdigest()
    say(f'sha256 of the {len(sources)} sources (sorted by path, concatenated): {digest}')
say('ALL CHECKS PASSED')
finish(0)
