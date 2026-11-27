#!/usr/bin/env python3
"""Collect, per LaTeX label of paper 0, the base-library theorems that the proof maps of the
companion papers cite for it (paper2/lean/PROOF_MAP.md and paper1/lean/PROOF_MAP.md, the
16 October 2026 statement table and the detailed section tables).  Output: tools/label_names.json.
Used once to assemble PROOF_MAP.md and the module list; kept for traceability."""
import json, re, sys
from pathlib import Path

root = Path(__file__).resolve().parents[2].parent   # .../multi_level_GOF
LABELS = ['prop:gaussian-O', 'lem:projected-noise', 'lem:projected-anticoncentration',
          'lem:radial-conditioning', 'lem:orthogonality', 'lem:modulus', 'prop:O3-sufficient',
          'thm:oracle', 'cor:FO', 'thm:estimated', 'thm:secondary', 'prop:pvalues',
          'lem:implemented-indicator', 'lem:sampled-ks', 'prop:implemented-pvalues',
          'prop:minp-scales', 'prop:ml-F', 'lem:covering', 'lem:dyadic-modulus',
          'lem:finite-gaussian-limit', 'lem:constructed-functional', 'lem:localized-geometries',
          'lem:tight-finite-approximation', 'lem:anchored-supremum', 'lem:marked-supremum',
          'prop:finite-rank-main', 'thm:power', 'prop:mean-function']
NAME = re.compile(r"`ResidualProcesses\.([A-Za-z0-9_']+(?:\.[A-Za-z0-9_']+)*)`")
out = {l: [] for l in LABELS}

def scan(path, ranges, statement_table=False):
    lines = path.read_text(encoding='utf-8').splitlines()
    for a, b in ranges:
        current = []
        for line in lines[a - 1:b]:
            if not line.startswith('|'):
                current = []
                continue
            cells = line.split('|')
            first = cells[1].strip() if len(cells) > 1 else ''
            second = cells[2].strip() if len(cells) > 2 else ''
            key = second if statement_table else first
            if first:   # a new row (continuation rows have an empty first cell)
                labs = re.findall(r'`([a-z]+:[A-Za-z0-9-]+)`', key)
                current = [l for l in labs if l in out]
            for l in current:
                for n in NAME.findall(line):
                    if n not in out[l]:
                        out[l].append(n)

scan(root / 'paper2/lean/PROOF_MAP.md', [(49, 72)], statement_table=True)
scan(root / 'paper2/lean/PROOF_MAP.md', [(176, 330), (389, 402)])
scan(root / 'paper1/lean/PROOF_MAP.md', [(29, 45)], statement_table=True)
scan(root / 'paper1/lean/PROOF_MAP.md', [(205, 235)])
json.dump(out, open(Path(__file__).with_name('label_names.json'), 'w'), indent=1)
for l in LABELS:
    print(f'{l}: {len(out[l])}')
