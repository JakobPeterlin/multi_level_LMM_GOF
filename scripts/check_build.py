#!/usr/bin/env python3
"""Sanity checks for the compiled paper-0 manuscript (main.pdf, supplement.pdf):
unresolved references, errors, page counts, overfull boxes, the statement
numbering of the main text and the length of the abstract."""
from pathlib import Path
import re, subprocess, sys

ROOT = Path(__file__).resolve().parents[1]
problems = []

def check_log(name):
    log = (ROOT / f'{name}.log').read_text(errors='replace')
    for pat in ['LaTeX Error', 'undefined', 'multiply defined', 'Missing',
                'Float too large', 'Overfull \\vbox']:
        hits = [l for l in log.splitlines() if pat in l and 'Token not allowed' not in l]
        if pat == 'undefined':
            hits = [l for l in hits if 'Reference' in l or 'Citation' in l or 'There were' in l]
        if hits:
            problems.append(f'{name}.log: {pat}: {hits[:3]}')
    over = len(re.findall(r'^Overfull \\hbox', log, re.M))
    if over:
        problems.append(f'{name}.log: {over} overfull horizontal boxes')
    pages = re.search(r'Output written on .*\((\d+) pages', log)
    return over, int(pages.group(1)) if pages else None

def pdf_text(name):
    out = subprocess.run(['pdftotext', '-layout', str(ROOT / f'{name}.pdf'), '-'],
                         capture_output=True, text=True).stdout
    if '??' in out:
        problems.append(f'{name}.pdf contains "??"')
    return out

for name in ['supplement', 'main']:
    over, pages = check_log(name)
    text = pdf_text(name)
    print(f'{name}: {pages} pages, {over} overfull boxes')
    if name == 'main' and pages and pages > 20:
        problems.append(f'main.pdf has {pages} pages; the target journal (TEST) allows 20')

# Numbered statements of the main text, in order of appearance.
aux = (ROOT / 'main.aux').read_text(errors='replace')
labels = re.findall(r'\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{([^}]*)\}', aux)
stmts = [(lab, num) for lab, num, page in labels
         if lab.split(':')[0] in ('thm', 'lem', 'prop', 'cor') and not lab.startswith('S-')]
print('main-text statements:', ', '.join(f'{lab}={num}' for lab, num in stmts))
abstract = re.search(r'^\\abstract\{(.*)\}$', (ROOT / 'main.tex').read_text(), re.M).group(1)
words = len(re.findall(r"[A-Za-z0-9$\\-]+", re.sub(r'\$[^$]*\$', 'x', abstract)))
print('abstract words (approx.):', words)
if not 150 <= words <= 250:
    problems.append(f'abstract has about {words} words; keep it within 150-250')

if problems:
    print('PROBLEMS:')
    for p in problems:
        print(' -', p)
    sys.exit(1)
print('check_build: OK')
