from pathlib import Path
import subprocess
r=Path(__file__).resolve().parents[1]
(r/'build').mkdir(exist_ok=True)
for cycle in range(3):
 for doc in ['supplement','main']:
  with (r/'build'/f'{doc}-build.log').open('w') as f:
   p=subprocess.run(['latexmk','-g','-pdf','-interaction=nonstopmode','-halt-on-error','-file-line-error',doc+'.tex'],cwd=r,stdout=f,stderr=subprocess.STDOUT)
  if p.returncode:
   print((r/'build'/f'{doc}-build.log').read_text()[-4500:]);raise SystemExit(p.returncode)
  print(doc,'pass',cycle+1,flush=True)
