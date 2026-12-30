"""Read-only by default. Pass --lean and --packages for a new single-worker build."""
import argparse, hashlib, json, os, subprocess, sys
from pathlib import Path
root=Path(__file__).resolve().parent
arg=argparse.ArgumentParser(description=__doc__)
arg.add_argument('--lean',type=Path)
arg.add_argument('--packages',type=Path)
opts=arg.parse_args()
def check(ok,why):
    if not ok: raise RuntimeError(why)

def step(name):
    p=subprocess.run([sys.executable,'-B','-X','utf8',str(root/name)],cwd=root,capture_output=True,
                 encoding='utf-8')
    check(p.returncode==0,name+' '+p.stderr)
    return json.loads(p.stdout)
if (root/'SHA256SUMS.txt').exists():
    for s in (root/'SHA256SUMS.txt').read_text('utf8').splitlines():
        digest,name=s.split('  ',1)
        check(hashlib.sha256((root/name).read_bytes()).hexdigest()==digest,'digest '+name)
    print('SHA256 passed')
for fn,record in [('construct.py','certificates.json'),('check.py','check.json'),
                  ('extension.py','extension.json'),('stress.py','stress.json')]:
    check(step(fn)==json.loads((root/record).read_bytes()),'certificate mismatch '+fn)
    print('PASS',fn,flush=True)
if opts.lean or opts.packages:
    if not (opts.lean and opts.packages):arg.error('--lean and --packages must be supplied together')
    env=dict(os.environ,LEAN_NUM_THREADS='1',GIT_OPTIONAL_LOCKS='0')
    env['PATH']=str(opts.lean.resolve().parent)+os.pathsep+env['PATH']
    subprocess.run([sys.executable,'-B','-X','utf8','verify.py','--packages',str(opts.packages.resolve())],
                   env=env,cwd=root/'Lean',check=True)
else:
    print('Lean rebuild skipped. Use --lean PATH_TO_LEAN --packages PATH_TO_LAKE_PACKAGES for a fresh build.')

