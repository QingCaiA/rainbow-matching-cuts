"""Run saved finite and arithmetic checks and verify Lean source hashes."""
import json, hashlib, subprocess, sys
from pathlib import Path
p = Path(__file__).resolve().parent
def read(f): return json.loads((p/f).read_text("utf-8-sig"))
files = {s: h for row in read("checks/build.json").values() for s,h in row["files"].items()}
if len(files)!=159 or set(files)!={"Rainbow.lean"}|{"Rainbow/"+f.name for f in (p/'Lean/Rainbow').glob('*.lean')}: raise RuntimeError("source set")
for s,h in files.items():
    if hashlib.sha256((p/'Lean'/s).read_bytes()).hexdigest()!=h: raise RuntimeError(s)
print("PASS 159 source hashes")
for script,target,args in [('finite.py','finite.json',[]),('quota.py','lower.json',['--lower']),('quota.py','upper.json',['--power','73728']),('verify_quota.py','independent.json',[])]:
    got=subprocess.run([sys.executable,'-B','-X','utf8',str(p/script),*args],cwd=p,capture_output=True,encoding="utf-8",check=True)
    if json.loads(got.stdout)!=read(target): raise RuntimeError(target)
    print("PASS",target)
print("Rebuilding the proofs is separate. See Lean/verify.py.")
