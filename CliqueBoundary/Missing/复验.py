"""Validate the archived source, logs and finite witnesses (Python 3.11+, no packages)."""
from pathlib import Path
import re,subprocess,json,sys,hashlib
root=Path(__file__).resolve().parent
def check(ok,msg):
    if not ok:raise RuntimeError(msg)
def read(p):return (root/p).read_text('utf-8-sig')
def sha(p):return hashlib.sha256((root/p).read_bytes()).hexdigest()
def call(name,*args):
    r=subprocess.run([sys.executable,'-B','-X','utf8',str(root/name),*args],
        cwd=root,capture_output=True,encoding='utf8')
    check(not r.returncode and not r.stderr,(name,r.returncode,r.stderr[-1200:]))
    return r.stdout
def compare(exe,out,*args):
    data=json.loads(call(exe,*args))
    check(data==json.loads(read(out)),out)
    print('PASS',out,flush=True)
def main():
    manifest=read('SHA256SUMS.txt').splitlines()
    checked=set()
    for line in manifest:
        h,name=line.split('  ',1)
        p=(root/name).resolve()
        check(p.is_relative_to(root) and p.is_file() and p not in checked and sha(name)==h,name)
        checked.add(p)
    print('PASS SHA-256',len(checked),'files',flush=True)
    raw=read('Lean/verification/check.txt')
    modules=re.findall(r'^(\S+) prefix object ([0-9a-f]{64})$',raw,re.M)
    inv=json.loads(read('Lean/verification/Objects.json'))
    check(len(modules)==len(inv['objects'])==109,'module count')
    check(dict((n.replace('.','/')+'.olean',h) for n,h in modules)==inv['objects'],'primary/secondary inventory')
    check(len(re.findall('^#print axioms ',read('Lean/Audit.lean'),re.M))==465,'audit count')
    log=call('kernel.py').strip()
    print(log,flush=True)
    check('Rainbow.Diamond.numbered' in log,'wrong root')
    files=set()
    for line in read('来源.tsv').splitlines()[1:]:
        s,*_,h=line.split('\t')
        check(sha('Lean/'+s)==h,s)
        files.add(s)
    check(files==set('Rainbow/'+p.name for p in (root/'Lean/Rainbow').glob('*.lean')),'source list')
    for name in ('数学证明.md','六点专证.md','双生类边界.md','研究结论.md','验收.md'):
        for dst in re.findall(r'\]\(([^)]+)\)',read(name)):
            if dst.startswith('https://'):continue
            check((root/dst.split('#')[0]).is_file(),(name,dst))
    print('PASS source table and document links',flush=True)
    compare('routes.py','routes.json')
    compare('boundary.py','boundary.json')
    compare('boundary_check.py','boundary_check.json')
    compare('quota.py','quota-check.json','--power','40960')
    compare('quota.py','quota-large.json','--power','73728')
    compare('independent.py','independent.json')
    check(sum(json.loads(read('independent.json'))['routes_by_r'].values())==71,'route count')
    print('PASS all archived checks. Lean was not rebuilt by this command.')
if __name__=='__main__':main()
