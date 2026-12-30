"""Read-only offline checks of the saved evidence, using only Python's standard library."""
from pathlib import Path
from hashlib import sha256
import sys,subprocess,json,re
root=Path(__file__).resolve().parent
def check(ok,msg):
    if not ok:raise ValueError(msg)
def run(*args):
    r=subprocess.run([sys.executable,'-B','-X','utf8',*args],cwd=root,capture_output=True,encoding='utf8')
    check(r.returncode==0 and not r.stderr,(args,r.returncode,r.stderr))
    return r.stdout
def main():
    hashes={}
    for line in (root/'SHA256SUMS.txt').read_text('utf8').splitlines():
        code,p=line.split('  ',1)
        f=(root/p).resolve()
        check(f.is_relative_to(root) and f not in hashes and f.is_file(),p)
        check(sha256(f.read_bytes()).hexdigest()==code,p)
        hashes[f]=code
    for f in (root/'Lean').rglob('*.lean'):
        if '.lake' not in f.parts:check(f in hashes,str(f))
    print('PASS sha256',len(hashes),'files',flush=True)
    print(run('kernel.py').strip(),flush=True)
    for p,file in [(32768,'quota-check.json'),(65536,'quota-large.json')]:
        a=json.loads(run('quota.py','--power',str(p)))
        check(a==json.loads((root/file).read_text('utf-8-sig')),file)
        print('PASS integer table',p,a['probes'],'bands',flush=True)
    b=json.loads(run('independent.py'))
    check(b==json.loads((root/'independent.json').read_text('utf-8-sig')),'independent results')
    print('PASS independent program',b['routing_checks'],'layouts,',
          sum(z['selected_intervals'] for z in b['quotas']),'nonempty intervals',flush=True)
    for f in root.glob('*.md'):
        for link in re.findall(r'\[[^\]\n]+\]\(([^)\n]+)\)',f.read_text('utf-8-sig')):
            if link.startswith(('https://','http://','#')):continue
            check((root/link.split('#')[0]).is_file(),(f.name,link))
    print('PASS local links and all recorded receipts')
if __name__=='__main__':main()
