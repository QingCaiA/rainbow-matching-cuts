"""Check a formal supplement in a fresh isolated directory."""
from pathlib import Path
import argparse, hashlib, json, os, re, shutil, subprocess, tempfile

HERE = Path(__file__).resolve().parent
def need(ok, why):
    if not ok:
        raise RuntimeError(why)

def main():
    data = json.loads((HERE/'inputs.json').read_bytes())
    parser = argparse.ArgumentParser()
    parser.add_argument('--base',type=Path,help='directory containing the preceding Rainbow/ sources')
    parser.add_argument('--objects',type=Path,help='reuse trusted compiled objects of the preceding release only')
    args = parser.parse_args()
    root = args.base or next((p/data['base'] for p in HERE.parents[:3] if (p/data['base']/'Rainbow').is_dir()), HERE.parent/data['base'])
    lean = shutil.which(os.environ.get('LEAN_EXE','lean'))
    need(lean,'Lean executable not found')
    sysroot = subprocess.check_output([lean,'--print-prefix'],text=True).strip()
    lean = Path(sysroot)/'bin'/('lean.exe' if os.name=='nt' else 'lean')
    libs = [str(Path(p).resolve()) for p in os.environ.get('LEAN_PATH','').split(os.pathsep) if p]
    with tempfile.TemporaryDirectory() as tmp:
        wd=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([tmp,*libs]))
        def run(*cmd):
            p=subprocess.run([lean,'-j1','-DwarningAsError=true',*cmd],cwd=wd,env=env,
                             encoding='utf-8',capture_output=True)
            need(not p.returncode and not p.stderr and not re.search('error:|warning:|sorryAx|PANIC',p.stdout),
                 (cmd,p.stderr[-1500:],p.stdout[-3200:]))
            return p.stdout
        version=run('--version').strip()
        print(version,flush=True)
        need('version 4.19.0,' in version,'Lean 4.19.0 is required')
        for mod,h in data['modules'].items():
            old=mod.startswith('Rainbow.')
            name=Path(*mod.split('.')).with_suffix('.lean')
            src=(root if old else HERE/'Lean')/name
            raw=src.read_bytes()
            need(hashlib.sha256(raw.replace(b'\r\n',b'\n')).hexdigest()==h,('source has changed',src))
            obj=name.with_suffix('.olean')
            (wd/name).parent.mkdir(parents=True,exist_ok=True)
            if old and args.objects:
                shutil.copyfile(args.objects/obj,wd/obj)
            else:
                shutil.copyfile(src,wd/name)
                run('-o',obj.as_posix(),name.as_posix())
                print('compiled',mod,flush=True)
        src='import '+data['entry']+'\n'+''.join('#print axioms '+n+'\n' for n in data['targets'])
        (wd/'Targets.lean').write_text(src,encoding='utf8')
        print(run('Targets.lean'),flush=True)
        shutil.copyfile(HERE/'Replay.lean',wd/'Replay.lean')
        out=run('--run','Replay.lean')
        done=set(re.findall(r'^CHECKED (.+)$',out,re.M))
        mods=set(re.findall(r'^MODULE (\S+) ',out,re.M))
        need(mods==set(data['modules']),('dependency mismatch',mods^set(data['modules'])))
        need(set(data['targets'])<=done,'missing theorem')
        report=out.strip().splitlines()[-1]
        need(report.startswith('PASS ') and ('unique='+str(len(done))+' ') in report,'incomplete replay')
        for s in out.splitlines():
            if s.startswith('AXIOM ') or (s.startswith('MODULE ') and not s.startswith('MODULE Rainbow.')):
                print(s)
        print(report,flush=True)

if __name__=='__main__':
    main()
