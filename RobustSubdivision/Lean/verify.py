"""Python 3.11+. Rebuild the complete project in a new directory. No downloads."""
import os,sys,hashlib,subprocess,re,json,argparse,shutil
from pathlib import Path
src=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--lean',required=True,type=Path)
parser.add_argument('--packages',required=True,type=Path)
parser.add_argument('--build',required=True,type=Path)
parser.add_argument('--through',default='audit')
parser.add_argument('--resume',action='store_true')
arg=parser.parse_args()
lean=arg.lean.resolve()
build=arg.build.resolve()
if not arg.resume:build.mkdir(parents=True,exist_ok=False)
def check(cond,msg):
 if not cond:raise RuntimeError(msg)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return p.read_text('utf-8-sig')
def put(p,s):p.write_bytes(s.encode())
out=build/'logs'
out.mkdir(exist_ok=True)
env=dict(os.environ,LEAN_NUM_THREADS='1',GIT_OPTIONAL_LOCKS='0',LEAN_PATH=str(build))
def call(args,folder=build,log=None):
 p=subprocess.run(list(map(str,args)),cwd=folder,env=env,encoding='utf8',stderr=subprocess.STDOUT,stdout=subprocess.PIPE)
 if log:put(out/log,p.stdout)
 check(not p.returncode and not any(x in p.stdout for x in ['warning:','error:','PANIC','uncaught exception']),(args,p.returncode,p.stdout[-2500:]))
 return p.stdout.strip()
lock={'compiler':call([lean,'--version']),'dependencies':{}}
check('4.19.0,' in lock['compiler'] and '6caaee842e94' in lock['compiler'],'toolchain')
paths=[]
for package in json.loads(read(src/'lake-manifest.json'))['packages']:
 name=package['name']
 p=arg.packages.resolve()/name
 check(call(['git','rev-parse','HEAD'],p)==package['rev'] and not call(['git','status','--porcelain','--untracked-files=no'],p),name)
 lock['dependencies'][name]=package['rev']
 paths.append(p/'.lake/build/lib/lean')
env['LEAN_PATH']=os.pathsep.join(map(str,[build,*paths]))
tool=lean.with_name('leanchecker'+lean.suffix)
lock['official_checker']=tool.is_file()
def dump(data):return json.dumps(data,sort_keys=True,ensure_ascii=False,indent=1)+'\n'
put(out/'environment.json',dump(lock))
# Bundle into six sequential modules to amortize loading the same mathlib imports.
# Every original file is included once in dependency order, with a local section.
groups={'Foundation':['UpperTests','Join','RecordCaps','Weighted','LogSizes','DegreeBands','Records','Crossing'],
 'BookSupply':['Interpolation','RateWindow','BookB2','BatchB2'],
 'Placements':['Medium','ForkJoin','Ordered','SumBands','LogBudget'],
 'ErasedMass':['Exact'],'Schedules':['ReadyStock'],'Rainbow':['Rainbow']}
closure={}
def visit(n,g):
 if n in closure:return
 p=src/('Rainbow' if n=='Rainbow' else 'Rainbow/'+n)
 p=p.with_suffix('.lean')
 t=read(p)
 check(not re.search(r'\b(sorry|admit|axiom|sorryAx|native_decide|implemented_by|extern|unsafe|partial|ofReduceBool|ofReduceNat|run_tac|run_cmd|proof_wanted|implementedBy|trustCompiler)\b',t),n)
 for child in re.findall(r'^import Rainbow\.(\w+)',t,re.M):visit(child,g)
 closure[n]=(g,t,p)
def bundle(g,ns):
 for n in ns:visit(n,g)
 imports=set();body='';sources={}
 for n,(group,t,p) in closure.items():
  if group!=g:continue
  sources[p.relative_to(src).as_posix()]=sha(p)
  for item in re.findall(r'^import (\S+)',t,re.M):
   if item.startswith('Rainbow.'):
    dep=closure[item[8:]][0]
    if dep!=g:imports.add('import Rainbow.'+dep)
   else:imports.add('import '+item)
  t=re.sub(r'^import .+$','',t,flags=re.M)
  t=re.sub(r'^noncomputable section\s*$', '',t,flags=re.M)
  if n=='Hist':t=t.replace('\nend\nend Rainbow.Fault','\nend Rainbow.Fault')
  if n=='Allocation':t=re.sub(r'\bprice\b','Rainbow.Book.price',t)
  body+='\nnoncomputable section Source'+n+'\n'+t+'\nend Source'+n+'\n'
 return '\n'.join(sorted(imports))+'\n'+body,sources
(build/'Rainbow').mkdir(exist_ok=True)
inv=out/'build.json'
old=json.loads(read(inv)) if arg.resume else {}
ledger={}
for g,ns in groups.items():
 code,sources=bundle(g,ns)
 p=Path('Rainbow.lean' if g=='Rainbow' else 'Rainbow/'+g+'.lean')
 obj=p.with_suffix('.olean')
 f=build/p
 b=build/obj
 if g in old:
  check(read(f)==code and b.is_file(),g+' changed')
 else:
  check(not b.exists(),g+' was not clean')
  put(f,code)
  print('Building',g,len(sources),flush=True)
  call([lean,'-j1','-DwarningAsError=true','-o',obj,p],log=g+'.txt')
 ledger[g]=dict(files=sources,code=sha(f),object=sha(b))
 check(g not in old or old[g]==ledger[g],g+' manifest differs')
 if g not in old:put(inv,dump(ledger))
 if arg.through==g:sys.exit(0)
check({p.stem for p in (src/'Rainbow').glob('*.lean')}==set(closure)-{'Rainbow'},'unreachable files')
print('Type checks and dependency audits',flush=True)
for name in ('Audit','Independent','Trace','Replay'):
 f=name+'.lean'
 shutil.copyfile(src/f,build/f)
 args=[lean,'-j1','-DwarningAsError=true']
 if name!='Audit':args.append('--run')
 log=call(args+[f],log=name+'.txt')
 if name=='Audit':
  check('sorryAx' not in log and 'native_decide' not in log,'axiom')
 elif name=='Trace':
  check('Rainbow.Diamond.double_order' in log,'trace')
 else:
  check('PASS' in log,'replay')
  print(log.splitlines()[-1],flush=True)
if tool.is_file():call([tool,'--fresh','Rainbow'],log='official.txt')
for g,ns in groups.items():
 code,sources=bundle(g,ns)
 check(sources==ledger[g]['files'] and hashlib.sha256(code.encode()).hexdigest()==ledger[g]['code'],'source drift')
print('PASS',len(closure),'source files. Clean build at',build,flush=True)
