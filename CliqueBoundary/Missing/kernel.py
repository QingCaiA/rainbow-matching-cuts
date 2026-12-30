"""Check verification records and the dependency closure of the numbered theorem.
--build DIR --packages DIR --bin DIR also regenerate the trace and second replay
from an existing, freshly built object directory (e.g. .lake/build/lib/lean).
"""
from pathlib import Path
import re,sys,os,subprocess,argparse,json,hashlib,collections

home=Path(__file__).resolve().parent/'Lean'
logs=home/'verification'
def ensure(cond,m):
    if not cond:raise RuntimeError(m)
def read(p):return p.read_text('utf8')
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def exec_replay(args):
    tools=args.bin.resolve()/('lean.exe' if os.name=='nt' else 'lean')
    mods=json.loads(read(home/'lake-manifest.json'))['packages']
    paths=[args.build.resolve()]+[args.packages.resolve()/x['name']/'.lake/build/lib/lean' for x in mods]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS='1')
    sources=list((home/'Rainbow').glob('*.lean'))+[home/'Rainbow.lean']
    objects=[args.build.resolve()/s.relative_to(home).with_suffix('.olean') for s in sources]
    files=sources+objects+[home/'Trace.lean',home/'Independent.lean',tools,home/'lake-manifest.json']
    before=[digest(p) for p in files]
    logs.mkdir(exist_ok=True)
    for what,file in [('Trace','Trace.tsv'),('Independent','Independent.txt')]:
        r=subprocess.run([tools,'-j1','-DwarningAsError=true','--run',what+'.lean'],cwd=home,env=env,
                         capture_output=True,encoding='utf8')
        ensure(r.returncode==0 and not r.stderr,(what,r.returncode,r.stderr,r.stdout[-400:]))
        (logs/file).write_bytes(r.stdout.encode())
        print(what,r.stdout.strip().splitlines()[-1],flush=True)
    ensure(before==[digest(p) for p in files],'object drift')
    table={'lean':digest(tools),'inputs':{p.relative_to(home).as_posix():digest(p) for p in sources+files[-4:-2]},
           'objects':{s.relative_to(home).with_suffix('.olean').as_posix():digest(p) for s,p in zip(sources,objects)}}
    (logs/'Objects.json').write_bytes((json.dumps(table,sort_keys=True,indent=2)+'\n').encode())

def verify():
    check=read(logs/'check.txt')
    graph=read(logs/'Trace.tsv')
    sec=read(logs/'Independent.txt')
    for s in (check,graph,sec):
        ensure(not any(m in s for m in ['error:','warning:','PANIC','sorryAx','ofReduceBool','uncaught exception']), 'unexpected diagnostic')
    ensure(check.rstrip().endswith('PASS all checks'),'check.txt')
    audit=re.search(r'PASS transitive axiom audit for (\d+) declarations, union \[(.*?)\]',check)
    replay=re.search(r'PASS kernel replay, (\d+) modules, (\d+) declarations, (\d+) theorem declarations',check)
    info=re.search(r'PASS modules=(\d+) physical=(\d+) unique=(\d+) thms=(\d+) base=(\d+)',sec)
    ensure(audit and replay and info,'missing terminator')
    modules,slots,unique,thms,base=map(int,info.groups())
    ensure([modules,unique,thms]==list(map(int,replay.groups())) and int(audit[1])==unique,'replay counts')
    blocks={p.stem if p.parent==home else 'Rainbow.'+p.stem for p in list((home/'Rainbow').glob('*.lean'))+[home/'Rainbow.lean']}
    names=set(re.findall(r'^MODULE (\S+) ',sec,re.M))
    ensure(names==blocks and len(names)==modules,'project inventory')
    axioms=set(re.findall(r'^AXIOM (\S+)',sec,re.M))
    ensure(axioms==set(audit[2].split(', '))=={'propext','Quot.sound','Classical.choice'},'axiom union')
    b=set(re.findall(r'^BASE (\S+)',sec,re.M))
    ext=set(re.findall(r'^DIRECT (\S+)',sec,re.M))
    ensure(len(b)==base and ext and ext<=b and not any(x.split('.')[0]=='Rainbow' for x in b),'base')
    nodes=set(re.findall(r'^NODE\t(\S+)',graph,re.M))
    counts=collections.Counter(re.findall(r'^SLOT \S+ (\S+)',sec,re.M))
    checked=set(re.findall(r'^CHECKED (\S+)',sec,re.M))
    ensure(sum(counts.values())==slots and len(nodes)==unique and set(counts)==nodes==checked,'node identity')
    extra=counts-collections.Counter(nodes)
    ensure(extra==collections.Counter(re.findall(r'^DUP (\S+)',sec,re.M))==
           collections.Counter(re.findall(r'^  identical theorem (\S+)',check,re.M)),'duplicate proof identity')
    obj=json.loads(read(logs/'Objects.json'))
    for f,h in obj['inputs'].items():ensure(digest(home/f)==h,'second round hash '+f)
    for h,f in re.findall(r'^([0-9a-f]{64})  (\S+)$',check,re.M):
        ensure(digest(home/f)==h,'primary hash '+f)
    for m,h in re.findall(r'^(\S+) prefix object ([0-9a-f]{64})$',check,re.M):
        ensure(obj['objects'][m.replace('.','/')+'.olean']==h,'object '+m)
    links=collections.defaultdict(set)
    for name,dep in re.findall(r'^EDGE\t(\S+)\t(\S+)',graph,re.M):
        ensure(name in nodes and dep in nodes,'edge id')
        links[name].add(dep)
    root='Rainbow.Diamond.numbered'
    paths={root:[root]}
    q=collections.deque([root])
    while q:
        t=q.popleft()
        for n in sorted(links[t]):
            if n not in paths:
                paths[n]=paths[t]+[n]
                q.append(n)
    want=['Rainbow.Diamond.'+n for n in ('finite_estimate','medium','leaf_cycle','band_bound','all_bands','double_diag','HubData.outside_mass','HubData.two_arms','cluster','high_clan','reserve_high','concentrate','block','near_join','three_join','pair_join','Same.move','opposite','HubData.top_mass','schedule','choose_probe','probe_cost','transfer','upper')]
    want+=['Rainbow.Crown.log_upper','Rainbow.Routes.Port.obtain_pool','Rainbow.Graph.Universal','Rainbow.Graph.Copy','Rainbow.Matches','Rainbow.any_budget']
    for x in want:ensure(x in paths,x)
    ensure('Rainbow.Diamond.numbered' in check and "'Rainbow.Diamond.numbered' depends on axioms:" in check,'root audit')
    return dict(modules=modules,physical=slots,distinct=unique,theorem_declarations=thms,axioms=sorted(axioms),
                external_modules=base,root=root,closure=len(paths),examples={x:paths[x] for x in want})

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--build',type=Path)
    p.add_argument('--packages',type=Path,default=home/'.lake/packages')
    p.add_argument('--bin',type=Path)
    args=p.parse_args()
    if args.build:exec_replay(args)
    r=verify()
    if args.build:(logs/'Closure.json').write_bytes((json.dumps(r,indent=2)+'\n').encode())
    else: ensure(r==json.loads(read(logs/'Closure.json')),'closure')
    print('PASS', {k:v for k,v in r.items() if k!='examples'})
