"""Check the 192-vertex example independently with closed formulas.
Project possible branch-vertex assignments to two parts for r=2 and r=3."""
import json
from itertools import combinations,product
from pathlib import Path
def check(ok,why):
    if not ok:raise ValueError(why)
def ink(i,j):
    i,j=sorted((i,j))
    if j<160:return i>>2
    if i>=160:return 106
    if i<128:return 40+(i>>1)
    return 104 if j-i==32 else 105
def verify(d):
    check((d['m'],d['C'],d['n'],d['k'])==(2,1,192,107),'parameters')
    expected=[4*(159-4*i)-6 for i in range(40)]+[64]*64+[32,992,496]
    check(d['quota']==expected and sum(expected)==192*191//2,'histogram')
    h=[0]*107
    for a,b in combinations(range(192),2):h[ink(a,b)]+=1
    check(h==expected,'ink')
    check([sum(all(ink(x,w)==ink(y,w) for w in range(192) if w not in (x,y))
        for x in range(192)) for y in range(160,192)]==d['Y_clan']==[1]*32,'classes')
    poles=d['core']+d['outer']
    R=d['routes']
    check(len(set(poles+[j for x,j,y in R]))==20 and len(R)==14,'joint injection')
    check(all(0<=i<192 for path in R for i in path),'vertices')
    need={frozenset(e) for e in combinations(poles,2)}-{frozenset(d['outer'])}
    check({frozenset((x,y)) for x,j,y in R}==need,'core edges')
    colours=[[ink(x,j),ink(y,j)] for x,j,y in R]
    check(colours==d['colours'] and len(set(sum(colours,[])))==28,'global rainbow')
def project(r):
    edges=[(x,y) for x,y in combinations(range(r+4),2) if x<4]
    allowed=[]
    for code in range(1<<(r+4)):
        Y={i for i in range(r+4) if (code>>i)&1}
        ny=sum(x in Y and y in Y for x,y in edges)
        if ny>1:continue
        X=set(range(r+4))-Y
        def ok(u):
            demand=sum(x in u and y in u for x,y in edges)
            return demand<=len(u)-1+(len(u)+1-ny)//2
        if all(ok(U) for n in range(1,len(X)+1) for U in combinations(sorted(X),n)):
            allowed.append(sorted(Y))
    return dict(r=r,masks=1<<(4+r),surviving_necessary_tests=allowed)

if __name__=='__main__':
    verify(json.loads(Path(__file__).with_name('boundary.json').read_text('utf8')))
    a,b=project(2),project(3)
    check([0,1] in a['surviving_necessary_tests'] and not b['surviving_necessary_tests'],'projection')
    print(json.dumps(dict(vertices=192,edges=18336,quota_entries=107,distinct_colours=28,
                         masks=[a,b]),indent=2))
