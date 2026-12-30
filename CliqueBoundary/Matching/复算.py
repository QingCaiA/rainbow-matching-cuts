"""Independent finite checks. Run with Python 3.10+ and no packages.
No Lean imports, network, git or input data. JSON is sent to stdout.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
import json
import sys

if not __debug__:
    raise RuntimeError("Run without -O")
sys.stdout.reconfigure(encoding="utf-8")
V = frozenset(range(8))
tri = ((2,3,4),(5,6,7))
E = frozenset(tuple(sorted(e)) for e in
    [e for t in tri for e in combinations(t,2)] +
    [(v,i) for i in range(2,8) for v in (0,1)])
assert len(E)==18 and (0,1) not in E
assert sorted(sum(x in e for e in E) for x in V)==[4]*6+[6]*2

def inside(X):
    return frozenset(e for e in E if set(e)<=X)

def sets(X):
    for r in range(len(X)+1):
        for t in combinations(sorted(X),r):
            yield frozenset(t)

def forest(X, edges):
    parent={u:u for u in X}
    def find(x):
        while x!=parent[x]:
            x=parent[x]
        return x
    for u,v in sorted(edges):
        a,b=find(u),find(v)
        if a==b:
            return False
        parent[a]=b
    return True

def peel(X, edges):
    """An algorithm independent of the union-find forest test."""
    left=set(X)
    while left:
        for x in sorted(left):
            if sum(x in e and set(e)<=left for e in edges)<2:
                left.remove(x)
                break
        else:
            return False
    return True

def matchings(edges):
    if not edges:
        yield frozenset()
        return
    u,v=min(edges)
    yield from matchings(edges-{(u,v)})
    for m in matchings(frozenset(e for e in edges if u not in e and v not in e)):
        yield m|{(u,v)}

def order_count(X,D,M):
    @lru_cache(None)
    def rec(T):
        if not T:
            return 1
        ans=0
        for x in T:
            a={e for e in D if x in e and set(e)<=T}
            b={e for e in M if x in e and set(e)<=T}
            if len(a)>1:
                continue
            assert len(b)<=1 and len(a|b)<=2
            assert {e for e in inside(T) if x in e}==a|b
            ans+=rec(T-{x})
        return ans
    return rec(X)

def numerical(j):
    w,e,p=8,18,2
    q=w+3*e+2*j+1
    h=2*w+5*e+j+5
    W=100*(q+1)
    K=p*W+(h*(10*h+6)+1)*h+1
    r=16*W*(p+1)
    G=h*(10*h+6)*h*(16*(10*h+6)+12)+1
    L0=W*4*(16*W)**p*G+1
    C0=3*K+K*K+(L0+W)*7*q+r*K+1
    limit=4*L0**(w+2)*C0
    rho=h+2*h*(h+h*h)
    R=limit+4*p+2*rho+2*j+3
    L=(16*R)**2
    k=(2*L)**3
    n=(2*L)**4//L
    m=k//(4*R)
    A=n*n//k+1
    small=k//2
    a,z=divmod(comb(n,2)-small*m,k-small)
    vector=((small,m),(k-small-z,a),(z,a+1))
    assert n==2*k and (n*L)**3==k**4
    assert sum(i for i,_ in vector)==k
    assert sum(i*v for i,v in vector)==comb(n,2)
    assert all(i>=0 and 0<=v<=A for i,v in vector)
    assert n<=A<=m**2 and A*n<=m**3 and n**3<=m**4
    assert small*m>R*m*m
    assert 2*small*m-2*A-2*j*n-2*rho*m*m-4*p*n>limit*m*m
    return dict(j=j,h=h,q=q,K=K,G=G,stretch=L0,
                digits_R=len(str(R)),digits_L=len(str(L)),digits_test_k=len(str(k)),
                split_quota_verified=True)

def check():
    mids={e:i for i,e in enumerate(sorted(E),8)}
    required={(x,mids[e]) for e in E for x in e}
    assert set(mids.values())==set(range(8,26))
    assert len(required)==36
    assert all(sum(z==y for x,z in required)==2 for y in mids.values())
    all_sets=list(sets(V))
    trees={X:forest(X,inside(X)) for X in all_sets}
    assert all(trees[X]==peel(X,inside(X)) for X in all_sets)
    B=[X for X in all_sets if trees[X] and trees[V-X]]
    assert not B
    supports=[X for X in all_sets if X and len(inside(X))>=2*len(X)]
    assert V in supports
    indep=[X for X in all_sets if not inside(X)]
    certs=[]
    attempts=0
    for I in indep:
        X=V-I
        A=inside(X)
        for M in matchings(A):
            attempts+=1
            assert len({v for e in M for v in e})==2*len(M)
            D=A-M
            ok=forest(X,D)
            assert ok==peel(X,D)
            if ok:
                ways=order_count(X,D,M)
                assert ways>0
                certs.append((sorted(I),sorted(M),ways))
    assert len(certs)==9 and all(i==[0,1] and len(m)==2 for i,m,_ in certs)
    assert any(m==[(2,3),(5,6)] for _,m,_ in certs)
    # Eight poles supply at most 15 private and lower-rank slots in total.
    # This checks the arithmetic after the general capacity theorem.
    assert len(E)>len(V)+(len(V)-1)
    return dict(vertices=len(V),edges=sorted(E),subdivision_vertices=len(V)+len(mids),
        subdivision_edges=len(required),subsets=len(all_sets),independent_sets=len(indep),
        tested_pairs_of_independent_set_and_matching=attempts,
        matching_cut_certificates=certs,split_wood_count=len(B),
        density_supports_by_size=dict(sorted(Counter(map(len,supports)).items())),
        max_slots=15,quota_checks=[numerical(j) for j in (0,1,7)],
        scope="仅复算八点底图结构、可行生长顺序和整数样本，不枚举宿主染色。")

if __name__=="__main__":
    print(json.dumps(check(),indent=2,ensure_ascii=False))
