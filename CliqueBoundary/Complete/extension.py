"""A fan with many genuine disagreements, in the same staircase class.
Full matrices, not segments. The example is independent of the large-n
quota algorithm. Usage: python extension.py    or python extension.py r t
"""
from itertools import combinations
from collections import Counter
import json,sys

def make(r,t):
    assert r>=2 and t>=1
    x=['m01','x0','x1','m12']
    d=[0]*4
    for i in range(1,r+1):
        for j in range(t):
            x.append(f'u{i}_{j}')
            d.append(i)
    x.append('x2');d.append(r+2)
    for a in range(3):
        for b in range(r+1):
            x.append(f'w{a}_{b}');d.append(r+2)
    y=[f'y{i}' for i in range(r+1)]+['m02']
    n=len(x)+len(y)
    label=[f'p_{v}' for v in x]+[f'a_{v}' for v in x]+[f'b_{v}' for v in y]
    col={};counts=Counter()
    def setc(a,b,g):
        assert (a,b) not in col and (b,a) not in col and a!=b
        col[a,b]=col[b,a]=g
        counts[g]+=1
    for side,tag in [(x,'p_'),(y,'b_')]:
        for a,b in combinations(side,2):setc(a,b,tag+b)
    for a,row in zip(x,d):
        for j,b in enumerate(y):setc(a,b,'a_'+a if j<row else 'b_'+b)
    assert len(col)==n*(n-1)
    quota=[counts[i] for i in label]
    assert sum(quota)==n*(n-1)//2 and len(label)==len(set(label))
    paths=[('x0','m01','x1'),('x1','m12','x2'),('x0','m02','x2')]
    paths.extend((f'x{a}',f'w{a}_{i}',f'y{i}') for a in range(3) for i in range(r+1))
    paths.extend(('y0',f'u{i}_0',f'y{i}') for i in range(1,r+1))
    core=['x0','x1','x2','y0']; leaves=y[1:-1]
    base={frozenset(e) for e in combinations(core,2)}|{frozenset([a,b]) for a in core for b in leaves}
    assert len(paths)==len(base)==6+4*r and {frozenset([a,b]) for a,j,b in paths}==base
    taken=set(core+leaves)
    ink=set();actual=[]
    for a,j,b in paths:
        assert j not in taken
        taken.add(j)
        u=col[a,j];v=col[b,j]
        assert u!=v and not {u,v}&ink
        ink.update([u,v]);actual.append([a,j,b,u,v])
    assert len(taken)==10+5*r and len(ink)==12+8*r
    pairs=[]
    for a,b in combinations(leaves,2):
        witness=[]
        for j in x+y:
            if j in (a,b) or col[a,j]==col[b,j]:continue
            assert col[b,j]=='b_'+b and col[b,j] in ink
            witness.append(j)
        unused=set(witness)-taken
        assert len(witness)>=t and len(unused)>=t-1
        pairs.append(dict(ends=[a,b],disagree=len(witness),fresh_vertices=len(unused),repeated='b_'+b))
    return dict(r=r,t=t,n=n,k=len(label),X=x,Y=y,d=d,labels=label,quota=quota,paths=actual,pairs=pairs)

if __name__=='__main__':
    if len(sys.argv)>1:
        print(json.dumps(make(*map(int,sys.argv[1:])),ensure_ascii=False,indent=1))
    else:
        rows=[]
        for r in [2,3,4,5,8,12,20]:
            for t in [1,3,16]:
                c=make(r,t)
                rows.append([r,t,c['n'],c['k'],len(c['paths']),len(c['pairs']),
                             min(x['fresh_vertices'] for x in c['pairs'])])
        print(json.dumps(dict(columns=['r','t','n','k','paths','pairs','minimum_unoccupied_disagreements'],
                              tests=rows,example=make(2,8)),indent=1))
