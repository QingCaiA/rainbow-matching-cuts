"""Exact staircase certificates, integer arithmetic on half-open intervals.
Usage: python construct.py     or    python construct.py n e0 e1 ... 
Printing JSON does not enumerate the edges of K_n.
"""
from math import comb
import json
import sys

def span(lo, hi):
    return (lo+hi-1)*(hi-lo)//2

def pieces(lo,hi,missing,tag):
    a=lo
    for u in sorted(t for t in missing if lo<=t<hi):
        if u>a: yield [a,u,tag]
        a=u+1
    if a<hi: yield [a,hi,tag]

def stars(x, money):
    todo=[i for i,w in enumerate(money) if w]
    assert all(money[i]>=100000*x for i in todo)
    assert sum(money)==span(0,x)
    runs=[]; tail=x; holes=set()
    for i in todo[:-1]:
        w=money[i]
        def rest(t):
            return w-span(t,tail)+sum(u for u in holes if t<=u<tail)
        # Largest surviving maximum for which the greedy loop stops.
        l=1; h=tail
        while l<h:
            t=(l+h+1)//2
            if rest(t)<=3*(t-1): l=t
            else: h=t-1
        while l-1 in holes: l-=1
        m=l-1
        r=rest(l)
        assert 2*m<=r<=3*m and m>=1000
        runs.extend(pieces(l,tail,holes,i))
        tail=l
        holes={v for v in holes if v<tail}
        assert len(holes)*100<=m
        for s in (r//2,r-r//2):
            for a in range((m+1)//2,3*m//4):
                b=s-a
                if a!=b and a not in holes and b not in holes:
                    assert m<=5*min(a,b) and max(a,b)<tail
                    runs.extend([[a,a+1,i],[b,b+1,i]])
                    holes.update([a,b])
                    break
            else: raise ArithmeticError("pair search")
        while tail-1 in holes:
            holes.remove(tail-1)
            tail-=1
    runs.extend(pieces(0,tail,holes,todo[-1]))
    return sorted(runs)

def build(n,w):
    w=list(w); k=len(w); y=400000*k; x=n-y; Q=100000*x
    assert k and x>=y and min(w)>=0 and sum(w)==comb(n,2)
    balances=w[:]; rows=[]; left=x
    for i,e in enumerate(w):
        if e>=Q: continue
        f,t=divmod(e,y)
        if f: rows.append((y,i,f))
        if t: rows.append((t,i,1))
        left-=f+bool(t)
        balances[i]=0
    assert left>=0
    if left: rows.append((0,0,left))
    rows.sort()
    ar=[]; pos=0; changes={0:0,y:0}
    for d,i,num in rows:
        ar.append([pos,pos+num,d,i])
        pos+=num
        changes[d]=changes.get(d,0)+num
    assert pos==x
    cols=[]; earlier=0
    cuts=sorted(changes)
    for lo,hi in zip(cuts,cuts[1:]):
        earlier+=changes[lo]
        while lo<hi:
            i=max(range(k),key=balances.__getitem__)
            assert balances[i]>Q+n
            def job(t):
                return span(lo,t)+earlier*(t-lo)
            l=lo+1; h=hi
            while l<h:
                t=(l+h+1)//2
                if balances[i]-job(t)>=Q: l=t
                else: h=t-1
            cols.append([lo,l,i])
            balances[i]-=job(l)
            lo=l
    return dict(n=n,x=x,y=y,quota=w,a=ar,b=cols,p=stars(x,balances))

def samples():
    cases=[]
    for k,delta in [(1,0),(6,0),(13,137),(29,1000003),(120,3),(500,0)]:
        n=800000*k+delta; y=400000*k; x=n-y; Q=100000*x
        total=comb(n,2)
        fixed=([0,1,y-1,y,y+1,Q-1,Q,Q+1]*k)[:k//2]
        count=k-len(fixed)
        u,r=divmod(total-sum(fixed),count)
        cases.append(build(n,fixed+[u+int(j<r) for j in range(count)]))
    return cases

if __name__=='__main__':
    print(json.dumps(build(int(sys.argv[1]),list(map(int,sys.argv[2:]))) if len(sys.argv)>1 else samples(),
                     separators=(',',':')))
