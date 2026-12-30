"""Independent reader. No imports from the constructor or the Lean project."""
from itertools import product,combinations,combinations_with_replacement
from pathlib import Path
from math import comb
import json,hashlib
root=Path(__file__).resolve().parent

def report(c):
    n,x,y=c['n'],c['x'],c['y']
    k=len(c['quota'])
    assert n==x+y and y==400000*k and x>=y
    cost=[0]*k
    for group,sz in [('a',x),('b',y),('p',x)]:
        start=0
        for lo,hi,*rest in c[group]:
            assert lo==start<hi<=sz and 0<=rest[-1]<k
            start=hi
        assert start==sz
    last=0
    for lo,hi,d,i in c['a']:
        assert last<=d<=y
        cost[i]+=d*(hi-lo)
        last=d
    for lo,hi,i in c['b']:
        cost[i]+=comb(hi,2)-comb(lo,2)
        for l,h,d,_ in c['a']:
            cost[i]+=(h-l)*max(hi-max(lo,d),0)
    for l,h,i in c['p']:
        cost[i]+=comb(h,2)-comb(l,2)
    assert cost==c['quota'] and sum(cost)==comb(n,2)
    return {'n':n,'k':k,'edges':sum(cost),'zero':cost.count(0),
            'segments':[len(c[t]) for t in ('a','b','p')]}

def local():
    tables=triples=0
    # Distinct symbolic labels give the strongest test. Identifying labels
    # can only remove bichromatic paths, and preserves membership in the palette.
    for x in range(1,8):
        for y in range(1,8):
            for d in combinations_with_replacement(range(y+1),x):
                tables+=1
                def edge(i,j):
                    if i>j: i,j=j,i
                    if j<x: return ('p',j)
                    if i>=x: return ('b',j-x)
                    return ('a',i) if d[i]>j-x else ('b',j-x)
                for group in (range(x),range(x,x+y)):
                    for j,i in combinations(group,2):
                        for z in range(x+y):
                            if z in (i,j):continue
                            triples+=1
                            u,v=edge(i,z),edge(j,z)
                            if u!=v:
                                assert u in ({('a',i),('p',i)} if i<x else {('b',i-x)})
    return tables,triples

def graph_cases():
    def fit(e,p):
        for t,d in enumerate((2,1)):
            v={j for j,b in enumerate(p) if b==t}
            while v:
                u=next((j for j in v if sum(j in l and set(l)<=v for l in e)<=d),None)
                if u is None:return False
                v.remove(u)
        return True
    full=list(combinations(range(6),2))
    no=full[:-1]
    count=lambda e:sum(fit(e,p) for p in product(range(2),repeat=6))
    assert count(full)==0 and count(no)>0
    fans=[]
    for r in range(1,30):
        e=list(combinations(range(4),2))+list(product(range(4),range(4,4+r)))
        assert len(set(e))==6+4*r and fit(e,(0,0,0)+(1,)*(r+1))
        assert 4+r+len(e)==10+5*r and 2*len(e)==12+8*r
        fans.append(r)
    return {'K6':count(full),'K6_minus_edge':count(no),'tried_per_graph':64,'fan_split':len(fans)}

def tests():
    # Compare the degree-weighted selection to an independent scan of every
    # centre and every column mask with nonempty heavy part.
    cases=0
    for m in product((1,2,3),repeat=4):
        total=sum(m)
        for bits in product((1,2,3),repeat=4):
            # Each row sees at least half of the two columns, L=2.
            cases+=1
            def active(v,j):
                return bool(bits[v]&j) and total<=4*sum(m[i] for i in range(4)
                                  if bits[i]&j and m[i]<=m[v])
            ok=False
            for v in range(4):
                good=sum(j for j in (1,2) if active(v,j))
                if not good:continue
                ok=True
                for w in (1,2,3):
                    if w&good!=w: continue
                    mass=sum(m[i] for i in range(4) if m[i]<=m[v] and bits[i]&w)
                    assert 8*mass>=total
            assert ok
    return cases

if __name__=='__main__':
    raw=(root/'certificates.json').read_bytes()
    t,u=local()
    print(json.dumps(dict(sha256=hashlib.sha256(raw).hexdigest(),quotas=[report(c) for c in json.loads(raw)],
        symbolic_tables=t,two_step_checks=u,splits=graph_cases(),weighted=tests()),indent=2))
