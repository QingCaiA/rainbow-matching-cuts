"""Independent finite stress tests. No prover or solver is called."""
from itertools import combinations,product
from math import comb
import json
def check(p):
 if not p:raise ValueError('witness failed')
def edges(n):return list(combinations(range(n),2))
def A():
 roots=range(6)
 # Outside vertices 0 and 1. Independently reconstruct all unordered edges.
 direct=set(edges(6))-{(0,1)}
 emitted=[(2,i) for i in (3,4,5)]+[(3,4),(4,5),(5,3)]+list(product((0,1),range(2,6)))
 check(len(emitted)==len(direct)==14 and {tuple(sorted(e)) for e in emitted}==direct)
 links=[(v,6+i) for i,e in enumerate(emitted) for v in e]
 check(len(set(links))==28 and set(sum(map(list,links),[]))==set(range(20)))
 return links
def stress():
 # On four vertices, search for a failure of transitivity. 2 is erased.
 t=fail=0;first=None
 for colors in product(range(3),repeat=6):
  c={k:i for e,i in zip(edges(4),colors) for k in [e,e[::-1]]}
  def mute(x,y):
   return all(2 in (c[x,j],c[y,j]) or c[x,j]==c[y,j] for j in range(4) if j not in (x,y))
  if mute(0,1) and mute(1,2):
   t+=1
   if not mute(0,2):
    fail+=1
    if first is None:first=colors
 check(fail>0)
 # One column on a pairwise mute set. Count all ternary columns and one optional diagonal.
 # Non-erased entries = colours 0 and 1, only 0 is marked as small.
 tested=admissible=positive=0;tight=0
 for n in range(4,11):
  for skip in (0,1):
   a=(n-2)//2
   for seq in product(range(3),repeat=n-skip):
    tested+=1
    if 0 in seq and 1 in seq or seq.count(0)>a:continue
    admissible+=1
    charge=seq.count(0)
    if charge:positive+=1
    check(charge<=seq.count(2))
    if charge==seq.count(2):tight+=1
 # Outside the smallness condition, the single-column inference really can fail.
 check(3>1 and [0,0,0,2].count(0)>[0,0,0,2].count(2))
 return dict(mute_pairs=t,nontransitive=fail,example_01_02_03_12_13_23=first,
   columns=tested,allowed=admissible,positive=positive,charge_equal=tight)
def compositions(n,p):
 if p==1:yield (n,);return
 for i in range(n+1):
  for t in compositions(n-i,p-1):yield (i,)+t
def overlay(e,g):
 # Nonzero cells of the common refinement, followed by zeros on (0,0).
 i=j=0;x=list(e);y=list(g);w=[]
 while i<len(x) and j<len(y):
  if not x[i]:i+=1;continue
  if not y[j]:j+=1;continue
  m=min(x[i],y[j]);w.append((i,j,m));x[i]-=m;y[j]-=m
 check(len(w)<=len(e)+len(g)-1)
 return w+[(0,0,0)]*(len(e)+len(g)-1-len(w))
def refinement():
 count=zero=0
 for n in range(5):
  for p,q in product(range(1,5),repeat=2):
   for e in compositions(comb(n,2),p):
    for g in compositions(comb(n,2),q):
     w=overlay(e,g)
     check(tuple(sum(x for i,j,x in w if i==h) for h in range(p))==e)
     check(tuple(sum(x for i,j,x in w if j==h) for h in range(q))==g)
     count+=1;zero+=int(0 in e or 0 in g)
 return dict(ordered_tables=count,with_zero=zero)
def test_graph():
 a=A()
 c={(x,y):i for i,(x,y) in enumerate(a)}
 c.update({(x+20,y+20):i+28 for i,(x,y) in enumerate(a)})
 n=40
 for j in range(3):
  for u,v in [(0,1),*product((0,1),range(2,5))]:c[n+u,n+v]=len(c)
  n+=5
 check(n==55 and len(set(c.values()))==77)
 palette={e:c.get(e,77) for e in edges(n)}
 # First copy uses 28, the entire image uses another filler colour.
 check(len({palette[e] for e in edges(20)})==29)
 w=[sum(v==i for v in palette.values()) for i in range(80)]
 check(sum(w)==comb(n,2) and w[78:]==[0,0])
 # A local collision, invisible to separate copies.
 palette[20+a[0][0],20+a[0][1]]=0
 check(len({palette[x+20,y+20] for x,y in a})==28 and len({palette[e] for e in c})==76)
 return dict(vertices=n,edges=len(c),first_budget=[20,28,400],coefficients=w,collision_detected=True)
print(json.dumps(dict(columns=stress(),overlay=refinement(),target=test_graph()),indent=2))

