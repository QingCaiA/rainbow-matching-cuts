"""Additional fixed-seed integer tests. No Lean files or original projects are needed."""
import random,json
from construct import build
from check import report
from math import comb
rng=random.Random(79306449)

def profile(k,x,y):
    Q=100000*x
    s=comb(x+y,2)
    w=[]
    for _ in range(k-1):
        u=rng.choice([0,1,Q-1,Q,Q+1,y-1,y,y+1,rng.randrange(Q),rng.randrange(2*Q),
                      rng.randrange(1+2*s//k)])
        u=min(u,s)
        w.append(u);s-=u
    w.append(s)
    rng.shuffle(w)
    return w
if __name__=='__main__':
    tests=0; biggest=0; repeated=False; maxk=0
    for k in [1,2,3,7,12,31,57,101]:
        y=400000*k
        for _ in range(12):
            x=y+rng.choice([0,1,y-1,10*y,10**18+rng.randrange(1000)])
            w=profile(k,x,y)
            stats=report(build(x+y,w))
            tests+=1; biggest=max(biggest,x+y); maxk=max(k,maxk)
            repeated=repeated or len(set(w))<k
    assert repeated
    print(json.dumps(dict(seed=79306449,tests=tests,largest_n=biggest,largest_k=maxk,
                          repeated_quotas=repeated),indent=2))
