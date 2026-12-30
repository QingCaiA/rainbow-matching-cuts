"""Independent integer and finite checks. No Lean cache, no import of quota.py."""
from pathlib import Path
from itertools import combinations as pairs, permutations, product
from math import isqrt
from hashlib import sha256
import json, sys
root=Path(__file__).resolve().parent
def check(ok,msg):
    if not ok: raise ValueError(msg)
def fp(n):
    return dict(bits=n.bit_length(),sha256_hex=sha256(hex(n)[2:].encode('ascii')).hexdigest())

def arithmetic(exponent,file):
    # Independent formula for the special profile at a power of two.
    receipt=json.loads((root/file).read_text('utf-8-sig'))
    K=2**exponent
    q=2**((exponent-(exponent.bit_length()))//3)
    check(q**3*exponent<K<=(2*q)**3*exponent or q**3*exponent==K,'cube')
    w=4100
    scale=64*w*w*10**200+1
    c0=4*(scale**6)*(10**24+10**12*(3+32*w)+280*(scale+w)+1)
    Q=10**1180+10**60
    c=c0+100*Q+100
    divisor=128*c+8
    L=(4*divisor)**2
    b=K//divisor
    N=K*q//L
    E=(N*(N-1))>>1
    a0=K//q
    A=(N*N>>exponent)+1
    d=isqrt(A)+1
    l=1
    while (N>>l):l+=1
    for name,x in dict(k=K,N=N,n=N,L=L,b=b,a0=a0,A=A).items():
        check(fp(x)==receipt[name],name)
    check(2*K<=N<=A and A<=b*b and 4*16*c*b<K and 1<=a0<=b<=K,'basic')
    check(N**2<=a0*b*b and N*a0<=b*b and A*l<=4*b*a0,'rates')
    check((N**3<=b**4) and A*N<=b**3 and l*A*N<=4*b**3 and l<=4*b,'extra')
    check(l==receipt['ell'],'log')
    count=1+((b//a0).bit_length()-1)//2
    check(0<count<=l and count==receipt['probes'],'count')
    # Count and sum all prescribed runs, with high-to-low bit halving.
    tmax=min(2*d,b+1)
    tmin=max(5*b*b//N+1,5*a0+1)
    check(2*c*c0>0 and 2*c>c0+100 and 2*c>30*Q,'constants')
    hsh=sha256()
    offset=0
    def put(tag,blocks,value):
        nonlocal offset
        check(0<=value<=A and blocks>0,'run')
        row='\t'.join([str(tag)]+[hex(y)[2:] for y in (offset,blocks,value)])+'\n'
        hsh.update(row.encode('ascii'))
        offset+=blocks
    put('medium',c*b,b)
    spent=c*b*b
    front=tmin
    relevant=0
    j0=j1=None
    floorB=b
    for j in range(count):
        width=a0<<(2*j)
        multiplicity=c*(floorB+2+b//l)
        floorB//=2
        put(j,multiplicity,width)
        spent+=width*multiplicity
        if width>d:continue
        left=max(tmin,width+2)
        right=tmax if 4*width>d else min(tmax,4*width+1)
        if left>right: continue
        check(left==front and right<=20*width,'interval')
        front=right+1
        # h_min is attained at the largest t allowed by this band.
        H=(5*b*b)//right+1
        check(H<=N and H*right>5*b*b,'minimum neighbourhood')
        charge=N*2*(isqrt(width)+1) + l*A + N*(1+A//H)
        check(30*(multiplicity//c)*width>=charge,'charge')
        check(2*multiplicity*width>Q*charge,'strict')
        relevant+=1
        if j0 is None:j0=j
        j1=j
    check(front>tmax,'coverage')
    check(2*offset<=K and spent<=E,'spending')
    remaining=K-offset
    base=(E-spent)//remaining
    extra=(E-spent)-remaining*base
    if extra>0:put('bonus',extra,base+1)
    put('common',remaining-extra,base)
    check(offset==K and spent+remaining*base+extra==E,'sum')
    check(hsh.hexdigest()==receipt['table_sha256'],'full table digest')
    return dict(exponent=exponent,log2_q=q.bit_length()-1,N_bits=l,probes=count,
        selected_intervals=relevant,indices=[j0,j1],empty_t_window=tmin>tmax,
        tested_all_possible_t_ranges=True,table=hsh.hexdigest())

def cuts(graph):
    v=set(range(5))
    def edge(u):return [(a,b) for a,b in graph if a in u and b in u]
    def sub(g):
        for s in range(len(g)+1): yield from pairs(sorted(g),s)
    ok=trials=0
    for ind in sub(v):
        if edge(ind):continue
        rest=v-set(ind)
        for mat in sub(edge(rest)):
            if len({a for e in mat for a in e})!=2*len(mat):continue
            trials+=1
            left=set(edge(rest))-set(mat)
            if all(len(set(edge(s))&left)<len(s) for s in sub(rest) if s):ok+=1
    return [trials,ok]

def validate(poles,mids,credits):
    check(len(set(poles))==len(poles)==5,'poles')
    check(len(mids)==len(credits)==10,'routes')
    target={frozenset(x) for x in pairs(poles,2)}
    check({frozenset(x) for x in mids}==target,'clique')
    check(len(set(poles)|set(mids.values()))==15,'midpoints')
    legs={frozenset((u,m)) for e,m in mids.items() for u in e}
    check(len(legs)==20 and len(set(sum(credits,[])))==20,'colours')
    check(all(sum(u in leg for leg in legs)==(4 if u in poles else 2)
              for u in set(poles)|set(mids.values())),'degree')
def schemes():
    # Read each route by its actual endpoint pair, not by the Lean sum-type tags.
    checked=0
    for rev,perm in product([False,True],permutations(range(3))):
        P='Y' if rev else 'X'; M='X' if rev else 'Y'
        poles=[P+str(i) for i in perm]+[P+'hub','z']
        mids={};credits=[]
        for i in range(3):
            mids[(poles[i],poles[3])]=P+'arm'+str(i)
            credits.append(['treeL'+str(i),'treeR'+str(i)])
            j=(i+1)%3
            mids[(poles[i],poles[j])]=M+str(perm[i])
            credits.append(['d'+str(perm[i]),'l'+str(perm[j if rev else i])])
        for i in range(4):
            mids[(poles[i],'z')]='fresh'+str(i)
            credits.append(['a'+str(i),'b'+str(i)])
        validate(poles,mids,credits)
        checked+=1
    for poles,existing in [
      (['p','p2','u','v','w'],{('p','p2'):'a',('u','v'):'b',('v','w'):'c',('w','u'):'s'}),
      (['x1','x2','w1','w2','z'],{('x1','x2'):'r',('x1','w1'):'y1',('x2','w2'):'y2',
                    ('w1','x2'):'t1',('w2','x1'):'t2',('w1','w2'):'s'})]:
        for u,v in pairs(poles,2):
            if (u,v) not in existing and (v,u) not in existing:
                existing[(u,v)]='fresh'+u+v
        validate(poles,existing,[[u+m,v+m] for (u,v),m in existing.items()])
        checked+=1
    return checked
def main():
    K=set(pairs(range(5),2))
    full=cuts(K)
    missing=[cuts(K-{e}) for e in sorted(K)]
    check(full[1]==0 and all(s[1]>0 for s in missing),'cut criterion')
    print(json.dumps(dict(K5_trials_pass=full,missing_edges=len(missing),
        each_missing_trials_pass=sorted(set(tuple(x) for x in missing)),
        routing_checks=schemes(),quotas=[arithmetic(32768,'quota-check.json'),
        arithmetic(65536,'quota-large.json')]),indent=2))
if __name__=='__main__':main()
