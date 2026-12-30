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
    w=5100
    scale=1024*w**3*10**200+1
    c0=4*(scale**7)*(10**24+10**12*(3+48*w)+350*(scale+w)+1)
    Q=10**1660+10**60
    c=c0+100*Q+1000100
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
    check(2*c*c0>0 and 2*c>c0+1000000 and 2*c>30*Q,'constants')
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


def validate(template):
    poles=template['poles']
    routes=template['routes']
    n=len(poles)
    check(n>=5 and len(set(poles))==n,'poles')
    # Recover the core by deleting the marked midpoints from the incidence graph.
    inc={}
    dots=set(poles)
    cols=set()
    for a,m,b,l,r in routes:
        check(a!=b and {a,b}<=set(poles) and m not in dots,'path vertices')
        check(l!=r and not {l,r}&cols,'colour collision')
        dots.add(m);cols.update((l,r))
        inc[m]=frozenset((a,b))
    required={frozenset((x,y)) for x in poles[:4] for y in poles if x!=y}
    check(required==set(inc.values()) and len(required)==len(inc),'core')
    check(len(dots)==10+5*(n-4) and len(cols)==12+8*(n-4),'counts')
    check([sum(u in xy for xy in inc.values()) for u in poles]==[n-1]*4+[4]*(n-4),'degrees')
    # The pair of newly used labels from a closing record depends on its orientation.
    if template['name'].startswith('leaves'):
        a,b,c=poles[1:4]
        for x,y in ((a,b),(b,c),(c,a)):
            e=next(t for t in routes if frozenset((t[0],t[2]))=={x,y})
            check(e[0]==x and e[1]=='m'+x and e[3]=='delta'+x,'wrong closing route')
            check(e[4]=='lambda'+(x if template['name']=='leaves_X' else y),'wrong projection')
    if template['name']=='double':
        check(set(inc['s'])=={'f0','f4'} and set(inc['t'])=={'f2','f6'},'disjoint closures')
    return n
def cuts():
    # Direct search via maximal forest size in each connected component.
    answer={}
    for n in [5,6,7]:
        edges={p for p in pairs(range(n),2) if p[0]<4}
        trials=passes=0
        def rec(pending,used,left):
            nonlocal trials,passes
            if pending:
                a,b=pending[-1]
                rec(pending[:-1],used,left+[(a,b)])
                if a not in used and b not in used:rec(pending[:-1],used|{a,b},left)
                return
            trials+=1
            label=list(range(n))
            for a,b in left:
                x,y=label[a],label[b]
                if x==y:return
                label[:]=[x if z==y else z for z in label]
            passes+=1
        for mask in range(1<<n):
            if any((mask>>i)&(mask>>j)&1 for i,j in edges):continue
            rec(sorted((a,b) for a,b in edges if not (((mask>>a)|(mask>>b))&1)),set(),[])
        check(passes==0,'matching obstruction')
        answer[str(n-4)]={'trials':trials,'passes':passes}
    return answer

def main():
    data=json.loads((root/'routes.json').read_text('utf8'))
    cases={}
    for t in data:
        n=validate(t)
        k=str(n-4)
        cases[k]=cases.get(k,0)+1
    check(cases=={'1':14,'2':15,'3':14,'4':14,'7':14},'case inventory')
    print(json.dumps(dict(routes_by_r=cases,obstruction=cuts(),quotas=[
        arithmetic(40960,'quota-check.json'),arithmetic(73728,'quota-large.json')]),indent=2))
if __name__=='__main__':main()
