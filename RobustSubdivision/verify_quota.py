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

def arithmetic(exponent,file,lower=False):
    # Independent formula for the special profile at a power of two.
    receipt=json.loads((root/file).read_text('utf-8-sig'))
    K=2**exponent
    labels=1201*K+13
    q=2**((exponent-(exponent.bit_length()))//3)
    check(q**3*exponent<K<=(2*q)**3*exponent or q**3*exponent==K,'cube')
    w=5100
    scale=1024*w**3*10**200+1
    c0=4*(scale**7)*(4*10**24+2*10**12*(3+48*w)+350*(scale+w)+1)
    Q=10**1660+10**60
    c=c0+100*Q+1000100
    divisor=128*c+8
    L=(4*divisor)**2
    b=K//divisor
    N=K*q//L
    n=2*labels if lower else N
    E=(n*(n-1))>>1
    a0=K//q
    A=(N*N>>exponent)+1
    d=isqrt(A)+1
    l=1
    while (N>>l):l+=1
    for name,x in dict(k=labels,p=K,N=N,n=n,L=L,b=b,a0=a0,A=A).items():
        check(fp(x)==receipt[name],name)
    check(labels//1201==K and 1200*n*n<=A*labels and 400*(n+n*n//labels+1)<=A,'damage')
    check(2*labels<=n<=N<=A and A<=b*b and 4*16*c*b<K and 1<=a0<=b<=K,'basic')
    check(N**2<=a0*b*b and N*a0<=b*b and A*l<=4*b*a0,'rates')
    check((N**3<=b**4) and A*N<=b**3 and l*A*N<=4*b**3 and l<=4*b,'extra')
    check(l==receipt['ell'],'log')
    count=1+((b//a0).bit_length()-1)//2
    check(0<count<=l and count==receipt['probes'],'count')
    # Count and sum all prescribed runs, with high-to-low bit halving.
    tmax=min(d,b+1)
    tmin=max(5*b*b//N+1,5*a0+1)
    check(2*c*c0>0 and 2*c>c0+1000000 and 2*c>30*Q,'constants')
    hsh=sha256()
    offset=0
    limit=n*n//labels+1
    def put(tag,blocks,value):
        nonlocal offset
        check(0<=value<=limit and blocks>0,'run')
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
        spent+=multiplicity<<(exponent-(q.bit_length()-1)+2*j)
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
        check(2*multiplicity*width-2*A>Q*charge,'strict')
        relevant+=1
        if j0 is None:j0=j
        j1=j
    check(front>tmax,'coverage')
    check(2*b*b*c-2*A>(c0+1000000)*b*b,'erased medium')
    check(2*offset<=K and spent<=E,'spending')
    remaining=labels-offset
    base=(E-spent)//remaining
    extra=(E-spent)-remaining*base
    if extra>0:put('bonus',extra,base+1)
    put('common',remaining-extra,base)
    check(offset==labels and spent+remaining*base+extra==E,'sum')
    check(hsh.hexdigest()==receipt['table_sha256'],'full table digest')
    return dict(exponent=exponent,log2_q=q.bit_length()-1,N_bits=l,probes=count,
        selected_intervals=relevant,indices=[j0,j1],empty_t_window=tmin>tmax,
        tested_all_possible_t_ranges=True,table=hsh.hexdigest())


print(json.dumps([arithmetic(40960,'lower.json',True),arithmetic(73728,'upper.json')],indent=2))
