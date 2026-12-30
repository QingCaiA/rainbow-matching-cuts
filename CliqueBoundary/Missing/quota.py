"""Exact, run-length encoded quota witness. Python 3.11+, standard library.
Inputs use decimal integers or a hexadecimal form such as 0x10000. Default k=2**40960.
The sample rounds the cube-root parameter down to a power of two. Every
integer inequality actually used in the quota step is checked before output.
No edge-colourings or long lists of individual colour labels are materialized.
"""
from pathlib import Path
import argparse, hashlib, json, math, sys
if hasattr(sys,'set_int_max_str_digits'): sys.set_int_max_str_digits(200000)

def require(test, why):
    if not test: raise ValueError(why)

def constants():
    width=100*(50+1)
    stretch=width*(4*(16*width)**2*10**200)+1
    base=3*10**12+10**24+(stretch+width)*(7*50)+16*width*3*10**12+1
    medium=4*stretch**7*base
    fee=10**60*((10**100)**16+1)
    C=100*(fee+1)+medium+1000000
    P=8*(16*C+1)
    return C,P,16*P**2,fee,medium

def scales(k):
    C,P,L,Q,M=constants()
    require(k>=2,'k must be at least two')
    f=k.bit_length()-1
    exponent=(f-f.bit_length())//3
    q=1<<exponent
    N=k*q//L
    b=k//P
    a=(k+q-1)//q
    return N,b,a

def scheme(k,n=None,top=None,base=None):
    C,P,L,Q,M=constants()
    N,b,a=scales(k)
    if top is not None: N=top
    if base is not None: a=base
    if n is None:n=N
    require(2*k<=n<=N,'the certified interval is empty or n is outside it')
    A=N*N//k+1
    ell=N.bit_length()
    require(1<=a<=b<=k and 16*C*b<k//4,'widths or label count')
    require(N<=A<=b*b and a*N<=b*b and N*N<=b*b*a,'size constraints')
    require(A*ell<=4*b*a and ell<=4*b,'integral logarithm constraints')
    require(N**3<=b**4 and A*N<=b**3 and A*N*ell<=4*b**3,'scale')
    require(2*C>M+1000000 and 2*C>30*Q,'separation constants')
    yield 'medium', C*b,b
    used=C*b
    spent=used*b
    j=0
    while a<=b:
        require(j<ell,'index budget')
        count=C*((b>>j)+b//ell+2)
        yield j,count,a
        used+=count
        spent+=count*a
        a*=4
        j+=1
    require(2*used<=k and 2*spent<=k*b,'cost of special colours')
    rest=k-used
    m,r=divmod(n*(n-1)//2-spent,rest)
    require(0<=m and m+(r!=0)<=A,'balanced remainder')
    if r:yield 'bonus',r,m+1
    if rest>r:yield 'common',rest-r,m

def fingerprint(x):
    return {'bits':x.bit_length(),'sha256_hex':hashlib.sha256(format(x,'x').encode()).hexdigest()}

def calculate(k,n=None,top=None,base=None,save=None):
    C,P,L,Q,M=constants()
    N,b,a=scales(k)
    if top is not None:N=top
    if base is not None:a=base
    if n is None:n=N
    A=N*N//k+1
    digest=hashlib.sha256()
    end=weight=probes=0
    out=Path(save).open('wb') if save else None
    try:
        for tag,cnt,val in scheme(k,n,top,base):
            require(cnt>0 and 0<=val<=A,'invalid run')
            line=f'{tag}\t{end:x}\t{cnt:x}\t{val:x}\n'.encode('ascii')
            digest.update(line)
            if out:out.write(line)
            end+=cnt
            weight+=cnt*val
            if isinstance(tag,int):probes+=1
    finally:
        if out:out.close()
    require((end,weight)==(k,n*(n-1)//2),'wrong total')
    return dict(k=fingerprint(k),N=fingerprint(N),n=fingerprint(n),A=fingerprint(A),
                b=fingerprint(b),a0=fingerprint(a),L=fingerprint(L),ell=N.bit_length(),
                probes=probes,table_sha256=digest.hexdigest(),verified_total=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    number=lambda s:int(s,0)
    g=p.add_mutually_exclusive_group()
    g.add_argument('--power',type=int,help='k=2^power')
    g.add_argument('--k',type=number)
    p.add_argument('--n',type=number)
    p.add_argument('--top',type=number)
    p.add_argument('--base',type=number)
    p.add_argument('--runs',help='optional output TSV, tag then hex start/count/quota')
    args=p.parse_args()
    k=args.k if args.k is not None else 1<<(40960 if args.power is None else args.power)
    print(json.dumps(calculate(k,args.n,args.top,args.base,args.runs),indent=2))
if __name__=='__main__':main()
