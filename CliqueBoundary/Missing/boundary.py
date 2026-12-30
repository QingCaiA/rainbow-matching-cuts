"""Small concrete instance of the two-reservoir obstruction in 双生类边界.md."""
import json
from itertools import combinations, product
from collections import Counter

m,C=2,1
h,t=m**8//2,2*C*m**4
b,A=m**6,m**10
n=h+2*t
X=list(range(h+t))
Y=list(range(h+t,n))
p=X[h:]
group=m*m
offset=len(X)//group
tau=offset+C*b
k=tau+3
matrix=[[-1]*n for _ in range(n)]
def connect(x,y,i):
    if matrix[x][y]!=-1 or x==y:raise ValueError('edge')
    matrix[x][y]=matrix[y][x]=i
for x,y in combinations(X,2):connect(x,y,x//group)
for x,y in product(X[:h],Y):connect(x,y,offset+x//(group//(2*C)))
for j,x in enumerate(p):
    for i,y in enumerate(Y):connect(x,y,tau+int(i!=j))
for x,y in combinations(Y,2):connect(x,y,tau+2)
hist=Counter(matrix[x][y] for x,y in combinations(range(n),2))
mid=[j*group for j in range(8)]
f=[j*group for j in range(8,15)]
cores=[Y[0],Y[1],f[2],f[4]]
out=[f[0],f[6]]
paths=[[f[i],f[i+1],f[i+2]] for i in range(0,5,2)]
paths+=[[Y[0],p[0],Y[1]],[f[0],Y[2],f[4]],[f[6],Y[3],f[2]]]
for j,(x,y) in enumerate(product(Y[:2],f[::2])):paths.append([x,mid[j],y])
colours=[[matrix[x][j],matrix[y][j]] for x,j,y in paths]
def twins(x,y):
    return all(x==z or y==z or matrix[x][z]==matrix[y][z] for z in range(n))
twin_sizes=[sum(twins(x,y) for y in range(n)) for x in Y]
q=[hist[i] for i in range(k)]
if len(set(i for a in colours for i in a))!=28 or max(q)>A or max(twin_sizes)!=1:
    raise ValueError('construction')
print(json.dumps(dict(C=C,m=m,n=n,k=k,quota=q,core=cores,outer=out,
                     routes=paths,colours=colours,Y_clan=twin_sizes),indent=2))
