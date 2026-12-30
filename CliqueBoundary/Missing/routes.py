"""Produce symbolic path and colour records.  Each tuple is
(start, midpoint, end, first colour, second colour). Free choices use fresh symbols.
For r=2 the extra double closure checks the two-spare pattern specific to this case."""
from itertools import permutations
import json

def record(name,core,leaves,fixed):
    poles=core+leaves
    edges=[(x,y) for i,x in enumerate(core) for y in poles[i+1:]]
    if not all(x!=y and (x,y) in edges or (y,x) in edges for x,_,y,*_ in fixed):
        raise ValueError(name)
    existing={frozenset((x,y)) for x,_,y,*_ in fixed}
    routes=[]
    for e in fixed:
        if len(e)==3:
            x,m,y=e
            e=(x,m,y,x+'~'+m,y+'~'+m)
        routes.append(e)
    for j,(x,y) in enumerate(edges):
        if frozenset((x,y)) not in existing:
            routes.append((x,'fresh'+str(j),y,'A'+str(j),'B'+str(j)))
    return dict(name=name,poles=poles,routes=routes)

def cases(r):
    z=['z'+str(i) for i in range(r)]
    for pole in 'XY':
        for pi in permutations('abc'):
            paths=[]
            for i,x in enumerate(pi):
                y=pi[(i+1)%3]
                paths += [('o','arm'+x,x),(x,'m'+x,y,'delta'+x,'lambda'+(x if pole=='X' else y))]
            yield record('leaves_'+pole,['o',*pi],z,paths)
    yield record('crossing',['x1','x2','w1','w2'],z,
        [('x1','r','x2'),('x1','y1','w1'),('x2','y2','w2'),('w1','t1','x2'),
         ('w2','t2','x1'),('w1','s','w2')])
    yield record('star',['x','f0','f2','f4'],z,
        [('f0','f1','f2'),('f2','f3','f4'),('f4','s','f0')]+[('x','b'+v,v) for v in z])
    if r==2:
        yield record('double',['x','y','f2','f4'],['f0','f6'],[('x','w','y'),
        ('f0','f1','f2'),('f2','f3','f4'),('f4','f5','f6'),('f0','s','f4'),('f6','t','f2')])

if __name__=='__main__':
    print(json.dumps([t for r in [1,2,3,4,7] for t in cases(r)],separators=(',',':')))
