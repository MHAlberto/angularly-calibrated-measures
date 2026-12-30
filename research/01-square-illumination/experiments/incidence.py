"""Numerical cell geometry, integer bit masks for all incidence calculations."""
from math import sin, cos, pi, atan2

def clip(poly, f):
    out = []
    for a,b in zip(poly,poly[1:]+poly[:1]):
        u,v = f(*a),f(*b)
        if u >= 0:
            out.append(a)
        if u*v < 0:
            out.append(tuple(x+(y-x)*u/(u-v) for x,y in zip(a,b)))
    return out

def audit(n):
    cells = [[(0,0),(1,0),(1,1),(0,1)]]
    frames = [lambda x,y:(x,y),lambda x,y:(y,1-x),
              lambda x,y:(1-x,1-y),lambda x,y:(1-y,x)]
    step = pi/(2*n)
    for frame in frames:
        for j in range(1,n):
            def f(x,y):
                a,b = frame(x,y)
                return b*cos(j*step)-a*sin(j*step)
            new = []
            for p in cells:
                vals = [f(*x) for x in p]
                if min(vals)<-1e-10 and max(vals)>1e-10:
                    new.extend([clip(p,f),clip(p,lambda x,y:-f(x,y))])
                else:
                    new.append(p)
            cells = new
    rows = []
    for p in cells:
        center = [sum(t)/len(p) for t in zip(*p)]
        row = 0
        for i,g in enumerate(frames):
            x,y = g(*center)
            row |= 1 << (i*n+int(atan2(y,x)/step))
        rows.append(row)
    base = {}
    for r in rows:
        while r:
            j = r.bit_length()-1
            if j not in base:
                base[j] = r
                break
            r ^= base[j]
    solutions = [0]
    # Solve the homogeneous equations, then translate by the first vertex fan.
    for j in range(4*n):
        if j in base:
            solutions = [x | (((x & base[j]).bit_count()%2)<<j) for x in solutions]
        else:
            solutions += [x | (1<<j) for x in solutions]
    masks = [x^((1<<n)-1) for x in solutions]
    good = [x for x in masks if x.bit_count()==n]
    exact = sum(all((x&r).bit_count()==1 for r in rows) for x in good)
    return n,len(rows),4*n,len(base),4*n-len(base),len(good),exact

if __name__ == "__main__":
    for n in range(1,7):
        print(*audit(n))
