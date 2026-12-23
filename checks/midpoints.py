"""Small exact checks for #653, independent verification of midpoint multiplicity."""
if not __debug__:
    raise RuntimeError("Run with assertions enabled")

from collections import Counter
import math, random
def check(L,b,mode):
    P=(3,5,7,11,13,17)[:b]
    Q=math.prod(P)
    d=(L.bit_length()-1)//2
    g=(L+d-1)//d
    N=Q*10*(L+g*d*(1<<d))+1
    assert (1<<(2*d))<=L<(1<<(2*d+2))
    rnd=random.Random(653000+L*17+b*3+mode)
    subset_order=list(range(1<<d));rnd.shuffle(subset_order)
    projs={};groups=[]
    for j,p in enumerate(P):
        for v in range(L):
            shift=Q//p+N*(v*Q+(p-1)*Q//p)
            for r in range(g):
                code=0
                pt=shift+Q*r
                for t in range(d):
                    u=r+g*t
                    if u>=L:break
                    bit=(mode if mode<2 else rnd.randrange(2))
                    code+=bit<<t
                    assert pt+Q*g*t not in projs
                    projs[pt+Q*g*t]=bit
                groups.append((pt,d*subset_order[code]))
    C=3*max(projs)+1
    right=[C+2*g*Q*(d*subset_order[code]+t) for code in range(1<<d) for t in range(d) if code>>t&1]
    left=[2*pt-C-2*g*Q*m for pt,m in groups]
    assert len(set(left+right))==b*L*g+d*(1<<(d-1))
    assert max(left)<min(projs)<=max(projs)<min(right)
    counts=Counter()
    for x in left:
        for y in right:
            assert (x+y)%2==0
            z=(x+y)//2
            if z in projs:counts[z]+=1
    assert all(counts[z]==bit for z,bit in projs.items())
    return len(projs)
if __name__=='__main__':
    print(sum(check(L,b,m) for L in (4,7,16,19,64,67,86) for b in (3,5) for m in (0,1,2,3)), 'observer tests')
