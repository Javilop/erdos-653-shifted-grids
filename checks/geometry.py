"""Finite consistency checks for the geometric and arithmetic lemmas. Only standard Python 3 is used."""
if not __debug__:
    raise RuntimeError("Run with assertions enabled")

from collections import Counter, defaultdict
from itertools import product, combinations
from math import gcd, lcm, ceil
from random import Random

def make_observers(L, shifts):
    Q = lcm(*(p for _, _, p in shifts))
    X = {}
    for i, (s,t,p) in enumerate(shifts):
        for u,v in product(range(L), repeat=2):
            X[i,u,v] = ((u*p+s)*(Q//p), (v*p+t)*(Q//p))
    assert len(set(X.values())) == len(X)
    return Q, X

def bank(L, bits, Q, X, d):
    g = ceil(L/d)
    N = Q * (10*(L+g*d*2**d)+1)
    intervals = {}
    for obs, (x,y) in X.items():
        i,u,v = obs
        r = u%g
        p0 = x+N*y-Q*(u-r)
        key = (i,v,r)
        intervals.setdefault(key,[p0,0])
        assert intervals[key][0] == p0
        if bits[obs]:
            intervals[key][1] |= 1 << (u//g)
    C = Q * (20*N*L+10*g*d*2**d)
    pos = [C+2*Q*g*(d*m+t) for m in range(2**d) for t in range(d) if m>>t & 1]
    pos += [2*p0-C-2*Q*g*d*m for p0,m in intervals.values()]
    assert len(set(pos)) == len(pos)
    return (1,N),pos

def test_masks():
    L = 2
    Q,X = make_observers(L, [(1,2,3),(2,1,5)])
    count=0
    for bitstring in product((0,1), repeat=len(X)):
        bits=dict(zip(X,bitstring))
        (a,b),pos=bank(L,bits,Q,X,2)
        for key,(x,y) in X.items():
            ds={abs(z-a*x-b*y) for z in pos}
            assert len(pos)-len(ds) == bits[key]
        count+=1
    print('All binary assignments on two 2-by-2 grids checked:',count)

def test_end_to_end():
    rng=Random(653)
    shifts=[(1,2,3),(2,3,5),(3,2,7)]
    L=7
    Q,X=make_observers(L,shifts)
    for (i,u,v),(x,y) in X.items():
        for (j,_,_),(s,t) in X.items():
            n=(s-x)**2+(t-y)**2
            denom=Q*Q//gcd(n,Q*Q)
            assert denom==(1 if i==j else (shifts[i][2]*shifts[j][2])**2)
    d=4
    K=3
    # Deliberately use a larger ramp than the asymptotic choice to test all three offsets.
    A,B=Q,2*Q
    H=(A+B)*L
    groups=[((A,B),[Q*i for i in range(-H,H+1)])]
    row=defaultdict(int)
    col=defaultdict(int)
    for i,(s,t,p) in enumerate(shifts):
        for j in range(L):
            row[i,j]=rng.randrange(4)
            col[i,j]=rng.randrange(4)
            h=Q*j+t*(Q//p)
            groups.extend([((0,1),[h-Q,h+Q]) for _ in range(row[i,j])])
            w=Q*j+s*(Q//p)
            groups.extend([((1,0),[w-Q,w+Q]) for _ in range(col[i,j])])
    target={k:rng.randrange(2*K+1) for k in X}
    for l in range(2*K):
        groups.append(bank(L,{k:target[k]>l for k in X},Q,X,d))

    # Integer coordinates after clearing all denominators. For direction (a,b),
    # pos/Q is the required dot product and shift/Q is the perpendicular one.
    mul=lcm(*(a*a+b*b for (a,b),_ in groups))
    observers={k:(x*mul,y*mul) for k,(x,y) in X.items()}
    pts=set(observers.values())
    for (a,b),pos in groups:
        shift=rng.randrange(10**14,10**18)
        scale=mul//(a*a+b*b)
        new={(scale*(j*a-shift*b),scale*(j*b+shift*a)) for j in pos}
        assert len(new)==len(pos) and pts.isdisjoint(new)
        pts.update(new)
    def counts(p,S):
        x,y=p
        return len({(x-u)**2+(y-v)**2 for u,v in S if (u,v)!=p})
    base={k:counts(p,observers.values()) for k,p in observers.items()}
    constant=H+1+sum(len(pos) for _,pos in groups[1:])
    for (i,u,v),p in observers.items():
        k=i,u,v
        x,y=X[k]
        projection=(A*x+B*y)//Q
        assert Q*projection==A*x+B*y
        actual=counts(p,pts)
        predicted=base[k]+constant+projection-row[i,v]-col[i,u]-target[k]
        assert actual==predicted,(k,actual,predicted)
    print('Exact Euclidean check:',len(pts),'points,',len(X),'observers,',len(groups),'auxiliary lines')

def test_norm_parametrization():
    checks=0
    for X,q in [(10,1),(24,15),(35,21)]:
        norms=defaultdict(list)
        for x,y in product(range(-X,X+1),repeat=2):
            norms[x*x+y*y,x%q,y%q].append((x,y))
        for points in norms.values():
            for (x,y),(u,v) in combinations(points,2):
                g=gcd((x-u)//q,(y-v)//q)
                a,b=(x-u)//(g*q),(y-v)//(g*q)
                h=(y+v)//a if a else -(x+u)//b
                assert (x+u,y+v)==(-b*h,a*h)
                assert 4*(x*x+y*y)==(a*a+b*b)*(q*q*g*g+h*h)
                checks+=1
    print('Congruent equal-norm pairs checked:',checks)

def test_bin_dither():
    for D in (2,4,7):
        for K in (1,3,6):
            for m in (1,2):
                w=Counter(sum(s[:m])-sum(s[m:]) for s in product(range(D),repeat=2*m))
                vals=[]
                for a in range(-2*D-K,2*D+K+1):
                    direct=sum(c for j in range(K) for x,c in w.items() if (a+x-j)//K==(-j)//K)
                    calc=sum(c*max(0,K-abs(a+x)) for x,c in w.items())
                    assert direct==calc
                    vals.append(calc)
                assert sum(vals)==K*K*D**(2*m)
                assert max(vals)<=K*K*D**(2*m-1)
                assert max(abs(j-i) for i,j in zip(vals,vals[1:]))<=K*K*D**(2*m-2)
    print('Exact bin kernel and dither inequalities checked for 18 cases')

if __name__=='__main__':
    test_masks()
    test_end_to_end()
    test_norm_parametrization()
    test_bin_dither()
