"""Finite parts of the signed harmonic-sum argument in opposite_cusp.md.

Only integer arithmetic and standard-library Fraction are used. The loops
are exhaustive within the proved reductions, with no class-number call.
"""
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, lcm

def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))

def row(j,p,q):
    # Least residue qj mod p need not be in the first half.
    return (q-1)//2-(q*j)//p

def harmonic(q):
    H=[0]
    for m in range(1,(q+1)//2):
        H.append((H[-1]+2*pow(2*m-1,-1,q))%q)
    return H

def contradicts(p,q,H):
    """Test equations (8.1)-(8.2). Inactive rows have no prescribed F."""
    assert prime(p) and q<p
    for j in range((p-1)//2,0,-1):
        x=row(j,p,q)
        if not x:continue
        if H[x]==0 or H[x]==1:return True
        k=q*j%p
        y=row(k,p,q)
        if not y:continue
        # x(1-H[x])/H[x] = y/H[abs(y)] in the residue field
        if (x*(1-H[x])*H[abs(y)]-y*H[x])%q:return True
    return False

def quadratic(t,j):
    def H(i):return sum((Fraction(1,k) for k in range(1,i+1)), Fraction(0))
    a,b=2*j-1,2*t*j-1
    k,r=H(j-1),H(t*j-1)
    coeff=[a,a*(k+r)-a-b,a*k*r-a*r-b*k]
    d=lcm(*(x.denominator for x in coeff))
    return [int(x*d) for x in coeff]

def resultant(v,w):
    a,b,c=v
    x,y,z=w
    return (a*z-c*x)**2-(a*y-b*x)*(b*z-c*y)

def short_intervals():
    for t in range(2,110,2):
        A=[quadratic(t,j) for j in range(1,5)]
        r=gcd(*(resultant(c,d) for c,d in combinations(A,2)))
        assert r!=0
        for m in range(2,4*t*t+1):
            if m>r:break
            while r%m==0:r//=m
        assert r==1
    print('54 resultant gcds passed.')

def remaining_pairs():
    small=large=0
    for q in range(5,4*108**2+1,2):
        if not prime(q):continue
        if q<=109:
            P=[p for p in range(q+2,q*q,2) if prime(p)]
            small+=len(P)
        else:
            P=[q+t for t in range(2,110,2)
               if q<=4*t*t and q-q*q//(q+t)<=55 and prime(q+t)]
            large+=len(P)
        if P:
            H=harmonic(q)
            for p in P:
                assert contradicts(p,q,H),(p,q)
    assert (small,large)==(13909,3834)
    print('The remaining',small,'+',large,'signed edge tests passed.')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('keep assertions enabled')
    short_intervals()
    remaining_pairs()
