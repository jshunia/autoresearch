"""Uniform Hecke lemma for p = 2 mod 3, p >= 17. Standard library only.

The equations are the necessary trace equalities forced if every
T_3 eigenvalue is +/-1 modulo 3 in weight two at level p.
See three_adic.md for the derivation. The last loop bounds the
number of discriminants, independently of how large p is.
"""
from functools import lru_cache
from itertools import product
from math import isqrt, prod

# The order only controls intermediate set sizes. The same list works
# for all four allowed classes mod 24.
INDICES = (
    1,4,2,9,81,16,25,36,6,24,8,5,15,7,11,49,64,10,12,14,20,18,28,
    144,100,121,26,196,169,22,13,17,21,225,35,39,19,23,27,31,30,
    48,192,32,40,38,29,44,34,33,37,79,54,41,42,52,56,60,46,72,62,
    50,43,45,47,57,
)
BOUND = 36*max(INDICES)


def isprime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


@lru_cache(None)
def kernel(D):
    """Tuple of prime factors of the squarefree part."""
    assert D >= 1
    out = []
    r = 2
    while r*r <= D:
        parity = 0
        while D % r == 0:
            D //= r
            parity ^= 1
        if parity:
            out.append(r)
        r += 1
    if D != 1:
        out.append(D)
    return tuple(out)


@lru_cache(None)
def h6(D):
    """6 H(D) for positive D, including imprimitive forms."""
    assert D > 0 and D % 4 in (0, 3)
    total = 0
    for a in range(1, isqrt(D//3)+1):
        for b in range(1-a,a+1):
            c,r = divmod(D+b*b,4*a)
            if r or c<a or (c==a and b<0):
                continue
            if a==c and b==0:
                total += 3
            elif a==c and b==a:
                total += 2
            else:
                total += 6
    return total


def terms(n, residue):
    """Return 12 tr(T_n) minus p[square], polynomial in (q/p), q>3."""
    assert residue in (5, 11, 17, 23)
    neg = 1 if residue%4==1 else -1
    two = 1 if residue%8 in (1,7) else -1
    three = 1 if residue%12 in (1,11) else -1
    out = {(): -6*sum(min(d,n//d) for d in range(1,n+1) if n%d==0)}
    for t in range(isqrt(4*n-1)+1):
        D = 4*n-t*t
        ks = kernel(D)
        var = tuple(r for r in ks if r>3)
        sign = neg * (two if 2 in ks else 1) * (three if 3 in ks else 1)
        out[var] = out.get(var,0) - (2 if t else 1)*sign*h6(D)
    return out


def legendre(q,p):
    v=pow(q,(p-1)//2,p)
    assert v in (0,1,p-1)
    return v if v!=p-1 else -1


def trace(n,p):
    assert n%p and p*p > 4*n
    d = terms(n,p%24)
    z = p*(isqrt(n)**2==n) + sum(a*legendre(prod(k),p) for k,a in d.items())
    assert z%12==0
    return z//12


def equation(m,residue):
    """12 times the difference must vanish modulo 36. Square parts cancel."""
    d=terms(9*m,residue)
    for k,a in terms(m,residue).items():
        d[k]=d.get(k,0)-a
    return [(v%36,ks) for ks,v in sorted(d.items()) if v%36]


def small():
    counts={}
    exceptions=[]
    for p in range(5,BOUND+1,3):
        if not isprime(p):
            continue
        for m in (1,2,4,5,6):
            if m%p and 36*m<p*p and (trace(9*m,p)-trace(m,p))%3:
                counts[m] = counts.get(m,0)+1
                break
        else:
            exceptions.append(p)
    print('Small-prime witness counts', counts, 'exceptions', exceptions)
    assert exceptions==[5,11]
    # Dimension one at 11, coefficient a_3=-1. No claim there.
    assert trace(1,11)==1 and trace(3,11)==-1
    assert trace(1,17)==1 and trace(3,17)==0


def uniform(residue):
    variables={}
    states=[()]
    peak=0
    for i,m in enumerate(INDICES,1):
        eq=equation(m,residue)
        old=len(variables)
        for _,ks in eq:
            for q in ks:
                assert 3<q<=BOUND and isprime(q)
                variables.setdefault(q,len(variables))
        new=len(variables)-old
        step=[(a,tuple(variables[q] for q in ks)) for a,ks in eq]
        survivors=[]
        peak=max(peak,len(states)*2**new)
        for v in states:
            for w in product((-1,1),repeat=new):
                u=v+w
                if sum(a*prod(u[j] for j in ids) for a,ids in step)%36==0:
                    survivors.append(u)
        states=survivors
        if not states:
            break
    print(f'p = {residue:2} mod 24, equations {i}, variables {len(variables)}, '
          f'peak candidates {peak}, survivors {len(states)}')
    assert not states


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    assert [h6(i) for i in (3,4,7,8,11,12,15,16)]==[2,3,6,6,6,8,12,9]
    assert BOUND==8100
    small()
    for residue in (5,11,17,23):
        uniform(residue)

