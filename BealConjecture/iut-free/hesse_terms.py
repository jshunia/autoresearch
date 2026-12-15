"""Exact low terms of two difference operators on w^m/m.

Omit monomials of valuation strictly above the requested precision.
Represent a+b*omega by (a,b). See the tail bounds in cm288.md.
"""
from fractions import Fraction as F
from math import comb


def v2(x):
    if not x:
        return float("inf")
    def ord2(a):
        return (a&-a).bit_length()-1
    return ord2(abs(x.numerator))-ord2(x.denominator)


def coeff(m,k,j):
    # [w^k] I_a(w)^m, with a=omega^j and I_a(w)=a(w+2a)/(w-a).
    d = (-1)**m * sum(comb(m,i)*2**(m-i)*comb(m+k-i-1,k-i)
                      for i in range(min(m,k)+1))
    return ((d,0),(0,d),(-d,-d))[j*(m-k)%3]


def diff(m,k,double):
    x = (int(k==m),0)
    for j,u in enumerate((-1,-int(double),int(double))):
        x = tuple(a+u*b for a,b in zip(x,coeff(m,k,j)))
    return tuple(F(d,m*(2 if double else 1)) for d in x)


def check(depth,double):
    # depth=4*v2(w). The requested precision is 0 for 1 and 1 for 3.
    level = int(depth==3)
    out = {}
    for m in range(1,33):
        for k in range(33):
            pair = diff(m,k,double)
            val4 = 4*min(map(v2,pair))+k*depth
            if val4 <= 4*level:
                assert val4 == 4*level
                assert k*depth%4 == 0
                a,b = (x*F(2)**(k*depth//4-level) for x in pair)
                assert a.denominator%2 and b.denominator%2
                out[m,k] = a.numerator%2 + 2*(b.numerator%2)
    return out


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    # Residue encoding 1, omega, omega^2 = 1,2,3.
    expected = {
        (1,False): {(2,4):1, (4,8):1},
        (1,True): {(1,4):1, (2,4):3, (2,8):1, (4,8):2},
        (3,False): {(1,0):1,(2,0):1},
        (3,True): {(1,0):3,(2,0):2},
    }
    for (d,b),want in expected.items():
        assert check(d,b)==want
        print("4*v(w)",d,"V" if b else "D",want)
