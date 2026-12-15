"""Independent exact spot checks for the local coefficient calculation in cm27.md.

All arithmetic uses Q[r], r^3=2. The tests use the *untruncated* rational
value at each individual monomial u^k/k, with u=rho*alpha, rho^2=-3.
They are not needed in the proof. In particular the estimates on the tail
and the quantifiers on the parameter t need to be proved on paper.
"""
from fractions import Fraction as F

P = F(4, 5)
ZERO = (F(0),)*3


def add(a,b):
    return tuple(x+y for x,y in zip(a,b))


def scale(a,c):
    return tuple(x*c for x in a)


def mul(x,y):
    a,b,c = x
    u,v,w = y
    return a*u+2*b*w+2*c*v, a*v+b*u+2*c*w, a*w+b*v+c*u


def alpha(t):
    if t is None:
        return F(1),F(0),F(0)
    c = F(2,2*t**3-1)
    return 1+c, c*t, c*t*t


def v3(x):
    x = F(x)
    assert x
    a,b = x.numerator, x.denominator
    k = 0
    while a%3 == 0:
        k += 1
        a //= 3
    while b%3 == 0:
        k -= 1
        b //= 3
    return k


def residue(x):
    assert x.denominator%3, x
    return x.numerator*pow(x.denominator,-1,3)%3


def monomials(t, bound=40):
    a = alpha(t)
    if t == P:
        b, exponent, divisor = ZERO, 1, F(1)    # rho*I
    elif t == 0 or t is None:
        raise ValueError("The two CM centers have no nonconstant coefficients")
    elif v3(t)<0:
        b, exponent, divisor = alpha(None), -1, 1/t
    elif v3(t)>0:
        b, exponent, divisor = alpha(0), -1, t
    elif residue(t)==1:
        b, exponent, divisor = ZERO, -1, F(1)
    else:
        b, exponent, divisor = alpha(P), -1, F(3)**(v3(t-P)-1)
    x = y = (F(1),F(0),F(0))
    for k in range(1,bound+1):
        x, y = mul(x,a), mul(y,b)
        c = F(-3)**((k+exponent)//2)/(k*divisor)
        values = add(scale(x,c),scale(y,-c))
        red = tuple(residue(m) for m in values)
        if (k+exponent)%2 == 0:
            yield red[1:]
        else:
            yield (0,0)


def expected(t):
    s, b = (0,0), (0,0)
    if t==P:
        s,b = (1,2), (1,0)
    elif v3(t)<0:
        s = (0,1)
    elif v3(t)>0:
        s = (1,0)
    elif residue(t)==1:
        s = (2,2)
    else:
        c = 2*residue((t-P)/3**v3(t-P))%3
        s,b = (c,0), (c,-c%3)
    return s,b


def run():
    # P is the parameter of the 3-isogenous comparator.
    x = F(0),F(5),F(4)
    assert mul(mul(x,x),x) == add(scale(x,120),(506,0,0))
    cases = {P, F(1), F(-1), F(13), F(17,2)}
    for s in (1,2,3,6,17):
        for kappa in (F(-2),F(-1),F(1),F(2),F(10,7)):
            a = kappa*3**s
            cases.update((a, 1/a, 1+a, P+a))
    for t in cases:
        first,third = expected(t)
        for k,coeff in enumerate(monomials(t),1):
            want = first if k==1 else third if k==3 else (0,0)
            assert coeff == want, (t,k,coeff,want)
    print(f"{len(cases)} exact parameters, primitive monomials 1 through 40 passed")


if __name__ == "__main__":
    run()
