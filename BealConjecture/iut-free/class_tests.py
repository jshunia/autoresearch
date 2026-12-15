"""Elementary 5-adic character tests for the repeated-fifth notes.

Input p is an odd prime with p != 1 (mod 5), p > 5.
Only the twisted characters with conductor divisible by p are tested.
No floating point operations or number-field class groups are needed.
Polynomials are lists of coefficients in increasing order.
"""
from math import isqrt, gcd

def prime(p):
    return p >= 2 and all(p % a for a in range(2,isqrt(p)+1))

def cycle(p):
    for g in range(2,p):
        v = [1]
        while (t := v[-1]*g % p) != 1:
            v.append(t)
        if len(v) == p-1:
            return v
    raise AssertionError("no primitive root")

def times(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c

def normalized(a):
    a = [x % 5 for x in a]
    while a and a[-1] == 0:
        a.pop()
    if not a:
        return []
    t = pow(a[-1],-1,5)
    return [t*x % 5 for x in a]

def pgcd(a,b):
    a,b = normalized(a),normalized(b)
    while b:
        while len(a)>=len(b):
            d = len(a)-len(b)
            t = a[-1]
            for j,z in enumerate(b):
                a[j+d] = (a[j+d]-t*z)%5
            while a and not a[-1]:
                a.pop()
        a,b = b,normalized(a)
    return a

def bernoulli(v,s,k=1):
    """An integral polynomial for B_1(chi), at z=chi_p(g) != 1.

    s is the exponent of the Teichmuller character at 5. Work mod 5^k.
    """
    p = len(v)+1
    if not s:
        return [i*pow(p,-1,5**k)%(5**k) for i in v]
    # w(a)=a^(5^k) (mod 5^(k+1)), including a=0.
    t = [pow(i,s*5**k,5**(k+1)) for i in range(5)]
    def diff(i):
        d = sum(j*(t[(i+p*j)%5]-t[p*j%5]) for j in range(5))
        assert d % 5 == 0
        return (d//5)%(5**k)
    return [diff(i) for i in v]

def poly_value(a,t,n):
    z = 0
    for x in reversed(a):
        z = (z*t+x)%n
    return z

def factors(p):
    assert prime(p) and p>5 and p%5 != 1
    v,h = cycle(p),(p-1)//2
    return [pgcd(bernoulli(v,s),[1]*h if s%2 else [1]+[0]*(h-1)+[1])
            for s in range(4)]

def order(a,p):
    u = a%p
    for k in range(1,p):
        if u == 1:
            return k
        u = a*u%p
    raise AssertionError("not a unit")

def quadratic_class(p,s):
    """When there is just one obstruction, a quadratic character,
    verify total minus valuation one and exhibit an anti-unit class
    whose localization is nonzero in the Kummer quotient.

    A generator alpha=(a+b*sqrt(-d))/2 of norm m^5 is sought with
    gcd(a,b)=1 and m prime to 2*d*5, or m even and a,b odd.
    """
    assert p%4 == 3 and s in [0,2]
    fac = factors(p)
    assert fac[s] == [1,1] and all(fac[j] == [1] for j in range(4) if j!=s)
    b1 = poly_value(bernoulli(cycle(p),s,k=2),-1,25)
    assert b1%5 == 0
    if b1 == 0:
        return
    d = p if s==0 else 5*p
    assert d%4 == 3
    n = 25 if s==0 else 125
    def mul(z,w):
        a,b = z
        u,v = w
        return ((a*u-d*b*v)%n,(a*v+b*u)%n)
    def power(z,k):
        t = (1,0)
        while k:
            if k%2:
                t = mul(z,t)
            z = mul(z,z)
            k //= 2
        return t
    for m in range(2,201):
        if gcd(m,5*d)!=1:
            continue
        N = 4*m**5
        for b in range(1,isqrt(N//d)+1):
            x = N-d*b*b
            a = isqrt(x)
            if not a or a*a != x or gcd(a,b)!=1:
                continue
            assert a%2 and b%2
            z = tuple(x*pow(2,-1,n)%n for x in (a,b))
            # For d=5p, (5)=(sqrt(-d))^2 locally. A fifth power
            # unit has fourth power in 1+P^3. For d=p the 24th power
            # is in 1+(25). See off_diagonal.md.
            u,v = power(z,24 if s==0 else 4)
            if (u%25,v%(25 if s==0 else 5)) != (1,0):
                return dict(d=d,a=a,b=b,m=m,power=(u,v),modulus=n,B1=b1)

def control():
    tests = {p:factors(p) for p in [7,13,17,19,23,29,37,43,47,53,59]}
    for p,fa in tests.items():
        print(p,order(5,p),fa)
    assert [p for p,F in tests.items() if len(F[1])+len(F[3])>2] == [17,37,53]
    assert [p for p,F in tests.items() if len(F[0])+len(F[2])>2] == [37,47,53]
    assert order(5,47)==46
    assert tests[47] == [[1,1],[1],[1],[1]]
    cert = quadratic_class(47,0)
    assert cert and cert['power']==(1,10) and cert['a']==9 and cert['b']==1
    # These include both local types and a nontrivial number of primes above 5.
    for p, s in [(47,0),(83,2),(103,0),(163,2),(223,2),(227,0),(523,0)]:
        f = order(5,p)
        assert f%2==0 and p>=13
        proof = quadratic_class(p,s)
        assert proof
        print(p,f,s,proof)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("keep assertions enabled")
    control()

