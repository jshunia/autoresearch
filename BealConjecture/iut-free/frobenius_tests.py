"""Arithmetic witnesses for frobenius.md. Python 3, no third-party libraries.

The tests check the finite calculations. They do not test the imported
geometric and local arithmetic theorems or prove general symbolic arguments.
"""
from math import isqrt, gcd
from class_tests import factors, bernoulli, cycle, poly_value, order, prime


def times(a, b, mod, poly):
    """Multiply in (Z/mod)[x]/(x^d+sum poly[i]*x^i)."""
    d = len(poly)
    assert len(a) == len(b) == d
    u = [0]*(2*d-1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            u[i+j] += ai*bj
    for i in range(len(u)-1,d-1,-1):
        for j, v in enumerate(poly):
            u[i-d+j] -= v*u[i]
    return [t%mod for t in u[:d]]


def power(a, k, mod, poly):
    u = [1]+[0]*(len(poly)-1)
    while k:
        if k%2:
            u = times(u, a, mod, poly)
        a = times(a, a, mod, poly)
        k //= 2
    return u


def v2(x):
    assert x > 0
    return (x&-x).bit_length()-1


def forced(p,l):
    assert prime(p) and prime(l) and gcd(10*p, l) == 1
    N = l if l%5 in [1,4] else l*l
    return (p>N+1 and (p-N-1)**2>4*N and v2(order(l,p))>v2(order(l,5)))


def example17():
    poly = [1]*16
    assert order(5,17)==order(3,17)==16 and order(3,5)==4
    assert sum(pow(2,i,5) for i in range(16)) == 40
    vals = {}
    for mod in [3,25]:
        x = [0,1]+[0]*14
        one = [1]+[0]*15
        f = one
        for i in range(16):
            z = power(x,pow(3,i,17),mod,poly)
            a = [s-t for s,t in zip(one,z)]
            f = times(f,power(a,pow(2,i,5),mod,poly),mod,poly)
        vals[mod] = power(f,(3**16-1)//5 if mod==3 else 5**16-1,mod,poly)
    assert vals[25]==one
    assert vals[3]!=one and power(vals[3],5,3,poly)==one
    print('17 residue at 3',vals[3])


def quadratic(d,A,B,w,expected,extra):
    # u = (A+B sqrt(d))/w
    assert A*A-d*B*B==-w*w and (w==1 or w==2 and A%2==B%2==1 and d%4==1)
    def calc(k,n):
        return power([a*pow(w,-1,n)%n for a in (A,B)],k,n,[-d,0])
    if d%5:
        assert calc(24,25)==[1,0]
    else:
        # sqrt(d) has normalized valuation 1.
        a,b = calc(4,25)
        assert a==1 and b%5==0
    assert pow(d,9,19)==18
    assert calc(72,19)==[expected,11]
    assert gcd(extra,5)==1 and calc(72*extra,19)!=[1,0]
    print('quadratic',d,calc(72,19))


def quartic(p,a,b,h,A,B,C,D,n,l,char):
    # w=(1+sqrt(p))/2.  (h+w)^2 = d^2/4 mod 4.
    assert a*a+b*b==p and p%8==5
    assert (h*h+(p-1)//4+5*((p-a)//2))%4==0 and (2*h+1+5*a)%4==0
    if b==6:
        assert pow(p,1,3)==1 and p*b*b%9==0 and p*b*b%27!=0
    # theta=(A+B sqrt(p)+(C+D sqrt(p))*d)/n
    assert pow(p,2,5)==4 and n%5 and (A*A-p*B*B)%5 and (C*C-p*D*D)%5
    # quadratic polynomial over Q(sqrt(p)), clearing n^2
    v = C*C+p*D*D
    w = 2*C*D
    r = [n*n,-2*A*n,A*A+p*B*B+10*(p*v+p*a*w)]
    s = [0,-2*B*n,2*A*B+10*(p*w+a*v)]
    poly = [0]*5
    for i in range(3):
        for j in range(3):
            poly[i+j]+= r[i]*r[j]-p*s[i]*s[j]
    assert poly==[z*n**4 for z in char],poly
    assert char[3]%l and char[4]==l**10
    print('quartic',p,char)


def check():
    # p, g, f, witness prime, order, exceptional Bernoulli values
    rows = [(17,3,16,3,16,[(3,3,20)]),
            (37,2,36,19,36,[(1,4,10),(2,2,20)]),
            (53,2,52,19,52,[(2,3,10),(3,4,5)]),
            (109,6,27,19,36,[(3,4,10)])]
    for p,g,f,l,t,exp in rows:
        v = cycle(p)
        assert v[1]==g and order(5,p)==f
        assert forced(p,l) and order(l,p)==t
        expected = [[1] for i in range(4)]
        for s,r,k in exp:
            assert k%5==0 and k%25!=0
            expected[s]=[(-r)%5,1]
            assert poly_value(bernoulli(v,s,2),pow(r,5,25),25)==k
        assert factors(p)==expected
        if p==37:
            assert expected[3]==[1] and expected[1]==[1,1] and pow(4,(p-1)//4,5)==4
        else:
            assert expected[0]==expected[1]==[1]
        print('p, exceptional cases, witness',p,exp,l)
    assert not forced(17,7) and not forced(37,3)
    example17()
    quadratic(185,68,5,1,2,18)
    quadratic(53,7,1,2,7,26)
    quadratic(109,261,25,2,2,18)
    quartic(37,1,6,1,-106,-18,-3,-1,8,3,[1,53,1280,1366,3**10])
    quartic(53,7,2,0,33,17,24,-2,2,7,[1,-66,24715,1148482,7**10])
    print('All four sets of arithmetic witnesses passed.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    check()

