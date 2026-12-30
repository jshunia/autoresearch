"""Exact finite checks for cusp-examples.md, using Python 3.

Prove the small-class-group claims by the Minkowski bound, giving
explicit elements and testing their characteristic polynomials over Q.
We use the preceding files' elementary finite field functions.
"""
from fractions import Fraction as Q
from itertools import permutations
from math import isqrt
from class_tests import factors, order, prime, cycle, poly_value, bernoulli
from frobenius_tests import power, times, forced

def product(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c

def ring(a,b,f):
    n=len(f)
    c=product(a,b)
    for i in range(len(c)-1,n-1,-1):
        for j,v in enumerate(f):
            c[i-n+j]-=v*c[i]
    return (c+[0]*n)[:n]

def linear(*terms):
    m = max(len(a) for h,a in terms)
    return [sum(h*a[i] for h,a in terms if i<len(a)) for i in range(m)]

def charpoly(a,f):
    n=len(f)
    cols=[ring(a,[0]*i+[1],f) for i in range(n)]
    u=[0]*(n+1)
    for r in permutations(range(n)):
        t=[(-1)**sum(r[i]>r[j] for j in range(n) for i in range(j))]
        for j,i in enumerate(r):
            t=product(t,[-cols[j][i],int(i==j)])
        u=[a+b for a,b in zip(u,t)]
    assert all(Q(t).denominator==1 for t in u)
    return list(map(int,u))

NORM_TABLE={
    2:(28,0,-3,3), 3:(-38,-3,-7,-1), 11:(2,1,-1,1),
    13:(-280,25,-15,81), 19:(-104,9,-6,29), 79:(-280,-15,30,1),
    83:(322,27,58,11), 103:(-140,27,-6,5), 113:(166,-15,9,-48),
    137:(18335,1533,3299,622), 139:(1112,93,200,37), 163:(7,0,1,0),
    181:(-10,1,-1,3), 263:(59,4,14,1), 269:(32,3,6,1),
    277:(64,11,-12,9), 313:(-494,45,-27,143), 317:(-26,-3,4,-1),
    349:(53,3,15,0), 383:(115,-18,13,-42), 389:(-1,-6,6,-9),
    421:(49,23,-20,11), 457:(-88,21,-3,-8), 463:(-3320,-277,-597,-112),
    487:(-133,13,6,-11)
}

def small_class_numbers():
    D=1565
    rows={5:(5,0),7:(18,1),11:(-39,2),17:(-143,7),19:(5,1)}
    assert isqrt(D)//2==19 and D%8==5
    for l in range(3,20):
        if not prime(l) or pow(D,(l-1)//2,l)==l-1:
            continue
        a,b=rows.pop(l)
        assert abs(a*a+a*b+(1-D)//4*b*b)==l*l
        assert b%l or l==5
    assert not rows
    p=313
    f=[-324,450,-117,1]
    assert charpoly([38,Q(-14,3),Q(-2,3)],f)==[4*p*12**2,0,-4*p,0,1]
    B=[[1],[0,1],[0,Q(-25,6),Q(7,18),Q(1,18)],[-19,Q(13,2),Q(-1,18),Q(-1,18)]]
    assert isqrt((24**2*p**3)//4**8)<=520
    used=set()
    for l in range(2,521):
        if not prime(l):continue
        r=1 if l==p else order(pow(l,(p-1)//4,p),p)
        if r==4 or l**r>520:continue
        a=linear(*zip(NORM_TABLE[l],B))
        assert abs(charpoly(a,f)[0])==l**r
        used.add(l)
    assert used==set(NORM_TABLE)
    print('Verified all',len(used),'quartic and 5 quadratic principal-ideal tests.')

def test_unit(p,a,k,Y,W,ell):
    # d^2=k*(p+a*sqrt(p)); u=(Y+W*d)/2
    b=isqrt(p-a*a)
    assert b*b+a*a==p and p%8==1
    assert any((r*r-p)%16==0 and (p+a*r)%8==2 for r in range(8))
    f=[k*k*p*b*b,0,-2*k*p,0]
    s=[Q(-p,a),0,Q(1,k*a),0]
    def quadratic(t):
        return linear((Q(t[0],t[2]),[1]),(Q(t[1],t[2]),s))
    x=quadratic(Y)
    y=ring(quadratic(W),[0,1],f)
    assert linear((1,ring(y,y,f)),(-1,ring(x,x,f)))==[4,0,0,0]
    u=linear((Q(1,2),x),(Q(1,2),y))
    assert charpoly(u,f)[0]==1
    # use Z_l[s,d] with basis 1,s,d,sd, so denominators only 2 and 3.
    # The equation for d alone may fail to give the full lattice at 5.
    def residual(m,t):
        def mul1(x,y):
            return [(x[0]*y[0]+p*x[1]*y[1])%m,(x[0]*y[1]+x[1]*y[0])%m]
        def mult(x,y):
            z=mul1([k*p,k*a],mul1(x[2:],y[2:]))
            return [(i+j)%m for i,j in zip(mul1(x[:2],y[:2])+mul1(x[:2],y[2:]),
                        z+mul1(x[2:],y[:2]))]
        z=[1,0,0,0]
        u=[i*pow(2*e,-1,m)%m for h,j,e in (Y,W) for i in (h,j)]
        while t:
            if t%2:z=mult(z,u)
            u=mult(u,u)
            t//=2
        return z
    deg=order(pow(5,(p-1)//4,p),p)
    assert deg==4
    e=2 if k==10 else 1
    z=residual(25,5**(deg//e)-1)
    assert z[:2]==[1,0] and all(t%(25//5**(e-1))==0 for t in z[2:])
    r=order(pow(ell,(p-1)//4,p),p)
    assert ell not in (2,3,5,p,7,13) and (ell**r-1)%5==0
    w=residual(ell,(ell**r-1)//5)
    assert w!=[1,0,0,0] and order(ell,p)%5!=0
    print(p,'unit at 5:',z,'at',ell,w)

def examples():
    for p,poly,ell in [(113,[[1],[2,1],[1],[1]],17),(313,[[1],[1,1],[1],[3,1]],11)]:
        assert factors(p)==poly
        v=cycle(p)
        assert v[1]==(3 if p==113 else 10)
        assert order(5,p)==(112 if p==113 else 8)
        for s,h in enumerate(poly):
            if len(h)==1:continue
            b=poly_value(bernoulli(v,s,k=3),pow(-h[0],125,125),125)
            assert b==(110 if p==113 else 50 if s==1 else 100)
        if p==113:
            assert order(ell,p)==112 and order(ell,5)==4
            assert 2*ell<49==min((ell**2+1)%p,(-(ell**2+1))%p)
        else:
            assert forced(p,ell) and order(ell,p)==78
    test_unit(113,7,10,(1386,125,1),(525,45,16),17)
    test_unit(313,13,2,(-273857259,15479319,2),(-255055229,14416577,24),11)
    assert 989**2-25**2*1565==-4
    assert power([989*6,25*6],2,11,[-1565,0])==[7,4]

if __name__=='__main__':
    if not __debug__:raise RuntimeError('keep assertions enabled')
    small_class_numbers()
    examples()

