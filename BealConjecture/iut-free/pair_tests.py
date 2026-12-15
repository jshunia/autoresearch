"""Exact tests for the two-prime criterion, with unbounded p,q formulas.

No computation of ideal class groups. Index s refers to a power of
the Teichmuller character on (Z/q)^*. Use with assertions enabled.
"""
from class_tests import prime,cycle,order

def gcdpoly(a,b,q):
    def norm(a):
        a=[x%q for x in a]
        while a and a[-1]==0:
            a.pop()
        if a:
            u=pow(a[-1],-1,q)
            return [u*x%q for x in a]
        return []
    a,b=norm(a),norm(b)
    while b:
        while len(a)>=len(b):
            t=a[-1]
            d=len(a)-len(b)
            for j,x in enumerate(b):
                a[d+j]=(a[d+j]-t*x)%q
            while a and a[-1]==0:
                a.pop()
        a,b=b,norm(a)
    return a

def irregular(p,q):
    assert p>3 and q>3 and prime(p) and prime(q) and p!=q and p%q!=1
    v=cycle(p)
    h=(p-1)//2
    positive=[1]*h
    negative=[1]+[0]*(h-1)+[1]
    r=q*q
    failures=[]
    for s in range(q-1):
        if s==0:
            poly=v
        else:
            w=[pow(t,q*s,r) for t in range(q)]
            if s%2:
                b=sum(i*w[i] for i in range(1,q))
                if s==q-2:
                    assert b%q==q-1
                else:
                    assert b%q==0
                    if b%r==0:
                        failures.append(('q',s))
            def coefficient(i):
                x=sum(k*(w[(i+k*p)%q]-w[k*p%q]) for k in range(1,q))
                assert x%q==0
                return (x//q)%q
            poly=[coefficient(i) for i in v]
        g=gcdpoly(poly,positive if s%2 else negative,q)
        if len(g)>1:
            failures.append(('p',s,len(g)-1))
    return failures

def fermat(a,q):
    assert a%q
    t=pow(a,q-1,q*q)-1
    assert t%q==0
    return (t//q)%q

def tests(p,q):
    assert p>q>=5 and p%q!=1
    q2=fermat(2,q)
    qp=fermat(p,q)
    lift=((p-1)*q2+p*qp)%q
    return [q2,qp,lift,irregular(p,q)]

def check_antipolynomial(p,q,x,h):
    """Cross-check the anti logarithm on a single residue against
    a binomial expansion over the integers modulo q^2."""
    from math import comb
    assert p>q and x%q not in (0,q-1)
    a=(pow(x,q,q*q)+q*h)%(q*q)
    c=[0]*p
    L=[(a-a**q)//q]+[-comb(q,i)*a**(q-i)//q for i in range(1,q)]
    for i,z in enumerate(L):
        c[i]+=a*z
        c[-i]-=a*z
        c[(i-q)%p]+=z
        c[(q-i)%p]-=z
    d=[0]*p
    d[q]-=h
    d[-q]+=h
    y=-pow(x,-1,q)
    for i in range(1,q):
        t=(x*x*pow(y,i,q)-pow(y,-i,q))*pow(i,-1,q)
        d[i]+=t
        d[-i]-=t
    assert all((u-v)%q==0 for u,v in zip(c,d))
    assert all(u%q==0 for u in c)==(x==1 and h==0)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("keep assertions enabled")
    for p,q in [(13,5),(17,7),(23,7),(47,7),(13,11),(29,13),
                (19,17),(23,19),(29,23),(37,29),(47,31),(43,41),(47,43)]:
        a,b,c,fail=tests(p,q)
        assert a*b*c and not fail
        print(p,q,order(p,q),order(q,p),a,b,c)
    for p,q in [(7,5),(13,11),(19,17),(43,41),(43,23),(47,23)]:
        for x in range(1,q-1):
            for h in range(q):
                check_antipolynomial(p,q,x,h)
    assert tests(41,37)[3] == [('q',31)]  # irregular at the q-factor
    assert tests(17,5)[3] == [('p',3,1)]
    assert tests(19,7)==[2,0,1,[]]
    assert tests(11,7)==[2,2,0,[]]
    print("All example character and local checks passed, including negative controls.")

