"""Squared Hecke traces for X^3+Y^7=Z^p, q split in Q(zeta_7)^+.
Run python3 h37.py 2 13 29 41 43 127 > h37.in; HGM input for b37.cpp.
"""
from math import isqrt,gcd
from functools import lru_cache
from sys import argv
def mul(x,y):
    a,b,c=x;d,e,f=y
    u=b*f+c*e;v=c*f
    return a*d+u-v,a*e+b*d+2*u-v,a*f+b*e+c*d-u+3*v
def sym(x):
    a,b,c=x
    t=3*a-b+5*c
    u,v,w=mul(x,x)
    t2=3*u-v+5*w
    u,v,w=mul((u,v,w),x)
    t3=3*u-v+5*w
    assert (t*t-t2)%2==0 and (t**3-3*t*t2+2*t3)%6==0
    return t,(t*t-t2)//2,(t**3-3*t*t2+2*t3)//6
def reduce21(C):
    m=[[C[(7*i+15*j)%21] for j in range(7)] for i in range(3)]
    S=[[m[i][j]-m[i][6]-m[2][j]+m[2][6] for j in range(6)] for i in range(2)]
    b=S[0]
    assert not any(S[1]) and b[1]==0 and b[2]==b[5] and b[3]==b[4]
    return b[0]-2*b[2]+b[3],-b[3],b[2]-b[3]
def logs(q):
    assert q>2 and all(q%i for i in range(2,isqrt(q)+1)) and q%7 in [1,6]
    Q=q if q%21==1 else q*q
    d=next(i for i in range(2,q) if pow(i,(q-1)//2,q)==q-1)
    for r in range(2,Q):
        c,e=r%q,r//q
        if not e and q!=Q:continue
        L=[-1]*Q;a,b=1,0
        for i in range(Q-1):
            h=a+q*b
            if L[h]>=0:break
            L[h]=i
            a,b=(a*c+b*d*e)%q,(a*e+b*c)%q
        if -1 not in L[1:]:
            s=(Q-1)//(q-1)
            assert all(x%s==0 for x in L[1:q])
            return Q,L,s
    raise AssertionError
@lru_cache(None)
def data(q):
    Q,L,s=logs(q);g=gcd(21,q-1);cls=[-1]+[(L[x]//s)%g for x in range(1,q)]
    R={}
    def append(C,h):
        a,b,c=reduce21(C)
        U=mul((a,b,c),(a,b,c)) if Q==q else (a+2*q,b,c)
        x=sym(U)
        assert 0<=x[0]<=12*q and 0<=x[1]<=48*q*q and 0<=x[2]<=64*q**3
        R.setdefault(x,set()).add(h)
    # h denotes log(Z^p) modulo g; -1 means q|Z
    for t in range(2,q):
        C=[0]*21
        for x in range(2,Q):
            y=(1-t*(x%q))%q+q*((-t*(x//q))%q)
            if not y:continue
            z=(1-x%q)%q+q*((-(x//q))%q)
            C[(-4*L[x]-10*L[z]+10*L[y]-7*L[t])%21]-=1
        h=(cls[1-t]-7*cls[t])%g
        append(C,h)
    for n in [3,7]:
        for h in range(0,g,gcd(21//n,g)):
            C=[0]*21
            for x in range(2,Q):
                z=(1-x%q)%q+q*((-(x//q))%q)
                u=(-4*L[x]+(-10 if n==3 else 10)*L[z]+(7 if n==3 else -3)*s*h)%21
                C[u]-=1;C[-u]-=1
            append(C,h)
    R.setdefault(sym(((q+1)**2,0,0)),set()).add(-1)
    return g,cls,R
def q2():
    L=[-1]*64;x=1
    for k in range(63):
        assert L[x]<0;L[x]=k
        x<<=1
        if x>=64:x^=67
    assert x==1
    for d,J in [(-10,-16),(10,9)]:
        C=[0]*21
        for x in range(2,64):
            u=(-4*L[x]+d*L[1^x])%21
            C[u]-=1;C[-u]-=1
        assert reduce21(C)==(J,0,0)
def write(Q):
    assert Q[0]==2
    q2(); print(len(Q),*Q)
    for q in Q[1:]:
        g,c,R=data(q);print(q,len(R))
        for u in sorted(R):print(*u)
if __name__=='__main__':
    write([int(x) for x in argv[1:]] or [2,13,29,41,43,127])

