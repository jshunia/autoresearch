"""Conditional irreducibility test for X^3+Y^7=Z^p. Integer arithmetic only."""
from math import prod, isqrt
from functools import lru_cache
def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))
def logs(q):
    assert prime(q) and q%21==1
    for g in range(2,q):
        L=[-1]*q
        y=1
        for i in range(q-1):
            if L[y]>=0: break
            L[y]=i
            y=y*g%q
        if -1 not in L[1:]: return L
    raise AssertionError
def reduced(C):
    # zeta^(7i+15j) = u^i v^j, u primitive of order 3, v of order 7
    m=[[C[(7*i+15*j)%21] for j in range(7)] for i in range(3)]
    B=[[m[i][j]-m[i][6]-m[2][j]+m[2][6] for j in range(6)] for i in range(2)]
    b=B[0]
    assert not any(B[1]) and b[1]==0 and b[2]==b[5] and b[3]==b[4]
    # W=v+v^-1, W^3+W^2-2W-1=0
    return b[0]-2*b[2]+b[3],-b[3],b[2]-b[3]
@lru_cache(None)
def data(q):
    L=logs(q); rows=[]
    for t in range(2,q):
        C=[0]*21
        for x in range(2,q):
            y=(1-t*x)%q
            if y: C[(-4*L[x]-10*L[1-x]+10*L[y]-7*L[t])%21]-=1
        rows.append((t,reduced(C)))
    for n in (3,7):
        for j in range(n):
            C=[0]*21
            for x in range(2,q):
                z=(-4*L[x]+(-10 if n==3 else 10)*L[1-x]-(21//n)*j)%21
                C[z]-=1;C[-z]-=1
            rows.append(((n,j),reduced(C)))
    return rows
def square(T):
    a,b,c=T
    return a*a+2*b*c-c*c,2*a*b+4*b*c-c*c,b*b+2*a*c-2*b*c+3*c*c
def possible(p,q,T):
    a,b,c=square(T)
    return (a-(q+1)**2)%p==b%p==c%p==0
if __name__=='__main__':
    for p in (11,13,17,19,23,29,31):
        Q=([43,211,379,547] if p==11 else [43,337,379,421] if p==13 else [43,127,211])
        for q in Q:
            assert p!=q
            assert all(not possible(p,q,T) for t,T in data(q)),(p,q)
        h=214 if p==11 else 195 if p==13 else 173
        assert prod(Q)**p*25**h>68**h
        print(p,Q,'all forced, product impossible')

