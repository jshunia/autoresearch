"""Sift signed bases of X^3+Y^7=Z^p against the terminal Hecke systems."""
import h37
from functools import lru_cache
from sys import argv
from collections import Counter
from math import isqrt

def upper(p,h):
    A=25**h;B=68**h
    l,u=0,1
    while u**p*A<=B:u*=2
    while l+1<u:
        m=(l+u)//2
        if m**p*A<=B:l=m
        else:u=m
    return l

@lru_cache(None)
def at(q,p,tri):
    g,CL,R=h37.data(q); ok=set()
    for v,L in R.items():
        if tuple(x%p for x in v)==tri:ok.update(L)
    return [(-1 in ok) if h<0 else ((p*h)%g in ok) for h in CL]

PRIMES=[n for n in range(2,40001) if all(n%d for d in range(2,isqrt(n)+1))]

def z_ok(p,z):
    z=abs(z);r=z
    for q in PRIMES:
        if q*q>r:break
        a=0
        while r%q==0:r//=q;a+=1
        if p*a>{2:216,3:94,5:69,7:69,11:68,13:68}.get(q,41):return False
    return True

def sift(p,t2,tri,Q):
    odd=upper(p,{11:214,13:195}.get(p,173))
    total={11:223,13:201,17:183,19:175}[p]
    hard=upper(p,total)
    masks=sorted([(q,at(q,p,t)) for q,t in zip(Q,tri,strict=True) if q!=p],key=lambda z:sum(z[1])/z[0])
    out=[]
    u=2 if abs(t2)==9 else 1
    while u<=hard and (u.bit_length()-1)*p<=216:
        for sign in (-1,1):
            M=2;S=[1];ceiling=min(odd,hard//u);n=0
            for q,F in masks:
                if M>ceiling:break
                R=[z for z in range(q) if F[z*u*sign %q]]
                if not R:
                    S=[];break
                if len(S)*len(R)>450000:break
                b=pow(M,-1,q)
                S=[y for x in S for r in R if (y:=x+M*((r-x)*b%q))<=ceiling]
                M*=q;n+=1
            for a in S:
                for v in range(a,ceiling+1,M):
                    if u*v<2:continue
                    if all(F[(v*u*sign)%q] for q,F in masks[n:]) and z_ok(p,u*v):
                        out.append(v*u*sign)
        if abs(t2)!=9:break
        u*=2
    return sorted(set(out))
if __name__=='__main__':
    x,*a=argv[1:]
    Q=list(map(int,a)) if a else [13,29,41,43,127]
    R={}; N=Counter(); C=Counter(); Z={}
    for l in open(x):
        p,b,d,t,*a=map(int,l.split())
        it=iter(a);tri=tuple(zip(it,it,it))
        k=(p,t,tri)
        N[p]+=1
        if k not in R:R[k]=sift(p,t,tri,Q)
        z=R[k];C[p]+=len(z);Z.setdefault(p,set()).update(z)
        if z:print(p,b,d,t,len(z),z[:30],flush=True)
    for p in [11,13,17,19]:print('total',p,N[p],C[p],len(Z.get(p,())))
