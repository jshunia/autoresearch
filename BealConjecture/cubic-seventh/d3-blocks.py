"""Build ramified-3 Brandt blocks from b37-d3.cpp exact neighbours."""
from functools import lru_cache
from collections import defaultdict
from sys import argv,stderr
from math import prod

def kadd(a,b):return tuple(x+y for x,y in zip(a,b))
def ksc(c,a):return tuple(c*x for x in a)
def kmul(a,b):
    c=[0]*5
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    for i in (4,3):
        c[i-1]-=c[i];c[i-2]+=2*c[i];c[i-3]+=c[i]
    return tuple(c[:3])
Z=(0,0,0); U=(1,0,0); T=(0,1,0); b=(0,1,1); w=(2,-1,-1)
def ea(a,b):return tuple(kadd(x,y) for x,y in zip(a,b))
def es(c,a):return tuple(ksc(c,x) for x in a)
def ec(a):return kadd(a[0],ksc(-1,a[1])),ksc(-1,a[1])
def em(a,b):
    A,B=a;C,D=b
    H=kmul(B,D)
    return kadd(kmul(A,C),ksc(-1,H)),kadd(kadd(kmul(A,D),kmul(B,C)),ksc(-1,H))
def qm(a,b):return ea(em(a[0],b[0]),es(-1,em(a[1],ec(b[1])))),ea(em(a[0],b[1]),em(a[1],ec(b[0])))
def qc(a):return ec(a[0]),es(-1,a[1])
def qs(k,a):return es(k,a[0]),es(k,a[1])
def qdiv(a,k):
    assert all(t%k==0 for x in a for y in x for t in y)
    return tuple(tuple(tuple(t//k for t in y) for y in x) for x in a)

ID=((U,Z),(Z,Z)); RR=((Z,U),(Z,Z)); II=((Z,Z),(U,Z))
Q4=((kadd(ksc(2,T),w),ksc(2,w)),(b,Z))
units=[[],[]]
h=ID
for k in range(3):
    units[0]+=[h,qm(h,II)]
    h=qm(h,RR)
assert h==ID
h=qs(4,ID)
for k in range(7):
    units[1].append(h)
    h=qdiv(qm(h,Q4),4)
assert h==qs(4,ID)

def idx(a):return sum((a[j]%3)*3**j for j in range(3))
K=[(i%3,i//3%3,i//9) for i in range(27)]
ka=[[idx(kadd(a,b)) for b in K] for a in K]
kp=[[idx(kmul(a,b)) for b in K] for a in K]
kn=[idx(ksc(-1,a)) for a in K]
def prod729(a,b):
    x,y=a%27,a//27;z,w=b%27,b//27
    return ka[kp[x][z]][kn[kp[y][w]]] + 27*ka[kp[x][w]][kp[y][z]]
def cj729(a):return a%27+27*kn[a//27]
def logs():
    for g in range(2,729):
        L=[-1]*729;P=[];a=1
        for i in range(728):
            if L[a]>=0:break
            L[a]=i;P.append(a);a=prod729(a,g)
        if len(P)==728:return L,P
    assert False
L,P=logs()
assert L[1]==0
# Tr_729/3(x+iy) = 2*Tr_27/3(x). For power basis 1,theta,theta^2 this is coefficient theta + coefficient theta^2.
trace=[(i//3%3+i//9%3)%3 for i in range(729)]

def f7(x,y):return (x%7)+7*(y%7)
def a7(a,b):return f7(a%7+b%7,a//7+b//7)
def n7(a):return f7(-a%7,-(a//7))
def m7(a,b):return f7((a%7)*(b%7),(a//7)*(b%7)+(a%7)*(b//7))
def k7(a):return f7(a[0]+2*a[1]+4*a[2],a[1]+4*a[2])
def e7(a,r):return a7(k7(a[0]),m7(r,k7(a[1])))
IV=[next((b for b in range(49) if m7(a,b)==1),0) for a in range(49)]
C7=[(a,1) for a in range(49)]+[(1,a) for a in range(0,49,7)]
C7idx={p:i for i,p in enumerate(C7)}
def proj7(x,y):
    if IV[y]:return C7idx[m7(x,IV[y]),1]
    assert IV[x]
    return C7idx[1,m7(y,IV[x])]

@lru_cache(None)
def action(h):
    A,B=h
    # A=a+b r, B=c+d r, and r=(pi−1)/2. pi^2=0 and pi*a=a^27*pi.
    a,b=map(idx,A);c,d=map(idx,B)
    r=ka[a][b]+27*ka[c][d] # -1/2=1 in F3
    s=kn[b]+27*d           # 1/2=−1 in F3
    assert r
    vstep=L[r]%28
    stem=((L[s]-L[cj729(r)])%728) if s else -1
    wex=[-1 if stem<0 else (stem+L[cj729(P[(k+vstep)%28])]-(k+vstep)%28)%728 for k in range(28)]
    ar,ac,br,bc=e7(A,2),e7(A,4),e7(B,2),e7(B,4)
    im7=[]
    for x,y in C7:
        rx=a7(m7(ar,x),m7(br,y))
        ry=a7(n7(m7(bc,x)),m7(ac,y))
        im7.append(proj7(rx,ry))
    return vstep,wex,im7

groups=[[action(h) for h in row] for row in units]
def phase(w,la):
    return trace[P[(w+la)%728]] if la>=0 and w>=0 else 0
def trans(g,k,s,la):
    a,w,im=g
    return ((k+a)%28)*56+im[s],phase(w[k],la)

def read(path):
    H=defaultdict(lambda:[[],[]])
    for l in open(path):
        q,a,b,c,i,j,*h=map(int,l.split())
        K=[tuple(h[k:k+3]) for k in range(0,12,3)]
        Q=(tuple(K[:2]),tuple(K[2:]))
        H[q,a,b,c][i].append((j,action(qc(Q))))
    return H

def oneblock(H,la):
    V=[]; R=[]
    for i in (0,1):
        u=[None]*(28*56)
        for x in range(len(u)):
            if u[x] is not None:continue
            k,s=divmod(x,56);col={}
            ok=True
            for g in groups[i]:
                f,e=trans(g,k,s,la)
                if f in col and col[f]!=e:ok=False
                col[f]=e
            for y,e in col.items():
                assert u[y] is None
                u[y]=(len(R),(-e)%3) if ok else (-1,0)
            if ok:R.append((i,k,s))
        V.append(u)
    print(la+1,len(R),flush=True)
    for g,M in H.items():
        norm=8 if g[0]==2 else g[0]
        for i,k,s in R:
            row=[]
            for j,h in M[i]:
                y,e1=trans(h,k,s,la)
                y,e2=V[j][y]
                row.append(-1 if y<0 else 21*y+7*((e1+e2)%3))
            assert len(row)==norm+1
            print(*row)
    print('block',la,len(R),file=stderr,flush=True)

if __name__=='__main__':
    H=read(argv[1])
    qs=list(dict.fromkeys(g[0] for g in H))
    assert all(sum(1 for g in H if g[0]==q)==(1 if q==2 else 3) for q in qs)
    print(len(qs),*qs)
    for la in (list(map(int,argv[2:])) if len(argv)>2 else range(-1,26)):
        oneblock(H,la)
