"""Class-one ramified-7 calculator. python3 d7.py 2 13 29 41 43 127 > m7
Optional env: ONLY=0,100,... restrict block list; ALL=1 run all Galois translates.
"""
import sys,os
import numpy as np
from math import isqrt
from functools import lru_cache
from itertools import product
Q=list(map(int,sys.argv[1:])) or [2,13,29,41,43,127]
assert Q[0]==2 and all(q%7 in [1,6] for q in Q[1:])
def diag(*x):print(*x,file=sys.stderr,flush=True)
def norm(a,b,c):
    # multiplication columns for a+bw+cw^2
    return a*((a+2*c)*(a-b+3*c)-(2*b-c)*(b-c))-c*(b*(a-b+3*c)-(2*b-c)*c)+(b-c)*(b*(b-c)-(a+2*c)*c)
def gens(q):
    if q==2:return [(2,0,0)]
    roots=(1.246979603717467,-0.445041867912629,-1.801937735804838)
    cand=[]
    for b in range(-15,16):
        for c in range(-15,16):
            for a in range(-24,32):
                if norm(a,b,c)!=q:continue
                if min(a+b*x+c*x*x for x in roots)>1e-5:
                    cand.append((3*a-b+5*c,a,b,c))
    _,a,b,c=min(cand)
    X=[]
    for _ in range(3):
        assert norm(a,b,c)==q
        X.append((a,b,c))
        # w -> w^2-2; (w^2-2)^2=3-w-w^2
        a,b,c=a-2*b+3*c,-c,b-c
    assert len(set(X))==3
    return X
pi=[z for q in Q for z in gens(q)]
B=max(2*(3*a-b+5*c) for a,b,c in pi)
diag('norm bound',B,'primes',pi)
def polys(n,h,t,tail):
    if not n:
        if abs(t)<=3 and 7*h-t*t<=B:yield tail
        return
    r=isqrt((B+9)//7-h)
    for j in range(-r,r+1):
        yield from polys(n-1,h+j*j,t+j,tail+(j,))
def rn(a):
    u,v,w,z=[sum(a[i]*a[(i+j)%7] for i in range(7)) for j in range(4)]
    return u-2*w+z,v-z,w-z
buckets={}
for A in polys(7,0,0,()):buckets.setdefault(rn(A),[]).append(A)
def neg(A):return tuple(-v for v in A)
def bar(A):return A[:1]+A[1:][::-1]
def rot(A,j):return A[-j:]+A[:-j]
def orbit(A,B):
    for a,b in [(A,B),(neg(bar(B)),bar(A))]:
        for j in range(7):
            u,v=rot(a,j),rot(b,j)
            yield (u,v)
            yield (neg(u),neg(v))
def reps(z):
    done=set();R=[]
    for t,As in buckets.items():
        Bs=buckets.get(tuple(x-y for x,y in zip(z,t)),())
        for a in As:
            for b in Bs:
                if (a,b) in done:continue
                R.append((a,b))
                done.update(orbit(a,b))
    assert len(R)==norm(*z)+1 and len(done)==28*len(R),(z,len(R))
    return R
one=(1,)+(0,)*6
U=list(orbit(one,(0,)*7))[::2]
Ls=[U]+[reps(z) for z in pi]
ms=list(map(len,Ls));IJ=np.cumsum([0]+ms)
M=sum(Ls,[]);N=len(M)
diag('representatives',ms)
# O_K/(9)
def enc(a,b,c):return a%9+9*(b%9)+81*(c%9)
v=np.arange(729)
x,y,z=v%9,(v//9)%9,v//81
a,b,c=x[:,None],y[:,None],z[:,None]
A=enc(a+x,b+y,c+z)
L=enc(a*x+b*z+c*y-c*z,a*y+b*x+2*(b*z+c*y)-c*z,a*z+b*y+c*x-b*z-c*y+3*c*z)
ng=enc(-x,-y,-z)
iv=(L==1).argmax(1)
mod=enc(x%3,y%3,z%3)
small=np.array([enc(i,j,k) for k,j,i in product(range(3),repeat=3)])
non=enc(3*x[small],3*y[small],3*z[small])
assert len(set(non))==27
def block(a,b,c,d):return np.broadcast_arrays(a,b,c,d)
def add(X,Y):return tuple(A[u,v] for u,v in zip(X,Y))
def mul(X,Y):
    a,b,c,d=X;e,f,g,h=Y
    return (A[L[a,e],L[b,g]],A[L[a,f],L[b,h]],A[L[c,e],L[d,g]],A[L[c,f],L[d,h]])
def eye(w):return (w,0,0,w)
def sub(a,b):return A[a,ng[b]]
def det(T):
    a,b,c,d=T;return sub(L[a,d],L[b,c])
W=9
Z=(0,ng[1],1,W)
i,j=map(int,np.argwhere(A[L[v,v][:,None],sub(L[v,v],L[W,L])]==ng[1])[0])
I=(i,j,sub(j,L[W,i]),ng[i])
assert mul(I,I)==eye(ng[1]) and mul(I,Z)==mul((W,1,ng[1],0),I)
Zs=[eye(1)]
for _ in range(7):Zs.append(mul(Zs[-1],Z))
assert Zs[-1]==eye(1)
def ev(a):
    R=eye(0)
    for t,h in zip(a,Zs):R=add(R,tuple(L[t%9,j] for j in h))
    return R
@lru_cache(None)
def evc(a):return ev(a)
vec=np.array([add(evc(a),mul(evc(b),I)) for a,b in M]).T
M3=tuple(x[:,None] for x in vec)
assert np.all(iv[det(M3)]>0)
def proj(u,v,level):
    if level:
        r=np.where(iv[v]>0,L[u,iv[v]],0)
        y=L[v,iv[u]]
        lut=np.zeros(729,dtype=int);lut[non]=729+np.arange(27)
        return np.where(iv[v]>0,r,lut[y])
    lut=np.zeros(729,dtype=int);lut[small]=np.arange(27)
    return np.where(iv[v]>0,lut[mod[L[u,iv[v]]]],27)
def low():
    u=np.r_[v,np.ones(27,dtype=int)]
    t=np.r_[np.ones(729,dtype=int),non]
    a,b,c,d=M3
    R=proj(A[L[a,u],L[b,t]],A[L[c,u],L[d,t]],True)
    return R,np.zeros_like(R),np.zeros_like(R)
def high():
    inf=np.arange(28)==27
    G=(np.r_[small,1],np.where(inf,0,ng[1]),np.where(inf,0,1),np.where(inf,1,0))
    a,b,c,d=mul(M3,G)
    J=proj(a,c,False)
    invG=(G[3][J],ng[G[1]][J],ng[G[2]][J],G[0][J])
    e,f,g,h=mul(invG,(a,b,c,d))
    assert not mod[g].any() and np.all(iv[e]) and np.all(iv[h])
    div=np.zeros(729,dtype=int);div[non]=small
    l=small[1:]
    def fill(x,y):return mod[L[x[:,:,None],y]].reshape(N,-1)
    lut=np.zeros(729,dtype=int);lut[small]=np.arange(27)
    R=np.repeat(J,26,axis=1)*26+lut[fill(L[e,iv[h]],l)]-1
    P=fill(L[f,iv[e]],iv[l]);S=fill(L[div[g],iv[h]],l)
    return R,P,S
# Ramified 7: a+b pi_D, b coefficient on left. encode a0+i a1 as a0+7 a1
def times(x,y):return (x%7*(y%7)-(x//7)*(y//7))%7+7*((x%7*(y//7)+(x//7)*(y%7))%7)
u=np.arange(49)
TT=times(u[:,None],u)
inv7=(TT==1).argmax(1)
cj=u%7+7*(-(u//7)%7)
nm=TT[u,cj]
def loc7(pair):
    a,b=pair
    val=lambda A:sum(A)%7
    der=lambda A:4*sum(i*t for i,t in enumerate(A))%7
    return val(a)+7*val(b),der(a)+7*((-der(b))%7)
a7,b7=np.array([loc7(pair) for pair in M]).T
assert np.all(a7)
lines=np.r_[1+7*np.arange(7),7]
idx=np.array([7 if x%7==0 else x//7*pow(int(x%7),-1,7)%7 for x in range(49)])
R7=idx[TT[a7[:,None],lines]]
S7=TT[TT[b7,inv7[a7]][:,None],TT[cj[lines],inv7[lines]]]
def blocks(R,P,S,kind):
    H=R.shape[1]
    # all unit orbits are free
    def dest(k,t):
        return R[k,t//8]*8+R7[k,t%8]
    t=np.arange(H*8);unit=dest(np.arange(14)[:,None],t)
    starts=t[unit.min(axis=0)==t];d=len(starts)
    assert d*14==H*8
    where=unit[:,starts]
    assert len(np.unique(where))==H*8
    inv=np.empty(H*8,dtype=int);inv[where]=np.arange(d)
    kk=np.arange(N)[:,None]
    dests=dest(kk,starts)
    cols=inv[dests]
    tr=(-y+5*z)%3
    def adjust(vals):
        shift=np.empty(H*8,dtype=int)
        shift[where]=-vals[:14]
        return vals+shift[dests]
    r3=adjust(7*tr[P[:,starts//8]])%21
    s3=S[:,starts//8]
    opts3=small[1:] if kind else [0]
    opts7=range(7) if os.getenv('ALL') else [0,1,3]
    opts=set(map(int,os.environ['ONLY'].split(','))) if os.getenv('ONLY') else None
    for e in opts7:
        la=int(np.where(nm==e)[0][0])
        r7=adjust(3*((2*TT[la,S7[:,starts%8]])%7))%21
        for ni,r in enumerate(opts3,1 if kind else 0):
            ID=100*e+ni
            if opts is not None and ID not in opts:continue
            phase=(r7+r3+adjust(7*tr[L[r,s3]]))%21
            assert np.all(phase[:14]==0)
            words=cols*21+phase
            diag('block',ID,d)
            print(ID,d)
            for j in range(1,len(ms)):
                np.savetxt(sys.stdout,words[IJ[j]:IJ[j+1]].T,fmt='%d')
print(len(Q),*Q)
blocks(*low(),False)
blocks(*high(),True)

