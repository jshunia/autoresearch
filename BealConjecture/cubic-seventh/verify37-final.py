"""Final exact arithmetic replay of the two modular branches."""
from post37 import sift
from functools import lru_cache
from pathlib import Path
from math import isqrt
from collections import Counter,defaultdict
import json,sys
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H/'zhou'))
from src.cubic_joint import local_system
from src.states import branches
from src.bounds import bound
from src.local import lo,Q

Qx=[13,29,41,43,127,211,337,379,421]
Qy=Qx+[547,673,757,883,1009]
height={11:(214,223),13:(195,201),17:(173,183),19:(173,175)}
G=json.loads((H/'seventh_lower_full.json').read_text())

def cubes(n):
    return any(a**3==n for a in range(2,11)) if n<=1000 else False
def factor(z):
    f={}
    for q in range(2,isqrt(z)+1):
        if q*q>z:break
        while z%q==0:f[q]=f.get(q,0)+1;z//=q
    if z>1:f[z]=1
    return f
def file(name):
    for line in (H/name).read_text().splitlines():
        p,b,d,t,*a=map(int,line.split())
        assert t in (-9,-5,0,5,9)
        it=iter(a);yield p,b,d,t,tuple(zip(it,it,it))
def options(q,name,include,expected=None):
    X=defaultdict(set);byblock=defaultdict(set);n=Counter();memo={}
    for p,b,d,t,L in file(name):
        if p not in include:continue
        assert len(q)==len(L) and all((x==(-1,-1,-1))==(g==p) for g,x in zip(q,L,strict=True))
        n[p]+=1;k=p,t,L
        if k not in memo:memo[k]=sift(p,t,L,q)
        e=0 if t==0 else 1 if abs(t)==5 else 2
        for z in memo[k]:X[p].add((abs(z),e));byblock[p].add(b)
    if expected is not None:assert dict(n)==expected,(name,n)
    return X,byblock

def keep(z):
    # Squares invoke (2,3,7) Poonen--Schaefer--Stoll; covers
    # even p=11, because its list has no square base a p-th power.
    pss={3,71,2213459,15312283,21063928}
    for p in height:
        assert 6**p>max(pss)
        assert all(a**p not in pss for a in range(2,6))
    # The only cubes we omit are 27 and 729: (3,3,7) is classified.
    return isqrt(z)**2!=z and z not in (27,729)

@lru_cache(None)
def system(p):
    o,h=height[p];P,cost,groups,ix=local_system(7,p,True,(550,550,o))
    assert max(bound(P,cost,[(m,v[:,2]) for m,v in B],G[f'{p},{e},{s}'])
               for e,s,B in branches(P,groups,ix))<h
    return P,cost,groups,ix

def replay(p,Z,W):
    P,cost,groups,ix=system(p)
    seen=set();positive=[]
    for z,e in sorted(Z):
        if not keep(z):continue
        F=factor(z)
        R=P[:-1]+sorted(q for q in F if q>=P[-1])+[max(10007,max(F)+1)]
        D=dict(zip(P,groups,strict=True))
        pre=[]
        for q in R:
            m,v=D.get(q,groups[-1]);mask=v[:,2]==p*F.get(q,0)
            pre.append((m[mask],v[mask]))
        if any(len(m)==0 for m,v in pre):continue
        hh=0
        for e0,s,B in branches(R,pre,ix):
            if e!=e0 or any(len(m)==0 for m,v in B):continue
            key=(p,z,e,s);seen.add(key)
            hh=max(hh,bound(R,cost,[(m,v[:,1]) for m,v in B],W[key]))
        if hh>0:positive.append((p,z,int(hh//(7*lo(2)))+1))
    return seen,positive

def weights(name,p=None):
    S=(H/name).read_text()
    if p is None:return {tuple(map(int,k.split(','))):v for k,v in json.loads(S).items()}
    return {(p,z,e,s):w for z,e,s,w in map(json.loads,S.splitlines())}

if __name__=='__main__':
    d3,_=options(Qx,'o37-d3x',{11,17,19},{11:5,17:5,19:5})
    q13,_=options(Qx,'o37-d3-13guard',{13},{13:68})
    d3[13]=q13[13]
    assert not d3[17] and not d3[19]
    assert len(d3[11])==10 and len(d3[13])==192
    d7start={b for p,b,d,t,L in file('o37-d7') if p in (11,17,19)}
    assert d7start<={0,4,7,11,12,18,21,22,23,26,100,102,122,302}
    d7x,sel=options(Qx,'o37-d7x',{11,17,19},{11:9,17:9,19:9})
    assert d7x[17]=={(27,1)} and d7x[19]=={(27,1)}
    assert sel[11]=={0,100,102,302}
    d7,_=options(Qy,'o37-d7y',{11},{11:9})
    q13,_=options(Qy,'o37-d7y-13guard',{13},{13:22})
    assert {b for p,b,d,t,L in file('o37-d7-13guard')}<={0,4,7,11,12,18,21,22,23,26,100,102,122,302}
    d7[13]=q13[13]
    assert d7[11]=={(27,0),(27,1),(81,0),(729,1),(279671081,1)}
    assert d7[13]=={(27,1),(243,0),(729,1),(702985,1)}
    P=[]
    for family,p,name,args in [(d3,11,'d3-p11-lp.json',None),
                                (d3,13,'fixed13-d3-early.jsonl',13),
                                (d7,11,'d7-p11-last.json',None),
                                (d7,13,'fixed13-d7-final.jsonl',13)]:
        W=weights(name,args)
        S,Y=replay(p,family[p],W)
        assert S==set(W),(name,len(S),len(W))
        print(name,len(family[p]),'base/parity pairs;',len(S),'rational certificates; CRT input',Y)
        P.extend(Y)
    assert set(P)=={(13,243,28),(13,7655,32)}
    print('Replay CRT and final exact tests on the two listed absolute bases, both signs.')
