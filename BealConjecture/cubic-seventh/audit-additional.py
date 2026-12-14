"""Check scan coverage and every residual candidate with integer arithmetic."""
import sys
from itertools import product
from math import gcd

def exact_root(h,e):
    if h<0:return None
    a,b=0,1<<((h.bit_length()+e)//e)
    while b-a>1:
        m=(a+b)//2
        if m**e<=h:a=m
        else:b=m
    return a if a**e==h else None

def audit(inputs,outputs,e):
    ins={tuple(map(int,s.split())) for s in open(inputs) if s.strip()}
    signs=[(-1,),(1,)] if e==3 else [(-1,-1),(1,-1),(1,1)]
    needed={(p,z,*s,k) for p,z,k in ins for s in signs}
    stats={};seen={}
    caps={(p,z):k for p,z,k in ins}
    for line in open(outputs):
        kind,*row=line.split()
        a=tuple(map(int,row))
        if kind=='summary':
            *key,considered,survivors=a
            key=tuple(key)
            assert key not in stats
            stats[key]=survivors
        else:
            assert kind=='candidate'
            *key,y=a;key=tuple(key)
            p,z=key[:2]
            stats_key=key+(caps[p,z],)
            seen[stats_key]=seen.get(stats_key,0)+1
            if e==3:
                p,z,sz=key
                h=abs(sz*z**p-y**7)
            else:
                p,z,sz,sy=key
                h=sz*z**p-sy*y**5
            x=exact_root(h,e)
            assert x is None or x<2 or gcd(x,gcd(y,z))>1,(e,a,x)
    assert set(seen)<=set(stats)
    assert set(stats)==needed and all(seen.get(k,0)==v for k,v in stats.items())
    print('covered sign/base categories:',len(needed),'residue survivors checked:',sum(seen.values()))
audit(sys.argv[1],sys.argv[2],3)
