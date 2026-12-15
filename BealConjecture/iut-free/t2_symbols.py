"""Tests for T_3 F(T_2)^2 modulo 2 for cm288.md. Standard library only.

Use projective Manin symbols, Heilbronn matrices and the cut space of a
trivalent graph. The zero test is in the whole symbol module.
"""
from math import isqrt
from collections import Counter


# A polynomial is represented by the tuple of its exponents with nonzero
# coefficients modulo two. Source polynomials in the order of the table.
POLYS = ((0,2,3), (0,1,3), (0,2), (0,1,2,3))
MAX_P = 60 * 3 * 2**(2 * 3)


def heilbronn(m):
    # ad-bc >= a+d-1 bounds both a and d by m.
    return [(a,b,c,d) for a in range(1,m+1) for d in range(1,m+1)
            for b in range(a) for c in range(d) if a*d-b*c == m]


H = {m: heilbronn(m) for m in (2,3)}


class Symbols:
    def __init__(self,p):
        self.p = p
        # Integer x represents (x:1) and p represents (1:0).
        inv = [0] + [pow(i,-1,p) for i in range(1,p)]
        self.inv = inv
        self.S = [p]+[p-v for v in inv[1:]]+[0]
        # (x:1) --> (1:-x-1)
        self.U = [p-inv[i+1] for i in range(p-1)] + [p, 0]
        assert all(self.S[self.S[i]] == i != self.S[i] and
                   self.U[self.U[self.U[i]]] == i for i in range(p+1))
        self.rank, self.reduce = self.quotient()

    def quotient(self):
        # In characteristic two one scalar on each vertex (U-orbit)
        # contributes its sum with its neighbour to the incident S-edge.
        # The edge vector vanishes iff it is a cut, tested on a tree.
        p = self.p
        U, S = self.U, self.S
        vertex = [min(i,U[i],U[U[i]]) for i in range(p+1)]
        verts = set(vertex)
        children = {v: [] for v in verts}
        for i in range(p+1):
            children[vertex[i]].append((vertex[S[i]],i))
        order = [0]
        seen = {0}
        tree = []
        for v in order:
            for u,i in children[v]:
                if u not in seen:
                    tree.append((v,u,i))
                    order.append(u)
                    seen.add(u)
        assert len(order)==len(verts)
        edges = [i for i in range(p+1) if i<S[i]]

        def reduced(x):
            e = {min(j,S[j]) for j in x if S[j] not in x}
            pot = {0: False}
            for v,u,i in tree:
                pot[u] = pot[v] ^ (min(i,S[i]) in e)
            return frozenset(i for i in edges if
                (i in e) ^ pot[vertex[i]] ^ pot[vertex[S[i]]])

        return len(edges)-len(tree), reduced

    def hecke(self,m,v):
        p = self.p
        out = set()
        for j in v:
            x,y = (1,0) if j==p else (j,1)
            for a,b,c,d in H[m]:
                u,w = (a*x+c*y)%p, (b*x+d*y)%p
                i = u*self.inv[w]%p if w else p
                out.symmetric_difference_update((i,))
        return out

    def test(self,polys):
        result = {}
        for j in range(1,self.p):
            # Both cusps are zero in the quotient by Gamma_0(p), so
            # the symbol represents a closed cycle.
            v = self.hecke(3,{j})
            powers = [v]
            for k in range(max(max(poly) for poly in polys)):
                powers.append(self.hecke(2,powers[-1]))
            for poly in polys:
                if poly in result:
                    continue
                x = set()
                for k in poly:
                    x ^= powers[k]
                if self.reduce(x):
                    result[poly] = j
            if len(result)==len(polys):
                break
        return tuple(result.get(poly) for poly in polys)


def small_witnesses():
    # Nonzero cycles killed by the indicated polynomial.
    for p, f in ((19,(1,)), (31,(0,1,2)), (79,(0,1,2,3,4))):
        s = Symbols(p)
        v = {2}
        assert s.reduce(v)
        result = set()
        for k in range(max(f)+1):
            if k in f:
                result ^= v
            v = s.hecke(2,v)
        assert not s.reduce(result)
        print(p,"cycle [2:1] killed by T2 polynomial with exponents",f)
    # T_3 is not nilpotent here. Use reduced representatives
    # for the powers to keep the supports short.
    for p in (127,139,151):
        s = Symbols(p)
        v = {2}
        for _ in range(s.rank):
            v = s.reduce(s.hecke(3,v))
        assert v
        print(p,"cycle [2:1] survives T3 exponent",s.rank)


def run(upper=MAX_P):
    polys=[tuple(2*i for i in c) for c in POLYS]
    stats=Counter()
    fail={}
    for p in range(19,upper+1,4):
        if any(p%d==0 for d in range(2,isqrt(p)+1)):
            continue
        s=Symbols(p)
        tests=s.test(polys)
        stats[tests]+=1
        if None in tests:
            fail[p]=tests
    print("Levels tested", sum(stats.values()), "failures",fail)
    if upper == MAX_P:
        assert sum(stats.values()) == 703
        assert stats[(2,2,2,2)]==697
        assert fail == {19:(None,)*4, 31:(None,)*4, 79:(3,3,None,None),
                        127:(None,2,2,2), 139:(2,None,2,2), 151:(2,None,2,2)}
    small_witnesses()


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    run()
