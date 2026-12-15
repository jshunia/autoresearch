"""The six small-level slope calculations of cm288.md. Standard library only.

The symbols 0, 1, 2, 3 denote the elements 0, 1, omega, omega^2 of F_4.
Addition is XOR. All ranks stay the same after any field extension.
"""

MUL = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
INV = (None,1,3,2)


def scale(v,c):
    return [MUL[c][e] for e in v]


def add(v,w):
    assert len(v)==len(w)
    return [x^y for x,y in zip(v,w)]


def total(rows):
    v = rows[0]
    for x in rows[1:]:
        v = add(v,x)
    return v


def nullspace(rows, width):
    pivots=[]
    for row in rows:
        assert len(row)==width
        for j,v in pivots:
            if row[j]:
                row = add(row,scale(v,row[j]))
        if any(row):
            i = next(i for i,b in enumerate(row) if b)
            row = scale(row,INV[row[i]])
            pivots = [(j,add(v,scale(row,v[i]))) for j,v in pivots]+[(i,row)]
    indices = {i for i,_ in pivots}
    out = []
    for j in range(width):
        if j in indices:
            continue
        v = [int(j==k) for k in range(width)]
        for i,row in pivots:
            v[i] = row[j]
        assert all(total([[MUL[x][y]] for x,y in zip(row,v)]) == [0]
                   for row in rows)
        out.append(v)
    return out


def perm(v,g):
    return [v[j] for j in g]


def convolution(x,y):
    assert len(x)==len(y)
    return total([scale(x[-j:]+x[:-j],c) for j,c in enumerate(y)])


class Quaternions:
    def __init__(self,p):
        n = self.n = p+1

        def matrix(a,b,c,d):
            # action on column lines x -> (a*x+b)/(c*x+d), p = infinity
            assert (a*d-b*c)%p
            return [(a*x+b)*pow(c*x+d,-1,p)%p if (c*x+d)%p else p
                    for x in range(p)] + [a*pow(c,-1,p)%p if c%p else p]

        def cycle(g):
            x=0
            out=[]
            while x not in out:
                out.append(x)
                x = g[x]
            return out

        # I = (0,-1;1,0), J = (a,b;b,-a), K = I*J.
        a,b = next((a,b) for a in range(p) for b in range(p)
                   if (a*a+b*b+1)%p==0)
        # Use an element 1+m*I of order n in PGL for cyclic indexing.
        for m in range(1,p):
            lines = cycle(matrix(1,-m,m,1))
            if len(lines)==n:
                break
        assert len(lines)==n

        def action(w,x,y,z):
            g = matrix(w+y*a-z*b,-x+y*b+z*a,x+y*b+z*a,w-y*a+z*b)
            return [lines.index(g[j]) for j in lines]

        self.V = [list(range(n)),action(0,1,0,0),action(0,0,1,0),action(0,0,0,1)]
        assert self.V[1] == [(i+n//2)%n for i in range(n)]
        self.W = action(1,1,1,1)
        # The first two kernels form a pair interchanged by I.
        self.phi = [action(0,1,y,z) for y,z in ((1,1),(-1,-1),(-1,1),(1,-1))]
        self.space = self.slope_basis()

    def slope_basis(self):
        # Invariant under V, transforms by omega under W.
        # Each orbit supplies one basis vector unless a stabilizer forbids it.
        out = []
        done = set()
        for j in range(self.n):
            if j in done:
                continue
            x = j
            v = [0]*self.n
            ok = True
            for a in (1,2,3):
                for g in self.V:
                    y = g[x]
                    if v[y] not in (0,a):
                        ok = False
                    v[y]=a
                    done.add(y)
                x=self.W[x]
            if ok:
                assert all(perm(v,g)==v for g in self.V)
                assert perm(v,self.W)==scale(v,2)
                out.append(v)
        return out

    def hecke3(self,v):
        return total([perm(v,g) for g in self.phi])

    def half(self,v):
        return total([perm(v,g) for g in self.phi[:2]])

    def obstruction(self,v):
        # S(Z)^2 * (1+Z^(n/4)) = 0 mod Z^(n/2)-1 iff this is zero.
        k = self.n//2
        sq = convolution(v[:k],v[:k])
        return add(sq,sq[k//2:]+sq[:k//2])

    def linear_obstruction(self,v):
        # Inverse Frobenius of each entry, for linear algebra over F4.
        return [MUL[e][e] for e in self.obstruction(v)]

    @staticmethod
    def kernel(op,basis):
        matrix = [op(v) for v in basis]
        return [total([scale(v,c) for v,c in zip(basis,a)])
                for a in nullspace(list(zip(*matrix)),len(basis))]


def run():
    for p in (19,31,79,127,139,151):
        q = Quaternions(p)
        b = q.space
        for v in b:
            assert perm(q.hecke3(v),q.W)==scale(q.hecke3(v),2)
        if p>79:
            z = q.kernel(q.linear_obstruction,b)
            both = q.kernel(lambda v:q.linear_obstruction(q.hecke3(v)),z)
            assert not both
            print(p, "slope space",len(b),"obstruction kernel",len(z),
                  "joint kernel",len(both))
        else:
            k = q.kernel(q.hecke3,b)
            assert len(k)==(2 if p==79 else 1)
            # On the T3 kernel, both complementary pairs have the same sum.
            # Odd coefficients of S*half(S) must detect every nonzero S.
            for v in k:
                assert all(perm(q.half(v),g)==q.half(v) for g in q.V)
            def prod(v,w):
                h = q.n//2
                return convolution(v[:h],q.half(w)[:h])[1::2]
            quadratic = [prod(v,v) for v in k]
            if len(k)==2:
                v,w=k
                quadratic.append(add(prod(v,w),prod(w,v)))
            assert not nullspace(list(zip(*quadratic)),len(quadratic))
            print(p, "slope space",len(b),"T3 kernel",len(k),
                  "odd coefficient rank",len(quadratic))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    run()
