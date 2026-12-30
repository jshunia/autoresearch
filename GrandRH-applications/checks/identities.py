"""Finite checks for the algebra and combinatorics in the two prime papers.

No zero hypotheses are tested. All comparisons below use exact arithmetic.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm, prod


def minorants():
    for r in range(2, 25):
        for sign in (1, -1):
            for eta in (F(0), F(1, 3*r), F(99, 100*r)):
                def P(t):
                    u = sign*t
                    return (u-eta)*(u+r)/(2*r*(r-eta))

                for k in range(-16*r, 16*r+1):
                    t = F(k, 16)
                    assert P(t) <= int(sign*t > eta)
                assert P(eta*sign) == P(-r*sign) == 0
                assert P(r*sign) == 1
                beta = (1-r*eta)/(2*r*(r-eta))
                assert (P(1)+P(-1))/2 == beta > 0
                for j, moment in enumerate([1, 0, 1]):
                    assert ((-r)**j + r*r*F(1, r)**j)/(r*r+1) == moment
    print("Quadratic minorants and the extremal two-moment measure passed.")


def tent(x, u):
    return max(F(0), 1 - abs(x-u)/u)


def sampling():
    # For arbitrary signed weights on second primes, compare the sum of
    # triangles to the integral of the corresponding step function.
    ws = {2: 5, 3: -2, 5: 7, 7: -11, 11: 13, 13: 17, 17: -19}
    for p, S, u in product(ws, (F(7), F(23, 2), F(21)), (F(1, 4), F(3), F(11, 2))):
        lhs = sum(w*tent(p+q-S, u) for q, w in ws.items())
        pts = {p-u, F(p)}
        pts.update(t for q in ws for t in (S-q, S+u-q) if p-u < t < p)
        pts = sorted(pts)
        rhs = F(0)
        for a, b in zip(pts, pts[1:]):
            y = (a+b)/2
            rhs += (b-a)*sum(w for q, w in ws.items() if S-y < q <= S-y+u)
        assert lhs == rhs/u
    for J in range(1, 9):
        H = F(41, 3)
        u = H/2**J
        for i in range(-2, 2**(J+1)+3):
            s = i*u/2
            actual = tent(s, H/2)
            for j in range(2, J+1):
                w = H/2**j
                assert tent(H-s, w) == tent(s-H+2*w, w)
                actual += (tent(s, w) + tent(H-s, w))/2
            expected = max(F(0), min(F(1), s/u, (H-s)/u))
            assert actual == expected
            # The sharp right endpoint belongs to (0,H].
            assert 0 <= int(0 < s <= H)-actual <= 2*(tent(s+2*u, 2*u)+tent(s-H+2*u, 2*u))
    print("Reflected intervals, triangular convolution and both end strips passed.")


def factors(n):
    fs = []
    p = 2
    while p*p <= n:
        while n % p == 0:
            fs.append(p)
            n //= p
        p += 1
    if n > 1:
        fs.append(n)
    return fs


def sieve():
    for z, m in product((8, 25, 49), (30, 98, 202, 210)):
        ds = {d: factors(d) for d in range(1, z+1, 2)}
        ds = {d: fs for d, fs in ds.items() if len(fs) == len(set(fs))}

        def h(d):
            return prod((F(1 if m % p == 0 else 2, p) for p in factors(d)), start=F(1))

        def g(d):
            return prod((h(p)/(1-h(p)) for p in factors(d)), start=F(1))

        G = sum(g(d) for d in ds)
        lam = {d: (-1)**len(fs) * prod(1+g(p) for p in fs)
               * sum(g(b) for b in ds if b*d <= z and gcd(b, d) == 1)/G
               for d, fs in ds.items()}
        assert lam[1] == 1 and all(abs(v) <= 1 for v in lam.values())
        for l, fs in ds.items():
            assert sum(lam[d]*h(d) for d in ds if d % l == 0) == (-1)**len(fs)*g(l)/G
        assert sum(lam[d]*lam[e]*h(lcm(d, e)) for d in ds for e in ds) == 1/G
    print("Selberg sieve inversion, size of the weights and main quadratic form passed.")


def layers(weights, score):
    """Enumerate the nonnegative multi-indices of a given weighted sum."""
    if not weights:
        if score == 0:
            yield ()
        return
    for i in range(score//weights[0]+1):
        for rest in layers(weights[1:], score-i*weights[0]):
            yield (i,)+rest


def sparse_product():
    # The final entry of each array represents mass at the endpoint, with
    # formal index infinity. All arrays are deliberately unnormalized.
    data = [[2, 7, 3, 19, 1], [11, 2, 7, 3], [0, 0, 0, 1], [8, 3, 4, 0, 17]]
    for k, b in ((1, 0), (2, 0), (4, 0), (1, 2), (2, 2), (0, 3)):
        w = [2]*k + [1]*b
        arrays = data[:k+b]
        terms = list(product(*(range(len(a)) for a in arrays)))
        for M in range(11):
            near = list(layers(w, M+1))+list(layers(w, M+2))
            tails = sum(prod(sum(a[min(t, len(a)-1):]) for t, a in zip(idx, arrays))
                        for idx in near)
            omitted = 0
            for idx in terms:
                levels = [t if t < len(a)-1 else M+2 for t, a in zip(idx, arrays)]
                if sum(i*j for i, j in zip(w, levels)) <= M:
                    continue
                assert any(all(i <= j for i, j in zip(test, levels)) for test in near)
                omitted += prod(a[j] for j, a in zip(idx, arrays))
            assert 0 <= omitted <= tails
    print("Sparse product covering with angle, circle and endpoint weights passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    minorants()
    sampling()
    sieve()
    sparse_product()

