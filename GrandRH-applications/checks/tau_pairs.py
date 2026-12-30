"""One finite illustration of Theorem 1.2 in hecke-signs.tex.

Use Jacobi's identity for the cube of Euler's product, raise its truncation
to the eighth power and take the coefficient of x^(n-1). All trace threshold
tests are exact. This is an example only. It cannot verify an asymptotic.
"""
from bisect import bisect_right
from math import isqrt

X, H = 10_000, 512


def primes(limit):
    table = bytearray(b"\x01")*(limit+1)
    table[:2] = b"\x00\x00"
    for i in range(2, isqrt(limit)+1):
        if table[i]:
            table[i*i::i] = bytes(1+(limit-i*i)//i)
    return [j for j in range(2, limit+1) if table[j]]


def tau_coefficients(limit):
    series = [(i*(i+1)//2, (-1)**i*(2*i+1)) for i in range(isqrt(2*limit)+1)
              if i*(i+1)//2 < limit]
    coefs = [1] + [0]*(limit-1)
    for _ in range(8):
        new = [0]*limit
        for offset, c in series:
            for j in range(limit-offset):
                new[j+offset] += c*coefs[j]
        coefs = new
    return [0]+coefs


def eisenstein_check(limit, ps, tau):
    # Independently use 1728 Delta = E4 E8 - E6^2 at every prime.
    a, b, c = ([1]+[0]*limit for _ in range(3))
    for d in range(1, limit+1):
        x, y, z = 240*d**3, -504*d**5, 480*d**7
        for j in range(d, limit+1, d):
            a[j] += x
            b[j] += y
            c[j] += z
    for n in ps:
        assert sum(a[j]*c[n-j] - b[j]*b[n-j] for j in range(n+1)) == 1728*tau[n]


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    assert H*4 <= X
    limit = (3*X)//4
    ps = primes(limit)
    tau = tau_coefficients(limit)
    eisenstein_check(limit, ps, tau)
    assert tau[1:6] == [1, -24, 252, -1472, 4830]
    for p in ps:
        assert tau[p]**2 <= 4*p**11
        if p*p <= limit:
            assert tau[p*p] == tau[p]**2 - p**11
    first = [p for p in ps if X < 2*p and 3*p <= 2*X
             and tau[p] > 0 and (100*tau[p])**2 > 49**2 * p**11]
    second = [q for q in ps if 3*q >= X and tau[q] < 0 and
              (100*tau[q])**2 > 49**2 * q**11]
    counts = [0]*(H+1)
    for p in first:
        for q in second:
            if X < p+q <= X+H:
                assert p != q and (p+q)%2 == 0
                counts[p+q-X] += 1
    total = sum(bisect_right(second, X+H-p)-bisect_right(second, X-p) for p in first)
    assert total == sum(counts) == 1319
    assert sum(v > 0 for v in counts) == 248
    print("All prime coefficients through", limit, "match the Eisenstein series calculation.")
    print(f"tau(p) > 0.49 p^(11/2), tau(q) < -0.49 q^(11/2), X = {X}, H = {H}")
    print("First primes in (X/2, 2X/3]", len(first))
    print("Ordered pairs", total, "  Distinct even sums", sum(v > 0 for v in counts))
    print("Even sums with at least five representations", sum(v >= 5 for v in counts))
    print("Largest multiplicity", max(counts), "  First attaining sum", X+counts.index(max(counts)))


if __name__ == "__main__":
    main()

