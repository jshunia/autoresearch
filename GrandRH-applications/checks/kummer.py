"""Check the Kummer example in nagao.tex using only integer arithmetic.

Each logarithm is bracketed between multiples of 2**-80 by the atanh
series. No floating point comparison enters the enclosure or rounding test.
"""
from math import isqrt

Q = 1 << 80
X = 1 << 19


def primes_to(limit):
    prime = bytearray(b"\x01") * (limit + 1)
    prime[:2] = bytes(2)
    for j in range(2, isqrt(limit) + 1):
        if prime[j]:
            prime[j*j::j] = bytes((limit - j*j) // j + 1)
    return [j for j in range(limit + 1) if prime[j]]


def log_unit(n, d):
    """Return lower/upper bounds for Q log(n/d) when 1 <= n/d <= 2."""
    assert d <= n <= 2*d
    a, b = n - d, n + d
    zlo, zhi = Q * a // b, -(-Q * a // b)
    lo = hi = 0
    # 2 atanh(z), z <= 1/3. The remaining tail after z**55 is below 1/Q.
    for j in range(1, 56, 2):
        lo += (2 * zlo) // j
        hi += -(-2 * zhi // j)
        zlo = (zlo * a * a) // (b * b)
        zhi = -(-zhi * a * a // (b * b))
    assert 2 * Q * 9 < 57 * 8 * 3**57
    return lo, hi + 1


LOG2 = log_unit(2, 1)


def log_integer(n):
    k = n.bit_length() - 1
    lo, hi = log_unit(n, 1 << k)
    return lo + k * LOG2[0], hi + k * LOG2[1]


def odd_squares(limit):
    # Every prime p = 1 (mod 4) appears once as a^2 + b^2, a odd, b even.
    squares = {}
    for a in range(1, isqrt(limit) + 1, 2):
        for b in range(2, isqrt(limit - a*a) + 1, 2):
            n = a*a + b*b
            if n in squares:
                squares[n] = None   # composite, never queried
            else:
                squares[n] = a*a
    return squares


def character(x, p):
    u = pow(x % p, (p-1)//2, p)
    return -1 if u == p-1 else u


def direct_trace(p):
    return -sum(character(u*u*u - u, p) for u in range(p))


def verify_fibres(p):
    # Compute each affine twist with its point at infinity. A singular
    # fibre contributes zero to the H^1 trace, including the fibre at infinity.
    total = 0
    for t in range(p):
        c = (t**3-t) % p
        if not c:
            continue
        points = 1 + sum(1 + character(c * (x**3-x), p) for x in range(p))
        total += p + 1 - points
    assert total == -(direct_trace(p)**2)


def format_bound(n, d, up=False):
    scale = 10**12
    v = -(-n*scale//d) if up else n*scale//d
    return f"{v//scale}.{v%scale:012d}"


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    ps = primes_to(X)[1:]
    squares = odd_squares(X)
    def v2_gl(rank):
        return sum(((3**i - 1) & -(3**i - 1)).bit_length() - 1
                   for i in range(1, rank + 1))

    c1 = 4*(3+2*v2_gl(4))
    c2 = 4*(3+2*(v2_gl(4)+v2_gl(1)))
    assert (c1, c2) == (84, 92)
    lo = hi = count = 0
    twistlo = twisthi = 0
    xl, xu = log_integer(X)
    for p in ps:
        t2 = 4*squares[p] if p%4 == 1 else 0
        if p < 2000:
            assert direct_trace(p)**2 == t2
        if p < 101:
            verify_fibres(p)
        if not t2:
            continue
        count += 1
        pl, pu = log_integer(p)
        # 4/X sum (a_p^2/p) log p (p/X) log(X/p)
        tlo = 4*t2*pl*max(0, xl-pu)
        thi = 4*t2*pu*(xu-pl)
        lo += tlo
        hi += thi
        assert p%4 == 1
        twistlo += tlo
        twisthi += thi
    assert (lo, hi) == (twistlo, twisthi)
    den = (X*Q)**2
    assert hi >= lo and (hi-lo)*10**15 < den
    # B = (1/2) log Q_W + 10 n + r log(R)/32, n=r=4 here.
    print("Kummer surface of y^2 = x^3 - x with itself over Q")
    print("Cutoff", X, "  Odd primes", len(ps), "  Split primes", count)
    print("Direct trace checks below 2000 and direct fibre sums below 101 passed.")
    print("Smoothed estimate in [" + format_bound(lo, den) + ", "
          + format_bound(hi, den, True) + "]")
    for label, c in [("trivial", c1), ("quadratic", c2)]:
        bup = 40*Q + (c*4+1)*LOG2[1]//8 + 1
        assert X*Q**2 > 64*bup**2
        # Rational upper bound on the error, rounded up. Check which integer
        # lies in the enlarged interval without consulting Mordell-Weil theory.
        error = -(-4*bup*den//(isqrt(X*Q**2)))
        first = -(-(lo-error)//den)
        last = (hi+error)//den
        assert first == last == 1
        print(label, "twist error at most", format_bound(error, den, True),
              "  Only possible multiplicity", first)
    print("Conditional character 1 + chi_{-4} by the geometric rank bound 2.")


if __name__ == "__main__":
    main()
