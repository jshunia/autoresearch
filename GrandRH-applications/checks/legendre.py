"""All 21 rational Legendre twists with a,1-a units away from 2,3.

The 168 estimates use the original double character sum at every prime.
The CM table is consulted only after the multiplicities have been isolated.
No floating-point arithmetic enters the computation. See legendre.tex.
"""
from fractions import Fraction as F
from math import isqrt
from kummer import Q, log_integer, primes_to, format_bound

X = 1 << 14
CHARACTERS = (1, -1, 2, -2, 3, -3, 6, -6)


def parameters():
    out = set()
    for n in (2, 3, 4, 9):
        a = F(n)
        out.update((a, 1/a, 1-a, 1/(1-a), a/(a-1), (a-1)/a))
    assert len(out) == 21
    return sorted(out)


def symbol(p):
    # Multiplicative character on 0,...,p-1 with value zero at zero.
    chi = [-1]*p
    chi[0] = 0
    for j in range(1, (p+1)//2):
        chi[j*j % p] = 1
    return chi


def bitmask(seq):
    return int("".join("1" if x == 1 else "0" for x in reversed(seq)), 2)


def fibre_sums(chi):
    # w(x) = chi(x(x-1)). Its zeros at 0 and 1 require the last two terms.
    p = len(chi)
    w = [chi[x]*chi[x-1] for x in range(p)]
    r, l = bitmask(chi), bitmask(w)
    r = r | (r << p)   # two copies implement a cyclic translation
    n = l.bit_count()
    return [2*(2*(l & (r >> (p-t))).bit_count() - n + int(w[t] == 1))
            + chi[-t] + chi[1-t] for t in range(p)]


def traces(p, aa):
    chi = symbol(p)
    fibres = fibre_sums(chi)
    if p < 101:
        assert fibres == [sum(chi[x]*chi[x-1]*chi[x-t] for x in range(p))
                          for t in range(p)]
    assert fibres[1] == -1
    weights = [z*c for z, c in zip(fibres, chi)]
    results = {}
    for a in aa:
        k = a.numerator * pow(a.denominator, -1, p) % p
        assert k not in (0, 1)
        results[a] = sum(x*y for x, y in zip(weights, chi[-k:]+chi[:-k]))
        assert abs(results[a]) <= 3*p
        if p < 101:
            # Compare with the independent single character sum of AOP.
            m = pow(1-k, -1, p)
            trace = sum(chi[x-1]*chi[(x*x-m) % p] for x in range(p))
            assert results[a] == chi[k-1]*(trace**2-p)
    # The substitution u=1/t realizes the -a twist of the reciprocal family.
    for a in aa:
        k = a.numerator * pow(a.denominator, -1, p) % p
        assert results[a] == chi[-k]*results[1/a]
    return results, {d: chi[d % p] for d in CHARACTERS}


def estimate(aa):
    lo = {a: {d: 0 for d in CHARACTERS} for a in aa}
    hi = {a: {d: 0 for d in CHARACTERS} for a in aa}
    xl, xu = log_integer(X)
    ps = primes_to(X)[2:]
    for p in ps:
        sums, twists = traces(p, aa)
        pl, pu = log_integer(p)
        small = 4*pl*max(0, xl-pu)
        large = 4*pu*(xu-pl)
        for a in aa:
            for d in CHARACTERS:
                z = sums[a]*twists[d]
                lo[a][d] += z*(small if z >= 0 else large)
                hi[a][d] += z*(large if z >= 0 else small)
    den = (X*Q)**2
    print(len(ps), "primes from 5 through", X)
    return {(a, d): (F(lo[a][d], den), F(hi[a][d], den))
            for a in aa for d in CHARACTERS}


def square_class(n):
    """Signed squarefree representative of a nonzero integer."""
    assert n
    j = 2
    while j*j <= abs(n):
        while n % (j*j) == 0:
            n //= j*j
        j += 1
    return n


def small_certificates(aa):
    """Use just the 5, 7, 11 table, with direct double sums."""
    rows = [(5, (2, 3), 1, {-1, -21}), (7, (2, 4), 9, {-3}),
            (7, (3, 5), 3, {-5, -6}), (11, (5, 7, 8, 9), 5, {-7, -57}),
            (11, (2, 6), 7, {-10, -13}), (11, (10,), 25, {-2})]
    tests = {}
    for p, residues, val, classes in rows:
        chi = symbol(p)
        for k in residues:
            z = sum(chi[(x*(x-1)*t*(t-k)*(x-t)) % p] for x in range(p) for t in range(p))
            assert abs(z) == val and abs(z) not in (p, 3*p)
            got = {square_class((z-e*p)**2 - 4*p*p)
                   for e in (-1, 1) if abs(z-e*p) < 2*p}
            assert got == classes
            tests[p, k] = got
    assert sum(sum((p, a % p) in tests for p in (5, 7, 11)) >= 2 for a in range(385)) == 214
    ranks_zero = set()
    for a in aa:
        matches = [(p, S) for (p, k), S in tests.items()
                   if (a.numerator - k*a.denominator) % p == 0]
        if any(p != q and not s & t for p, s in matches for q, t in matches):
            ranks_zero.add(a)
    assert len(ranks_zero) == 16
    print("Two-prime certificates using 5, 7, 11:", len(ranks_zero), "geometric rank zeros.")
    return ranks_zero


def cm_table():
    """Compare the rational possibilities with the class number one table."""
    ds = [-3, -4, -7, -8, -11, -12, -16, -19, -27, -28, -43, -67, -163]
    js = [0, 1728, -3375, 8000, -32768, 54000, 287496, -884736,
          -12288000, 16581375, -884736000, -147197952000, -262537412640768000]
    cm = dict(zip(js, ds))
    result = {}
    for sign in [-1, 1]:
        for i in range(-6, 7):
            a = sign*F(2)**i
            if a == 1:
                continue
            j = 64*(4-a)**3/a**2
            if j in cm:
                d = cm[j]
                # Identify the square class by an exact rational-square test.
                possible = []
                for k in CHARACTERS:
                    t = d*(a-1)/k
                    if t > 0 and isqrt(t.numerator)**2 == t.numerator and \
                            isqrt(t.denominator)**2 == t.denominator:
                        possible.append(k)
                assert len(possible) == 1
                result[a] = (d, possible[0])
    assert len(result) == 7
    return result


def error_bound():
    assert len(primes_to(isqrt(X))) == 31
    def group_valuation(n, q, p):
        order = 1
        for i in range(n):
            order *= q**n-q**i
        power = 0
        while order % p == 0:
            order //= p
            power += 1
        return power

    c2 = 3*(3+2*(group_valuation(3, 3, 2)+group_valuation(1, 3, 2)))
    c3 = 3*(3+2*(group_valuation(3, 2, 3)+group_valuation(1, 2, 3)))
    assert (c2, c3) == (45, 15)
    log2, log3 = F(694, 1000), F(1099, 1000)
    assert log_integer(2)[1] < Q*log2 and log_integer(3)[1] < Q*log3
    assert F(65, 24) > F(100, 37)  # first five terms of exp(1)
    L = c2*log2 + c3*log3
    B = L/3 + 7 + F(3, 128) + (L+96)/X + F(3*37, 128*100)*(31*14*log2+log2+log3)
    assert B/32 < F(4, 5)
    return B/32


def display(t, up=False):
    return format_bound(t.numerator, t.denominator, up)


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    aa = parameters()
    err = error_bound()
    print("Uniform conditional error below", display(err, True), flush=True)
    tests = estimate(aa)
    found = {}
    worst = F(0)
    for (a, d), (lo, hi) in tests.items():
        assert 0 <= hi-lo < F(1, 10**15)
        first = -((-(lo-err))//1)
        last = (hi+err)//1
        assert first == last and first in (0, 1)
        if first:
            assert a not in found
            found[a] = d
            print(f"a={str(a):>4s}  d={d:2d}  estimate in [{display(lo)}, {display(hi, True)}]")
        worst = max(worst, abs(hi-first), abs(lo-first))
    print(len(tests), "tests. Largest distance to the isolated integer at most", display(worst, True))
    assert worst < F(1, 10)
    assert small_certificates(aa) == set(aa)-set(found)
    table = cm_table()
    assert found == {a: d for a, (_, d) in table.items() if a in aa}
    print("All rational CM cases (parameter, discriminant, character)")
    for a, (disc, d) in sorted(table.items()):
        print(str(a).rjust(5), str(disc).rjust(3), str(d).rjust(2))
    print(len(aa)-len(found), "of the 21 parameters have geometric rank zero.")
    print("All 168 results agree with the unconditional CM criterion.")


if __name__ == "__main__":
    main()

