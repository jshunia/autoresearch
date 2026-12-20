"""Rational verification of the two polynomial tests in the random partition appendix.

Run with Python 3. No floating point calculation or external packages are used.
Polynomials are lists in increasing degree. Subdivision uses de Casteljau's
algorithm for the Bernstein coefficients on the two half intervals.
"""

from fractions import Fraction as Q
from math import comb


def value(poly, x):
    return sum(c * x**i for i, c in enumerate(poly))


def positive(poly, width, splits=6):
    """Show strict positivity on [0,width] using a polynomial convex hull."""
    n = len(poly) - 1
    scaled = [c * width**i / comb(n, i) for i, c in enumerate(poly)]
    coef = [sum(scaled[i] * comb(j, i) for i in range(j + 1)) for j in range(n + 1)]

    def lower(a, depth):
        if min(a) > 0 or not depth:
            return min(a)
        left, right = [a[0]], [a[-1]]
        while len(a) > 1:
            a = [(p + q) / 2 for p, q in zip(a, a[1:])]
            left.append(a[0])
            right.append(a[-1])
        return min(lower(left, depth - 1), lower(right[::-1], depth - 1))

    bound = lower(coef, splits)
    assert bound > 0
    return bound


def verify(level, coeff, sign):
    b = 1 - level
    B = b + Q(1, 2)
    f = [Q(0), Q(1), *(Q(c, 10**6) for c in coeff)]
    assert positive(f[1:], b) > Q(1, 2)
    assert value(f, B) > 0 and value([max(Q(0), z) for z in f], Q(1, 2)) < 1
    # L(u) = log(1+2u). Retain 24 terms of
    # sum_{k>=1} r^k (1-(1-u/b)^k)/k, where r=2b/(1+2b).
    K, r = 24, b/B
    L = [Q(0)] * (K + 1)
    for k in range(1, K + 1):
        for j in range(1, k + 1):
            L[j] -= r**k * comb(k, j) * (-1/b)**j / k
    if sign == -1:
        # Upper bound the tail using 1-(1-u/b)^k <= k*u/b.
        L[1] += r**(K + 1) / ((1 - r) * b)
    assert sign in (-1, 1)
    # (Jf-f)(u) = (f(u)+f(B))*L(u) - f(u)
    #              - sum_i f_i sum_{j=1}^i B^(i-j)*(b^j-(b-u)^j)/j.
    p = [Q(0)] * (K + len(f))
    for i, c in enumerate(f):
        for k, t in enumerate(L):
            p[i + k] += (c if i else value(f, B)) * t
        p[i] -= c
        for j in range(1, i + 1):
            for h in range(1, j + 1):
                p[h] += c * B**(i-j) * comb(j, h) * b**(j-h) * (-1)**h / j
    assert p[0] == 0
    lower = positive([sign*c for c in p[1:]], b)
    assert lower > Q(3 if sign == 1 else 5, 10**6)
    print(f"D = {level}, sign {sign:+d}, certified margin >= {lower * 10**8 // 1}/10^8")


if __name__ == "__main__":
    verify(Q(53353, 100000), [-465634, 1313650, 145228, -1954655, 3765604], 1)
    verify(Q(53355, 100000), [-499376, 1546556, -626612, -734777, 3022309], -1)
