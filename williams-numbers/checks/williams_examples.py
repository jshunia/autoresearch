"""Exact checks of the two replacement steps and the local example at (83, 5)."""

from math import prod


def multiply(a, b, p):
    """Multiply coefficient lists in F_p[X]/(X^r - 1)."""
    r = len(a)
    return tuple(sum(a[h] * b[(i - h) % r] for h in range(r)) % p for i in range(r))


def power(constant, exponent, p=83, r=5):
    base = (constant, 1) + (0,) * (r - 2)
    result = (1,) + (0,) * (r - 1)
    while exponent:
        if exponent % 2:
            result = multiply(result, base, p)
        base = multiply(base, base, p)
        exponent //= 2
    return result


def main():
    for factors, value, residues in [
        ((83, 347), 28801, (1, 1, 3)),
        ((107, 347), 37129, (1, -1, 1)),
        ((107, 227), 24289, (1, -1, -1)),
    ]:
        assert prod(factors) == value
        assert all((value - a) % m == 0 for a, m in zip(residues, (24, 5, 7)))
    p, r = 83, 5
    period = 2 * r * (p * p - 1)
    target = power(2, p)
    assert target == (2, 0, 0, 1, 0)
    rows = {
        13: (44, 81, 74, 42, 11),
        53: (28, 12, 8, 9, 29),
        83: (9, 16, 33, 66, 45),
        689: target,
    }
    for j, row in rows.items():
        assert power(2, p + period * j) == row
    e = p + period * 83
    assert e == 5717123 and e % p == 0
    assert power(-1, e) == (82, 0, 0, 1, 0)
    # Check minimality independently of the divisor argument in the paper.
    u = power(2, period)
    v = target
    for j in range(1, (p * p + 1) // (2 * r) + 1):
        v = multiply(v, u, p)
        if v == target:
            break
    assert v == target and j == 689
    print("Replacement residues and polynomial coefficients verified. tau(83, 5) =", j)


if __name__ == "__main__":
    main()
