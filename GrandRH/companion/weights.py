"""Check the exponent bookkeeping in the two polarizations of Section 9.

No estimates on intersection numbers are inferred here. Those hypotheses are
spelled out in the paper. Smaller powers of epsilon give larger upper bounds.
"""


def powers(a, b, step, last, retain_degree):
    """Return the least exponents for type U, type V and the last term."""
    costs = {"U": [], "V": [], "last": []}
    for j in range(last):
        current = step * j
        following = step * (j + 1)
        for weight in [0, b]:
            # U = [Z][u]Y. Scale Z by epsilon**(-a), u by epsilon**following.
            scalar = weight + current + a - following
            assert scalar >= 0
            assert scalar - a + following == weight + current
            costs["U"].append(2 * scalar - a)
        # V = [D]Y occurs only for the reflected class. D lies between 0 and Z.
        scalar = b + current - following
        assert scalar >= 0
        assert scalar + following == b + current
        costs["V"].append(2 * scalar + (following if retain_degree else 0))
    for weight in [0, b]:
        costs["last"].append(2 * weight + step * last - a)
    result = tuple(min(values) for values in costs.values())
    assert all(exponent > b for exponent in result)
    return result


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python's -O flag.")
    for name, a, b, h, steps, retain, expected in [
        ("Source", 6, 3, 1, 12, False, (4, 4, 6)),
        ("Short variation", 14, 5, 4, 5, True, (6, 6, 6)),
    ]:
        actual = powers(a, b, h, steps, retain)
        assert actual == expected
        print(f"{name} with {steps} steps gives {actual} against mixed exponent {b}.")
