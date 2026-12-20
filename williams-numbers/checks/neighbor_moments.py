"""Check the Williams two-neighbor moment inequalities by rational integration.

Run with Python 3. Formulas, hypotheses and the prime-density conclusion are
in the paper. This is only the constant calculation.
"""

from fractions import Fraction as Q
from math import factorial as fact

g, H = Q(4999, 10000), Q(3, 20)
B = Q(9599, 20000)
h = 2 * B - g
m = {1: Q(414, 1000), 2: Q(432, 1000), 3: Q(447, 1000)}
c = {1: 1, 2: 9, 3: 210}
knots = sorted({Q(0), B, h, *m.values(), *(min(B, 2 * h - a) for a in m.values())})
assert 0 < B < g < Q(1, 2) and max(2 * B, g + H) < Q(96, 100)
assert all(0 < a < h for a in m.values())


def integrate(f, a, b, degree):
    """Closed Newton-Cotes on [a,b], exact for the asserted polynomial degree."""
    if a == b:
        return Q(0)
    nodes = [Q(j, degree) for j in range(degree + 1)]
    result = Q(0)
    for x in nodes:
        # Coefficients in increasing order for the Lagrange polynomial at x.
        poly = [Q(1)]
        for y in nodes:
            if x == y:
                continue
            poly = [(p - y * q) / (x - y)
                    for p, q in zip([Q(0)] + poly, poly + [Q(0)])]
        weight = sum(z / (i + 1) for i, z in enumerate(poly))
        result += weight * f(a + (b - a) * x)
    return result * (b - a)


def pieces(f, degree, start=Q(0)):
    return Q(0) + sum(integrate(f, max(a, start), b, degree)
               for a, b in zip(knots, knots[1:]) if start < b)


def phi(k, s):
    return max(Q(0), h - m[k] - abs(s - h))


def density(s):
    return sum(2**k * c[k] * s**(k - 1) * phi(k, s) / (fact(k) * fact(k - 1))
               for k in c)


def shared(r, s):
    value = c[r] * phi(r, s)
    for k in range(r + 1, 4):
        j = k - r
        piece = pieces(lambda v: phi(k, v) * (v - s)**(j - 1), j, s)
        value += 2**j * c[k] * piece / (fact(j) * fact(j - 1))
    return value


def verify():
    mu = pieces(density, 3)
    J = pieces(lambda s: density(s) * (H - 2 + 3*g + s - 2*max(s - h, Q(0))), 4)
    V = mu**2
    for r in range(1, 4):
        value = pieces(lambda s: s**(2*r - 1) * shared(r, s)**2, 7)
        V += 2**r * value / (fact(r) * fact(2*r - 1))
    # The alternating sum through the 15th term bounds log(1 + H/g) above.
    u = H / g
    assert 0 < u < 1
    log_upper = sum((-1)**(j - 1) * u**j / j for j in range(1, 16))
    G_upper = 2 * ((H + g)**2 * log_upper - g * H - 3 * H**2 / 2)
    j_min, v_max, d_max = (Q(z, 10**7) for z in (14989, 5229, 41987))
    assert all(isinstance(z, Q) for z in (mu, J, V, G_upper))
    assert J > j_min and 0 < V < v_max and 0 < G_upper < d_max
    lower = (j_min**2 / v_max - d_max) / (H + g)**2
    assert lower > Q(1, 5000)
    for name, value in (("mean", mu), ("J", J), ("V", V), ("tail upper", G_upper),
                        ("density lower using rounded bounds", lower)):
        print(f"{name} = {value} ({float(value):.10g})")


if __name__ == "__main__":
    verify()
