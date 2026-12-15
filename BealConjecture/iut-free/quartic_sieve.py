"""Small comparisons for X^4+Y^3=Z^m, using only integer point counts.

Models and twists from Freitas-Naskrecki-Stoll (FNS), Lemma 2.3.
In the nodal case we allow both signs even when one is locally impossible.
"""

from functools import cache


MODELS = {
    "27a": (0, 0, 1, 0, -7),
    "54a": (1, -1, 0, 12, 8),
    "96a": (0, 1, 0, -2, 0),
    "288a": (0, 0, 0, 3, 0),
    "864a": (0, 0, 0, -3, 6),
    "864b": (0, 0, 0, -24, 48),
    "864c": (0, 0, 0, 24, -16),
}
ALL = (1, -1, 2, -2, 3, -3, 6, -6)
# FNS Tables 1-3, a=X^2. For 96a the 2-row gives an even twist
# and the 3-row gives -3 or 6. At 864c only row 5 at 2 survives.
ALLOWED = {"54a": (1, -3), "96a": (6,), "864a": ALL,
           "864b": ALL, "864c": (2, -2, 6, -6)}
AUX = (5, 7, 11, 13, 17, 19, 23)


@cache
def legendre_table(q):
    return tuple(0 if i == 0 else 1 if pow(i, (q-1)//2, q) == 1 else -1
                 for i in range(q))


@cache
def trace(q, model):
    a, b, c, d, e = model
    chi = legendre_table(q)
    return -sum(chi[((a*x+c)**2 + 4*(((x+b)*x+d)*x+e)) % q]
                for x in range(q))


@cache
def local(q):
    return {trace(q, (0, 0, 0, 3*y, -2*a))
            for a in {x*x % q for x in range(q)} for y in range(q)
            if (a*a+y**3) % q} | {q+1, -q-1}


def passes(p, q, model, d):
    if p == q:
        return True
    target = legendre_table(q)[d % q] * trace(q, model)
    return any((a-target) % p == 0 if p else a == target for a in local(q))


def survivors(p=None):
    return {(label, d) for label, model in MODELS.items()
            for d in ALLOWED.get(label, ())
            if all(passes(p, q, model, d) for q in AUX)}


def run():
    pairs = {label: tuple(abs(trace(q, model)) for q in (5, 7))
             for label, model in MODELS.items()}
    print("Absolute traces (5,7)", pairs)
    assert len(set(pairs.values())) == len(MODELS)
    for p in (17, 19, 23, 29, 31, None):
        keep = survivors(p)
        print(p or "exact for p >= 37", sorted(keep))
        assert keep == {('864a', -3), ('864b', -6), ('864c', 2)} | (
            {('96a', 6)} if p == 17 else set()
        )


if __name__ == "__main__":
    run()
