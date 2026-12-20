"""Try the class 11 mod 24 Williams construction on one finite prime interval.

Run with Python 3, optionally passing x (default 131072). The enumeration is
exponential. Test odd composites made entirely from the pool, and even-sized
selections for possible completion by a prime in the prescribed CRT class.
Only a passing odd composite establishes a Williams number.
"""

import argparse
from math import gcd, isqrt


def smooth_limit(x):
    """Floor of x^(4999/10000), including any exact boundary."""
    limit = isqrt(x)
    target = x**4999
    while limit**10000 > target:
        limit -= 1
    return limit


def pool(x, limit):
    prime = bytearray([1]) * (x + 2)
    prime[0:2] = bytes(2)
    for q in range(2, isqrt(x + 1) + 1):
        if prime[q]:
            prime[q * q :: q] = bytes((x + 1 - q * q) // q + 1)

    smooth = bytearray([1]) * (x + 2)
    for q in range(limit + 1, x + 2):
        if prime[q]:
            smooth[q::q] = bytes((x + 1) // q)

    return [
        p for p in range(11, x + 1, 24)
        if 2 * p > x and prime[p] and smooth[p - 1] and smooth[p + 1]
    ]


def compatible(p, q):
    # Opposite signs at a common odd prime would force 1 = -1 there.
    return gcd(p - 1, q + 1) == gcd(p + 1, q - 1) == 2


def search(primes):
    # Each set appears once, in increasing order. Intersecting masks
    # enforces compatibility with every earlier choice.
    later = [
        sum(1 << j for j in range(i + 1, len(primes)) if compatible(p, primes[j]))
        for i, p in enumerate(primes)
    ]
    sizes = [0] * (len(primes) + 1)
    first_pass = [0, 0]
    all_pass = [0, 0]
    chosen = []

    def extend(available, product, first, modulus):
        while available:
            bit = available & -available
            available ^= bit
            j = bit.bit_length() - 1
            p = primes[j]
            m = product * p
            chosen.append(p)
            size = len(chosen)
            sizes[size] += 1

            # For odd size, m itself must be p modulo p^2-1. For even size,
            # n = p0*m with p0 = p modulo p^2-1 requires m = 1 there.
            odd = size % 2
            if m % modulus == (first if odd else 1):
                first_pass[odd] += 1
                if first_pass[odd] == 1:
                    print("First set passing its smallest factor test", chosen)
                if all(m % (q * q - 1) == (q if odd else 1) for q in chosen):
                    all_pass[odd] += 1
                    if odd:
                        assert all((m - 1) % (q - 1) == (m + 1) % (q + 1) == 0 for q in chosen)
                    print("Williams number" if odd else "Possible inner product", m, chosen)

            # A failed partial product can still have a successful extension.
            remaining = available & later[j]
            if remaining:
                extend(remaining, m, first, modulus)
            chosen.pop()

    for i, p in enumerate(primes):
        chosen.append(p)
        extend(later[i], p, p, p * p - 1)
        chosen.pop()
    return sizes, first_pass, all_pass


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int, nargs="?", default=131072)
    args = parser.parse_args()
    if args.x < 2:
        parser.error("x must be at least two")
    limit = smooth_limit(args.x)
    primes = pool(args.x, limit)
    print("x, smoothness limit, pool size", args.x, limit, len(primes), flush=True)
    sizes, first_pass, all_pass = search(primes)
    print("Compatible sets by size", {k: v for k, v in enumerate(sizes) if v})
    print("Type, compatible, first congruence, all congruences")
    for parity, label in enumerate(("Even inner products", "Odd direct products")):
        print(label, sum(sizes[parity::2]), first_pass[parity], all_pass[parity])


if __name__ == "__main__":
    main()
