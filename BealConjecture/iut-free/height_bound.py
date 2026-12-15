"""Integer upper bounds for project 11, P.M51623, theorem w794403.

All large arguments are upper-bounded symbolically by powers of two.
A bit length cost b means x < 2**b, including at a power of two.
No arithmetic in this script depends on floating point calculations.
"""
from fractions import Fraction as F
from math import isqrt

def threshold_bits(a, s, n, k):
    """Return b with w761092(w257939)(a,s,n,k) < 2**b."""
    # P.M09223, w935577, outer step
    A = (4*s + 2)*a
    K = 1000*k**8
    d = (2*K + 2).bit_length()
    # P.M67108, w262951 and w673512. P.M09223, w783123
    c = (2*s+3)*A
    Ebits = (4*s+12)*d
    xbits = ((4*s+14)*c*n + 10*(s+2))*d
    # P.M67108, w879222, w885786, w693083
    w = 2*isqrt((6*c*n).bit_length()) + 3
    ybits = (2 + c*(n.bit_length()+1)*n**2*w**2
             + c*n*((128*n**3*w**2*(c*n)**4).bit_length()+4*Ebits))
    mbits = xbits + 1 + 2*ybits
    # P.M69332, w847092. P.M54950, v533259. P.M12451, w257939
    exponent = (84*n+94+max(n,10,2000))*530
    # 3**100 < 2**159, 100 < 2**7
    assert 3**100 < 2**159
    Lbits = (200*(7+3*mbits) + 159*n*n)*exponent
    # Undo w262951 and w935577. One extra bit for each addition of one.
    bits = 2*((10**4*k**8).bit_length()+Lbits+1+xbits+1)
    return dict(A=A, Kbits=d, c=c, Ebits=Ebits, xbits=xbits, w=w,
                ybits=ybits, mbits=mbits, exponent=exponent, Lbits=Lbits,
                bits=bits)

def check_parameters():
    t, k = 26, 2048
    # Every exponent e >= 12 can use d=floor(e/floor(e/12)).
    # If v=floor(e/12), 12 <= d <= 23 and e=d*v+r, r<v.
    for e in range(3, 10000):  # smoke test only, see the uniform proof
        v = max(1, e//12)
        d, r = divmod(e, v)
        assert 3 <= d <= 23
        assert r == 0 or (d >= 12 and 13*r < e)
    assert (F(1,4)-F(1,12))/2 > F(1,13)
    assert t*(F(1,24)-F(2,k)) - 1 > F(4,k)
    assert 24*t*(F(5,2) + F(2,k)) < k
    assert t*22 < k
    assert 3*F(1,3) == 1  # the diagonal has zero formal margin
    assert 1-2*F(1,3)-F(1,4) == F(1,12)
    beal = threshold_bits(6, 1, 2, k)
    k = 5600
    for t, dmax, margin in [(90, 23, F(1,84)), (46, 47, F(9,400))]:
        assert t*(margin - F(2,k)) - 1 > F(4,k)
        assert (dmax+1)*t*(F(5,2) + F(2,k)) < k
        assert t*(dmax-1) < k
    for m, other in [(1,F(5,6)), (2,F(1,2)), (3,0)]:
        assert (1 - other - F(m,24))/2 - F(m,25) >= F(9,400)
    return beal, threshold_bits(6, 1, 2, k)

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    beal, general = check_parameters()
    for name in beal:
        print(f"{name:10} Beal {beal[name]:18}    hyperbolic {general[name]:18}")
    assert beal['bits'] == 8046352783807108 < 2**53
    assert general['bits'] == 8954244666523370 < 2**53
    print("Arithmetic bound checked. The polynomial argument is in height.md.")
