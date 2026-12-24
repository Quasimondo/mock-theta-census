# 26c: polynomials over Z[w], w = e^{2 pi i/3} (w^2 = -1 - w), as pairs (a, b) <-> a + b w of fmpz_poly in q.
from flint import fmpz_poly, fmpz

class ZW:
    __slots__ = ("a", "b")
    def __init__(self, a, b=None):
        self.a = a if isinstance(a, fmpz_poly) else fmpz_poly(a)
        self.b = fmpz_poly([]) if b is None else (b if isinstance(b, fmpz_poly) else fmpz_poly(b))
    def __add__(s, o): return ZW(s.a + o.a, s.b + o.b)
    def __sub__(s, o): return ZW(s.a - o.a, s.b - o.b)
    def __neg__(s): return ZW(-s.a, -s.b)
    def __mul__(s, o):
        if isinstance(o, int): return ZW(s.a * o, s.b * o)
        # (a + b w)(c + d w) = ac + (ad + bc) w + bd w^2 = (ac - bd) + (ad + bc - bd) w
        ac = s.a * o.a; bd = s.b * o.b
        return ZW(ac - bd, s.a * o.b + s.b * o.a - bd)
    __rmul__ = __mul__
    def is_zero(s): return s.a == 0 and s.b == 0
    def deg(s): return max(s.a.degree(), s.b.degree())
    def divisible(s, g): return divmod(s.a, g)[1] == 0 and divmod(s.b, g)[1] == 0
    def val(s, g, cap=10**9):
        """largest n with g^n | s (g in Z[q], irreducible over Q(w) or a product of conjugate factors)"""
        n = 0; a, b = s.a, s.b
        while n < cap:
            qa, ra = divmod(a, g); qb, rb = divmod(b, g)
            if ra != 0 or rb != 0: return n
            a, b, n = qa, qb, n + 1
        return n
    def ev(s, x, w):
        return s.a(x) + s.b(x) * w if hasattr(s.a, '__call__') else None

def q(e, unit=(1, 0)):
    """unit * q^e, unit = (x, y) <-> x + y w"""
    v = [0] * e
    return ZW(fmpz_poly(v + [unit[0]]), fmpz_poly(v + [unit[1]]))
ONE = ZW(fmpz_poly([1]))
W = ZW(fmpz_poly([0]), fmpz_poly([1]))
