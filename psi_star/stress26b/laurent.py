# 26b: Laurent polynomials in q over Z as (fmpz_poly P, v): q^v * P(q).
from flint import fmpz_poly, fmpz

class L:
    __slots__ = ("P", "v")
    def __init__(self, P, v=0):
        self.P = P if isinstance(P, fmpz_poly) else fmpz_poly(P); self.v = v
        self._norm()
    def _norm(self):
        c = self.P.coeffs()
        if not c: self.v = 0; return
        i = 0
        while i < len(c) and c[i] == 0: i += 1
        if i: self.P = fmpz_poly(c[i:]); self.v += i
    @staticmethod
    def mono(e, c=1): return L(fmpz_poly([c]), e)
    def __add__(s, o):
        if isinstance(o, int): o = L(fmpz_poly([o]))
        if s.P == 0: return o
        if o.P == 0: return s
        v = min(s.v, o.v)
        return L(s.P * fmpz_poly([0] * (s.v - v) + [1]) + o.P * fmpz_poly([0] * (o.v - v) + [1]), v)
    __radd__ = __add__
    def __neg__(s): return L(-s.P, s.v)
    def __sub__(s, o): return s + (-o)
    def __mul__(s, o):
        if isinstance(o, int): return L(s.P * o, s.v)
        return L(s.P * o.P, s.v + o.v)
    __rmul__ = __mul__
    def is_zero(s): return s.P == 0
    def divexact(s, D):
        """s / D for a polynomial D (L with v = 0) if exact, else None"""
        qq, r = divmod(s.P, D.P)
        if r != 0: return None
        return L(qq, s.v - D.v)
    def mod_divisible(s, D):
        """is s divisible by the polynomial D in Z[q, 1/q] (D with D(0) = +-1, so units q^v do not matter)"""
        return divmod(s.P, D.P)[1] == 0
    def subs_inv(s):
        """s(1/q)"""
        c = s.P.coeffs()
        if not c: return L(fmpz_poly([]))
        d = len(c) - 1
        return L(fmpz_poly(c[::-1]), -(s.v + d))

def poch(n, step=1):
    """(q^step; q^step)_n as L"""
    P = fmpz_poly([1])
    for i in range(1, n + 1):
        P *= fmpz_poly([1] + [0] * (step * i - 1) + [-1])
    return L(P)

_qb = {}
def qbin(A, B):
    """[A; B]_q as L (0 if B < 0 or B > A)"""
    if B < 0 or B > A or A < 0: return L(fmpz_poly([]))
    key = (A, B)
    if key not in _qb:
        num = poch(A).P; den = (poch(B) * poch(A - B)).P
        qq, r = divmod(num, den); assert r == 0
        _qb[key] = L(qq)
    return _qb[key]
