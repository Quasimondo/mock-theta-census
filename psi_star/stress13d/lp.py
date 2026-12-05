"""Exact Laurent polynomials in Q with integer coefficients (own code, round 13d).

L(e, p) represents Q^e * p(Q), p an fmpz_poly. Gaussian binomials, q-Pochhammer,
reflection Q -> 1/Q, evaluation at exact rationals (Fraction) and at mpmath numbers.
"""
from fractions import Fraction
from functools import lru_cache
import flint

P = flint.fmpz_poly


class L:
    __slots__ = ("e", "p")

    def __init__(self, e=0, p=None):
        if p is None:
            p = P([0])
        elif not isinstance(p, P):
            p = P(p)
        # normalise: strip low zero coefficients
        if p == 0:
            self.e, self.p = 0, P([0])
            return
        c = p.coeffs()
        k = 0
        while c[k] == 0:
            k += 1
        if k:
            p = P(c[k:])
        self.e, self.p = e + k, p

    @staticmethod
    def c(n):
        return L(0, P([n]))

    @staticmethod
    def mono(k, coef=1):
        return L(k, P([coef]))

    def iszero(self):
        return self.p == 0

    def __add__(self, o):
        if isinstance(o, int):
            o = L.c(o)
        if self.iszero():
            return o
        if o.iszero():
            return self
        e = min(self.e, o.e)
        a = self.p * P([0] * (self.e - e) + [1])
        b = o.p * P([0] * (o.e - e) + [1])
        return L(e, a + b)

    __radd__ = __add__

    def __neg__(self):
        return L(self.e, -self.p)

    def __sub__(self, o):
        if isinstance(o, int):
            o = L.c(o)
        return self + (-o)

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        if isinstance(o, int):
            return L(self.e, self.p * o)
        return L(self.e + o.e, self.p * o.p)

    __rmul__ = __mul__

    def shift(self, k):
        return L(self.e + k, self.p)

    def __eq__(self, o):
        if isinstance(o, int):
            o = L.c(o)
        d = self - o
        return d.iszero()

    def __hash__(self):
        return hash((self.e, str(self.p)))

    def reflect(self):
        """Q -> 1/Q."""
        if self.iszero():
            return self
        c = self.p.coeffs()
        deg = len(c) - 1
        return L(-self.e - deg, P(c[::-1]))

    def divexact(self, o):
        """exact division by a Laurent polynomial (raises if not exact)."""
        q, r = divmod(self.p, o.p)
        if r != 0:
            raise ValueError("not exact")
        return L(self.e - o.e, q)

    def ev(self, x):
        c = self.p.coeffs()
        s = 0
        xp = 1
        for a in c:
            s += int(a) * xp
            xp *= x
        if self.e >= 0:
            return s * x ** self.e
        return s / x ** (-self.e)

    def coeffs(self):
        return self.e, [int(a) for a in self.p.coeffs()]

    def __repr__(self):
        if self.iszero():
            return "0"
        e, c = self.coeffs()
        t = []
        for k, a in enumerate(c):
            if a:
                t.append(f"{a:+d}Q^{e + k}")
        return " ".join(t)


ZERO = L.c(0)
ONE = L.c(1)


@lru_cache(maxsize=None)
def poch(n):
    """(Q;Q)_n as fmpz_poly-based L."""
    r = P([1])
    for j in range(1, n + 1):
        r = r * P([1] + [0] * (j - 1) + [-1])
    return L(0, r)


@lru_cache(maxsize=None)
def gb(n, k):
    """Gaussian binomial [n; k], zero unless 0 <= k <= n."""
    if k < 0 or n < 0 or k > n:
        return ZERO
    if k == 0 or k == n:
        return ONE
    # Pascal: [n;k] = [n-1;k-1] + Q^k [n-1;k]
    return gb(n - 1, k - 1) + gb(n - 1, k).shift(k)


def pochF(x, n):
    """(x;x)_n for an exact or mpmath number x."""
    r = 1
    for j in range(1, n + 1):
        r *= 1 - x ** j
    return r
