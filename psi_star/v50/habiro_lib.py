"""Addendum v50: tools for the integrality test of saddle series (the Habiro ring of Garoufalidis-Scholze-Wheeler-Zagier).
   saddle_series: the Laplace expansion at a saddle of  sum_k s^k Q^(A k^2/2 + B k) prod_f (c_f Q^(a_f + k); Q)_inf,  Q = e^(-h)  (roots.series of v48).
   to_field: exact coefficients in Q(sqrt d) by rational reconstruction (continued fractions) from 1100 digits.
   QS: power series over Q(sqrt d); in_u: re-expansion in u = q - 1, h = -log(1 + u); primes_in_den: the primes < 400 in the denominators."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v48"))
from roots import *
from fractions import Fraction as Fr
from mpmath import mp, mpf, mpc, sqrt, pi as mpi, nstr
import sympy
sys.set_int_max_str_digits(1000000)

def saddle_series(A, B, es, factors, x0, order, prec, strict=True):
    """a_0 = 1, a_1, ..., a_order (acb) of the Laplace expansion at the saddle x0; es = phase of s as a Fraction (s = e(es)); the Poisson index is chosen so that x0 is a saddle"""
    ctx.prec = prec
    pi = acb.pi()
    lam0 = acb(0, 2)*pi*cq(es)
    d0 = -cq(A)*mid(x0).log() - lam0
    for c, a in factors: d0 += mid(1 - c*x0).log()
    n = d0/(acb(0, 2)*pi); nr = float(n.real.mid())
    if strict: assert abs(nr - round(nr)) < 1e-9 and abs(float(n.imag.mid())) < 1e-9, ("not a saddle", complex(n))
    else: assert abs(2*nr - round(2*nr)) < 1e-9, ("not a saddle on any sheet", complex(n))
    res = series(A, B, lam0 + acb(0, 2)*pi*round(nr), factors, x0, order)
    return [acb(1)] + res["a"], res

def ratl(x, digits):
    """rational reconstruction of an mpf known to `digits` digits (continued fraction); returns Fraction or None"""
    from mpmath import floor
    a = x; num0, num1, den0, den1 = 0, 1, 1, 0
    bound = mpf(10)**(digits//2 - 5); eps = mpf(10)**(-(digits - 15))
    for _ in range(4000):
        t = int(floor(a)); num0, num1 = num1, t*num1 + num0; den0, den1 = den1, t*den1 + den0
        if den1 > bound: return None
        if abs(x - mpf(num1)/den1) < eps*max(1, abs(x)): return Fr(num1, den1)
        fr = a - t
        if fr == 0: return Fr(num1, den1)
        a = 1/fr
    return None

def in_u(f, M, sign=-1):
    """f = list of Fractions (coefficients in h); returns the coefficients in u, h = sign*log(1+u), to order M"""
    L = [Fr(0)] + [Fr((-1)**(k + 1), k)*sign for k in range(1, M + 1)]      # h as a series in u
    out = [Fr(0)]*(M + 1); pw = [Fr(1)] + [Fr(0)]*M
    for j in range(min(len(f), M + 1)):
        if f[j] != 0:
            for k in range(M + 1): out[k] += f[j]*pw[k]
        new = [Fr(0)]*(M + 1)
        for a in range(M + 1):
            if pw[a] == 0: continue
            for b in range(1, M + 1 - a): new[a + b] += pw[a]*L[b]
        pw = new
    return out
def mul(f, g, M):
    out = [Fr(0)]*(M + 1)
    for i, a in enumerate(f[:M + 1]):
        if a == 0: continue
        for j, b in enumerate(g[:M + 1 - i]): out[i + j] += a*b
    return out
SMALL = list(sympy.primerange(2, 400))
def primes_in_den(coefs):
    """primes < 400 in the denominators, and the largest cofactor (digits) not explained by them"""
    ps = set(); worst = 0
    for c in coefs:
        d = Fr(c).denominator
        for p in SMALL:
            while d % p == 0: d //= p; ps.add(p)
        worst = max(worst, len(str(d)) if d > 1 else 0)
    return sorted(ps), worst

class QS:
    """power series over Q(sqrt d): two lists of Fractions (alpha_j, beta_j)"""
    def __init__(self, d, al, be): self.d, self.al, self.be = d, list(al), list(be)
    def __mul__(self, o):
        M = len(self.al) - 1; d = self.d
        aa = mul(self.al, o.al, M); bb = mul(self.be, o.be, M); ab = mul(self.al, o.be, M); ba = mul(self.be, o.al, M)
        return QS(d, [x + d*y for x, y in zip(aa, bb)], [x + y for x, y in zip(ab, ba)])
    def flip(self):                      # h -> -h
        return QS(self.d, [x*(-1)**j for j, x in enumerate(self.al)], [x*(-1)**j for j, x in enumerate(self.be)])
    def conj(self): return QS(self.d, self.al, [-x for x in self.be])
    def in_u(self, sign=-1):
        M = len(self.al) - 1
        return QS(self.d, in_u(self.al, M, sign), in_u(self.be, M, sign))
    def report(self, name):
        pa, wa = primes_in_den(self.al); pb, wb = primes_in_den(self.be)
        nz = "" if any(self.be) else " (rational)"
        print(f"   {name}{nz}: primes in the denominators: {sorted(set(pa) | set(pb))};  largest unexplained cofactor: {max(wa, wb)} digits")
def to_field(a, d, digits, a_conj=None):
    """acb list -> QS.  d < 0: alpha = Re, beta = Im/sqrt|d|.  d > 0: needs the series at the conjugate saddle."""
    al, be = [], []
    for j, x in enumerate(a):
        z = tomp(x, digits)
        if d < 0: A_, B_ = z.real, z.imag/sqrt(-d)
        else:
            zc = tomp(a_conj[j], digits); A_, B_ = (z.real + zc.real)/2, (z.real - zc.real)/(2*sqrt(d))
        ra, rb = ratl(A_, digits), ratl(B_, digits)
        assert ra is not None and rb is not None, ("reconstruction failed at order", j)
        al.append(ra); be.append(rb)
    return QS(d, al, be)
