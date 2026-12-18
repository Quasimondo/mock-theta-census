"""Second independent check of addendum v238 (Claude Opus, 18 Dec 2026, another session than check_v238.py; written
without seeing it). Own code; nothing from g3_radial_limits.py or check_v238.py. Output in run_log_check_v238b.txt.

A. Exact algebra (own Laurent polynomials with Fraction coefficients, over Q reduced modulo the cyclotomic polynomial Phi_m(q)):
   Lemma P318 (a), (b) in Q(x, q) for m <= 10; Lemma P317 (a), (b) (existence: N_m(xq) + x^3 N_m(x) =
   -(1 + x^{3m})(x^2 + x)) and (c); Theorem 250 (G_m = F^tail = F^Sch = F^fwd by cross-multiplication)
   and (1 + x^m) | N_m, all for m <= 12; Corollary 102 (a) for k <= 4.
B. Numerically (mpmath, 40 digits) for every primitive m-th root, m <= 18, at random x: Theorem 250 and P317 (c);
   Corollary 102 (b) at every x = q^r, k <= 8, and (3.3) for m <= 18; (c): the printed form fails for k = 2..8.
C. The print of arXiv:1504.05365v3, from our own text extraction of the PDF: Conjecture 2.8 has q(1 + x^{3k} q^k),
   Lemma 3.6 has (q)_inf in the last term, eq. (7) has (q)_inf^2 (read on the extraction; recorded here).
   Numerically: Lemma 3.6 with (q)_inf^2 holds at a generic (x, q, z); with (q)_inf it fails.
D. Kang's identity (1) as quoted by Jang-Loebrich, at generic points: with their j(x, q) = (x, q/x, q; q)_inf the
   factor is 3, not 3i. Theorem 251 at cusps found by a search over small (a, b, A, B, h, k), none with (A, B) of
   v238: v(t) = g3(X, Q) - M^eps(q) at k'^2 B t = 0.4, 0.2, 0.1, 0.05, extrapolated to t = 0, against G_{k'}(X0; Q0);
   the Appell-Lerch part AL = v - (-1/X + X^{-2} g~_t) against the rate (4.5); the tail part alone down to
   k'^2 B t = 1/2560 (error c k'^2 B t with c converging). Cases: 3 | k' (even k'; odd k' with hB' odd and even),
   3 not dividing k' (also against Theorem 2.6 of JL with Kang's form, with 3 and with 3i), alpha = 0 (their
   Theorem 2.2) and alpha in (1/6, 5/6) (their Theorem 2.5, M = 0). The other sign of eps where v238 says it
   fails (odd k', hB' even), and Kang's form with 3i: no limit.
"""
import random
from math import gcd
import sympy as sp
from mpmath import mp, mpf, mpc, exp, pi, log, fabs, nstr

N_OK = N_ALL = 0


def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1
    N_OK += bool(c)
    print(("PASS " if c else "FAIL ") + msg, flush=True)


# ---------------------------------------------------------------- A. exact algebra
# Laurent polynomials in x, q with rational coefficients as dicts {(ex, eq): Fraction}; with MOD = m the exponent of
# q is taken mod m (the ring Q[x, 1/x][q]/(q^m - 1)) and the result is reduced modulo Phi_m(q) at the end.
from fractions import Fraction
MOD = None


class L:
    def __init__(self, d=None):
        self.d = {k: v for k, v in (d or {}).items() if v != 0}

    @staticmethod
    def mono(c, ex=0, eq=0):
        if MOD:
            eq %= MOD
        return L({(ex, eq): Fraction(c)})

    def __add__(self, o):
        o = o if isinstance(o, L) else L.mono(o)
        d = dict(self.d)
        for k, v in o.d.items():
            d[k] = d.get(k, 0) + v
        return L(d)

    __radd__ = __add__

    def __neg__(self):
        return L({k: -v for k, v in self.d.items()})

    def __sub__(self, o):
        return self + (-(o if isinstance(o, L) else L.mono(o)))

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        o = o if isinstance(o, L) else L.mono(o)
        d = {}
        for (a1, b1), v1 in self.d.items():
            for (a2, b2), v2 in o.d.items():
                k = (a1 + a2, (b1 + b2) % MOD if MOD else b1 + b2)
                d[k] = d.get(k, 0) + v1 * v2
        return L(d)

    __rmul__ = __mul__

    def __pow__(self, n):
        r = L.mono(1)
        for _ in range(n):
            r = r * self
        return r


def X(ex=1, eq=0, c=1):
    return L.mono(c, ex, eq)


def is_zero(P, m=None):
    """P == 0 in Q(x, q) (m None) or in Q(zeta_m)[x, 1/x]."""
    if m is None:
        return not P.d
    phi = sp.Poly(sp.cyclotomic_poly(m, sp.Symbol('q')), sp.Symbol('q'))
    byx = {}
    for (ex, eq_), v in P.d.items():
        byx.setdefault(ex, [Fraction(0)] * m)[eq_] += v
    for ex, cs in byx.items():
        poly = sp.Poly([sp.Rational(c.numerator, c.denominator) for c in reversed(cs)], sp.Symbol('q'))
        if not poly.rem(phi).is_zero:
            return False
    return True


def poch(a, n):
    """(a; q)_n for a Laurent monomial-sum a."""
    r = L.mono(1)
    for i in range(n):
        r = r * (1 - a * X(0, i))
    return r


print("A. Exact algebra", flush=True)
x_, one = X(1), L.mono(1)
allA = True
for m in range(1, 11):
    xq = X(1, 1)
    Sx = sum((poch(X(-1, 1), j - 1) * poch(x_, j) * X(0, j) for j in range(1, m + 1)), L())
    Sxq = sum((poch(X(-1, 0), j - 1) * poch(xq, j) * X(0, j) for j in range(1, m + 1)), L())   # (q/(xq)) = 1/x
    T = sum((X(0, n) * poch(x_, n) * poch(X(-1, 1), n) for n in range(m)), L())
    a_ = Sxq + X(3, 2) * Sx + X(3, 2) - X(1, 1) - X(0, 1) * (1 - X(2, 1)) * poch(X(-1, 1), m - 1) * poch(x_, m + 1)
    b_ = Sx + X(2) * T - x_ * (1 - poch(x_, m) * poch(X(-1, 1), m))
    allA &= is_zero(a_) and is_zero(b_)
ok(allA, "P318 (a), (b) are identities in Q(x, q), m = 1..10")


def Npoly(m, sx):
    """N_m(x q^sx; q) in Q[x, 1/x][q]/(q^m - 1)."""
    r = L()
    for j in range(1, m + 1):
        e = -((3 * j + 1) * j) // 2 + sx * (3 * j - 2)
        r = r + X(3 * j - 2, e, (-1)**j) * (X(0, j) + X(1, sx))
    return r


res = {k: True for k in ('a', 'b', 'c', 'tail', 'sch', 'fwd', 'div', 'c102')}
for m in range(1, 13):
    MOD = m
    res['a'] &= is_zero(X(0, -3 * m * (m + 1) // 2, (-1)**m) + 1, m)
    N = Npoly(m, 0)
    res['b'] &= is_zero(Npoly(m, 1) + X(3) * N + (1 + X(3 * m)) * (X(2) + X(1)), m)
    # (c): only exponents of x that are 1, 2 mod 3 occur
    res['c'] &= all(ex % 3 != 0 for (ex, _) in N.d)
    Delta = 2 - X(m) - X(-m)
    D3 = 1 + X(3 * m)
    Sx = sum((poch(X(-1, 1), j - 1) * poch(x_, j) * X(0, j) for j in range(1, m + 1)), L())
    # F^tail = -1/x + S/(x^2 (1 - Delta)):  (-x (1 - Delta) + S) D3 = x^2 (1 - Delta) N
    res['tail'] &= is_zero((-x_ * (1 - Delta) + Sx) * D3 - X(2) * (1 - Delta) * N, m)
    T = sum((X(0, n) * poch(x_, n) * poch(X(-1, 1), n) for n in range(m)), L())
    res['sch'] &= is_zero(T * D3 - (1 - X(m) - X(-m)) * N, m)
    Pm = poch(x_, m) * poch(X(-1, 1), m)
    fw = L()
    for j in range(1, m + 1):
        rest = L.mono(1)
        for i in range(j, m):
            rest = rest * (1 - X(1, i)) * (1 - X(-1, i + 1))
        fw = fw + X(0, j * (j - 1)) * rest
    # F^fwd = fw/Pm * Delta/(Delta - 1)
    res['fwd'] &= is_zero(fw * Delta * D3 - N * (Delta - 1) * Pm, m)
    # (1 + x^m) | N: N(x) at x^m = -1, i.e. reduce x^m -> -1 (exponents of N are >= 1)
    red = {}
    for (ex, eq_), v in N.d.items():
        k = (ex % m, eq_)
        red[k] = red.get(k, 0) + v * (-1)**(ex // m)
    res['div'] &= is_zero(L(red), m)
    if m % 3 == 0:
        k = m // 3
        lhs = L()
        for j in range(1, k + 1):
            e = -((3 * j + 1) * j) // 2
            lhs = lhs + X(3 * j - 2, e, (-1)**j) * (X(0, j) * (1 + X(3 * k, k)) + x_ * (1 + X(3 * k, 2 * k)))
        res['c102'] &= is_zero(lhs * (1 + X(9 * k)) - N * (1 - X(3 * k) + X(6 * k)), m)
MOD = None
ok(res['a'], "P317 (a): (-1)^m q^{-3m(m+1)/2} = -1 for primitive m-th roots, m = 1..12")
ok(res['b'], "P317 (b) existence: N_m(xq) + x^3 N_m(x) = -(1 + x^{3m})(x^2 + x) in Q(zeta_m)[x], m = 1..12")
ok(res['c'], "P317 (c): N_m has only powers x^e with 3 not dividing e, so the sum over x, wx, w^2 x is 0, m = 1..12")
ok(res['tail'] and res['sch'] and res['fwd'],
   "Theorem 250: G_m = F^tail = F^Sch = F^fwd in Q(zeta_m)(x), exact, m = 1..12")
ok(res['div'], "Theorem 250: (1 + x^m) divides N_m in Q(zeta_m)[x], m = 1..12")
ok(res['c102'], "Corollary 102 (a): the 3k-reduction (3.1) equals G_{3k}, exact, k = 1..4")

# ---------------------------------------------------------------- B. numerics at roots of unity
print("B. Numerics at roots of unity", flush=True)
mp.dps = 40


def e(s):
    return exp(2j * pi * s)


def pm(a, qq, n):
    r = mpc(1)
    for i in range(n):
        r *= 1 - a * qq**i
    return r


def G(m, X, Q):
    s = sum((-1)**j * X**(3 * j - 2) * Q**(-((3 * j + 1) * j) // 2) * (Q**j + X) for j in range(1, m + 1))
    return s / (1 + X**(3 * m))


def Ftail(m, X, Q):
    D = (1 - X**m) * (1 - X**(-m))
    return -1 / X + sum(pm(Q / X, Q, j - 1) * pm(X, Q, j) * Q**j for j in range(1, m + 1)) / (X**2 * (1 - D))


def Fsch(m, X, Q):
    return sum(Q**n * pm(X, Q, n) * pm(Q / X, Q, n) for n in range(m)) / (1 - X**m - X**(-m))


def Ffwd(m, X, Q):
    D = (1 - X**m) * (1 - X**(-m))
    return sum(Q**(j * (j - 1)) / (pm(X, Q, j) * pm(Q / X, Q, j)) for j in range(1, m + 1)) / (1 - 1 / D)


random.seed(238)
w250 = w317 = mpf(0)
for m in range(1, 19):
    for h in range(m):
        if gcd(h, m) != 1:
            continue
        Q = e(mpf(h) / m)
        for _ in range(2):
            X = mpc(random.uniform(-1.5, 1.5), random.uniform(-1.5, 1.5))
            g = G(m, X, Q)
            w250 = max(w250, abs(Ftail(m, X, Q) - g), abs(Fsch(m, X, Q) - g), abs(Ffwd(m, X, Q) - g))
            w317 = max(w317, abs(G(m, X, Q) + G(m, e(mpf(1) / 3) * X, Q) + G(m, e(mpf(2) / 3) * X, Q)))
ok(w250 < 1e-30, "Theorem 250 at all primitive m-th roots, m <= 18, random x: %s" % nstr(w250, 3))
ok(w317 < 1e-30, "P317 (c) at the same points: %s" % nstr(w317, 3))

wb = wc = mpf(0)
wprint = mpf(10)
for k in range(1, 9):
    for h in range(3 * k):
        if gcd(h, 3 * k) != 1:
            continue
        Q = e(mpf(h) / (3 * k))
        for r in range(3 * k):
            X = Q**r
            rhs = -1 / X + sum(pm(Q / X, Q, j - 1) * pm(X, Q, j) * Q**j for j in range(1, 3 * k + 1)) / X**2
            core = lambda pw: sum((-1)**j * X**(3 * j - 2) * Q**(-((3 * j + 1) * j) // 2)
                                  * (Q**pw(j) * (1 + X**(3 * k) * Q**k) + X * (1 + X**(3 * k) * Q**(2 * k)))
                                  for j in range(1, k + 1)) / (1 - X**(3 * k) + X**(6 * k))
            wb = max(wb, abs(core(lambda j: j) - rhs))
            if k >= 2 and r == 1 and h == 1:
                wprint = min(wprint, abs(core(lambda j: 1) - rhs))
ok(wb < 1e-30, "Corollary 102 (b): corrected Conjecture 2.8 at every x = q^r, every primitive 3k-th q, k <= 8: %s"
   % nstr(wb, 3))
ok(wprint > 0.1, "Corollary 102 (c): printed form (q for q^j) fails at q = x = zeta_{3k}, k = 2..8 (min |diff| %s)"
   % nstr(wprint, 3))
Q = e(mpf(1) / 6)
X = Q
rhs = -1 / X + sum(pm(Q / X, Q, j - 1) * pm(X, Q, j) * Q**j for j in range(1, 7)) / X**2
pr = sum((-1)**j * X**(3 * j - 2) * Q**(-((3 * j + 1) * j) // 2) * (Q * (1 + X**6 * Q**2) + X * (1 + X**6 * Q**4))
         for j in (1, 2))
ok(abs(rhs + 1) < 1e-30 and abs(pr - (-1 - Q)) < 1e-30,
   "Corollary 102 (c) at k = 2, q = x = zeta_6: RHS = -1, printed LHS = -1 - zeta_6")
w33 = mpf(0)
for m in range(1, 19):
    for h in range(m):
        if gcd(h, m) != 1:
            continue
        Q = e(mpf(h) / m)
        for r in range(m):
            X = Q**r
            lhs = sum((-1)**j * X**(3 * j - 2) * Q**(-((3 * j + 1) * j) // 2) * (Q**j + X) for j in range(1, m + 1)) / 2
            rhs = -1 / X + sum(pm(Q / X, Q, j - 1) * pm(X, Q, j) * Q**j for j in range(1, m + 1)) / X**2
            w33 = max(w33, abs(lhs - rhs))
ok(w33 < 1e-30, "Corollary 102 (3.3) for every m <= 18 (3 need not divide m), x = q^r: %s" % nstr(w33, 3))

# ---------------------------------------------------------------- C. Lemma 3.6 at generic points


def qinf(a, Q):
    """(a; Q)_inf by direct product."""
    r = mpc(1)
    tol = mpf(10)**(-mp.dps - 5)
    i = 0
    while True:
        f = a * Q**i
        r *= 1 - f
        i += 1
        if abs(f) < tol and i > 5:
            return r


def jac(z, Q):
    return qinf(z, Q) * qinf(Q / z, Q) * qinf(Q, Q)


def g3(X, Q, nmax=None):
    s = mpc(0)
    den = mpc(1)
    tol = mpf(10)**(-mp.dps - 5)
    n = 1
    big = mpf(0)
    while True:
        den *= (1 - X * Q**(n - 1)) * (1 - Q**n / X)
        term = Q**(n * (n - 1)) / den
        s += term
        big = max(big, abs(term))
        if n > 10 and abs(term) < tol * max(1, abs(s)) and abs(Q**(n * (n - 1))) < tol:
            return s, big
        n += 1


def gtail(X, Q):
    s = mpc(0)
    tol = mpf(10)**(-mp.dps - 5)
    n = 1
    a = mpc(1)          # (Q/X; Q)_{n-1}
    b = 1 - X           # (X; Q)_n
    while True:
        term = a * b * Q**n
        s += term
        if n > 10 and abs(Q**n) < tol:
            return s
        a *= 1 - Q**n / X
        b *= 1 - X * Q**n
        n += 1


def bilat(X, Q, z, Qh=None):
    """sum_{n in Z} (-z)^n Q^{n(n-1)/2} / (1 - X^{-2} z Q^{n-1})."""
    s = mpc(0)
    tol = mpf(10)**(-mp.dps - 5)
    for sgn in (1, -1):
        n = 0 if sgn == 1 else -1
        while True:
            if Qh is None:
                num = (-z)**n * Q**(mpf(n * (n - 1)) / 2)
            else:      # z = X Qh, Qh^2 = Q: (-X)^n Qh^{n^2}
                num = (-X)**n * Qh**(n * n)
            term = num / (1 - z * Q**(n - 1) / X**2)
            s += term
            if abs(num) < tol and abs(n) > 5:
                break
            n += sgn
    return s


print("C. Lemma 3.6 at a generic point", flush=True)
mp.dps = 40
X = mpc('0.41', '-0.37')
Q = mpc('0.22', '0.31')
z = mpc('0.6', '0.45')
lhs = g3(X, Q)[0]
base = -1 / X + gtail(X, Q) / X**2 + jac(X, Q) / (X**3 * qinf(Q, Q) * jac(z, Q)) * bilat(X, Q, z)
last = z * jac(X / z, Q) * jac(z / X, Q) / (X**3 * jac(z, Q) * jac(1 / X, Q) * jac(z / X**2, Q))
d2 = abs(lhs - base - qinf(Q, Q)**2 * last)
d1 = abs(lhs - base - qinf(Q, Q) * last)
ok(d2 < 1e-30 and d1 > 1e-3, "Lemma 3.6 holds with (q)_inf^2 (%s) and fails with (q)_inf as printed (%s)"
   % (nstr(d2, 3), nstr(d1, 3)))

# ---------------------------------------------------------------- D. Theorem 251 near cusps
print("D. Radial limits", flush=True)


def frac(u):
    return u - (u.numerator // u.denominator)


from fractions import Fraction as Fr


def cusp_data(a, b, A, B, h, k):
    g = gcd(k, B)
    kp, Bp = k // g, B // g
    alpha = frac(kp * (Fr(a, b) + Fr(A * h, k)))
    return kp, Bp, alpha


def M_eps(a, b, A, B, h, k, t, eps):
    tau_re = mpf(h) / k
    qB = exp(2j * pi * B * tau_re - B * t)
    qBh = eps * exp(1j * pi * B * tau_re - B * t / 2)
    X = e(mpf(a) / b) * exp(2j * pi * A * tau_re - A * t)
    return qinf(qB, qB)**2 * jac(qBh, qB)**2 / (X * jac(X * qBh, qB)**2 * jac(X, qB)), X, qB, qBh


def setprec(a, b, A, B, h, k, t, sgn):
    """precision: 30 digits beyond the largest term of g3 and the size of M (found at low precision first)."""
    mp.dps = 30
    M, X, Qq, Qh = M_eps(a, b, A, B, h, k, mpf(t), sgn if sgn in (1, -1) else 1)
    big = g3(X, Qq)[1]
    mp.dps = int(30 + max(0, float(log(max(big, abs(M), 1), 10))))


def kang_check():
    """Kang's identity (1) of Jang-Loebrich at generic points: the factor is 3, not 3i as printed."""
    w = e(mpf(1) / 3)
    worst_3 = worst_3i = mpf(0)
    best_3i = mpf(10)
    for xx, qq in ((mpc('0.41', '-0.37'), mpc('0.22', '0.31')), (mpc('1.3', '0.2'), mpc('-0.3', '0.1')),
                   (mpc('-0.7', '0.9'), mpc('0.05', '-0.6'))):
        lhs = g3(xx, qq)[0] + g3(w * xx, qq)[0] + g3(w * w * xx, qq)[0]
        q3 = qq**3
        K = qinf(q3, q3)**3 / (qinf(qq, qq) * jac(xx**3, q3))
        worst_3 = max(worst_3, abs(lhs - 3 * K))
        best_3i = min(best_3i, abs(lhs - 3j * K))
    return worst_3, best_3i


mp.dps = 40
k3, k3i = kang_check()
ok(k3 < 1e-30 and k3i > 0.1, "Kang's identity (1) of JL holds with 3 (%s), not with 3i as printed (|diff| >= %s)"
   % (nstr(k3, 3), nstr(k3i, 3)))


def tail_double(X0, Q0, A, B, h, k, t):
    """-1/X + X^{-2} g~_t(X, Q) in double precision (its terms stay bounded), X = X0 e^{-At}, Q = e(hB/k) e^{-Bt}."""
    import cmath
    import math
    X = complex(X0) * math.exp(-A * t)
    Q = cmath.exp(2j * math.pi * h * B / k) * math.exp(-B * t)
    s, a, bb, Qn = 0, 1 + 0j, 1 - X, Q
    while abs(Qn) > 1e-17:
        s += a * bb * Qn
        a *= 1 - Qn / X
        bb *= 1 - X * Qn
        Qn *= Q
    return -1 / X + s / X**2


def neville(ts, vs):
    """value at t = 0 of the interpolating polynomial through (ts, vs)."""
    P = list(vs)
    n = len(ts)
    for lev in range(1, n):
        for i in range(n - lev):
            P[i] = (ts[i + lev] * P[i] - ts[i] * P[i + 1]) / (ts[i + lev] - ts[i])
    return P[0]


def values(a, b, A, B, h, k, taus, form):
    kp, Bp, alpha = cusp_data(a, b, A, B, h, k)
    out = []
    for tau in taus:
        t = tau / (kp**2 * B)
        setprec(a, b, A, B, h, k, t, form if form in (1, -1) else 1)
        M, X, Qq, Qh = M_eps(a, b, A, B, h, k, t, form if form in (1, -1) else 1)
        if form == 0:
            M = 0
        elif form in ('kang', 'kang_i'):
            q3 = Qq**3
            M = (3 if form == 'kang' else 3j) * qinf(q3, q3)**3 / (qinf(Qq, Qq) * jac(X**3, q3))
        gv, big = g3(X, Qq)
        AL = gv - M - (-1 / X + gtail(X, Qq) / X**2)
        out.append((t, gv - M, AL))
    return out


# cusps: a search over small (a, b, A, B, h, k), none with (A, B) of the cases of v238
cases = {}
for b in range(1, 8):
    for a in range(0, b):
        if gcd(a, b) != 1:
            continue
        for B in range(1, 5):
            for A in range(1, 7):
                if (b == 1 and A % B == 0) or (A, B) in ((2, 5), (5, 2), (4, 3)):
                    continue
                for k in range(2, 19):
                    for h in range(1, k):
                        if gcd(h, k) != 1:
                            continue
                        kp, Bp, al = cusp_data(a, b, A, B, h, k)
                        na = min(al, 1 - al)
                        hb_even = (h * Bp) % 2 == 0
                        if al == 0:
                            key, score = 'alpha = 0 (JL Theorem 2.2)', (kp < 3, kp, k)
                        elif na < Fr(1, 6):
                            if kp % 3 == 0:
                                key = "3 | k', " + ("even k'" if kp % 2 == 0 else
                                                    "odd k', hB' even" if hb_even else "odd k', hB' odd")
                            else:
                                if kp == 1:
                                    continue
                                key = "3 does not divide k', " + ("odd k', hB' even" if (kp % 2 and hb_even)
                                                                   else "other")
                            score = (kp, abs(na - Fr(1, 12)), k)
                        elif kp % 3 == 0 and Fr(1, 6) < na:
                            key, score = "alpha in (1/6, 5/6), 3 | k' (JL Theorem 2.5)", (kp, abs(na - Fr(1, 3)), k)
                        else:
                            continue
                        if key not in cases or score < cases[key][0]:
                            cases[key] = (score, (a, b, A, B, h, k))

taus = [mpf('0.4'), mpf('0.2'), mpf('0.1'), mpf('0.05')]     # t = tau / (k'^2 B)
print("D. Radial limits: v(t) = g3(X, Q) - (form) at t = tau/(k'^2 B), tau = 0.4, 0.2, 0.1, 0.05; "
      "extrapolated to t = 0 (Neville) and compared with G_{k'}(X0; Q0)", flush=True)
for key in sorted(cases):
    a, b, A, B, h, k = cases[key][1]
    kp, Bp, alpha = cusp_data(a, b, A, B, h, k)
    eps = 1 if (h * Bp) % 2 == 1 else -1
    na = min(alpha, 1 - alpha)
    X0 = e(mpf(a) / b) * e(mpf(h * A) / k)
    Q0 = e(mpf(h * Bp) / kp)
    mp.dps = 40
    target = G(kp, X0, Q0)
    print("  case %s: (a, b, A, B) = (%d, %d, %d, %d), h/k = %d/%d, k' = %d, hB' = %d, alpha = %s, G = %s"
          % (key, a, b, A, B, h, k, kp, h * Bp, alpha, nstr(target, 8)), flush=True)
    if 'Theorem 2.5' in key:
        forms = [(0, 'M = 0')]
    else:
        forms = [(eps, "M^eps, eps = (-1)^{hB'-1} = %+d" % eps)]
        if kp % 2 == 1 and (h * Bp) % 2 == 0 and alpha != 0:
            forms.append((-eps, "M^{-eps} (the other sign)"))
        if kp % 3 != 0 and alpha != 0:
            forms.append(('kang', "Kang form with 3 (JL Theorem 2.6 corrected)"))
            forms.append(('kang_i', "Kang form with 3i (as printed)"))
    for form, lab in forms:
        out = values(a, b, A, B, h, k, taus, form)
        mp.dps = 40
        ds = [abs(v - target) for (_, v, _) in out]
        ext = neville([o[0] for o in out], [o[1] for o in out])
        print("    %-46s |v - G| = %s; extrapolated |v(0) - G| = %s; |AL| = %s"
              % (lab, ", ".join(nstr(d, 3) for d in ds), nstr(abs(ext - target), 3),
                 ", ".join(nstr(abs(o[2]), 3) for o in out)), flush=True)
        if form in (1, -1) and form == eps or form in (0, 'kang'):
            good = abs(ext - target) < 2e-2 and all(ds[i + 1] < ds[i] for i in range(len(ds) - 1))
            name = {0: "JL Theorem 2.5 limit = G (Theorem 250)", 'kang': "corrected JL Theorem 2.6 limit = G"}.get(
                form, "Theorem 251")
            ok(good, "%s [%s]: |v - G| decreasing, extrapolated %s" % (name, key, nstr(abs(ext - target), 3)))
            if form == eps:
                small = [mpf(1) / 160, mpf(1) / 640, mpf(1) / 2560]
                r = [abs(tail_double(X0, Q0, A, B, h, k, float(tau) / (kp**2 * B)) - complex(target)) / float(tau)
                     for tau in small]
                ok(r[-1] < 5 and abs(r[-1] - r[-2]) < 0.02 * r[-1],
                   "  [%s]: the tail part -1/X + X^{-2} g~_t -> G with error c k'^2 B t, c = %.3f, %.3f, %.3f "
                   "at k'^2 B t = 1/160, 1/640, 1/2560" % (key, r[0], r[1], r[2]))
            if form == eps and na < Fr(1, 6) and alpha != 0:
                rates = [exp(-2 * pi**2 / (kp**2 * B * o[0]) * (mpf(1) / 6 - mpf(na.numerator) / na.denominator))
                         for o in out]
                ok(all(abs(o[2]) <= r for o, r in zip(out, rates)),
                   "  (4.5) [%s]: |AL_eps| <= exp(-2 pi^2 (1/6 - |alpha|)/(k'^2 B t)) at all four t" % key)
        else:
            ok(ds[-1] > 10 * ds[0] and ds[-1] > 100,
               "  %s [%s]: no limit, |v - G| grows like the Appell-Lerch term" % (lab, key))

print("\n%d of %d checks passed" % (N_OK, N_ALL))
