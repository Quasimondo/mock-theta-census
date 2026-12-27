"""Independent check of addendum v287 (Claude Opus 5.5, 27 Dec 2026).

Own code; nothing imported from psi_star/v287/verify_orders7_11.py.
Exact power series with python-flint; numerics with mpmath (35 digits).
The S-laws are tested from the raw q-series (orders 5, 7) and from Zagier's
indefinite double sum (order 11), with N(tau) computed by quadrature along a
path that passes to the right of -tau, and near w = 0 by the theta law itself.
"""
import time, random
from flint import fmpq_series
import mpmath as mp

T0 = time.time()
mp.mp.dps = 35
ok_all = True


def report(name, ok, info=""):
    global ok_all
    ok_all &= bool(ok)
    print(f"[{'PASS' if ok else 'FAIL'}] {name} {info}", flush=True)


def leg12(n):
    r = n % 12
    return 1 if r in (1, 11) else -1 if r in (5, 7) else 0


def leg_m4(n):
    r = n % 4
    return 1 if r == 1 else -1 if r == 3 else 0


def primes(a, b):
    return [p for p in range(a, b) if all(p % d for d in range(2, int(p ** .5) + 1))]


# ---------- the characters chi_j^{(p)} directly from the four residues ----------
def chi(p, j, n):
    a = [6 * j - p, 7 * p - 6 * j, 6 * j + p, 5 * p - 6 * j]
    r = n % (12 * p); s = 0
    for b in a:
        if r == b % (12 * p): s += 1
        if r == (-b) % (12 * p): s -= 1
    return s


def Mmat(p):
    l = (p - 1) // 2
    return mp.matrix([[2 / mp.sqrt(p) * (-1) ** (j + k) * leg12(p) * mp.sin(6 * mp.pi * j * k / p)
                       for k in range(1, l + 1)] for j in range(1, l + 1)])


# ---------- 1. Lemma P406 (1), (2) ----------
ok1 = ok2 = okM = okfl = True
for p in primes(5, 60):
    l = (p - 1) // 2
    okfl &= (-1) ** ((p + 3) // 6) == leg12(p)
    for m in range(1, 12 * p):
        if m % 2 == 0 or m % 3 == 0 or m % p == 0:
            ok1 &= all(chi(p, j, m) == 0 for j in range(1, l + 1)); continue
        k = next(k for k in range(1, l + 1) if (m - 6 * k) % p == 0 or (m + 6 * k) % p == 0)
        eps = 1 if (m - 6 * k) % p == 0 else -1
        for j in range(1, l + 1):
            want = eps * (-1) ** k * leg12(p) * leg12(m) if j == k else 0
            ok1 &= chi(p, j, m) == want
    if p <= 23:
        M = Mmat(p)
        okM &= mp.mnorm(M * M - mp.eye(l), 1) < 1e-30
        for j in range(1, l + 1):
            for m in range(0, 12 * p, 7):
                lhs = 2 / mp.sqrt(12 * p) * mp.fsum(chi(p, j, a) * mp.sin(mp.pi * m * a / (6 * p)) for a in range(1, 6 * p))
                rhs = mp.fsum(M[j - 1, k - 1] * chi(p, k, m) for k in range(1, l + 1))
                ok2 &= abs(lhs - rhs) < 1e-30
report("P406 (1): character factorisation, all primes 5 <= p < 60, all m mod 12p", ok1)
report("(-1)^floor((p+3)/6) = (12/p) for primes 5 <= p < 60", okfl)
report("P406 (2): sine transform = M chi, p <= 23; M^2 = I", ok2 and okM)


# ---------- theta vector h^{(p)} and the law (3) ----------
def h_vec(p, w, nmax=None):
    l = (p - 1) // 2
    nq = mp.exp(mp.pi * 1j * w / (12 * p))
    if nmax is None:
        y = mp.im(w); nmax = int(mp.sqrt(90 * 12 * p / (mp.pi * y))) + 3
    out = [mp.mpc(0)] * l
    for n in range(1, nmax):
        if n % 2 == 0 or n % 3 == 0 or n % p == 0: continue
        t = n * nq ** (n * n)
        for j in range(1, l + 1):
            c = chi(p, j, n)
            if c: out[j - 1] += c * t
    return mp.matrix(out)


ok3 = True; e3 = 0
for p in (5, 7, 11, 13):
    M = Mmat(p)
    for z in (mp.mpc(0.3, 0.9), mp.mpc(-0.6, 0.7)):
        lhs = h_vec(p, -1 / z); rhs = (-1j * z) ** 1.5 * (M * h_vec(p, z))
        e = mp.mnorm(lhs - rhs, 1) / mp.mnorm(rhs, 1); e3 = max(e3, e); ok3 &= e < 1e-28
report("P406 (3): h(-1/z) = (-iz)^{3/2} M h(z), p = 5, 7, 11, 13, two z", ok3, f"rel err {float(e3):.1e}")


def h_any(p, w, M):
    """h(w) for Im w > 0, using the law when Im w is small."""
    if mp.im(w) >= 0.6:
        return h_vec(p, w)
    # h(w) = h(-1/z) with z = -1/w:  (-iz)^{3/2} M h(z)
    z = -1 / w
    return (-1j * z) ** 1.5 * (M * h_vec(p, z))


def N_vec(p, tau, M):
    """k_p int_0^{i inf} h(w)(w+tau)^{-1/2} dw, path to the right of -tau."""
    l = (p - 1) // 2
    kp = mp.exp(-mp.pi * 1j / 4) / mp.sqrt(12 * p)
    mt = -tau
    s = mp.mpf(1) if mp.im(mt) <= 0 else min(mp.mpf(1), mp.im(mt) / 2)
    x0 = max(mp.mpf(0), mp.re(mt)) + 1
    res = []
    for j in range(l):
        f = lambda w: h_any(p, w, M)[j] * (w + tau) ** (-0.5)
        I1 = mp.quad(lambda y: f(1j * y) * 1j, [0, s / 8, s / 2, s])
        I2 = mp.quad(lambda x: f(x + 1j * s), [0, x0 / 2, x0])
        I3 = mp.quad(lambda y: f(x0 + 1j * y) * 1j, [s, s + 1, s + 4, mp.inf])
        res.append(kp * (I1 + I2 + I3))
    return mp.matrix(res)


def c(tau):
    return mp.exp(mp.pi * 1j / 4) * tau ** (-0.5)


def Psi_vec(p, tau):
    """(sum chi_j(n) Q^{n^2/24p}) with Q = e^{-2 pi i tau} (Im tau < 0)."""
    l = (p - 1) // 2
    base = mp.exp(-2j * mp.pi * tau / (24 * p))
    out = [mp.mpc(0)] * l
    for n in range(1, 400):
        if n % 2 == 0 or n % 3 == 0 or n % p == 0: continue
        t = base ** (n * n)
        for j in range(1, l + 1):
            cc = chi(p, j, n)
            if cc: out[j - 1] += cc * t
    return mp.matrix(out)


def law_err(p, Vfun, tau, M):
    V = Vfun(tau); Vi = Vfun(-1 / tau)
    rhs = c(tau) * ((-M) * Vi) + N_vec(p, tau, M)
    return mp.mnorm(V - rhs, 1) / mp.mnorm(V, 1)


# ---------- order 7 from the raw q-series ----------
def qp(a, q, n):
    r = mp.mpc(1)
    for k in range(n):
        r *= 1 - a * q ** k
    return r


def F7(q):
    F0 = mp.nsum(lambda n: q ** (n * n) / qp(q ** (n + 1), q, int(n)), [0, mp.inf])
    F1 = mp.nsum(lambda n: q ** (n * n) / qp(q ** n, q, int(n)), [1, mp.inf])
    F2 = mp.nsum(lambda n: q ** (n * n + n) / qp(q ** (n + 1), q, int(n) + 1), [0, mp.inf])
    return F0, F1, F2


def V7(tau):
    q = mp.exp(2j * mp.pi * tau)
    F0, F1, F2 = F7(q)
    e = lambda r: mp.exp(2j * mp.pi * tau * r)
    return mp.matrix([-e(-mp.mpf(1) / 168) * F0, -e(-mp.mpf(25) / 168) * F1, -e(-mp.mpf(121) / 168) * q * F2])


def V5(tau):
    q = mp.exp(2j * mp.pi * tau)
    c0 = mp.nsum(lambda n: q ** n / qp(q ** (n + 1), q, int(n)), [0, mp.inf])
    c1 = mp.nsum(lambda n: q ** n / qp(q ** (n + 1), q, int(n) + 1), [0, mp.inf])
    e = lambda r: mp.exp(2j * mp.pi * tau * r)
    return mp.matrix([-mp.mpf(2) / 3 * e(-mp.mpf(1) / 120) * (c0 - 2), -mp.mpf(2) / 3 * e(-mp.mpf(49) / 120) * q * c1])


# ---------- order 11 from Zagier's double sum ----------
def eta(tau):
    q = mp.exp(2j * mp.pi * tau)
    return mp.exp(2j * mp.pi * tau / 24) * mp.qp(q)


def V11(tau):
    """(M_{11,5}, M_{11,1}, M_{11,4}, M_{11,2}, M_{11,3})(tau)."""
    y = mp.im(tau)
    nmax = int(mp.sqrt(90 * 2904 / (2 * mp.pi * y))) + 5
    acc = {j: mp.mpc(0) for j in range(11)}
    base = mp.exp(2j * mp.pi * tau / 264)       # q^{1/264}
    for n in range(-nmax, nmax + 1):
        if leg12(n) == 0: continue
        m0 = 2 * abs(n) // 11 + 1
        for m in range(m0, m0 + 60):
            if leg_m4(m) == 0 or not (11 * m > 2 * abs(n)): continue
            ex = 33 * m * m - n * n               # 264*(m^2/8 - n^2/264)
            if ex * y * 2 * mp.pi / 264 > 95: break
            sg = 1 if n > 0 else -1
            acc[n % 11] += leg_m4(m) * leg12(n) * (m * sg - mp.mpf(n) / 6) * base ** ex
    e3 = eta(tau) ** 3
    return mp.matrix([acc[j] / e3 for j in (5, 1, 4, 2, 3)])


random.seed(287)
for p, Vf, name in ((5, V5, "order 5 (chi_0, chi_1; v53 normalisation)"), (7, V7, "order 7 (raw q-series)"), (11, V11, "order 11 (Zagier's double sum)")):
    M = Mmat(p)
    errs = [law_err(p, Vf, t, M) for t in (mp.mpc(0.15, 0.8), mp.mpc(-0.35, 0.95))]
    report(f"T333 hypothesis: S-law above the axis for {name}, two tau", max(errs) < 1e-25, f"rel err {float(max(errs)):.1e}")
    errs = [law_err(p, lambda t: Psi_vec(p, t), t, M) for t in (mp.mpc(0.2, -0.85), mp.mpc(-0.4, -0.9))]
    report(f"T333 (1): Psi^{{(p)}}(Q) solves the law below the axis, p = {p}, incl. Re tau < 0", max(errs) < 1e-25, f"rel err {float(max(errs)):.1e}")

# uniqueness mechanism: c(tau) c(-1/tau) = -1 below the axis (v38 Proposition X)
okc = all(abs(c(t) * c(-1 / t) + 1) < 1e-30 for t in (mp.mpc(0.2, -0.85), mp.mpc(-0.4, -0.9), mp.mpc(3, -0.1)))
report("c(tau)c(-1/tau) = -1 for Im tau < 0 (uniqueness step)", okc)

# ---------- 3. Lemma P407 exactly ----------
NP = 200
import flint
flint.ctx.cap = NP + 5   # fmpq_series arithmetic is capped at ctx.cap (default 10); without this the 'exact to q^N' checks only reach q^10


def S(c=None): return fmpq_series(c or [], prec=NP)


def mono(e, k=1):
    if e < 0 or e >= NP: return S()
    a = [0] * (e + 1); a[e] = k; return S(a)


ONE = mono(0)


def poch(a, step, n, sgn=1):
    r = ONE
    for k in range(n):
        e = a + k * step
        if e >= NP: break
        r = r * (ONE - mono(e, sgn))
    return r


def eq(a, b):
    return all(x == 0 for x in (a - b).coeffs())


def qb(n, k):
    if k < 0 or k > n: return S()
    num, den = ONE, ONE
    for i in range(k):
        num *= ONE - mono(n - i); den *= ONE - mono(i + 1)
    return num / den


okL = True
for Nn in range(0, 10):
    D = C0 = C1 = C2 = S()
    for k in range(-Nn - 2, Nn + 3):
        D += mono(6 * k * k + k) * qb(2 * Nn, Nn + 3 * k) - mono(6 * k * k + 5 * k + 1) * qb(2 * Nn, Nn + 3 * k + 1)
        C0 += mono(6 * k * k - 2 * k) * qb(2 * Nn, Nn + 3 * k) - mono(6 * k * k + 2 * k) * qb(2 * Nn, Nn + 3 * k + 1)
        C1 += mono(6 * k * k + k) * qb(2 * Nn + 1, Nn + 3 * k + 1) - mono(6 * k * k + 5 * k + 1) * qb(2 * Nn + 1, Nn + 3 * k + 2)
        C2 += mono(6 * k * k + 4 * k) * (qb(2 * Nn + 1, Nn + 3 * k + 1) - qb(2 * Nn + 1, Nn + 3 * k + 2))
    okL &= eq(D, ONE) and eq(C1, ONE) and eq(C2, mono(Nn)) and eq(C0, mono(Nn))
report("P407: D(N) = 1, C1(N) = 1, C2(N) = q^N, C0(N) = q^N for N <= 9 (to q^200)", okL)

# ---------- 4. Theorem 334 exactly ----------
qq = lambda n: poch(1, 1, n)


def Phi7(j):
    D = (6 * j - 7) ** 2
    r = S()
    for n in range(1, 1200):
        cc = chi(7, j, n)
        if cc and n * n >= D:
            assert (n * n - D) % 168 == 0
            r += mono((n * n - D) // 168, cc)
    return r


F0i = sum(((-1) ** n * mono(n * (n + 1) // 2) * qq(n) / qq(2 * n) for n in range(0, 22)), S())
F1i = sum(((-1) ** n * mono(n * (n - 1) // 2) / poch(n, 1, n) for n in range(1, 22)), S())
F2i = -mono(1) * sum(((-1) ** n * mono(n * (n + 1) // 2 + n) * qq(n) / qq(2 * n + 1) for n in range(0, 22)), S())
# F1(1/q): directly from (q^{-n};q^{-1})_n
report("T334: F0(1/q) = -Phi_1, F1(1/q) = -Phi_2, F2(1/q) = -q Phi_3 (to q^200)",
       eq(F0i, -Phi7(1)) and eq(F1i, -Phi7(2)) and eq(F2i, -mono(1) * Phi7(3)))

# the three Bailey pairs and the r-sums
a0 = lambda r: ONE if r == 0 else (mono(6 * (r // 3) ** 2 - 2 * (r // 3)) + mono(6 * (r // 3) ** 2 + 2 * (r // 3))) if r % 3 == 0 else \
    (-mono(6 * (r // 3) ** 2 + 2 * (r // 3)) if r % 3 == 1 else -mono(6 * ((r + 1) // 3) ** 2 - 2 * ((r + 1) // 3)))


def a1(r):
    m, s = divmod(r, 3)
    return [mono(6 * m * m + m), -mono(6 * m * m + 5 * m + 1) - mono(6 * m * m + 7 * m + 2), mono(6 * m * m + 11 * m + 5)][s]


def a2(r):
    m, s = divmod(r, 3)
    return [mono(6 * m * m + 4 * m), -mono(6 * m * m + 4 * m) - mono(6 * m * m + 8 * m + 2), mono(6 * m * m + 8 * m + 2)][s]


okbp = True
for n in range(0, 12):
    okbp &= eq(mono(n) / qq(2 * n), sum((a0(r) / (qq(n - r) * qq(n + r)) for r in range(n + 1)), S()))
    okbp &= eq((ONE - mono(1)) / qq(2 * n + 1), sum((a1(r) / (qq(n - r) * poch(2, 1, n + r)) for r in range(n + 1)), S()))
    okbp &= eq((ONE - mono(1)) * mono(n) / qq(2 * n + 1), sum((a2(r) / (qq(n - r) * poch(2, 1, n + r)) for r in range(n + 1)), S()))
report("T334: the three Bailey pairs (a = 1, q, q) from C0, C1, C2, n <= 11", okbp)
s0 = sum(((-1) ** r * mono(r * (r - 1) // 2) * (ONE - mono(r)) * a0(r) for r in range(1, 40)), S())
s1 = -sum(((-1) ** r * mono(r * (r + 1) // 2) * a1(r) for r in range(0, 40)), S())
s2 = -mono(1) * sum(((-1) ** r * mono(r * (r + 1) // 2) * a2(r) for r in range(0, 40)), S())
report("T334: Bailey r-sums equal the three F_i(1/q) (bookkeeping of the families)", eq(s0, F0i) and eq(s1, F1i) and eq(s2, F2i))

# ---------- Corollary 156: defining series at |q| > 1 against G^{(7)} ----------
mp.mp.dps = 35
worst = 0
for tau in (mp.mpc(0.25, -0.65), mp.mpc(-0.3, -0.75), mp.mpc(0.05, -0.4)):
    V = V7(tau); G = Psi_vec(7, tau)
    worst = max(worst, mp.mnorm(V - G, 1))
report("Cor 156: Ramanujan's series summed at |q| > 1 equal G^{(7)}(tau), three tau", worst < 1e-28, f"err {float(worst):.1e}")

print(f"\nALL {'PASS' if ok_all else 'FAIL'}  ({time.time() - T0:.1f} s)")
