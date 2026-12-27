"""Independent check of addendum v288 (Claude Opus 5.5, 27 Dec 2026).

Own code; nothing imported from psi_star/v288/verify_g2_census_outside.py.
Exact series with python-flint, numerics with mpmath (35 digits).
Zwegers' mu, theta and R are implemented from his general definitions (thesis,
Def. 1.1, 1.2 / Prop. 1.4 / Def. 1.6), not from the specialised forms of v288.
"""
import time
from flint import fmpq_series, fmpq
import mpmath as mp

T0 = time.time()
mp.mp.dps = 35
ok_all = True


def report(name, ok, info=""):
    global ok_all
    ok_all &= bool(ok)
    print(f"[{'PASS' if ok else 'FAIL'}] {name} {info}", flush=True)


def qp(a, q, n=None):
    if n is None:
        return mp.qp(a, q)
    r = mp.mpc(1)
    for k in range(n):
        r *= 1 - a * q ** k
    return r


def nsum0(f, start=0):
    return mp.nsum(f, [start, mp.inf])


# ---------------- defining series ----------------
def H(x, q):           # |q| < 1
    return nsum0(lambda n: q ** (n * (n - 1) / 2) * qp(-q, q, int(n)) / (qp(x * q, q, int(n)) * qp(q / x, q, int(n))))


def H_inv(x, q):       # H(x; 1/q), defining series summed AT 1/q (|1/q| > 1)
    Q = 1 / q
    return nsum0(lambda n: Q ** (n * (n - 1) / 2) * qp(-Q, Q, int(n)) / (qp(x * Q, Q, int(n)) * qp(Q / x, Q, int(n))))


def g21_at(x, Q):      # g_{2,1}(x; Q), any |Q| != 1, summed directly
    return nsum0(lambda n: qp(-Q, Q, int(n)) * Q ** ((n + 1) * n / 2) / (qp(x, Q, int(n) + 1) * qp(Q / x, Q, int(n) + 1)))


def O2_at(x, Q):
    return nsum0(lambda n: qp(-1, Q, int(n)) * Q ** ((n + 1) * n / 2) / (qp(x * Q, Q, int(n)) * qp(Q / x, Q, int(n))))


def g22_at(x, Q):
    return (1 + x) / (2 * x * (1 - x)) * O2_at(x, Q) - 1 / (2 * x)


def H2_at(x, Q):
    return (1 + x) ** 2 / (2 * x) * O2_at(x, Q) - (1 - x) ** 2 / (2 * x)


def H_at(x, Q):
    return nsum0(lambda n: Q ** (n * (n - 1) / 2) * qp(-Q, Q, int(n)) / (qp(x * Q, Q, int(n)) * qp(Q / x, Q, int(n))))


def g33_at(w, Q):
    return nsum0(lambda n: w ** (-n) * Q ** n / qp(w, Q, int(n) + 1))


def psi3(w, q):
    return nsum0(lambda n: (-1) ** (int(n) + 1) * w ** (2 * n + 1) * q ** (n * n))


def psi4(w, q):
    return nsum0(lambda n: w ** (3 * n - 2) * q ** ((3 * n * n - n) / 2) * (1 - w * q ** n), 1)


def leg12(n):
    r = n % 12
    return 1 if r in (1, 11) else -1 if r in (5, 7) else 0


def psi1(w, q):
    return -w - w ** 2 * mp.fsum(leg12(n) * w ** ((n - 1) / 2) * q ** ((n * n - 1) / 24) for n in range(1, 600) if leg12(n))


def S4(w, q):
    return qp(-q, q) / (qp(w * q, q) * qp(1 / w, q)) * psi4(w, q)


def prodP(x, q):       # (-q;q)_inf / (xq, q/x; q)_inf
    return qp(-q, q) / (qp(x * q, q) * qp(q / x, q))


# ---------------- 1. Lemma P408 and BFR (4.6), Theorem 335 (1) ----------------
pts = [(mp.mpc(0.7, 0.45), mp.mpc(0.31, 0.22)), (mp.mpc(-1.3, 0.6), mp.mpc(-0.25, 0.38)), (mp.exp(2j * mp.pi / 3), mp.mpf('0.42')),
       (-mp.exp(2j * mp.pi / 3), mp.mpc(0.2, -0.33))]
e = []
for x, q in pts:
    Hi = H_inv(x, q); Q = 1 / q
    e.append(abs(H_at(x, q) - H2_at(x, q)))                                        # inside equality (BFR 4.1)
    e.append(abs(Hi - ((1 - x * x) * g21_at(x, Q) + (1 - x) + x * prodP(x, q))))  # telescoping outside
    e.append(abs(H2_at(x, Q) - Hi - prodP(x, q)))
    e.append(abs(g22_at(x, Q) - g21_at(x, Q) - qp(-q, q) / (qp(x, q) * qp(q / x, q))))
    e.append(abs(g21_at(x, Q) - (-psi3(x, q) / x ** 2 - 1 / x + S4(x, q))))         # BFR (4.6) as quoted
    e.append(abs(Hi - ((1 - 1 / x) + (1 - x ** -2) * psi3(x, q) + prodP(x, q) * (x - x * (1 + x) * psi4(x, q)))))
report("P408 (1), (2) [3 identities], BFR (4.6) as quoted, T335 (1): at 4 (x, q), incl. x = omega, -omega", max(e) < 1e-28,
       f"max err {float(max(e)):.1e}")

# ---------------- 2. Theorem 335 (2), (3) exactly ----------------
NP = 220
import flint
flint.ctx.cap = NP + 5   # fmpq_series arithmetic is capped at ctx.cap (default 10); without this the 'exact to q^N' checks only reach q^10


def S(c=None): return fmpq_series(c or [], prec=NP)


def mono(k, c=1):
    if k < 0 or k >= NP: return S()
    a = [0] * (k + 1); a[k] = c; return S(a)


ONE = mono(0)


def poch(a, step, n, sg=1):     # prod_{k<n} (1 - sg q^{a+k step})
    r = ONE
    for k in range(n):
        ex = a + k * step
        if ex >= NP: break
        r = r * (ONE - mono(ex, sg))
    return r


def eq(a, b): return all(c == 0 for c in (a - b).coeffs())


def leg3(n): return [0, 1, -1][n % 3]


F = sum((mono(n * n, (-1) ** n * leg3(n)) for n in range(1, 16)), S())
Psi3 = sum((mono((m * m - 1) // 24, leg3(m) * (1 if m % 3 else 0) * (1 if m % 2 else 0) * (-1 if m % 3 == 2 else 1) * (-1 if m % 3 == 2 else 1))
            for m in range(1, 200) if m % 6 in (1, 5)), S())
# (-3/m) = +1 for m = 1 mod 3, -1 for m = 2 mod 3
Psi3 = sum((mono((m * m - 1) // 24, 1 if m % 3 == 1 else -1) for m in range(1, 200) if m % 6 in (1, 5)), S())
Psi4 = sum((mono((m * m - 1) // 24, 1 if m % 4 == 1 else -1) for m in range(1, 200) if m % 6 in (1, 5)), S())
P3 = ONE - sum((mono((3 * n * n - n) // 2) * (ONE - mono(n)) for n in range(1, 14)), S())
P4 = ONE - sum((mono((3 * n * n - n) // 2, (-1) ** n) * (ONE - mono(n)) for n in range(1, 14)), S())
report("Psi_3, Psi_4: character forms = pentagonal tails (to q^220)", eq(Psi3, P3) and eq(Psi4, P4))
C1inv = sum((mono(n) * poch(1, 1, n, -1) ** 2 / poch(3, 3, n, -1) for n in range(0, NP)), S())
C2inv = sum((mono(n) * poch(2, 2, n) / poch(3, 3, n) for n in range(0, NP)), S())
pr1 = poch(1, 1, NP, -1) ** 2 / poch(3, 3, NP, -1)
pr2 = poch(2, 2, NP) / poch(3, 3, NP)
h = fmpq(1, 2)
okC1 = eq(C1inv, h * ONE + 3 * h * F + h * pr1 * (3 * Psi4 - 2 * ONE))
okC2 = eq(C2inv, 3 * h * ONE - 3 * h * F - h * pr2 * (2 * ONE - Psi3))
report("T335 (2): C1(1/q), C2(1/q) closed forms (defining series at 1/q, exact to q^220)", okC1 and okC2)
# companions inside equal C1, C2; outside shift by the products
C1 = sum((mono(n * (n - 1) // 2) * poch(1, 1, n, -1) ** 2 / poch(3, 3, n, -1) for n in range(0, 22)), S())
C2 = sum((mono(n * (n - 1) // 2) * poch(2, 2, n) / poch(3, 3, n) for n in range(0, 22)), S())
C1c = 2 * ONE + 3 * sum((mono(n * (n + 1) // 2) * poch(1, 1, n - 1, -1) * poch(1, 1, n, -1) / poch(3, 3, n, -1) for n in range(1, 22)), S())
C2c = 2 * ONE + sum((mono(n * (n + 1) // 2) * poch(2, 2, n - 1) * (ONE - mono(n)) / poch(3, 3, n) for n in range(1, 22)), S())
# companions at 1/q: from O_2(x;1/q) = sum q^n (-1;q)_n/(xq,q/x;q)_n with the same x-prefactors
O2m = sum((mono(n) * (2 * poch(1, 1, n - 1, -1) if n else ONE) * poch(1, 1, n, -1) / poch(3, 3, n, -1) for n in range(0, NP)), S())   # x = -omega
O2p = sum((mono(n) * (2 * poch(1, 1, n - 1, -1) if n else ONE) * poch(1, 1, n) / poch(3, 3, n) for n in range(0, NP)), S())        # x = omega
C1c_inv = 3 * h * O2m + h * ONE
C2c_inv = h * O2p + 3 * h * ONE
report("T335 (2): companions = C1, C2 inside; at 1/q they shift by the two products",
       eq(C1c, C1) and eq(C2c, C2) and eq(C1c_inv, C1inv + pr1) and eq(C2c_inv, C2inv + pr2))
th4 = lambda k: sum((mono(k * n * n, 2 * (-1) ** n) for n in range(1, 16)), ONE)
lhs = h * (3 * th4(9) - th4(1))
pent = sum((mono((3 * n * n - n) // 2) for n in range(-14, 15)), S())
r2 = pr2 * pent; r3 = pr1 * poch(1, 1, NP)
r4 = poch(2, 2, NP) * poch(1, 3, NP, -1) * poch(2, 3, NP, -1)
report("T335 (3): cubic theta identity, all four forms (exact to q^220)", eq(lhs, r2) and eq(r2, r3) and eq(r3, r4))
# numerical: C1(1/q), C2(1/q) summed at |q|>1 for complex q
q = mp.mpc(0.3, 0.25); Q = 1 / q
c1d = nsum0(lambda n: Q ** (n * (n - 1) / 2) * qp(-Q, Q, int(n)) ** 2 / qp(-Q ** 3, Q ** 3, int(n)))
Fn = mp.fsum((-1) ** n * leg3(n) * q ** (n * n) for n in range(1, 60))
P4n = mp.fsum((1 if m % 4 == 1 else -1) * q ** ((m * m - 1) / 24) for m in range(1, 600) if m % 6 in (1, 5))
v = 0.5 + 1.5 * Fn + 0.5 * qp(-q, q) ** 2 / qp(-q ** 3, q ** 3) * (3 * P4n - 2)
report("T335 (2) numerically: C1's defining series summed at |q| > 1 (complex q)", abs(c1d - v) < 1e-28, f"err {float(abs(c1d-v)):.1e}")

# ---------------- 3. Lemma P409 ----------------
q = mp.mpc(0.21, 0.33); tau = mp.log(q) / (2j * mp.pi)
e = []
for x in (mp.mpc(0.8, 0.5), mp.mpc(-1.4, 0.3)):
    A = qp(-q, q) / qp(q, q) * mp.nsum(lambda n: (-1) ** int(n) * q ** (n * n + n) / (1 - x * q ** n), [-mp.inf, mp.inf])
    e.append(abs(g21_at(x, q) - A))
    e.append(abs(H_at(x, q) + H_at(-x, q) - 2 - 2 * qp(-q, q) / qp(q, q) * qp(q ** 2, q ** 2) ** 2 / (qp(x * x * q * q, q * q) * qp(q * q / (x * x), q * q))))
report("P409 (1) McIntosh's Appell-Lerch form, (2) the modular sum, at two x", max(e) < 1e-28, f"max err {float(max(e)):.1e}")
Csum = 2 * ONE + 2 * poch(1, 1, NP, -1) * poch(2, 2, NP) ** 3 / (poch(1, 1, NP) * poch(6, 6, NP))
report("P409 (2): C1 + C2 = 2 + 2(-q)(q^2)^3/((q)(q^6)) (exact to q^220)", eq(C1 + C2, Csum))


def zth(v, t):     # Zwegers' vartheta(v; tau)
    return mp.nsum(lambda m: mp.exp(mp.pi * 1j * (m + 0.5) ** 2 * t + 2j * mp.pi * (m + 0.5) * (v + 0.5)), [-mp.inf, mp.inf])


def zmu(u, v, t):
    qq = mp.exp(2j * mp.pi * t)
    s = mp.nsum(lambda n: (-1) ** int(n) * qq ** (n * (n + 1) / 2) * mp.exp(2j * mp.pi * n * v) / (1 - mp.exp(2j * mp.pi * u) * qq ** n), [-mp.inf, mp.inf])
    return mp.exp(mp.pi * 1j * u) / zth(v, t) * s


def zR(z, t):      # Zwegers R(z; tau), Def. 1.6 with E(x) = 2 int_0^x e^{-pi u^2} du
    y = mp.im(t); a = mp.im(z) / y
    E = lambda w: mp.erf(mp.sqrt(mp.pi) * w)
    tot = 0
    for k in range(-60, 60):
        nu = k + mp.mpf(1) / 2
        xx = (nu + a) * mp.sqrt(2 * y)
        dif = mp.erfc(mp.sqrt(mp.pi) * xx) if nu > 0 else -mp.erfc(-mp.sqrt(mp.pi) * xx)   # sgn(nu) - E(xx), no cancellation
        tot += dif * (-1) ** k * mp.exp(-mp.pi * 1j * nu ** 2 * t - 2j * mp.pi * nu * z)
    return tot


w = mp.exp(2j * mp.pi / 3)
D = H_at(-w, q) - H_at(w, q)
q14 = mp.exp(-2j * mp.pi * tau / 4)
mu_rep = 2j * q14 * (zmu(mp.mpf(2) / 3, tau, 2 * tau) - zmu(mp.mpf(1) / 3, tau, 2 * tau))
report("P409 (3): C1 - C2 = 2i q^{-1/4}(mu(2/3,tau;2tau) - mu(1/3,tau;2tau)) with Zwegers' mu", abs(D - mu_rep) < 1e-28, f"err {float(abs(D-mu_rep)):.1e}")
y = mp.im(tau)
RD_z = 2j * q14 * (1j / 2) * (zR(mp.mpf(2) / 3 - tau, 2 * tau) - zR(mp.mpf(1) / 3 - tau, 2 * tau))
leg = lambda n: (-1) ** n * leg3(n)
RD_erfc = 1 - 3 * mp.fsum(leg(n) * mp.erfc(2 * n * mp.sqrt(mp.pi * y)) * mp.exp(-2j * mp.pi * n * n * tau) for n in range(1, 60))
gz = lambda z: mp.fsum(leg(n) * n * mp.exp(2j * mp.pi * n * n * z) for n in range(1, 80))
eich = 1 - 3 * mp.sqrt(2) * mp.quad(lambda s: gz(-mp.conj(tau) + 1j * s) / mp.sqrt(2 * y + s), [0, 1, mp.inf])
report("P409 (3): R_D from Zwegers' R = erfc form = Eichler-integral form", abs(RD_z - RD_erfc) < 1e-28 and abs(RD_erfc - eich) < 1e-25,
       f"errs {float(abs(RD_z-RD_erfc)):.1e}, {float(abs(RD_erfc-eich)):.1e}")

# ---------------- 4. Theorem 336 ----------------
e = []
for x in (mp.exp(0.7j), mp.exp(2.3j), -w, w):
    for q in (mp.mpc(0.3, 0.2), mp.mpc(-0.35, 0.1)):
        Q = 1 / q
        fac_in = -1 / x + (1 + x) / x ** 2 * g33_at(-1 / x, q)
        Hs_in = H_at(x, q) + (H2_at(x, q) - H_at(x, q)) * fac_in
        fac_out = -1 / x + (1 + x) / x ** 2 * g33_at(-1 / x, Q)
        Hs_out = H_at(x, Q) + (H2_at(x, Q) - H_at(x, Q)) * fac_out
        e.append(abs(Hs_in - H_at(x, q)))
        e.append(abs(Hs_out - ((1 - 1 / x) + (1 - x ** -2) * psi3(x, q))))
report("T336 (1): H* = H inside, = (1-1/x) + (1-x^-2) psi_3 outside (direct sums at |q|>1), 4 x on |x| = 1, 2 q", max(e) < 1e-27,
       f"max err {float(max(e)):.1e}")


def C1s_at(Q):
    c = H_at(-w, Q); cc = H2_at(-w, Q)
    return c + (cc - c) * (-0.5 + 1j * mp.sqrt(3) / 2 * (g33_at(w ** 2, Q) - g33_at(w, Q)))


def C2s_at(Q):
    c = H_at(w, Q); cc = H2_at(w, Q)
    return c + (cc - c) * (0.5 - 0.5 * (g33_at(-w ** 2, Q) + g33_at(-w, Q)))


e = []
for q in (mp.mpf('0.4'), mp.mpc(0.25, 0.3)):
    Fq = mp.fsum(leg(n) * q ** (n * n) for n in range(1, 60))
    e += [abs(C1s_at(q) - H_at(-w, q)), abs(C2s_at(q) - H_at(w, q)), abs(C1s_at(1 / q) - (0.5 + 1.5 * Fq)), abs(C2s_at(1 / q) - (1.5 - 1.5 * Fq))]
report("T336 (2): C1*, C2* inside = C1, C2; outside = 1/2 + 3/2 F, 3/2 - 3/2 F (real and complex q)", max(e) < 1e-27, f"max err {float(max(e)):.1e}")

# ---------------- 5. Corollary 157 numerically ----------------
mp.mp.dps = 30


def bern_series(chi_vals, period, t, K, sgn):
    # sum_k L(-2k, chi) (sgn t)^k / k!, L(-m, chi) = -period^m/(m+1) sum_a chi(a) B_{m+1}(a/period)
    s = 0
    for k in range(K):
        m = 2 * k
        L = -mp.mpf(period) ** m / (m + 1) * mp.fsum(chi_vals[a] * mp.bernpoly(m + 1, mp.mpf(a) / period) for a in range(1, period + 1))
        s += L * (sgn * t) ** k / mp.factorial(k)
    return s


chi6 = {a: (-1) ** a * leg3(a) for a in range(1, 7)}
chi3 = {a: leg3(a) for a in range(1, 4)}
Lv6 = [-mp.mpf(6) ** (2 * k) / (2 * k + 1) * mp.fsum(chi6[a] * mp.bernpoly(2 * k + 1, mp.mpf(a) / 6) for a in range(1, 7)) for k in range(4)]
Lv3 = [-mp.mpf(3) ** (2 * k) / (2 * k + 1) * mp.fsum(chi3[a] * mp.bernpoly(2 * k + 1, mp.mpf(a) / 3) for a in range(1, 4)) for k in range(4)]
report("L(-2k, chi_6) = -1, 2, -22, 602 and L(-2k, chi_3) = 1/3, -2/9, 2/3, -14/3 as printed",
       [int(mp.nint(v)) for v in Lv6] == [-1, 2, -22, 602] and all(abs(a - b) < 1e-20 for a, b in zip(Lv3, [mp.mpf(1) / 3, -mp.mpf(2) / 9, mp.mpf(2) / 3, -mp.mpf(14) / 3])))


def Hreal(x, q):  # H at real q, |q|<1 or >1, direct
    return H_at(x, q)


errs = {}
for t in (mp.mpf('0.01'), mp.mpf('0.005')):
    qi, qo = mp.exp(-t), mp.exp(t)
    errs[t] = (abs(Hreal(w, qi).real - (1.5 - 1.5 * bern_series(chi6, 6, t, 6, +1))),
               abs(Hreal(w, qo).real - (1.5 - 1.5 * bern_series(chi6, 6, t, 6, -1))))
r_in = errs[mp.mpf('0.01')][0] / errs[mp.mpf('0.005')][0]; r_out = errs[mp.mpf('0.01')][1] / errs[mp.mpf('0.005')][1]
report("Cor 157 (1): C2(e^{-t}), C2(e^{+t}) minus the 6-term expansions scale like t^6 (ratio ~64 from t = 0.01 to 0.005)",
       40 < r_in < 90 and 40 < r_out < 90 and errs[mp.mpf('0.005')][0] < 2e-8,
       f"errs at 0.005: {float(errs[mp.mpf('0.005')][0]):.1e}, {float(errs[mp.mpf('0.005')][1]):.1e}; ratios {float(r_in):.0f}, {float(r_out):.0f}")
t = mp.mpf('0.01')
qi, qo = mp.exp(-t), mp.exp(t)
c1i = Hreal(-w, -qi).real; c1o = Hreal(-w, -qo).real
c2mi = Hreal(w, -qi).real
e3 = abs(c1i - (0.5 + 1.5 * bern_series(chi3, 3, t, 6, +1)))
e4 = abs(c1o - (0.5 + 1.5 * bern_series(chi3, 3, t, 6, -1)))
e5 = abs(c2mi - (2 - c1i))
report("Cor 157 (2): C1(-e^{-t}), C1(-e^{+t}) against the expansions; C2 = 2 - C1 at -e^{-t} up to exp. small", e3 < 1e-9 and e4 < 1e-9 and e5 < 1e-10,
       f"errs {float(e3):.1e}, {float(e4):.1e}, {float(e5):.1e}")
rat = []
for t in (mp.mpf('0.04'), mp.mpf('0.02')):
    qi, qo = mp.exp(-t), mp.exp(t)
    r1 = Hreal(-w, qi).real / (mp.sqrt(3 * mp.pi / t) * mp.exp(mp.pi ** 2 / (36 * t)))
    r2 = Hreal(-w, qo).real / (mp.exp(5 * mp.pi ** 2 / (36 * t)) / (2 * mp.sqrt(2)))
    r3 = H2_at(-w, qo).real / (3 * mp.exp(5 * mp.pi ** 2 / (36 * t)) / (2 * mp.sqrt(2)))
    r4 = C1s_at(qo).real
    rat.append((t, r1, r2, r3, r4))
for t, r1, r2, r3, r4 in rat:
    print(f"   t={float(t)}: C1 inside ratio {float(r1):.8f}, C1 outside ratio {float(r2):.5f}, C1^(2) outside ratio {float(r3):.5f}, C1*(e^t) {float(r4):.5f}")
ok3 = abs(rat[1][1] - 1) < 1e-5 and abs(rat[1][2] - 1) < 0.03 and abs(rat[1][3] - 1) < 0.03 and abs(rat[1][4] + 1) < 0.1 \
    and abs(rat[1][2] - 1) < abs(rat[0][2] - 1) and abs(rat[1][4] + 1) < abs(rat[0][4] + 1)
report("Cor 157 (3): the growth of C1 at q -> 1 inside and outside, the companion's factor 3, C1*(e^t) -> -1", ok3)


# Cor 157 (2): the exponents of the two outside product prefactors at q = -e^{-t}
def Pm(a, qq, N=100000):
    r = mp.mpf(1); xx = a
    for k in range(N):
        r *= 1 - xx; xx *= qq
        if abs(xx) < mp.mpf(10) ** -32: break
    return r


ex = []
for t in (mp.mpf('0.02'), mp.mpf('0.01'), mp.mpf('0.005')):
    qq = -mp.exp(-t)
    p1 = Pm(-qq, qq) ** 2 / Pm(-qq ** 3, qq ** 3)
    p2 = Pm(qq * qq, qq * qq) / Pm(qq ** 3, qq ** 3)
    ex.append((float(t), float(-t * mp.log(abs(p1))), float(-t * mp.log(abs(p2)))))
print("   -t log|prefactor| at q = -e^{-t} (C1, C2):", ex, " 5pi^2/72 =", float(5 * mp.pi ** 2 / 72), " pi^2/9 =", float(mp.pi ** 2 / 9))
report("Cor 157 (2): C1's outside prefactor decays like e^{-5pi^2/(72t)} as stated", abs(ex[-1][1] - 5 * mp.pi ** 2 / 72) < 0.01)
report("Cor 157 (2): C2's outside prefactor decays like e^{-5pi^2/(72t)}, NOT e^{-pi^2/(9t)} as printed (correction)",
       abs(ex[-1][2] - 5 * mp.pi ** 2 / 72) < 0.01 and abs(ex[-1][2] - mp.pi ** 2 / 9) > 0.3)

print(f"\nALL {'PASS' if ok_all else 'FAIL'}  ({time.time() - T0:.1f} s)")
