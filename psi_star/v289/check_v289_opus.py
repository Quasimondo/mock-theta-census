"""Independent check of addendum v289 (Claude Opus 5.5, 27 Dec 2026).

Own code; nothing imported from psi_star/v289/verify_cohen_sigma_all_roots.py.
T(n) from the q-series of sigma and sigma* (python-flint, exact); u(it), u_x(it)
from the K_0 series; the Fricke law of u is TESTED here before it is used to
evaluate u near t = 0.
"""
import time
from flint import fmpq_series, fmpz
import mpmath as mp

T0 = time.time()
mp.mp.dps = 40
ok_all = True


def report(name, ok, info=""):
    global ok_all
    ok_all &= bool(ok)
    print(f"[{'PASS' if ok else 'FAIL'}] {name} {info}", flush=True)


# ---------------- T(n) ----------------
NP = 140
import flint
flint.ctx.cap = NP + 5   # fmpq_series arithmetic is capped at ctx.cap (default 10); without this the 'exact to q^N' checks only reach q^10
def S(c=None): return fmpq_series(c or [], prec=NP)
def mono(k, c=1):
    if k < 0 or k >= NP: return S()
    a = [0] * (k + 1); a[k] = c; return S(a)
ONE = mono(0)
def poch(a, step, n, sg=1):
    r = ONE
    for k in range(n):
        ex = a + k * step
        if ex >= NP: break
        r = r * (ONE - mono(ex, sg))
    return r
sig = sum((mono(n * (n + 1) // 2) / poch(1, 1, n, -1) for n in range(0, 20)), S())
sig2 = ONE + sum(((-1) ** n * mono(n + 1) * poch(1, 1, n) for n in range(0, NP)), S())
sigs = 2 * sum(((-1) ** n * mono(n * n) / poch(1, 2, n) for n in range(1, 14)), S())
sigs2 = -2 * sum((mono(n + 1) * poch(2, 2, n) for n in range(0, NP)), S())
report("Notation: both forms of sigma and of sigma* agree (to q^140)", all(c == 0 for c in (sig - sig2).coeffs()) and all(c == 0 for c in (sigs - sigs2).coeffs()))
a = [int(c) for c in sig.coeffs()] + [0] * NP
b = [int(c) for c in sigs.coeffs()] + [0] * NP
T = {}
for k in range(NP):
    if a[k]: T[24 * k + 1] = a[k]
    if k >= 1 and b[k]: T[1 - 24 * k] = b[k]
report("T(1) = 1 and T(n) = 0 for 1 < |n| < 23 (used for the O(23^-m) claims)", T.get(1) == 1 and all(T.get(n, 0) == 0 for n in range(-22, 23) if n != 1))
nmax_T = 24 * (NP - 1)


_UC = {}
def u_ser(t):        # u(it) and u_x(it)/i, direct K_0 series (memoised: mp.quad reuses its nodes)
    key = (mp.mp.dps, t)
    if key in _UC: return _UC[key]
    s0 = s1 = mp.mpf(0)
    for n, c in T.items():
        al = mp.pi * abs(n) * t / 12
        if al > 2.4 * mp.mp.dps + 10: continue
        k = mp.besselk(0, al)
        s0 += c * k; s1 += c * (mp.pi * n / 12) * k
    _UC[key] = (mp.sqrt(t) * s0, mp.sqrt(t) * s1)
    return _UC[key]


# Fricke law of u on the imaginary axis, tested where both sides converge
e = 0
for t in (mp.mpf('0.5'), mp.mpf('0.62'), mp.mpf('0.9')):
    u1, ux1 = u_ser(t); u2, ux2 = u_ser(1 / (2 * t))
    e = max(e, abs(u1 - u2), abs(ux1 - ux2 / (2 * t * t)))
report("Fricke law tested: u(it) = u(i/(2t)), u_x(it)/i = u_x(i/(2t))/(i 2t^2), t = 0.5, 0.62, 0.9", e < 1e-25, f"max err {float(e):.1e}")

t0 = 1 / mp.sqrt(2)
def u_ax(t):
    if t >= t0: return u_ser(t)
    u2, ux2 = u_ser(1 / (2 * t))
    return u2, ux2 / (2 * t * t)


# ---------------- f ----------------
def sigma_H(q):
    return mp.nsum(lambda n: q ** (n * (n + 1) / 2) / mp.qp(-q, q, int(n)), [0, mp.inf])


def sigmas(q):
    return 2 * mp.nsum(lambda n: (-1) ** int(n) * q ** (n * n) / mp.qp(q, q * q, int(n)), [1, mp.inf])


def sigma_root(z):   # z = e(x), root of unity of order m: 2 sum_{n<m} (-1)^n (z;z)_n
    m = None
    for d in range(1, 5000):
        if abs(z ** d - 1) < mp.mpf(10) ** (-mp.mp.dps + 8): m = d; break
    s = 0; p = mp.mpc(1)
    for n in range(m):
        s += (-1) ** n * p; p *= 1 - z ** (n + 1)
    return 2 * s


def f(z):
    if isinstance(z, mp.mpf) or (isinstance(z, mp.mpc) and mp.im(z) == 0):
        x = mp.re(z)
        return mp.exp(2j * mp.pi * x / 24) * sigma_root(mp.exp(2j * mp.pi * x))
    q = mp.exp(2j * mp.pi * z)
    if mp.im(z) > 0:
        return mp.exp(2j * mp.pi * z / 24) * sigma_H(q)
    return -mp.exp(2j * mp.pi * z / 24) * sigmas(1 / q)


def f_fourier(z):    # the T(n) Fourier forms, as in the notation
    if mp.im(z) > 0:
        return mp.fsum(c * mp.exp(mp.pi * 1j * n * z / 12) for n, c in T.items() if n > 0)
    return -mp.fsum(c * mp.exp(mp.pi * 1j * n * z / 12) for n, c in T.items() if n < 0)


e = max(abs(f(z) - f_fourier(z)) for z in (mp.mpc(0.3, 0.8), mp.mpc(-0.2, -0.9)))
report("f on H and H_- equals the T(n) Fourier series", e < 1e-30, f"err {float(e):.1e}")


def HW2(z):
    def integrand(t):
        uu, uxi = u_ax(t)
        sq = mp.sqrt(z * z + t * t)
        return mp.sqrt(t) / sq * uxi - 1j * z * mp.sqrt(t) / sq ** 3 * uu
    return mp.sqrt(2) * z / mp.pi * mp.quad(integrand, [0, mp.mpf(1) / 8, mp.mpf(1) / 2, t0, 1, 2, 6, mp.inf])


# ---------------- Lemma P410 (2), (3) ----------------
mp.mp.dps = 25
e = []
for z in (mp.mpc(0.4, 0.7), mp.mpc(1.1, 0.6), mp.mpc(0.9, -0.5), mp.mpc(0.35, -1.2)):
    lhs = f(-1 / (2 * z)) + mp.sqrt(2) * z * f(-z)
    e.append(abs(lhs - HW2(z)) / max(1, abs(lhs)))
report("P410 (2): f(-1/2z) + sqrt2 z f(-z) = H_W2(z) at 2 points in H and 2 in H_- (Re z > 0)", max(e) < 1e-17, f"max rel err {float(max(e)):.1e}")
e = []
for (p, q) in ((1, 1), (3, 2), (1, 3), (5, 2), (7, 4), (2, 5), (9, 7), (5, 6), (11, 3), (13, 10)):
    x = mp.mpf(p) / q
    lhs = f(-1 / (2 * x)) + mp.sqrt(2) * x * mp.conj(f(x))
    e.append(abs(lhs - HW2(mp.mpc(x, 0))) / max(1, abs(lhs)))
report("P410 (3): the identity at 10 positive rationals (both parities, h = 1..7 in x = N/2h)", max(e) < 1e-17, f"max rel err {float(max(e)):.1e}")

# ---------------- Lemma P411 ----------------
mp.mp.dps = 25
# fhat coefficients exactly
NT = 18
from fractions import Fraction as Fr
import sympy as sp
tt = sp.symbols('t')
def sigma_hat_coeffs(M):
    # 2 sum (-1)^n (e^{-t};e^{-t})_n; (e^{-t};e^{-t})_n = O(t^n)
    tot = 0
    p = sp.Integer(1)
    for n in range(0, M + 1):
        tot += 2 * (-1) ** n * p
        p = sp.expand(sp.series(p * (1 - sp.exp(-(n + 1) * tt)), tt, 0, M + 1).removeO())
    s = sp.series(tot, tt, 0, M + 1).removeO()
    return [sp.Rational(s.coeff(tt, k)) for k in range(M + 1)]
sh = sigma_hat_coeffs(NT)
fh_ser = sp.series(sp.exp(-tt / 24) * sum(c * tt ** k for k, c in enumerate(sh)), tt, 0, NT + 1).removeO()
fh = [sp.Rational(fh_ser.coeff(tt, k)) for k in range(NT + 1)]
report("sigma-hat, f-hat leading coefficients as printed",
       sh[:6] == [2, -2, 5, sp.Rational(-55, 3), sp.Rational(1073, 12), sp.Rational(-32671, 60)] and
       fh[:4] == [2, sp.Rational(-25, 12), sp.Rational(2929, 576), sp.Rational(-769033, 41472)])

e = []
for m in range(0, 7):
    k, par = divmod(m, 2)
    if par == 0:
        I = mp.quad(lambda t: t ** (2 * k + mp.mpf(1) / 2) * u_ax(t)[1], [0, mp.mpf(1) / 8, mp.mpf(1) / 2, t0, 1, 2, 6, mp.inf])
        A = mp.sqrt(2) / mp.pi * mp.binomial(-mp.mpf(1) / 2, k) * I
    else:
        I = mp.quad(lambda t: t ** (2 * k + mp.mpf(1) / 2) * u_ax(t)[0], [0, mp.mpf(1) / 8, mp.mpf(1) / 2, t0, 1, 2, 6, mp.inf])
        A = -mp.sqrt(2) / mp.pi * mp.binomial(-mp.mpf(3) / 2, k) * I
    want = (-1) ** k * mp.pi ** m * mp.mpf(fh[m].p) / fh[m].q
    e.append(abs(A / want - 1))
report("P411: moments A_m = (-1)^k pi^m fhat_m, m = 0..6, from u(it) by quadrature", max(e) < 1e-15, f"max rel err {float(max(e)):.1e}")

# L-values: L_odd(2k+1), L_even(2k+2) from the direct Dirichlet series (k >= 1), against the closed form
e = []
for k in range(1, 4):
    Lodd = mp.fsum((1 if n > 0 else -1) * c / mp.mpf(abs(n)) ** (2 * k + 1) for n, c in T.items())
    Lev = mp.fsum(c / mp.mpf(abs(n)) ** (2 * k + 2) for n, c in T.items())
    co = mp.pi ** (4 * k + 2) / (mp.sqrt(2) * mp.mpf(12) ** (2 * k + 1) * mp.factorial(2 * k)) * mp.mpf(fh[2 * k].p) / fh[2 * k].q
    ce = -mp.pi ** (4 * k + 4) / (mp.sqrt(2) * mp.mpf(12) ** (2 * k + 2) * mp.factorial(2 * k + 1)) * mp.mpf(fh[2 * k + 1].p) / fh[2 * k + 1].q
    e += [abs(Lodd - co), abs(Lev - ce)]
report("P411 (3): L_odd(3,5,7), L_even(4,6,8) from the truncated Dirichlet series (|n| < 3336) vs the closed forms", max(e) < 1e-8, f"max err {float(max(e)):.1e}")
# k = 0: L_even(2) converges absolutely? sum |T(n)|/n^2 yes; L_odd(1) = pi^2/(6 sqrt2) only via continuation
ce0 = -mp.pi ** 4 / (mp.sqrt(2) * 144) * mp.mpf(fh[1].p) / fh[1].q
Lev2 = mp.fsum(c / mp.mpf(abs(n)) ** 2 for n, c in T.items())
co0 = mp.pi ** 2 / (mp.sqrt(2) * 12) * 2
report("P411 (3) at k = 0: L_odd(1) = pi^2/(6 sqrt2) is the closed form with fhat_0 = 2; L_even(2) truncated agrees to 1e-3",
       abs(co0 - mp.pi ** 2 / (6 * mp.sqrt(2))) < 1e-25 and abs(Lev2 - ce0) < 1e-3, f"|diff L_even(2)| {float(abs(Lev2-ce0)):.1e}")
# large-order law
for m in (12, 16):
    r = mp.mpf(fh[m].p) / fh[m].q / ((-1) ** m * mp.sqrt(2) * mp.factorial(m) * (12 / mp.pi ** 2) ** (m + 1)) - 1
    print(f"   fhat_{m} / (law) - 1 = {float(r):.3e}   (23^-m = {float(mp.mpf(23) ** -m):.3e})")
report("P411 (3): fhat_m ~ (-1)^m sqrt2 m! (12/pi^2)^{m+1} with relative error ~ 23^-m (m = 16)",
       abs(mp.mpf(fh[16].p) / fh[16].q / (mp.sqrt(2) * mp.factorial(16) * (12 / mp.pi ** 2) ** 17) - 1) < 5 * mp.mpf(23) ** -16)

# Gevrey-1 bound of P411 (2)
def LabsT(s): return mp.fsum(abs(c) / mp.mpf(abs(n)) ** s for n, c in T.items())
ok = True
for x in (mp.mpf(8), mp.mpf(30)):
    Hx = HW2(mp.mpc(x, 0))
    for K in (1, 2, 3):
        approx = mp.fsum(mp.mpf(fh[m].p) / fh[m].q * (mp.pi * 1j / x) ** m for m in range(2 * K))
        bound = mp.sqrt(2) * mp.factorial(2 * K) * (12 / (mp.pi * x)) ** (2 * K) * 12 / mp.pi ** 2 * (LabsT(2 * K + 1) + 12 * (2 * K + 1) / (mp.pi * x) * LabsT(2 * K + 2))
        ok &= abs(Hx - approx) <= bound
        if x == 30 and K == 1: rat = abs(Hx - approx) / bound
report("P411 (2): the explicit Gevrey-1 bound holds at x = 8, 30 for K = 1, 2, 3", ok, f"(ratio {float(rat):.3f} at x = 30, K = 1)")

# ---------------- Theorem 337 against Cohen's terminating sum ----------------
mp.mp.dps = 60
def sig_exact(h, N):
    z = mp.exp(-2j * mp.pi * h / N)
    s = 0; p = mp.mpc(1)
    for n in range(N):
        s += (-1) ** n * p; p *= 1 - z ** (n + 1)
    return 2 * s
def sigma_hat(tau, J): return mp.fsum(mp.mpf(sh[m].p) / sh[m].q * tau ** m for m in range(J))
ok = True; info = []
for (h, N) in ((1, 400), (1, 401), (2, 401), (3, 400), (3, 401), (5, 402), (7, 403), (4, 401)):
    q_, r = divmod(N, 2 * h)
    main = -N / (h * mp.sqrt(2)) * mp.conj(f(mp.mpf(r) / (2 * h))) * mp.exp(2j * mp.pi * (-(N - r) / mp.mpf(48 * h) + h / mp.mpf(24 * N)))
    tau = 2j * mp.pi * h / N
    ex = sig_exact(h, N)
    rem = [abs(ex - main - sigma_hat(tau, J)) for J in (4, 6)]
    nxt = abs(mp.mpf(sh[6].p) / sh[6].q * tau ** 6)
    ok &= rem[1] < 3 * nxt and rem[1] < rem[0]
    info.append(f"({h},{N}): {float(rem[1]/nxt):.3f}")
report("T337 (1): sigma(e(-h/N)) from Cohen's sum minus main term minus sigma-hat_6 is of the size of the next term", ok, ", ".join(info))
# odd/even h = 1 sign and the examples
z1 = sig_exact(1, 401) - sigma_hat(2j * mp.pi / 401, 6); z2 = mp.sqrt(2) * 401 * mp.exp(2j * mp.pi * (-401 / mp.mpf(48) + 1 / mp.mpf(24 * 401)))
report("T337 (2): odd N = 401: leading term is +sqrt2 N e(-N/48 + 1/24N)", abs(z1 - z2) < 1e-6, f"err {float(abs(z1-z2)):.1e}")
mp.mp.dps = 30
ex = [sigma_root(mp.mpc(0, 1)), sigma_root(mp.mpc(0, -1)), sigma_root(mp.exp(2j * mp.pi / 3)), sigma_root(mp.exp(-2j * mp.pi / 3)),
      sigma_root(mp.exp(2j * mp.pi / 6)), sigma_root(mp.exp(-2j * mp.pi / 6)), sigma_root(mp.mpf(-1))]
want = [-4 - 2j, -4 + 2j, 5 + 1j * mp.sqrt(3), 5 - 1j * mp.sqrt(3), -5 - 3j * mp.sqrt(3), -5 + 3j * mp.sqrt(3), -2]
print("   sigma(i), sigma(-i), sigma(e(1/3)), sigma(e(-1/3)), sigma(e(1/6)), sigma(e(-1/6)), sigma(-1) =", [mp.nstr(v, 8) for v in ex])
report("T337 (3): the small-h values sigma(+-i) = -4 -+ 2i, sigma(e(+-1/3)) = 5 +- i sqrt3, sigma(e(+-1/6)) = -5 -+ 3i sqrt3, sigma(-1) = -2",
       max(abs(a_ - b_) for a_, b_ in zip(ex, want)) < 1e-20)

# ---------------- Corollary 158 ----------------
mp.mp.dps = 25
mn = 10 ** 9; arg = None; zeros = []
from math import gcd
for qq in range(1, 101):
    for p in range(qq):
        if gcd(p, qq) != 1: continue
        v = abs(sigma_root(mp.exp(2j * mp.pi * p / qq)))
        if v < mn: mn, arg = v, (p, qq)
report("Cor 158 (1): min over q <= 100 of |sigma(e(p/q))| = 2", abs(mn - 2) < 1e-15, f"min {float(mn):.6f} at {arg}")
# Cohen's Remark 4.6 at general h: sum_{i<M} (-zeta;zeta)_i = -sigma(zeta)/2 at zeta = e(-h/N), N = 2M
mp.mp.dps = 50
e = []
for (h, N) in ((3, 400), (5, 402), (7, 100), (9, 62)):
    z = mp.exp(-2j * mp.pi * h / N); M = N // 2
    s = 0; p = mp.mpc(1)
    for i in range(M):
        s += p; p *= 1 + z ** (i + 1)
    e.append(abs(s + sig_exact(h, N) / 2))
report("Cor 158 (2): Cohen's Remark 4.6 at e(-h/N) for h = 3, 5, 7, 9", max(e) < 1e-30, f"max err {float(max(e)):.1e}")

print(f"\nALL {'PASS' if ok_all else 'FAIL'}  ({time.time() - T0:.1f} s)")
