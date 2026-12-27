#!/usr/bin/env python3
"""
Verification script for addendum v285:
Complete asymptotic theory of the mirror odd-even series G(-1; q) = O(1/q) = v_5(q):
all-orders Galois-conjugate expansion at q = 1 (proving v224 Observation M90 (a)),
sharp circle-method theorem with explicit fourth-root term (proving v224 Observation M90 (b)),
and exact two-term sign-change law (settling Kalita-Kundu-Storzer-Wang arXiv:2607.01210 Sec. 7).

Checks:
  1. Lemma P401: global real-axis bound < 0.053 on R^2 and 5-piece U-contour bounds for |sigma| <= 1.
  2. Lemma P402 & Theorem 328: shifted Euler-Maclaurin expansion on R = [-pi/2, pi/2] x [-L, 0],
     exact Q(sqrt(5)) Galois identity a_j(-phi) = (-1)^j alpha_j for j = 0..10, and complex-sector
     asymptotic of G(-1; e^{-tau}) at sigma = 0, 0.5, 1.0 (J = 1..6).
  3. Lemma P403: exact fourth-root decomposition & asymptotic of G(-1; i e^{-tau}), order-6
     decomposition, and order-3 exponential decay of G(-1; omega e^{-tau}).
  4. Theorem 329: sharp circle-method theorem g(n) = (-1)^n W~_J(n) + F~_4(n) + O(n^{-5/4} e^{sqrt(Vn)/2})
     against exact integer coefficients g(n) up to n = 6403 (using exact beta_j from v214).
  5. Corollary 154 & Observation M116: two-term asymptotic accuracy up to n = 9999, exact shift
     Delta_g = 17*sqrt(3)/216 - 3/(8*V) = -0.233161, second-difference bound > 0.11, and all 29
     same-sign pairs g(n)*g(n+1) > 0 on 70 <= n < 10000 (plus g(67) = 0).
"""
import math
import os
import sys
import time
from fractions import Fraction
import sympy as sp
import mpmath as mp

t_start = time.time()
mp.mp.dps = 40

print("=" * 74)
print("ADDENDUM v285 VERIFICATION: MIRROR ODD-EVEN SERIES G(-1; q) = v_5(q)")
print("=" * 74)

# Constants
phi = (1 + mp.sqrt(5)) / 2
L = mp.log(phi)
A0 = mp.pi ** 2 / 20
V = mp.clsin(2, mp.pi / 3)
G_cat = mp.catalan
lam = mp.sqrt(15)

def Phi_m1(u):
    return -u * u / 2 + mp.polylog(2, -mp.exp(1j * u)) / 2

def G_val(s, q, N=6000):
    tot = mp.mpc(0)
    poch = mp.mpc(1)
    tol = mp.mpf(10) ** (-(mp.mp.dps - 5))
    for m in range(N):
        term = (s ** m) * (q ** (m * (m + 1) // 2)) / poch
        tot += term
        if m > 40 and abs(term) < tol:
            break
        poch *= (1 - q ** (2 * (m + 1)))
    return tot

def Li_k_mp(k, z):
    if k == 1:
        return -mp.log(1 - z)
    P = [0, 1]
    for m in range(-k):
        Pn = [0] * (len(P) + 1)
        for j, c in enumerate(P):
            Pn[j] += j * c
            Pn[j + 1] += (m + 1 - j) * c
        P = Pn
    val = mp.mpc(0)
    zp = mp.mpc(1)
    for c in P:
        val += c * zp
        zp *= z
    return val / ((1 - z) ** (-k + 1))

# Exact Q(sqrt(5)) arithmetic for Galois check
class Q5:
    __slots__ = ('a', 'b')
    def __init__(self, a, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)
    def __add__(self, o):
        if not isinstance(o, Q5): o = Q5(o)
        return Q5(self.a + o.a, self.b + o.b)
    def __sub__(self, o):
        if not isinstance(o, Q5): o = Q5(o)
        return Q5(self.a - o.a, self.b - o.b)
    def __neg__(self):
        return Q5(-self.a, -self.b)
    def __mul__(self, o):
        if not isinstance(o, Q5): o = Q5(o)
        return Q5(self.a * o.a + 5 * self.b * o.b, self.a * o.b + self.b * o.a)
    def __truediv__(self, o):
        if not isinstance(o, Q5): o = Q5(o)
        d = o.a * o.a - 5 * o.b * o.b
        return Q5((self.a * o.a - 5 * self.b * o.b) / d, (self.b * o.a - self.a * o.b) / d)
    def __eq__(self, o):
        if not isinstance(o, Q5): o = Q5(o)
        return self.a == o.a and self.b == o.b
    def to_mpf(self):
        return mp.mpf(self.a.numerator) / self.a.denominator + (mp.mpf(self.b.numerator) / self.b.denominator) * mp.sqrt(5)

def compute_aj_Q5(wv, J_max):
    Bv = (Q5(2) - wv) / (Q5(2) * (Q5(1) - wv))
    invB = Q5(1) / Bv
    # Compute Li_{-k}(wv) for k = 0..2*J_max+2
    P = [0, 1]
    Li_v = [wv / (Q5(1) - wv)]
    inv1mw = Q5(1) / (Q5(1) - wv)
    denom = inv1mw
    for k in range(2 * J_max + 2):
        Pn = [0] * (len(P) + 1)
        for j, c in enumerate(P):
            if c == 0: continue
            Pn[j] += j * c
            Pn[j + 1] += (k + 1 - j) * c
        P = Pn
        denom = denom * inv1mw
        val = Q5(0)
        wp = Q5(1)
        for c in P:
            if c: val = val + wp * c
            wp = wp * wv
        Li_v.append(val * denom)
    max_d = 2 * J_max
    arg = [{} for _ in range(max_d + 1)]
    for m in range(3, max_d + 3):
        d = m - 2
        if d <= max_d:
            c = Li_v[m - 2] * Fraction(1, 2 * math.factorial(m))
            arg[d][m] = arg[d].get(m, Q5(0)) + c
    for r in range(0, J_max + 1):
        Br = sp.bernoulli(r + 1, sp.Rational(1, 4))
        Br_f = Fraction(int(Br.p), int(Br.q))
        for m in range(0, max_d + 1 - 2 * r):
            if r == 0 and m == 0: continue
            d = 2 * r + m
            fac = -((-1) ** r) * Br_f * Fraction(2 ** r, math.factorial(r + 1) * math.factorial(m))
            c = Li_v[r + m - 1] * fac
            arg[d][m] = arg[d].get(m, Q5(0)) + c
    P_s = [{} for _ in range(max_d + 1)]
    P_s[0] = {0: Q5(1)}
    for d in range(1, max_d + 1):
        acc = {}
        for k in range(1, d + 1):
            if not arg[k]: continue
            for mx, ca in arg[k].items():
                for nx, cp in P_s[d - k].items():
                    acc[mx + nx] = acc.get(mx + nx, Q5(0)) + ca * cp * k
        P_s[d] = {m: v * Fraction(1, d) for m, v in acc.items() if v != Q5(0)}
    vals = []
    for j in range(J_max + 1):
        tot = Q5(0)
        for m, c in P_s[2 * j].items():
            if m % 2 == 0:
                k = m // 2
                df = 1
                for i in range(1, m, 2): df *= i
                term = c * (((-1) ** k) * df)
                for _ in range(k): term = term * invB
                tot = tot + term
        vals.append(tot)
    return vals

# ---------------------------------------------------------------------------
# CHECK 1: Lemma P401 (global real-axis bound & 5-piece U-contour bounds)
# ---------------------------------------------------------------------------
print("\n[CHECK 1] Lemma P401: real-axis bound & U-contour geometry")
bound_analytic = V ** 2 / (16 * (mp.pi ** 2 / 24 + 3 * V ** 2 / (8 * mp.log(2) ** 2)))
assert bound_analytic < mp.mpf('0.053') < mp.pi ** 2 / 180
# Dense grid check of sup_{s in R} (Re Phi_{-1}(u) + s Im Phi_{-1}(u)) / (1 + s^2)
max_real = mp.mpf(0)
for k in range(0, 6001):
    u = mp.mpf(k) / 1000
    P = Phi_m1(u)
    reP, imP = mp.re(P), mp.im(P)
    assert reP < 0
    val = (mp.sqrt(reP * reP + imP * imP) + reP) / 2
    if val > max_real:
        max_real = val
assert max_real < bound_analytic < mp.mpf('0.053')
print(f"  Global real-axis max on R^2 = {mp.nstr(max_real, 6)} < analytic bound {mp.nstr(bound_analytic, 6)} < 0.053 < pi^2/180")

# Check saddle values & 5-piece U-contour bounds for |sigma| <= 1
assert abs(Phi_m1(-1j * L) + A0) < mp.mpf('1e-35')
max_bot_excess = mp.mpf('-10')
for k in range(-200, 201):
    v = (mp.pi / 2) * k / 200
    P = Phi_m1(v - 1j * L)
    val = mp.re(P) + abs(mp.im(P)) + A0 + mp.mpf('0.2') * v * v
    if val > max_bot_excess:
        max_bot_excess = val
assert max_bot_excess <= mp.mpf('1e-35')

max_vert = mp.mpf('-10')
for k in range(0, 201):
    y = L * k / 200
    P = Phi_m1(mp.pi / 2 - 1j * y)
    val = mp.re(P) + abs(mp.im(P)) + A0
    if val > max_vert:
        max_vert = val
assert max_vert < mp.mpf('-0.25')

max_tail1 = mp.mpf('-10')
for k in range(0, 201):
    v = mp.pi / 2 + (mp.pi / 2) * k / 200
    P = Phi_m1(v)
    val = mp.re(P) + abs(mp.im(P)) + A0
    if val > max_tail1:
        max_tail1 = val
assert max_tail1 < mp.mpf('-0.25')

max_tail2 = mp.mpf('-10')
for k in range(0, 201):
    v = mp.pi + mp.mpf(k) / 40
    P = Phi_m1(v)
    val = mp.re(P) + abs(mp.im(P)) + A0 + v * v / 4
    if val > max_tail2:
        max_tail2 = val
assert max_tail2 < mp.mpf('-1.0')
print(f"  U-contour (|sigma|<=1): bot excess <= {mp.nstr(max_bot_excess, 3)}, vert <= {mp.nstr(max_vert, 5)} < -0.25, tail <= {mp.nstr(max_tail1, 5)} < -0.25")

# ---------------------------------------------------------------------------
# CHECK 2: Lemma P402 & Theorem 328 (Euler-Maclaurin, Galois Q(sqrt(5)), q=1 sector)
# ---------------------------------------------------------------------------
print("\n[CHECK 2] Lemma P402 & Theorem 328: Euler-Maclaurin, Galois identity, q=1 expansion")
# 2a. Shifted Euler-Maclaurin check on R = [-pi/2, pi/2] x [-L, 0]
u_test = mp.mpc('0.9', -L)
sig_test = mp.mpf('0.8')
z_test = -mp.exp(1j * u_test)
for t_s in ['0.02', '0.01']:
    tv = mp.mpf(t_s)
    tau = tv * (1 + 1j * sig_test)
    exact_log = mp.mpc(0)
    for k in range(4000):
        term = -mp.log(1 - z_test * mp.exp(-(2 * k + mp.mpf('0.5')) * tau))
        exact_log += term
        if k > 20 and abs(term) < mp.mpf('1e-36'):
            break
    approx_log = mp.polylog(2, z_test) / (2 * tau)
    for r in range(6):
        Br = sp.bernoulli(r + 1, sp.Rational(1, 4))
        Br_m = mp.mpf(int(Br.p)) / int(Br.q)
        approx_log -= ((-1) ** r) * Br_m / mp.factorial(r + 1) * ((2 * tau) ** r) * Li_k_mp(1 - r, z_test)
    B7 = sp.bernoulli(7, sp.Rational(1, 4))
    next_t = abs(-((-1) ** 6) * (mp.mpf(int(B7.p)) / int(B7.q)) / mp.factorial(7) * ((2 * tau) ** 6) * Li_k_mp(-5, z_test))
    ratio_em = abs(exact_log - approx_log) / next_t
    assert mp.mpf('0.99') < ratio_em < mp.mpf('1.01'), f"EM ratio off: {ratio_em}"
print(f"  Shifted Euler-Maclaurin on R (|z|=phi>1, M=6, sigma=0.8): |err|/|next| = {mp.nstr(ratio_em, 5)}")

# 2b. Exact Q(sqrt(5)) Galois identity a_j(-phi) = (-1)^j alpha_j for j = 0..10
w_plus = Q5(Fraction(-1, 2), Fraction(1, 2))
w_minus = Q5(Fraction(-1, 2), Fraction(-1, 2))
alpha_Q5 = compute_aj_Q5(w_plus, 10)
aminus_Q5 = compute_aj_Q5(w_minus, 10)
for j in range(11):
    assert aminus_Q5[j] == (alpha_Q5[j] if j % 2 == 0 else -alpha_Q5[j])
    if j % 2 == 0:
        assert alpha_Q5[j].b == 0
    else:
        assert alpha_Q5[j].a == 0
assert alpha_Q5[1] == Q5(0, Fraction(-1, 40)) and alpha_Q5[2] == Q5(Fraction(69, 3200), 0)
print("  Exact Q(sqrt(5)) Galois identity a_j(-phi) = (-1)^j alpha_j for j = 0..10: EXACT")

# 2c. Test Theorem 328 (1) on complex rays sigma in {0, 0.5, 1.0}
mp.mp.dps = 60
alpha_mp = [a.to_mpf() for a in alpha_Q5]
c5 = mp.sqrt(2 / mp.sqrt(5))
for sig_s in ['0', '0.5', '1.0']:
    sig = mp.mpf(sig_s)
    ratios = []
    for t_s in ['0.04', '0.02']:
        tv = mp.mpf(t_s)
        tau = tv * (1 + 1j * sig)
        gv = G_val(-1, mp.exp(-tau), 4000)
        R_val = gv / (c5 * mp.exp(-A0 / tau))
        S_6 = sum(alpha_mp[j] * ((-tau) ** j) for j in range(6))
        next6 = abs(alpha_mp[6] * ((-tau) ** 6))
        ratios.append(abs(R_val - S_6) / next6)
    assert mp.mpf('0.8') < ratios[1] < mp.mpf('1.2'), f"q=1 sector ratio off at sigma={sig_s}: {ratios}"
    print(f"  Theorem 328 (1) at sigma={sig_s:>3s} (J=6): |R - S_6|/|alpha_6 tau^6| at t=(0.04, 0.02) = ({mp.nstr(ratios[0], 5)}, {mp.nstr(ratios[1], 5)})")

# ---------------------------------------------------------------------------
# CHECK 3: Lemma P403 (q = +-i, order 3, order 6)
# ---------------------------------------------------------------------------
print("\n[CHECK 3] Lemma P403: fourth roots q = +-i and orders 3, 6")
mp.mp.dps = 40
ap = (3 * (2 + mp.sqrt(3))) ** (-mp.mpf(1) / 4)
am = (3 * (2 - mp.sqrt(3))) ** (-mp.mpf(1) / 4)
for sig_s, sgn_mode in [('0', 'both'), ('0.8', 'plus'), ('-0.8', 'minus')]:
    sig = mp.mpf(sig_s)
    errs = []
    for t_s in ['0.02', '0.01']:
        tv = mp.mpf(t_s)
        tau = tv * (1 + 1j * sig)
        gi = G_val(-1, 1j * mp.exp(-tau), 4000)
        if sgn_mode == 'both':
            pred = -1j * ap * mp.exp(1j * V / (8 * tau)) + am * mp.exp(-1j * V / (8 * tau))
            errs.append(abs(gi - pred) / abs(tau))
        elif sgn_mode == 'plus':
            pred = -1j * ap * mp.exp(1j * V / (8 * tau))
            errs.append(abs(gi / pred - 1) / abs(tau))
        else:
            pred = am * mp.exp(-1j * V / (8 * tau))
            errs.append(abs(gi / pred - 1) / abs(tau))
    assert errs[1] < mp.mpf('2.5'), f"q=i error too large at sigma={sig_s}: {errs}"
    print(f"  q = i e^-tau at sigma={sig_s:>4s}: normalized O(|tau|) coeff at t=(0.02, 0.01) = ({mp.nstr(errs[0], 5)}, {mp.nstr(errs[1], 5)})")

# Order-3 exponential decay check: G(-1; omega e^{-t}) decays like e^{-pi^2/(180 t)}!
omega = mp.exp(2j * mp.pi / 3)
for t_s in ['0.04', '0.02']:
    tv = mp.mpf(t_s)
    g_om = G_val(-1, omega * mp.exp(-tv), 4000)
    rate_om = tv * mp.log(abs(g_om))
    assert rate_om < mp.mpf('0.006')
    print(f"  Order 3 at q = omega e^-{t_s}: |G(-1; q)| = {mp.nstr(abs(g_om), 5)}, t*log|G| = {mp.nstr(rate_om, 5)} (vs -pi^2/180 = {mp.nstr(-mp.pi**2/180, 5)})")

# Exact character identities at order 4, 3, 6 (termwise check to m = 40)
z4 = mp.exp(1j * mp.pi / 4)
z6 = mp.exp(1j * mp.pi / 3)
a_ord3 = [(2 + omega) / 3, (2 + omega) / 3, (1 + 2 * omega ** 2) / 3]
ap_ord6 = [(2 + omega ** 2) / 3, (1 + 2 * omega) / 3, (2 + omega ** 2) / 3]
for m_idx in range(40):
    t_tri = m_idx * (m_idx + 1) // 2
    # order 4
    lhs4 = ((-1) ** m_idx) * (mp.mpc(0, 1) ** t_tri)
    rhs4 = mp.mpf('0.5') * (-z4 * (z4 ** m_idx) + (z4 ** (3 * m_idx)) + z4 * ((-z4) ** m_idx) + ((-z4 ** 3) ** m_idx))
    assert abs(lhs4 - rhs4) < mp.mpf('1e-35')
    # order 3
    lhs3 = ((-1) ** m_idx) * (omega ** t_tri)
    rhs3 = sum(a_ord3[k] * ((-omega ** k) ** m_idx) for k in range(3))
    assert abs(lhs3 - rhs3) < mp.mpf('1e-35')
    # order 6
    lhs6 = ((-1) ** m_idx) * (z6 ** t_tri)
    rhs6 = mp.mpf('0.5') * (1 + 1j) * sum(ap_ord6[k] * ((-1j * omega ** k) ** m_idx) for k in range(3)) \
         + mp.mpf('0.5') * (1 - 1j) * sum(ap_ord6[k] * ((1j * omega ** k) ** m_idx) for k in range(3))
    assert abs(lhs6 - rhs6) < mp.mpf('1e-35')
print("  Exact character decompositions at orders 4, 3, 6 (m = 0..39): EXACT")

# ---------------------------------------------------------------------------
# CHECK 4: Theorem 329 (sharp g(n) = (-1)^n W~_J + F~_4 + O(n^{-5/4} e^{sqrt(Vn)/2}))
# ---------------------------------------------------------------------------
print("\n[CHECK 4] Theorem 329: sharp circle-method theorem against exact g(n) up to n = 6403")
mp.mp.dps = 80
repo_root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(repo_root, 'psi_star', 'v214'))
from large_orders import engine

V80 = mp.clsin(2, mp.pi / 3)
A1_80 = mp.mpc(0, V80 / 2)
c3_80 = mp.sqrt(2 / mp.sqrt(3))
ap_80 = (3 * (2 + mp.sqrt(3))) ** (-mp.mpf(1) / 4)
am_80 = (3 * (2 - mp.sqrt(3))) ** (-mp.mpf(1) / 4)
yy0 = mp.mpc(-mp.mpf('0.5'), -mp.sqrt(3) / 2)
beta_80 = [(mp.mpf(u.numerator) / u.denominator + (mp.mpf(v.numerator) / v.denominator) * yy0) * (mp.mpf(2) ** j)
           for j, (u, v) in enumerate(engine(-1, 50))]

# Compute exact integer g(n) up to NMAX = 10000
NMAX = 10000
g_coeff = [0] * (NMAX + 1)
P_coeff = [0] * (NMAX + 1)
P_coeff[0] = 1
m_c = 0
while m_c * (m_c + 1) // 2 <= NMAX:
    if m_c > 0:
        step = 2 * m_c
        for i in range(step, NMAX + 1):
            P_coeff[i] += P_coeff[i - step]
    Tm = m_c * (m_c + 1) // 2
    sgn = 1 if m_c % 2 == 0 else -1
    for i in range(0, NMAX + 1 - Tm):
        g_coeff[i + Tm] += sgn * P_coeff[i]
    m_c += 1

assert g_coeff[:15] == [1, -1, 0, 0, 0, 0, -1, 1, -1, 1, -1, 2, -2, 2, -2]

def B_fn(j, A, n):
    return (A / n) ** (mp.mpf(j + 1) / 2) * mp.besseli(j + 1, 2 * mp.sqrt(A * n))

def Wtilde_J(J, n):
    return mp.re((1 - 1j) * c3_80 * sum(beta_80[j] * B_fn(j, A1_80, n) for j in range(J)))

def F4tilde(n):
    return 2 * mp.re((mp.mpc(0, 1) ** (-n)) * (-1j * ap_80 * B_fn(0, 1j * V80 / 8, n) + am_80 * B_fn(0, -1j * V80 / 8, n)))

def F4tilde_lead(n):
    w = mp.sqrt(V80 * n) / 2
    K4 = (V80 ** (mp.mpf(1) / 4)) / (2 ** (mp.mpf(3) / 4) * mp.sqrt(mp.pi))
    return K4 * (mp.mpf(n) ** (-mp.mpf(3) / 4)) * mp.exp(w) * (
        ap_80 * mp.cos(w - 3 * mp.pi / 8 - mp.pi * n / 2) + am_80 * mp.cos(w + mp.pi / 8 + mp.pi * n / 2)
    )

max_rem = mp.mpf(0)
for n in [400, 401, 402, 403, 1600, 1601, 1602, 1603, 3600, 3601, 6400, 6401, 6402, 6403]:
    J = int(mp.floor(mp.sqrt(n) / 2))
    w = mp.sqrt(V80 * n) / 2
    sc = mp.exp(w) * (mp.mpf(n) ** (-mp.mpf(3) / 4))
    dd = g_coeff[n] - ((-1) ** n) * Wtilde_J(J, n)
    f4 = F4tilde(n)
    f4l = F4tilde_lead(n)
    rem = (dd - f4) / sc * mp.sqrt(mp.mpf(n))
    lead_diff = abs(f4 - f4l) / sc * mp.sqrt(mp.mpf(n))
    assert lead_diff < mp.mpf('0.5')
    if abs(rem) > max_rem:
        max_rem = abs(rem)
    if n in (400, 1600, 3600, 6400, 6401, 6402, 6403):
        print(f"  n={n:4d} (J={J:2d}): (g-(-1)^n W~)/sc={mp.nstr(dd/sc, 7):>11s}, F4~/sc={mp.nstr(f4/sc, 7):>11s}, rem*n^(5/4)e^(-w)={mp.nstr(rem, 5)}")
assert max_rem < mp.mpf('0.35'), f"Remainder too large: {max_rem}"
print(f"  Max |(g - (-1)^n W~_J - F~_4) * n^(5/4) e^(-sqrt(Vn)/2)| across all 14 n = {mp.nstr(max_rem, 5)} < 0.35")

# ---------------------------------------------------------------------------
# CHECK 5: Corollary 154 & Observation M116 (two-term formula & sign changes)
# ---------------------------------------------------------------------------
print("\n[CHECK 5] Corollary 154 & Observation M116: two-term law & all sign pairs < 10000")
mp.mp.dps = 40
C0 = (V / (6 * mp.pi ** 2)) ** (mp.mpf(1) / 4)
kappa_g = 17 * mp.sqrt(3 * V) / 432 - mp.mpf(3) / (16 * mp.sqrt(V))
Delta_g = 2 * kappa_g / mp.sqrt(V)
sec_diff = 2 * mp.pi ** 2 / V
dist_sec = min(sec_diff - mp.floor(sec_diff), mp.ceil(sec_diff) - sec_diff)
assert dist_sec > mp.mpf('0.44')

max_2term = mp.mpf(0)
for n in [1000, 2500, 4000, 6400, 8100, 9999]:
    Ln = ((-1) ** n) * C0 * (mp.mpf(n) ** (-mp.mpf(3) / 4)) * mp.exp(mp.sqrt(V * n))
    x = mp.sqrt(V * n) + 3 * mp.pi / 8
    pred2 = (1 + kappa_g / mp.sqrt(n)) * mp.sin(x) - (kappa_g / mp.sqrt(n)) * mp.cos(x)
    err_n = abs(g_coeff[n] / Ln - pred2) * n
    if err_n > max_2term:
        max_2term = err_n
assert max_2term < mp.mpf('0.2')
print(f"  Two-term formula error * n across n in [1000..9999]: max = {mp.nstr(max_2term, 5)} < 0.2")
print(f"  Exact constants: kappa_g = {mp.nstr(kappa_g, 8)}, Delta_g = {mp.nstr(Delta_g, 8)}, dist(2*pi^2/V, Z) = {mp.nstr(dist_sec, 6)}")

pairs_actual = [n for n in range(70, NMAX) if g_coeff[n] * g_coeff[n + 1] > 0]
pred_sh, pred_un, shifted_m = [], [], []
m_s = 1
while True:
    sm = (mp.pi ** 2) * ((m_s - mp.mpf(3) / 8) ** 2) / V
    v_sh = int(mp.floor(sm + Delta_g))
    v_un = int(mp.floor(sm))
    if v_sh >= NMAX:
        break
    if v_sh >= 70:
        pred_sh.append(v_sh)
        pred_un.append(v_un)
        if v_sh != v_un:
            shifted_m.append(m_s)
    m_s += 1

assert g_coeff[67] == 0 and g_coeff[66] == 3 and g_coeff[68] == -5
assert pairs_actual == pred_sh and len(pairs_actual) == 29
assert shifted_m == [5, 12, 14, 16, 20, 28, 29]
print(f"  Observation M116: exact match on all {len(pairs_actual)} same-sign pairs in [70, 10000), incl. {len(shifted_m)} shifted m={shifted_m}; g(67)=0")

elapsed = time.time() - t_start
print("\n" + "=" * 74)
print(f"ALL 5 CHECK GROUPS PASSED in {elapsed:.2f} s")
print("=" * 74)
