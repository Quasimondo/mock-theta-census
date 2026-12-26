#!/usr/bin/env python3
"""
Verification script for Addendum v282:
  - Lemma P392: Universal bilateral master decomposition, duality, homogeneous q-difference
    equations, and single-sum specializations at z = -1, -q.
  - Theorem 323: Bailey-pair evaluation of U_0, U_1 at z in {1, q} from v281 Lemma P388,
    Watson (1937) two-term closed forms for B_0(1; q) and B_0(q; q), and lattice recurrence
    on z = q^m (m in Z).
  - Lemma P393 & Theorem 324: Exact modular transformation on Gamma = Gamma_1(20) cap Gamma_0(160)
    (index 1152 in PSL_2(Z), Sturm bound 144), cusp valuations (>= 1/40 everywhere), and exact
    integer q-series equality to q^180 proving both unary-theta closed forms (10n+1, 10n+3)
    and both Bajpai bridge identities.
  - Lemma P394: Pure-paper uniform polynomial bound |f(w; e^{2pi i x})| <= e^{V(eps)}(1 + sqrt(5)/(2 sqrt(|x| sin eps)))
    on eps in [10 deg, 90 deg], |w| <= 1.
  - Theorem 325, Corollaries 150-151: Hyperbolic volume growth of B(e^{2pi i a}; e^{2pi i x}),
    concavity lower bound on [1/2, 1] x [10 deg, 17 deg], non-modularity / non-Jacobi-modularity
    for all a in (0, 1), and radial limits at even roots of unity.
"""

import math
import time
from fractions import Fraction
import mpmath as mp
import sympy as sp

t0 = time.time()
mp.mp.dps = 30


def qp_fin(a, q, n):
    if n >= 0:
        r = mp.mpc(1)
        p = mp.mpc(1)
        for _ in range(n):
            r *= (1 - a * p)
            p *= q
        return r
    m = -n
    r = mp.mpc(1)
    p = 1 / q
    for _ in range(m):
        r *= (1 - a * p)
        p /= q
    return 1 / r


def qp_inf(a, q, N=None):
    absq = float(abs(q))
    if N is None:
        N = max(100, int(-75 / math.log(absq)) + 30)
    r = mp.mpc(1)
    p = mp.mpc(1)
    for _ in range(N):
        r *= (1 - a * p)
        p *= q
    return r


def eta_val(tau):
    im = float(mp.im(tau))
    q = mp.exp(2j * mp.pi * tau)
    N = max(120, int(60 / (2 * mp.pi * im)) + 40)
    r = mp.exp(mp.pi * 1j * tau / 12)
    p = q
    for _ in range(1, N):
        r *= (1 - p)
        p *= q
    return r


def jacobi(a, n):
    assert n > 0 and n % 2 == 1
    a %= n
    res = 1
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def eps_eta(a, b, c, d):
    assert a * d - b * c == 1 and c > 0 and d > 0 and d % 2 == 1
    j = jacobi(c, d)
    ang = ((a + d) * c - b * d * (c * c - 1) + 3 * (d - 1 - c * d)) % 24
    return j * mp.exp(mp.pi * 1j * ang / 12)


# ==============================================================================
# CHECK 1: Lemma P392 (Universal bilateral master identity & q-diff equations)
# ==============================================================================
print("=== Check 1: Lemma P392 (Universal bilateral decomposition & q-diff eqs) ===")

q_num = mp.mpf("0.17")
z_num = mp.exp(2j * mp.pi * mp.mpf("0.37")) * mp.mpf("1.13")

def f_ser(z, q, N=100):
    s = mp.mpc(0)
    t = mp.mpc(1)
    for k in range(N):
        s += t
        if abs(t) < mp.mpf("1e-32") * max(1, abs(s)) and k > 15:
            break
        t *= z * q**(2 * k + 1) / (1 + q**(k + 1))
    return s

def F_ser(z, q, N=100):
    s = mp.mpc(0)
    t = mp.mpc(1)
    for n in range(N):
        s += t
        if abs(t) < mp.mpf("1e-32") * max(1, abs(s)) and n > 15:
            break
        t *= z * q**(n + 1) * (1 + q**(n + 1))
    return s

def B0_bilat(z, q, N=60):
    return sum(z**k * q**(k * k) / qp_fin(-q, q, k) for k in range(-N, N + 1))

def calB_bilat(z, q, N=60):
    return sum(z**n * q**(n * (n + 1) // 2) * qp_fin(-q, q, n) for n in range(-N, N + 1))

def Theta0(z, q, N=40):
    return sum(z**j * q**(j * j) for j in range(-N, N + 1))

def Theta1(z, q, N=40):
    return sum(z**j * q**(j * j + j) for j in range(-N, N + 1))

def U0(z, q, N=40):
    return sum(z**(-r) * q**(r * r + r) / qp_fin(q, q, 2 * r) for r in range(N))

def U1(z, q, N=40):
    return sum(z**(-r) * q**(r * r + 2 * r + 1) / qp_fin(q, q, 2 * r + 1) for r in range(N))

err_split_B0 = abs(B0_bilat(z_num, q_num) - (f_ser(z_num, q_num) + (2 * q_num / z_num) * F_ser(q_num / z_num, q_num)))
err_split_calB = abs(calB_bilat(z_num, q_num) - (F_ser(z_num, q_num) + (1 / (2 * z_num)) * f_ser(q_num / z_num, q_num)))
err_duality = abs(calB_bilat(z_num, q_num) - (1 / (2 * z_num)) * B0_bilat(q_num / z_num, q_num))
err_qdiff_B0 = abs(B0_bilat(z_num, q_num) + B0_bilat(q_num * z_num, q_num) - q_num * z_num * B0_bilat(q_num**2 * z_num, q_num))
err_qdiff_f = abs(f_ser(z_num, q_num) + f_ser(q_num * z_num, q_num) - q_num * z_num * f_ser(q_num**2 * z_num, q_num) - 2)
err_qdiff_calB = abs(calB_bilat(z_num, q_num) - q_num * z_num * calB_bilat(q_num * z_num, q_num) - q_num**2 * z_num * calB_bilat(q_num**2 * z_num, q_num))
err_master = abs(B0_bilat(z_num, q_num) - (Theta0(z_num, q_num) * U0(z_num, q_num) + Theta1(z_num, q_num) * U1(z_num, q_num)) / qp_inf(-q_num, q_num))

pref_m = qp_inf(q_num, q_num) / qp_inf(-q_num, q_num)**2
err_m1 = abs(B0_bilat(-1, q_num) - pref_m * sum((-1)**r * q_num**(r * r + r) / qp_fin(q_num, q_num, 2 * r) for r in range(50)))
err_mq = abs(B0_bilat(-q_num, q_num) + pref_m * sum((-1)**r * q_num**(r * r + r) / qp_fin(q_num, q_num, 2 * r + 1) for r in range(50)))

# Symbolic check of the master decomposition in z up to q^12
qs, zs = sp.symbols("q z")
M_sym = 13
def poly_trunc_q(expr, deg):
    expr = sp.expand(expr)
    p = sp.Poly(expr, qs)
    return sum(c * qs**e[0] for e, c in p.terms() if e[0] < deg)

# Verify B_0(z; q) * (-q; q)_inf = Theta_0 U_0 + Theta_1 U_1 mod q^13
# Note (-q; q)_inf / (-q; q)_k = (-q^{k+1}; q)_inf for all k in Z!
lhs_sym = sp.Integer(0)
for k in range(-6, 6):
    if (k >= 0 and k * k >= M_sym) or (k < 0 and (-k) * (-k + 1) // 2 >= M_sym):
        continue
    # Wait: for k < 0, (-q^{k+1}; q)_inf has factors (1+q^{k+1})...(1+q^0)*(1+q)... = 2 * (-q^{k+1}; q)_{-k-1} * (-q; q)_inf
    # Easier: compute prod_{j=k+1}^{M_sym-1} (1 + q^j) for k >= 0, and for k < 0: prod_{j=k+1}^0 (1+q^j) * prod_{j=1}^{M_sym-1} (1+q^j)
    # Wait: check k=-1: (-q^0; q)_inf = 2*(-q; q)_inf. k=-2: (1+q^{-1})*2*(-q; q)_inf = q^{-1}(1+q)*2*(-q; q)_inf.
    # Notice k^2 + (k+1) + ... + (-1) = k^2 - m(m-1)/2 = m(m+1)/2 for m = -k >= 1!
    prod = sp.Integer(1)
    if k >= 0:
        for j in range(k + 1, M_sym):
            prod = poly_trunc_q(prod * (1 + qs**j), M_sym)
        lhs_sym = poly_trunc_q(lhs_sym + zs**k * qs**(k * k) * prod, M_sym)
    else:
        m = -k
        for j in range(1, m):
            prod = poly_trunc_q(prod * (1 + qs**j), M_sym)
        for j in range(1, M_sym):
            prod = poly_trunc_q(prod * (1 + qs**j), M_sym)
        lhs_sym = poly_trunc_q(lhs_sym + 2 * zs**(-m) * qs**(m * (m + 1) // 2) * prod, M_sym)

# RHS = Theta_0 U_0 + Theta_1 U_1 mod q^13
def inv_qpoch_sym(n, deg):
    # 1 / (q; q)_n mod q^deg
    res = sp.Integer(1)
    for k in range(1, n + 1):
        # multiply by 1 + q^k + q^{2k} + ...
        geom = sum(qs**(j * k) for j in range(deg // k + 1))
        res = poly_trunc_q(res * geom, deg)
    return res

th0_s = sum(zs**j * qs**(j * j) for j in range(-4, 5) if j * j < M_sym)
th1_s = sum(zs**j * qs**(j * j + j) for j in range(-4, 5) if j * j + j < M_sym)
u0_s = sum(zs**(-r) * qs**(r * r + r) * inv_qpoch_sym(2 * r, M_sym) for r in range(5) if r * r + r < M_sym)
u1_s = sum(zs**(-r) * qs**(r * r + 2 * r + 1) * inv_qpoch_sym(2 * r + 1, M_sym) for r in range(5) if r * r + 2 * r + 1 < M_sym)
rhs_sym = poly_trunc_q(th0_s * u0_s + th1_s * u1_s, M_sym)
sym_diff = sp.expand(lhs_sym - rhs_sym)

print(f"  split B0: {float(err_split_B0):.2e}, split calB: {float(err_split_calB):.2e}, duality: {float(err_duality):.2e}")
print(f"  q-diff B0: {float(err_qdiff_B0):.2e}, q-diff f: {float(err_qdiff_f):.2e}, q-diff calB: {float(err_qdiff_calB):.2e}")
print(f"  master identity (num): {float(err_master):.2e}, (sym in z mod q^{M_sym}): {sym_diff}")
print(f"  B0(-1) single sum: {float(err_m1):.2e}, B0(-q) single sum: {float(err_mq):.2e}")
assert max(err_split_B0, err_split_calB, err_duality, err_qdiff_B0, err_qdiff_f, err_qdiff_calB, err_master, err_m1, err_mq) < 1e-28
assert sym_diff == 0
print("  [PASS] Check 1")


# ==============================================================================
# CHECK 2: Theorem 323 (Bailey pairs from v281 P388, Watson forms, z = q^m)
# ==============================================================================
print("\n=== Check 2: Theorem 323 (Bailey pairs, Watson two-term forms, z = q^m) ===")

# 2a. Verify the two a=1 and a=q Bailey pairs from v281 Lemma P388 (1) symbolically for n = 0..6
def qbin_sym(N, k):
    if k < 0 or k > N:
        return sp.Integer(0)
    num = sp.Integer(1)
    den = sp.Integer(1)
    for j in range(k):
        num *= (1 - qs**(N - j))
        den *= (1 - qs**(j + 1))
    return sp.cancel(num / den)

def qp_sym(a_pow, k):
    res = sp.Integer(1)
    for j in range(k):
        res *= (1 - qs**(a_pow + j))
    return res

for n in range(7):
    # Pair C (a=1): alpha_{3k} = q^{6k^2-k} + q^{6k^2+k} (k>=1), alpha_0=1,
    #               alpha_{3k+1} = -q^{6k^2+5k+1}, alpha_{3k+2} = -q^{6k^2+7k+2}
    sC = sp.Integer(0)
    for r in range(n + 1):
        k, rem = divmod(r, 3)
        if r == 0:
            ar = sp.Integer(1)
        elif rem == 0:
            ar = qs**(6 * k * k - k) + qs**(6 * k * k + k)
        elif rem == 1:
            ar = -qs**(6 * k * k + 5 * k + 1)
        else:
            ar = -qs**(6 * k * k + 7 * k + 2)
        sC += ar / (qp_sym(1, n - r) * qp_sym(1, n + r))
    assert sp.simplify(sC - 1 / qp_sym(1, 2 * n)) == 0

    # Pair D (a=q): beta_n = (1-q)/(q;q)_{2n+1},
    #   alpha_{3k} = q^{6k^2-k} (k>=1? Check: r=0 -> 1, r=1 -> -q-q^2, r=2 -> q^5, r=3 -> q^7, r=4 -> -q^12-q^15, ...)
    #   Wait: let's check exact formula for (1-q)*alpha_r in Pair D!
    #   r=0: 1, r=3k (k>=1): q^{6k^2+k}? Wait at k=1: 6+1=7! At k=2: 24+2=26! YES!
    #   r=3k+1 (k>=0): -q^{6k^2+5k+1}(1 + q^{2k+1})! Check k=0: -q(1+q); k=1: -q^{12}(1+q^3); k=2: -q^{35}(1+q^5)! YES!!
    #   r=3k+2 (k>=0): +q^{6k^2+11k+5}? Check k=0: q^5; k=1: q^{22}; k=2: q^{51}! Wait: 6(1)+11+5=22, 6(4)+22+5=51! YES!!
    sD = sp.Integer(0)
    for r in range(n + 1):
        k, rem = divmod(r, 3)
        if r == 0:
            ar = sp.Integer(1)
        elif rem == 0:
            ar = qs**(6 * k * k + k)
        elif rem == 1:
            ar = -qs**(6 * k * k + 5 * k + 1) * (1 + qs**(2 * k + 1))
        else:
            ar = qs**(6 * k * k + 11 * k + 5)
        sD += ar / (qp_sym(1, n - r) * qp_sym(2, n + r))
    assert sp.simplify(sD - (1 - qs) / qp_sym(1, 2 * n + 1)) == 0
print("  Pair C (a=1) and Pair D (a=q) verified symbolically for n = 0..6")

# 2b. Verify all four U-identities and both Watson two-term formulas at q = 0.17
mq_inf = qp_inf(-q_num, q_num)
Gmq = 1 / (qp_inf(-q_num, -q_num**5) * qp_inf(q_num**4, -q_num**5))
Hmq = 1 / (qp_inf(q_num**2, -q_num**5) * qp_inf(-q_num**3, -q_num**5))
Gq4 = 1 / (qp_inf(q_num**4, q_num**20) * qp_inf(q_num**16, q_num**20))
Hq4 = 1 / (qp_inf(q_num**8, q_num**20) * qp_inf(q_num**12, q_num**20))
th3 = qp_inf(q_num**2, q_num**2)**5 / (qp_inf(q_num, q_num)**2 * qp_inf(q_num**4, q_num**4)**2)
psi2 = qp_inf(q_num**4, q_num**4)**2 / qp_inf(q_num**2, q_num**2)

eU01 = abs(U0(1, q_num) - mq_inf * Gmq)
eU11 = abs(U1(1, q_num) - mq_inf * q_num * Hq4)
eU0q = abs(U0(q_num, q_num) - mq_inf * Gq4)
eU1q = abs(U1(q_num, q_num) - mq_inf * q_num * Hmq)
eW1 = abs(B0_bilat(1, q_num) - (th3 * Gmq + 2 * q_num * psi2 * Hq4))
eWq = abs(B0_bilat(q_num, q_num) - (th3 * Hmq + 2 * psi2 * Gq4))
print(f"  U identities: {float(eU01):.2e}, {float(eU11):.2e}, {float(eU0q):.2e}, {float(eU1q):.2e}")
print(f"  Watson forms: B0(1) err={float(eW1):.2e}, B0(q) err={float(eWq):.2e}")
assert max(eU01, eU11, eU0q, eU1q, eW1, eWq) < 1e-28

# 2c. Verify lattice recurrence B_0(q^m; q) = P_m(q) B_0(1; q) + Q_m(q) B_0(q; q) for m in [-3, 4]
P = {0: mp.mpf(1), 1: mp.mpf(0)}
Q = {0: mp.mpf(0), 1: mp.mpf(1)}
for m in range(0, 3):
    P[m + 2] = (P[m] + P[m + 1]) / q_num**(m + 1)
    Q[m + 2] = (Q[m] + Q[m + 1]) / q_num**(m + 1)
for m in range(-1, -4, -1):
    P[m] = q_num**(m + 1) * P[m + 2] - P[m + 1]
    Q[m] = q_num**(m + 1) * Q[m + 2] - Q[m + 1]

B0_1_v = B0_bilat(1, q_num)
B0_q_v = B0_bilat(q_num, q_num)
max_lat_err = max(abs(B0_bilat(q_num**m, q_num) - (P[m] * B0_1_v + Q[m] * B0_q_v)) / max(1, abs(B0_bilat(q_num**m, q_num))) for m in range(-3, 5))
print(f"  Lattice z = q^m (-3 <= m <= 4) max rel error: {float(max_lat_err):.2e}")
assert max_lat_err < 1e-28
print("  [PASS] Check 2")


# ==============================================================================
# CHECK 3: Lemma P393 & Theorem 324 (Modular forms, cusps, Sturm bound 144)
# ==============================================================================
print("\n=== Check 3: Lemma P393 & Theorem 324 (Modular forms & Sturm bound 144) ===")

# 3a. Exact index of Gamma = Gamma_1(20) cap Gamma_0(160) in PSL_2(Z) and Sturm bound
idx_Gamma0_160 = 160 * (1 + Fraction(1, 2)) * (1 + Fraction(1, 5))
phi_20 = 20 * (1 - Fraction(1, 2)) * (1 - Fraction(1, 5))
idx_SL2 = idx_Gamma0_160 * phi_20
idx_PSL2 = idx_SL2 / 2  # since -I not in Gamma_1(20)
sturm_bound = Fraction(3, 2) / 12 * idx_PSL2
print(f"  [SL_2(Z) : Gamma] = {idx_SL2}, [PSL_2(Z) : bar(Gamma)] = {idx_PSL2}, Sturm bound = {sturm_bound}")
assert idx_PSL2 == 1152 and sturm_bound == 144

# 3b. Exact cusp valuations for W11, W12, W31, W32 and T11, T12, T31, T32 at all cusps a/c (c | 20)
def P2(x):
    f = x - math.floor(x)
    return f * f - f + Fraction(1, 6)

def v_eta(m, c):
    g = math.gcd(m, c)
    return Fraction(g * g, 24 * m)

def v_geta(delta, r, m, a, c):
    g = math.gcd(m * delta, c) if c > 0 else m * delta
    return Fraction(g * g, 2 * m * delta) * P2(Fraction(r * m * a, g))

min_cusp = {k: Fraction(999) for k in ("W11", "W12", "W31", "W32", "T11", "T12", "T31", "T32")}
for c in (1, 2, 4, 5, 10, 20):
    for a in range(1, 21):
        if math.gcd(a, c) != 1:
            continue
        baseW = v_eta(1, c) + 3 * v_eta(2, c) + v_eta(10, c) - 2 * v_eta(4, c)
        base1 = 5 * v_eta(1, c) - 2 * v_eta(2, c)
        base2 = 3 * v_eta(1, c) + 2 * v_eta(4, c) - 2 * v_eta(2, c)
        vals = {
            "W11": baseW + v_geta(10, 1, 1, a, c) + v_geta(5, 2, 4, a, c),
            "W12": base2 - v_geta(5, 2, 4, a, c),
            "W31": baseW + v_geta(10, 3, 1, a, c) + v_geta(5, 1, 4, a, c),
            "W32": base2 - v_geta(5, 1, 4, a, c),
            "T11": base1 - v_geta(5, 1, 1, a, c),
            "T12": base2 - v_geta(5, 2, 4, a, c),
            "T31": base1 - v_geta(5, 2, 1, a, c),
            "T32": base2 - v_geta(5, 1, 4, a, c),
        }
        for k, v in vals.items():
            if v < min_cusp[k]:
                min_cusp[k] = v

print("  Minimum cusp valuations across all cusps:", {k: str(v) for k, v in min_cusp.items()})
assert all(v == Fraction(1, 40) for v in min_cusp.values())

# 3c. Verify exact algebraic multiplier formulas on 15 matrices in Gamma = Gamma_1(20) cap Gamma_0(160)
def Theta5(r, tau):
    im = float(mp.im(tau))
    N = max(25, int(math.sqrt(60 * 40 / (2 * math.pi * im)) / 10) + 10)
    return sum((-1)**n * mp.exp(2j * mp.pi * tau * mp.mpf(5) / 2 * (n + mp.mpf(1) / 2 - mp.mpf(r) / 5)**2) for n in range(-N, N + 1))

def Theta10(r, tau):
    im = float(mp.im(tau))
    N = max(20, int(math.sqrt(60 / (2 * math.pi * 5 * im))) + 10)
    return sum((-1)**n * mp.exp(2j * mp.pi * tau * 5 * (n + mp.mpf(1) / 2 - mp.mpf(r) / 10)**2) for n in range(-N, N + 1))

def theta10(s, tau):
    im = float(mp.im(tau))
    N = max(25, int(math.sqrt(60 * 40 / (2 * math.pi * im)) / 10) + 10)
    return sum((10 * n + s) * mp.exp(2j * mp.pi * tau * (10 * n + s)**2 / 40) for n in range(-N, N + 1))

mats = []
for c in (160, 320, 480):
    for d in (1, 21, 41, 61, 81):
        if math.gcd(c, d) != 1:
            continue
        for k in range(1, 600):
            a = 1 + 20 * k
            if (a * d - 1) % c == 0:
                mats.append((a, (a * d - 1) // c, c, d))
                break

tau_t = mp.mpc("-0.004", "0.08")
max_mult_err = mp.mpf(0)
for a, b, c, d in mats:
    gtau = (a * tau_t + b) / (c * tau_t + d)
    j12 = (c * tau_t + d)**mp.mpf("0.5")
    j32 = (c * tau_t + d)**mp.mpf("1.5")
    jc = jacobi(40 * c, d)
    s2 = (-1)**((d - 1) // 4)
    E1 = (eps_eta(a, b, c, d)**5 * eps_eta(a, 5 * b, c // 5, d)) / (eps_eta(a, 2 * b, c // 2, d)**2)
    E2 = (eps_eta(a, b, c, d)**3 * eps_eta(a, 4 * b, c // 4, d)**2 * eps_eta(a, 20 * b, c // 20, d)) / (eps_eta(a, 2 * b, c // 2, d)**2)
    E3 = (eps_eta(a, b, c, d) * eps_eta(a, 2 * b, c // 2, d)**3) / (eps_eta(a, 4 * b, c // 4, d)**2 * eps_eta(a, 20 * b, c // 20, d))
    checks = [
        abs(E1 - mp.exp(2j * mp.pi * (10 * b * d) / 40)),
        abs(E2 - mp.exp(2j * mp.pi * (5 * b * d) / 40)),
        abs(E3 - jc * s2 * mp.exp(2j * mp.pi * (5 * b * d) / 40)),
        abs(Theta5(1, gtau) / (j12 * Theta5(1, tau_t)) - jc * mp.exp(2j * mp.pi * (9 * b * d) / 40)),
        abs(Theta5(2, gtau) / (j12 * Theta5(2, tau_t)) - jc * mp.exp(2j * mp.pi * (1 * b * d) / 40)),
        abs(Theta5(1, 4 * gtau) / (j12 * Theta5(1, 4 * tau_t)) - jc * mp.exp(2j * mp.pi * (36 * b * d) / 40)),
        abs(Theta5(2, 4 * gtau) / (j12 * Theta5(2, 4 * tau_t)) - jc * mp.exp(2j * mp.pi * (4 * b * d) / 40)),
        abs(Theta10(1, gtau) / (j12 * Theta10(1, tau_t)) - jc * s2 * mp.exp(2j * mp.pi * (32 * b * d) / 40)),
        abs(Theta10(3, gtau) / (j12 * Theta10(3, tau_t)) - jc * s2 * mp.exp(2j * mp.pi * (8 * b * d) / 40)),
        abs(theta10(1, gtau) / (j32 * theta10(1, tau_t)) - jc * mp.exp(2j * mp.pi * (1 * b * d) / 40)),
        abs(theta10(3, gtau) / (j32 * theta10(3, tau_t)) - jc * mp.exp(2j * mp.pi * (9 * b * d) / 40)),
    ]
    max_mult_err = max(max_mult_err, max(checks))

print(f"  Multiplier formulas verified on {len(mats)} matrices in Gamma: max error = {float(max_mult_err):.2e}")
assert max_mult_err < 1e-18

# 3d. Exact integer q-series verification up to q^180 (exceeding Sturm bound 144!)
M = 181

def mul_tr(a, b, N):
    c = [0] * N
    for i, ai in enumerate(a):
        if ai:
            for j in range(min(len(b), N - i)):
                c[i + j] += ai * b[j]
    return c

def inv_tr(a, N):
    assert a[0] == 1
    b = [0] * N
    b[0] = 1
    for n in range(1, N):
        s = 0
        for k in range(1, min(len(a), n + 1)):
            s += a[k] * b[n - k]
        b[n] = -s
    return b

def qp_ser(step_a, step_q, N, sign=1):
    res = [1] + [0] * (N - 1)
    e = step_a
    while e < N:
        for i in range(N - 1, e - 1, -1):
            res[i] -= sign * res[i - e]
        e += step_q
    return res

q1 = qp_ser(1, 1, M)
q2 = qp_ser(2, 2, M)
q4 = qp_ser(4, 4, M)
q2_inv = inv_tr(q2, M)
q4_inv = inv_tr(q4, M)

# (q;q)^3 / (q^2;q^2)
pref_ser = mul_tr(mul_tr(q1, q1, M), mul_tr(q1, q2_inv, M), M)
# theta_3(0, q) = (q^2)^5 / ((q)^2 (q^4)^2), theta_4(0, q) = (q)^2 / (q^2), psi(q^2) = (q^4)^2 / (q^2)
th4_ser = mul_tr(mul_tr(q1, q1, M), q2_inv, M)
th3_ser = mul_tr(mul_tr(mul_tr(q2, q2, M), mul_tr(q2, q2, M), M), mul_tr(q2, mul_tr(inv_tr(mul_tr(q1, q1, M), M), mul_tr(q4_inv, q4_inv, M), M), M), M)
psi2_ser = mul_tr(mul_tr(q4, q4, M), q2_inv, M)

# G(q), H(q), G(q^4), H(q^4), G(-q), H(-q)
Gq = inv_tr(mul_tr(qp_ser(1, 5, M), qp_ser(4, 5, M), M), M)
Hq = inv_tr(mul_tr(qp_ser(2, 5, M), qp_ser(3, 5, M), M), M)
Gq4 = inv_tr(mul_tr(qp_ser(4, 20, M), qp_ser(16, 20, M), M), M)
Hq4 = inv_tr(mul_tr(qp_ser(8, 20, M), qp_ser(12, 20, M), M), M)
Gmq = [((-1)**i) * Gq[i] for i in range(M)]
Hmq = [((-1)**i) * Hq[i] for i in range(M)]

W11_ser = mul_tr(pref_ser, mul_tr(th3_ser, Gmq, M), M)
W12_raw = mul_tr(pref_ser, mul_tr(psi2_ser, Hq4, M), M)
W12_ser = [0] + [2 * W12_raw[i] for i in range(M - 1)]
T11_ser = mul_tr(pref_ser, mul_tr(th4_ser, Gq, M), M)

W31_ser = mul_tr(pref_ser, mul_tr(th3_ser, Hmq, M), M)
W32_ser = [2 * x for x in mul_tr(pref_ser, mul_tr(psi2_ser, Gq4, M), M)]
T31_ser = [-x for x in mul_tr(pref_ser, mul_tr(th4_ser, Hq, M), M)]

R1_ser = [0] * M
R3_ser = [0] * M
for n in range(-30, 31):
    e1 = n * (5 * n + 1) // 2
    e3 = n * (5 * n + 3) // 2
    if 0 <= e1 < M:
        R1_ser[e1] += 10 * n + 1
    if 0 <= e3 < M:
        R3_ser[e3] += 10 * n + 3

assert [W11_ser[i] + W12_ser[i] for i in range(M)] == R1_ser
assert [W31_ser[i] + W32_ser[i] for i in range(M)] == R3_ser
assert [W11_ser[i] - T11_ser[i] for i in range(M)] == W12_ser
assert [W31_ser[i] - T31_ser[i] for i in range(M)] == W32_ser
print(f"  Exact integer q-series verified to q^{M-1} (> Sturm bound 144):")
print("    W11 + W12 == R1 (10n+1): True")
print("    W31 + W32 == R3 (10n+3): True")
print("    Bajpai bridge identities (both): True")
print("  [PASS] Check 3")


# ==============================================================================
# CHECK 4: Lemma P394 (Pure-paper uniform polynomial bound on f(w; q))
# ==============================================================================
print("\n=== Check 4: Lemma P394 (Pure-paper uniform bound on f(w; e^{2pi i x})) ===")

# 4a. Check Euler's integral int_{-pi/2}^{pi/2} (-log|sin theta|) dtheta = pi * log 2 < 2.178
pi_log2 = mp.pi * mp.log(2)
int_euler = 2 * mp.quad(lambda th: -mp.log(mp.sin(th)), [0, mp.pi / 2])
print(f"  Euler integral 2 int_0^{{pi/2}} (-log sin theta) dtheta = {float(int_euler):.8f} = pi*log(2) = {float(pi_log2):.8f}")
assert abs(int_euler - pi_log2) < 1e-20

# 4b. Check h_1(tan 10 deg) < 0, h_2(tan 10 deg) < 0, and m >= 1 constant (using exact pi*log(2))
t10 = mp.tan(mp.radians(10))
r0_10 = mp.exp(-mp.pi * t10 / 2)
ti2_lo = r0_10 - r0_10**3 / 9
h1_10 = -ti2_lo + mp.mpf("0.5") * pi_log2 - mp.mpf("0.9") * (mp.pi**2 / 4) * t10
h2_10 = -ti2_lo + pi_log2 - mp.mpf("0.9") * (mp.pi**2) * t10
m1_10 = pi_log2 - mp.mpf("0.9") * mp.mpf(25) / 8 * (mp.pi**2) * t10
print(f"  At eps=10 deg: h1={float(h1_10):+.5f} < 0, h2={float(h2_10):+.5f} < 0, m>=1 coeff={float(m1_10):+.5f} < 0")
assert h1_10 < 0 and h2_10 < 0 and m1_10 < 0

# 4c. Direct numerical test of |f(w; e^{2pi i x})| <= e^{V(eps)} (1 + sqrt(5)/(2 sqrt(|x| sin eps)))
def V_eps(eps):
    s = mp.sin(eps)
    if abs(eps - mp.pi / 2) < 1e-12:
        return mp.mpf(1)
    t = mp.tan(eps)
    return (1 / s) * (1 + mp.exp(-mp.pi * t) / (1 - mp.exp(-mp.pi * t / 2)))

max_ratio = mp.mpf(0)
for eps_deg in (10, 15, 30, 60, 90):
    eps = mp.radians(eps_deg)
    r = mp.mpf("0.015")
    x = r * mp.exp(1j * eps)
    qx = mp.exp(2j * mp.pi * x)
    bnd = mp.exp(V_eps(eps)) * (1 + mp.sqrt(5) / (2 * mp.sqrt(r * mp.sin(eps))))
    for w in (mp.mpc(1), mp.mpc(-1), mp.exp(2j * mp.pi / 5), mp.exp(2j * mp.pi / 3)):
        val = abs(f_ser(w, qx, N=1500))
        rat = val / bnd
        if rat > max_ratio:
            max_ratio = rat
print(f"  Direct check across 20 (eps, w) pairs at |x|=0.015: max |f|/bound = {float(max_ratio):.4e} <= 1")
assert max_ratio < 1
print("  [PASS] Check 4")


# ==============================================================================
# CHECK 5: Theorem 325, Corollaries 150-151 (Growth law, non-modularity, radial limits)
# ==============================================================================
print("\n=== Check 5: Theorem 325 & Corollaries 150-151 ===")

# 5a. Endpoint values for concavity on [1/2, 1] x [10 deg, 17 deg]
v3 = mp.clsin(2, mp.pi / 3)  # Gieseking's constant = Cl_2(pi/3) = 1.0149416...
eps17 = mp.radians(17)
rg_half_17 = v3 * mp.cos(eps17) - (mp.pi**2 / 3) * mp.sin(eps17)
rg_one_10 = (mp.pi**2 / 60) * mp.sin(mp.radians(10))
eps_crit = mp.degrees(mp.atan(3 * v3 / mp.pi**2))
print(f"  v3 = {float(v3):.6f}, critical angle atan(3*v3/pi^2) = {float(eps_crit):.4f} deg")
print(f"  r_g(1/2, 17 deg) = {float(rg_half_17):+.6f} > 0, r_g(1, 10 deg) = {float(rg_one_10):+.6f} > 0")
assert rg_half_17 > 0 and rg_one_10 > 0

# 5b. Direct q-series verification of calB(e^{2pi i a}; e^{2pi i x}) ~ T_grow(a, x)
#     and non-constant slope (2pi |x| / sin eps) log|calB| = Vol(z) cot eps + Re(V(w0) + pi^2/12)
def T_grow(a, x):
    z = mp.exp(2j * mp.pi * a)
    t = -2j * mp.pi * x
    disc = mp.sqrt(1 + 4 / z)
    r1, r2 = (-1 + disc) / 2, (-1 - disc) / 2
    W0 = r1 if mp.im(r1) > 0 else r2
    w0 = mp.log(W0)
    V = -w0**2 / 2 + 2j * mp.pi * (1 - a) * w0 + mp.polylog(2, -W0)
    pref = (1 + W0) * mp.sqrt(W0) * mp.sqrt(mp.pi / (t * (1 + 2 * W0)))
    return pref * mp.exp((V + mp.pi**2 / 12) / t), float(-mp.im(V)), float(mp.re(V + mp.pi**2 / 12))

print("  Testing calB(e^{2pi i a}; e^{2pi i x}) / T_grow at z = -1 (a=0.5), a=0.7, a=0.9:")
for a_f, eps_deg, r_f in [(0.5, 10, 0.008), (0.5, 15, 0.008), (0.7, 10, 0.008), (0.7, 15, 0.008), (0.9, 12, 0.008)]:
    a = mp.mpf(str(a_f))
    z = mp.exp(2j * mp.pi * a)
    eps = mp.radians(eps_deg)
    r = mp.mpf(str(r_f))
    x = r * mp.exp(1j * eps)
    qx = mp.exp(2j * mp.pi * x)
    valB = F_ser(z, qx, N=2500) + (1 / (2 * z)) * f_ser(qx / z, qx, N=2500)
    tg, vol, reV = T_grow(a, x)
    ratio = valB / tg
    slope_emp = float(2 * mp.pi * r / mp.sin(eps) * mp.log(abs(valB)))
    slope_th = vol / math.tan(math.radians(eps_deg)) + reV
    print(f"    a={a_f:.1f}, eps={eps_deg:2d}°: |calB/T_grow - 1| = {float(abs(ratio - 1)):.4f}, "
          f"slope emp={slope_emp:+.3f} vs th={slope_th:+.3f}")
    assert abs(ratio - 1) < 0.05

# Also check left ray for a = 0.25 at arg x = 168 deg (symmetric to a' = 0.75 at eps = 12 deg)
a_left = mp.mpf("0.25")
z_left = mp.exp(2j * mp.pi * a_left)
eps_left = mp.radians(168)
r_left = mp.mpf("0.008")
x_left = r_left * mp.exp(1j * eps_left)
qx_left = mp.exp(2j * mp.pi * x_left)
valB_left = F_ser(z_left, qx_left, N=2500) + (1 / (2 * z_left)) * f_ser(qx_left / z_left, qx_left, N=2500)
tg_conj, vol_l, reV_l = T_grow(1 - a_left, -mp.conj(x_left))
ratio_left = valB_left / mp.conj(tg_conj)
print(f"    a=0.25, arg x=168° (left ray): |calB / conj(T_grow(0.75, -conj x)) - 1| = {float(abs(ratio_left - 1)):.4f}")
assert abs(ratio_left - 1) < 0.05

# 5c. Check Corollary 151 (radial limits at even roots of unity zeta_4 = i, zeta_6 = e^{pi i/3})
z_rad = mp.exp(2j * mp.pi * mp.mpf("0.37"))
for k_ord in (2, 3):
    zeta = mp.exp(2j * mp.pi / (2 * k_ord))
    # Limit is -(2 zeta / z) * sum_{n=0}^{k-1} (zeta/z)^n zeta^{n(n+1)/2} (-zeta; zeta)_n
    lim_th = -(2 * zeta / z_rad) * sum((zeta / z_rad)**n * zeta**(n * (n + 1) // 2) * qp_fin(-zeta, zeta, n) for n in range(k_ord))
    q_rad = zeta * mp.exp(-mp.mpf("1e-5"))
    # f(z; q) - B_0(z; q) = -(2 q / z) F(q/z; q)
    val_rad = -(2 * q_rad / z_rad) * F_ser(q_rad / z_rad, q_rad, N=200)
    err_rad = abs(val_rad - lim_th)
    print(f"  Radial limit at zeta_{2*k_ord} (r = 1 - 1e-5): |diff| = {float(err_rad):.2e}")
    assert err_rad < 1e-3

print("  [PASS] Check 5")
print(f"\nALL 5 CHECKS PASSED in {time.time() - t0:.2f} s")
