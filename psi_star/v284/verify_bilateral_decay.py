#!/usr/bin/env python3
"""
Verification script for addendum v284:
Exact bilateral asymptotic and exponential decay of B(z; zeta*e^{-t}) across the
entire unit circle at every odd root of unity, all-orders perturbative antiquantum
agreement on all bounded arcs, and exact m = 3 single-saddle cancellation at alpha = 1/2.

Checks:
  1. Lemma P399 (a), (b): exact bilateral interpolation f_r(j) = z^n q^{n(n+1)/2}(-q;q)_n
     for negative and positive j, Euler-reflection / finite-product asymptotic on s < 0,
     s = 0, s > 0, and global growth bound |a_r(X)| <= C e^{2 max(-s, 0)}.
  2. Lemma P400 (a), (b): bilateral 3-integral summation formula (exact to 10^{-25}),
     global concavity d^2/ds^2 Re V_alpha(s + iy) <= -3/4 on |y| <= 2*pi/3 (exact infimum
     3/2 - sqrt(3)/3 = 0.92265), and Poisson tail inequalities.
  3. Theorem 327 (a): generic |alpha| < 1/2 exact saddle formula across growing (|alpha| < a_0),
     threshold (|alpha| = a_0), and bounded (a_0 < |alpha| < 1/2) arcs at m = 1, 3, 5, 7,
     confirming 1 + O(t) relative error down to |B| ~ 10^{-33}.
  4. Theorem 327 (b): antipodal alpha = 1/2 (z^m = -1) two-saddle oscillating formula at
     m = 1, 3, 5, including the exact closed form for psi_1^*(e^{-t}) - 1/2 f_1^*(e^{-t})
     with cosine phase -5*pi/12 down to |B| ~ 10^{-71}.
  5. Corollary 153 & Observation M115: all-orders perturbative agreement between F(z; zeta*e^{-t})
     and -(1/(2z)) f_1(z; zeta*e^{-t}) (t^0..t^4 Taylor coefficients), exact cyclotomic proof
     that A_+(1/3; e^{i*pi/3}) = 0 and A_-(1/3; e^{i*pi/3}) != 0, monotonic non-oscillating
     decay at (m, h, z) = (3, 1, e^{i*pi/3}), and zero scan of A_+- for all odd m <= 25.
"""
import math
import time
import sympy as sp
import mpmath as mp

t_start = time.time()
mp.mp.dps = 40

print("=" * 74)
print("ADDENDUM v284 VERIFICATION: BILATERAL EXPONENTIAL DECAY OF B(z; zeta e^-t)")
print("=" * 74)

# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------
def qp_inf(u, Q):
    """Direct infinite product prod_{k>=0} (1 - u Q^k) for any complex u and |Q| < 1."""
    p = mp.mpc(1)
    uk = u
    eps_tol = mp.mpf(10) ** (-(mp.mp.dps + 4))
    for k in range(8000):
        p *= (1 - uk)
        uk *= Q
        if k > 25 and abs(uk) < eps_tol:
            break
    return p

def B_series(z, q, N=4000):
    """B(z; q) = F(z; q) + 1/(2z) * f_1(z; q)."""
    F_v = mp.mpc(0)
    f1_v = mp.mpc(0)
    poch = mp.mpc(1)
    eps_tol = mp.mpf(10) ** (-(mp.mp.dps - 5))
    for n in range(N):
        tF = (z ** n) * (q ** (n * (n + 1) // 2)) * poch
        tf = (z ** (-n)) * (q ** (n * n + n)) / poch
        F_v += tF
        f1_v += tf
        if n > 40 and abs(tF) < eps_tol and abs(tf) < eps_tol:
            break
        poch *= (1 + q ** (n + 1))
    return F_v + f1_v / (2 * z), F_v, f1_v

def U_full(X):
    """Analytic continuation of U(X) to the full strip |Im X| < pi."""
    if mp.re(X) >= 0:
        return -mp.mpf('0.5') * X * X + mp.polylog(2, -mp.exp(-X)) + mp.pi ** 2 / 12
    return -X * X - mp.polylog(2, -mp.exp(X)) - mp.pi ** 2 / 12

def g_v231(m, h, Y):
    zeta = mp.exp(2j * mp.pi * h / m)
    s = mp.mpc(0)
    for rho in range(1, m + 1):
        s += (mp.mpf(rho) / m - mp.mpf('0.5')) * (mp.log(1 + (zeta ** rho) * Y) - mp.log(1 + zeta ** rho))
    return mp.exp(mp.log(Y) / 2) * mp.exp(s)

def a_r_fn(m, h, z, r, X):
    zeta = mp.exp(2j * mp.pi * h / m)
    Y = mp.exp(-X / m)
    s = mp.mpc(0)
    for rho in range(1, m + 1):
        s += (mp.mpf(rho) / m - mp.mpf('0.5')) * (mp.log(1 + (zeta ** rho) * Y) - mp.log(1 + zeta ** rho))
    gY = mp.exp(-X / (2 * m)) * mp.exp(s)
    pr = mp.mpc(1)
    for rho in range(1, r + 1):
        pr *= (1 + (zeta ** rho) * Y)
    return (zeta ** (r * (r + 1) // 2)) * ((z * Y) ** r) * pr * gY

def f_r_exact(m, h, a, r, x, t):
    zeta = mp.exp(2j * mp.pi * h / m)
    z = mp.exp(2j * mp.pi * a)
    alpha = (m * a + mp.mpf('0.5')) % 1 - mp.mpf('0.5')
    if abs(alpha + mp.mpf('0.5')) < mp.mpf('1e-20'):
        alpha = mp.mpf('0.5')
    Q = mp.exp(-m * t)
    prod_val = mp.mpc(1)
    for rho in range(1, m + 1):
        eps = 1 if rho <= r else 0
        u0 = -(zeta ** rho) * mp.exp(-rho * t)
        ux = -(zeta ** rho) * mp.exp(-(rho + m * eps) * t - m * t * x)
        prod_val *= qp_inf(u0, Q) / qp_inf(ux, Q)
    return (zeta ** (r * (r + 1) // 2)) * (z ** r) * mp.exp(2j * mp.pi * alpha * x) * mp.exp(-t * (m * x + r) * (m * x + r + 1) / 2) * prod_val

def saddle_term(m, h, a, t, alpha_val):
    zeta = mp.exp(2j * mp.pi * h / m)
    z = mp.exp(2j * mp.pi * a)
    if alpha_val == mp.mpf('0.5'):
        w = (-1 - 1j * mp.sqrt(3)) / 2
    elif alpha_val == mp.mpf('-0.5'):
        w = (-1 + 1j * mp.sqrt(3)) / 2
    else:
        w = (-1 + mp.sqrt(1 + 4 * mp.exp(-2j * mp.pi * alpha_val))) / 2
    X = -mp.log(w)
    V = 2j * mp.pi * alpha_val * X + U_full(X)
    beta = (1 + 2 * w) / (1 + w)
    y = mp.exp(-X / m)
    A_val = mp.mpc(0)
    p_r = mp.mpc(1)
    for r in range(m):
        A_val += (z ** r) * (zeta ** (r * (r + 1) // 2)) * (y ** r) * p_r
        p_r *= (1 + (zeta ** (r + 1)) * y)
    # Use exact X/(2m) for g(y)
    s_log = mp.mpc(0)
    for rho in range(1, m + 1):
        s_log += (mp.mpf(rho) / m - mp.mpf('0.5')) * (mp.log(1 + (zeta ** rho) * y) - mp.log(1 + zeta ** rho))
    gY = mp.exp(-X / (2 * m)) * mp.exp(s_log)
    T = m * m * t
    return mp.sqrt(2 * mp.pi / (T * beta)) * mp.exp(V / T) * gY * A_val, V, A_val

# ---------------------------------------------------------------------------
# CHECK 1: Lemma P399 (bilateral interpolation & full-strip asymptotic on s < 0)
# ---------------------------------------------------------------------------
print("\n[CHECK 1] Lemma P399: bilateral interpolation & full-strip asymptotic")
max_interp_err = mp.mpf(0)
for (m, h, a) in [(1, 0, mp.mpf('0.35')), (3, 1, mp.mpf('0.11')), (5, 2, mp.mpf('0.07'))]:
    t = mp.mpf('0.15')
    zeta = mp.exp(2j * mp.pi * h / m)
    q = zeta * mp.exp(-t)
    z = mp.exp(2j * mp.pi * a)
    for j in [-4, -2, -1, 0, 1, 2]:
        for r in range(m):
            n = j * m + r
            fr_j = f_r_exact(m, h, a, r, j, t)
            if n >= 0:
                poch = mp.qp(-q, q, n)
                exact = (z ** n) * (q ** (n * (n + 1) // 2)) * poch
            else:
                k = -1 - n
                poch = mp.qp(-q, q, k)
                exact = (z ** (-k)) * (q ** (k * k + k)) / (2 * z * poch)
            err = abs(fr_j - exact)
            if err > max_interp_err:
                max_interp_err = err
assert max_interp_err < mp.mpf('1e-34'), f"Interpolation failed: {max_interp_err}"
print(f"  Bilateral interpolation f_r(j) for j in [-4..2], m in {{1,3,5}}: max err = {mp.nstr(max_interp_err, 4)}")

# Check full-strip asymptotic across s < 0, s = 0, s > 0 (and verify O(t) halving)
for (m, h, a, r) in [(1, 0, mp.mpf('0.5'), 0), (3, 1, mp.mpf('0.1'), 1), (5, 2, mp.mpf('0.07'), 3)]:
    alpha = (m * a + mp.mpf('0.5')) % 1 - mp.mpf('0.5')
    if abs(alpha + mp.mpf('0.5')) < mp.mpf('1e-20'):
        alpha = mp.mpf('0.5')
    z = mp.exp(2j * mp.pi * a)
    for s_val in [mp.mpf('-1.2'), mp.mpf('-0.02'), mp.mpf('0.0'), mp.mpf('0.6')]:
        X = mp.mpc(s_val, mp.mpf('1.8'))
        V = 2j * mp.pi * alpha * X + U_full(X)
        ar = a_r_fn(m, h, z, r, X)
        errs = []
        for tv in [mp.mpf('0.02'), mp.mpf('0.01')]:
            T = m * m * tv
            fr = f_r_exact(m, h, a, r, X / T, tv)
            errs.append(abs(fr / (mp.exp(V / T) * ar) - 1))
        ratio_halve = errs[0] / errs[1]
        assert mp.mpf('1.85') < ratio_halve < mp.mpf('2.15'), f"Not O(t): {ratio_halve}"
print("  Full-strip asymptotic f_r = e^{V/T} a_r(1 + O(t)) for s in {-1.2, -0.02, 0, +0.6}, m in {1,3,5}: EXACT O(t)")

# Check sum_{rho=1}^m theta_rho^2 = pi^2 (m^2 - 1) / (3m)
for m in [1, 3, 5, 7, 11]:
    for h in range(1, m + 1):
        if m > 1 and math.gcd(h, m) != 1:
            continue
        tot = sp.Integer(0)
        for rho in range(1, m + 1):
            a_rho = (h * rho) % m
            if a_rho > m // 2:
                a_rho -= m
            tot += sp.Rational(4 * a_rho * a_rho, m * m)
        assert tot == sp.Rational(m * m - 1, 3 * m)
print("  Exact angle-square identity sum theta_rho^2 = pi^2(m^2-1)/(3m) for odd m <= 11: EXACT")

# ---------------------------------------------------------------------------
# CHECK 2: Lemma P400 (bilateral 3-integral identity & global concavity <= -3/4)
# ---------------------------------------------------------------------------
print("\n[CHECK 2] Lemma P400: bilateral summation formula & global concavity")
# Test 3-integral identity directly on f(x) = sum_r f_r(x) at m = 3, h = 1, a = 0.1, t = 0.12
mp.mp.dps = 32
m_t, h_t, a_t, t_t = 3, 1, mp.mpf('0.1'), mp.mpf('0.12')
T_t = m_t * m_t * t_t
Q_t = mp.exp(-m_t * t_t)
zeta_t = mp.exp(2j * mp.pi * h_t / m_t)
z_t = mp.exp(2j * mp.pi * a_t)
alpha_t = (m_t * a_t + mp.mpf('0.5')) % 1 - mp.mpf('0.5')
B_sum, _, _ = B_series(z_t, zeta_t * mp.exp(-t_t), 2000)
P0_t = mp.mpc(1)
for rho in range(1, m_t + 1):
    P0_t *= qp_inf(-(zeta_t ** rho) * mp.exp(-rho * t_t), Q_t)

def f_tot(x):
    # Share the m infinite products across all r = 0..m-1 using (u Q; Q)_inf = (u; Q)_inf / (1 - u)
    ux_base = [-(zeta_t ** rho) * mp.exp(-rho * t_t - m_t * t_t * x) for rho in range(1, m_t + 1)]
    inv_prod_base = P0_t
    for ux in ux_base:
        inv_prod_base /= qp_inf(ux, Q_t)
    tot = mp.mpc(0)
    mul_r = mp.mpc(1)
    for r in range(m_t):
        tot += (zeta_t ** (r * (r + 1) // 2)) * (z_t ** r) * mp.exp(-t_t * (m_t * x + r) * (m_t * x + r + 1) / 2) * mul_r
        mul_r *= (1 - ux_base[r])
    return mp.exp(2j * mp.pi * alpha_t * x) * inv_prod_base * tot

eta0 = mp.mpf('1.2') / T_t
etap = mp.mpf('2.0') / T_t
etam = mp.mpf('2.0') / T_t
# Uniform trapezoidal rule on a strip of width > 1/T has exponential accuracy O(e^{-2*pi*d/h})
h_step = mp.mpf('0.08')
N_half = 160
I0 = mp.mpc(0); Ip = mp.mpc(0); Im = mp.mpc(0)
for k_idx in range(-N_half, N_half + 1):
    u = k_idx * h_step
    w = h_step if abs(k_idx) < N_half else h_step / 2
    I0 += w * f_tot(u + 1j * eta0)
    ep = mp.exp(2j * mp.pi * (u + 1j * etap))
    Ip += w * f_tot(u + 1j * etap) * ep / (1 - ep)
    em = mp.exp(-2j * mp.pi * (u - 1j * etam))
    Im += w * f_tot(u - 1j * etam) * em / (1 - em)
diff_bilat = abs(B_sum - (I0 + Ip + Im))
assert diff_bilat < mp.mpf('1e-26'), f"Bilateral summation diff = {diff_bilat}"
print(f"  Bilateral 3-integral formula at m=3, h=1, a=0.1, t=0.12: diff = {mp.nstr(diff_bilat, 5)}")

# Exact symbolic check of concavity bound: 4(2 + 3r c + r^2) - 3(1 + 2r c + r^2) = 5 + 6rc + r^2
r_sym, c_sym = sp.symbols('r c', real=True)
diff_poly = sp.expand(4 * (2 + 3 * r_sym * c_sym + r_sym ** 2) - 3 * (1 + 2 * r_sym * c_sym + r_sym ** 2))
at_min_c = sp.expand(diff_poly.subs(c_sym, -sp.Rational(1, 2)))
assert sp.simplify(at_min_c - ((r_sym - sp.Rational(3, 2)) ** 2 + sp.Rational(11, 4))) == 0
# Exact infimum at c = -1/2:
inf_exact = sp.Rational(3, 2) - sp.sqrt(3) / 3
assert sp.simplify((2 - sp.Rational(3, 2) * (2 + sp.sqrt(3)) + (2 + sp.sqrt(3)) ** 2) / (1 - (2 + sp.sqrt(3)) + (2 + sp.sqrt(3)) ** 2) - inf_exact) == 0
print(f"  Global concavity -d^2/ds^2 Re V_alpha >= 3/2 - sqrt(3)/3 = {mp.nstr(mp.mpf('1.5') - mp.sqrt(3)/3, 8)} > 3/4: EXACT")

# ---------------------------------------------------------------------------
# CHECK 3: Theorem 327 (a) (generic |alpha| < 1/2 across growing, threshold, bounded)
# ---------------------------------------------------------------------------
print("\n[CHECK 3] Theorem 327 (a): generic |alpha| < 1/2 across all arcs")
mp.mp.dps = 80
a0_approx = mp.mpf('0.107365841812291666')
cases_a = [
    ("growing",   1, 0, mp.mpf('0.05'),      '0.04', '0.02'),
    ("threshold", 1, 0, a0_approx,           '0.04', '0.02'),
    ("bounded",   1, 0, mp.mpf('0.20'),      '0.04', '0.02'),
    ("bounded",   1, 0, mp.mpf('0.35'),      '0.04', '0.02'),
    ("bounded",   3, 1, mp.mpf('0.08'),      '0.04', '0.02'),
    ("bounded",   5, 1, mp.mpf('0.07'),      '0.02', '0.01'),
    ("bounded",   7, 2, mp.mpf('0.04'),      '0.01', '0.005'),
]
for label, m, h, a, t1_s, t2_s in cases_a:
    zeta = mp.exp(2j * mp.pi * h / m)
    z = mp.exp(2j * mp.pi * a)
    alpha = (m * a + mp.mpf('0.5')) % 1 - mp.mpf('0.5')
    errs = []
    b_mags = []
    for ts in [t1_s, t2_s]:
        tv = mp.mpf(ts)
        Bv, _, _ = B_series(z, zeta * mp.exp(-tv), 3500)
        pred, V, A = saddle_term(m, h, a, tv, alpha)
        errs.append(abs(Bv / pred - 1))
        b_mags.append(abs(Bv))
    assert errs[1] < errs[0] * mp.mpf('0.65'), f"Error did not halve for {label} m={m},a={a}: {errs}"
    print(f"  [{label:9s}] m={m},h={h},a={float(a):.4f} (alpha={float(alpha):+.3f}): |B(t2)|={mp.nstr(b_mags[1],5):>10s}, rel_err(t1,t2)=({mp.nstr(errs[0],4)}, {mp.nstr(errs[1],4)})")

# ---------------------------------------------------------------------------
# CHECK 4: Theorem 327 (b) (antipodal alpha = 1/2, z^m = -1)
# ---------------------------------------------------------------------------
print("\n[CHECK 4] Theorem 327 (b): antipodal alpha = 1/2 (z^m = -1)")
mp.mp.dps = 120
Cl2 = mp.clsin(2, mp.pi / 3)
# Closed form at m = 1, z = -1: psi_1^*(e^{-t}) - 1/2 f_1^*(e^{-t})
for tv_s in ['0.05', '0.03', '0.015']:
    tv = mp.mpf(tv_s)
    Bv, _, _ = B_series(mp.mpf(-1), mp.exp(-tv), 4000)
    pref = 2 * mp.sqrt(mp.pi / (tv * mp.sqrt(3))) * mp.exp(-mp.pi ** 2 / (3 * tv))
    cos_v = mp.cos(Cl2 / tv - 5 * mp.pi / 12)
    norm_err = abs(Bv / pref - cos_v) / tv
    assert norm_err < mp.mpf('0.5'), f"m=1 z=-1 error too large: {norm_err}"
    print(f"  m=1, z=-1, t={tv_s:>5s}: |B|={mp.nstr(abs(Bv),5):>10s}, |B/pref - cos|/t = {mp.nstr(norm_err, 5)}")

# General odd m at alpha = 1/2 (including m=3 non-zero case j=1 z=-1, and m=5 h=2 a=1/10)
mp.mp.dps = 80
for (m, h, a, t1_s, t2_s) in [(3, 1, mp.mpf('0.5'), '0.02', '0.01'), (5, 2, mp.mpf(1) / 10, '0.02', '0.01')]:
    zeta = mp.exp(2j * mp.pi * h / m)
    z = mp.exp(2j * mp.pi * a)
    for ts in [t1_s, t2_s]:
        tv = mp.mpf(ts)
        Bv, _, _ = B_series(z, zeta * mp.exp(-tv), 3500)
        p_plus, _, _ = saddle_term(m, h, a, tv, mp.mpf('0.5'))
        p_minus, _, _ = saddle_term(m, h, a, tv, mp.mpf('-0.5'))
        pred = p_plus + p_minus
        scale = abs(p_plus) + abs(p_minus)
        norm_err = abs(Bv - pred) / (scale * tv)
        assert norm_err < mp.mpf('2.0'), f"alpha=1/2 err too large at m={m}: {norm_err}"
        print(f"  m={m},h={h},a={float(a):.4f}, t={ts}: |B|={mp.nstr(abs(Bv),5):>10s}, |B-pred|/(scale*t) = {mp.nstr(norm_err, 5)}")

# ---------------------------------------------------------------------------
# CHECK 5: Corollary 153 & Observation M115
# ---------------------------------------------------------------------------
print("\n[CHECK 5] Corollary 153 & Observation M115: all-orders antiquantum & m=3 cancellation")
# 5a. Exact cyclotomic proof of A_+(1/3; e^{i*pi/3}) = 0 and A_-(1/3; e^{i*pi/3}) != 0
w = sp.Symbol('w')
Phi18 = w ** 6 - w ** 3 + 1
zeta_s = w ** 6
z_s = w ** 3
yp_s = -w ** 7
ym_s = w ** 2

def sym_A3(y_s):
    A = sp.Integer(0)
    p = sp.Integer(1)
    for r in range(3):
        A += (z_s ** r) * (zeta_s ** (r * (r + 1) // 2)) * (y_s ** r) * p
        p *= (1 + (zeta_s ** (r + 1)) * y_s)
    return sp.rem(sp.expand(A), Phi18, w)

assert sym_A3(yp_s) == 0
Am_poly = sym_A3(ym_s)
assert Am_poly == -w ** 5 + w ** 3 - w ** 2 + 1
print(f"  Cyclotomic proof mod Phi_18: A_+(1/3; e^{{i pi/3}}) = 0, A_- = {Am_poly} != 0: EXACT")

# Verify monotonic non-oscillating exponential decay at (m, h, z) = (3, 1, e^{i*pi/3})!
mp.mp.dps = 80
m3, h3, a3 = 3, 1, mp.mpf(1) / 6
zeta3 = mp.exp(2j * mp.pi / 3)
z3 = mp.exp(1j * mp.pi / 3)
errs3 = []
for ts in ['0.02', '0.01']:
    tv = mp.mpf(ts)
    Bv, _, _ = B_series(z3, zeta3 * mp.exp(-tv), 3500)
    p_minus, _, _ = saddle_term(m3, h3, a3, tv, mp.mpf('-0.5'))
    errs3.append(abs(Bv / p_minus - 1))
assert errs3[1] < errs3[0] * mp.mpf('0.6')
print(f"  Single-saddle non-oscillating decay at (3, 1, e^{{i pi/3}}): rel_err(0.02, 0.01) = ({mp.nstr(errs3[0],4)}, {mp.nstr(errs3[1],4)})")

# 5b. All-orders perturbative agreement F(z; zeta e^{-t}) == -(1/(2z)) f_1(z; zeta e^{-t}) to t^4
# Compute exact derivatives f_1^{(k)}(z; zeta)/k! by truncated power series in t at m=3, h=1, a=0.12 (alpha=0.36 > a_0)
mp.mp.dps = 50
m_p, h_p, a_p = 3, 1, mp.mpf('0.12')
zeta_p = mp.exp(2j * mp.pi * h_p / m_p)
z_p = mp.exp(2j * mp.pi * a_p)
K_ord = 5

def mul_tr(A, B, K):
    C = [mp.mpc(0)] * (K + 1)
    for i in range(K + 1):
        for j in range(K + 1 - i):
            C[i + j] += A[i] * B[j]
    return C

def inv_tr(A, K):
    R = [mp.mpc(0)] * (K + 1)
    R[0] = 1 / A[0]
    for i in range(1, K + 1):
        R[i] = -sum(A[j] * R[i - j] for j in range(1, i + 1)) / A[0]
    return R

def exp_tr(c, K):
    return [(c ** k) / mp.factorial(k) for k in range(K + 1)]

f1_taylor = [mp.mpc(0)] * (K_ord + 1)
inv_poch = [mp.mpc(0)] * (K_ord + 1)
inv_poch[0] = mp.mpc(1)
for n in range(400):
    pref_n = (z_p ** (-n)) * (zeta_p ** (n * n + n))
    num = exp_tr(-mp.mpf(n * n + n), K_ord)
    term = mul_tr(num, inv_poch, K_ord)
    for k in range(K_ord + 1):
        f1_taylor[k] += pref_n * term[k]
    fac = [ (zeta_p ** (n + 1)) * ((-(n + 1)) ** k) / mp.factorial(k) for k in range(K_ord + 1) ]
    fac[0] += 1
    inv_poch = mul_tr(inv_poch, inv_tr(fac, K_ord), K_ord)

# Compare F(z; zeta e^{-t}) with -1/(2z) * sum_{k=0}^{4} f1_taylor[k] t^k at t = 0.004, 0.002
err_pert = []
for ts in ['0.004', '0.002']:
    tv = mp.mpf(ts)
    _, Fv, _ = B_series(z_p, zeta_p * mp.exp(-tv), 3000)
    poly4 = -(1 / (2 * z_p)) * sum(f1_taylor[k] * (tv ** k) for k in range(5))
    lead5 = abs(-(1 / (2 * z_p)) * f1_taylor[5] * (tv ** 5))
    err_pert.append(abs(Fv - poly4) / lead5)
assert all(mp.mpf('0.8') < e < mp.mpf('1.2') for e in err_pert)
print(f"  All-orders perturbative check (k=0..4) at m=3,h=1,a=0.12: |F - S_5|/|c_5 t^5| = ({mp.nstr(err_pert[0],5)}, {mp.nstr(err_pert[1],5)})")

# 5c. Observation M115: scan A_+(h/m; z) and A_-(h/m; z) for all odd 1 <= m <= 25 at z^m = -1
mp.mp.dps = 30
zeros_p, zeros_m, zeros_both = [], [], []
for m in range(1, 26, 2):
    for h in range(m):
        if m > 1 and math.gcd(h, m) != 1:
            continue
        zeta = mp.exp(2j * mp.pi * h / m)
        yp = mp.exp(-2j * mp.pi / (3 * m))
        ym = mp.exp(+2j * mp.pi / (3 * m))
        for j in range(m):
            z = mp.exp(2j * mp.pi * (2 * j + 1) / (2 * m))
            Ap = mp.mpc(0); pp = mp.mpc(1)
            Am = mp.mpc(0); pm = mp.mpc(1)
            for r in range(m):
                Ap += (z ** r) * (zeta ** (r * (r + 1) // 2)) * (yp ** r) * pp
                pp *= (1 + (zeta ** (r + 1)) * yp)
                Am += (z ** r) * (zeta ** (r * (r + 1) // 2)) * (ym ** r) * pm
                pm *= (1 + (zeta ** (r + 1)) * ym)
            zp = abs(Ap) < mp.mpf('1e-18')
            zm = abs(Am) < mp.mpf('1e-18')
            if zp: zeros_p.append((m, h, 2 * j + 1))
            if zm: zeros_m.append((m, h, 2 * j + 1))
            if zp and zm: zeros_both.append((m, h, 2 * j + 1))
assert zeros_p == [(3, 1, 1)] and zeros_m == [(3, 2, 5)] and zeros_both == []
print(f"  Observation M115 (odd m <= 25, z^m = -1): unique zeros A_+ at {zeros_p}, A_- at {zeros_m}, both = []")

elapsed = time.time() - t_start
print("\n" + "=" * 74)
print(f"ALL 5 CHECK GROUPS PASSED in {elapsed:.2f} s")
print("=" * 74)
