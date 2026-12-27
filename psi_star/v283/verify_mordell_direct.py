#!/usr/bin/env python3
"""
Verification script for addendum v283:
Direct, self-contained proof of v24 Theorem 17 (M_1, M_0 = fifth-order Mordell
integrals) without using any fifth-order mock theta transformation laws.

Checks:
  1. Andrews (1986) Bailey pairs & double sums (6.4) and corrected (6.8) to q^150,
     plus exact square-completion and 2D shift symmetries mod 60.
  2. 2D Euler-Maclaurin Bernoulli-sum expansion of 2*e^{s/120}*phi_0(-e^{-s}) and
     -2*e^{49s/120}*phi_1(-e^{-s}) vs K_0^{(2m)}(0), K_1^{(2m)}(0) to m=8,
     plus -2*e^{-11t/60}*F(1; t) vs B_1(t) to t^8, and numerical 2D EM check.
  3. Mordell integral B_j(t) contour rotation & Gevrey-1 bound on |arg t| <= 162 deg.
  4. Shift identity and Patch D Gevrey-1 constants for M_0(t) from J(b + 1/b),
     plus residue-series match with B_0(t) to t^6.
  5. Exact involution M(t) = sqrt(pi/t) A_1 M(pi^2/t) and exact identification
     M_0(t) = 2 e^{t/60} phi_0(-e^{-2t}) - ..., M_1(t) = -2 e^{49t/60} phi_1(-e^{-2t}) - ...
     from direct quadrature of J(1/b), J(b+1/b), plus uniqueness parameters.
"""
import time
import sympy as sp
import mpmath as mp

t_start = time.time()
mp.mp.dps = 30

print("=" * 72)
print("ADDENDUM v283 VERIFICATION: DIRECT PROOF OF v24 THEOREM 17")
print("=" * 72)

# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------
def chi_A(a):
    r = a % 60
    if r in (1, 11, 19, 29):
        return 1
    if r in (31, 41, 49, 59):
        return -1
    return 0

def chi_B(a):
    r = a % 60
    if r in (7, 13, 17, 23):
        return 1
    if r in (37, 43, 47, 53):
        return -1
    return 0

def K0_fn(v):
    return 2 * mp.cosh(mp.mpf(9) / 10 * v) / (2 * mp.cosh(v) - 1)

def K1_fn(v):
    return 2 * mp.cosh(mp.mpf(3) / 10 * v) / (2 * mp.cosh(v) - 1)

def B_mordell_rot(j, t):
    """Mordell integral B_j(t) evaluated on the rotated ray v = e^{i*theta/2} u."""
    Kfn = K0_fn if j == 0 else K1_fn
    theta = mp.arg(t)
    r_t = abs(t)
    phase = mp.exp(0.5j * theta)
    # B_j(t) = sqrt(3/(5*pi*|t|)) int_0^inf exp(-3 u^2 / (20 |t|)) K_j(e^{i theta/2} u) du
    pref = mp.sqrt(mp.mpf(3) / (5 * mp.pi * r_t))
    # Integrate with adaptive breakpoints scaled to sqrt(|t|)
    scale = mp.sqrt(r_t)
    pts = [0, scale, 5 * scale, 15 * scale, 40 * scale, mp.inf]
    val = mp.quad(lambda u: mp.exp(-mp.mpf(3) * u * u / (20 * r_t)) * Kfn(phase * u), pts)
    return pref * val

def Phi_b(y, b):
    cb = 0.5j * (b + 1 / b)
    q = mp.exp(2j * mp.pi * b * b)
    qt = mp.exp(-2j * mp.pi / (b * b))
    return mp.qp(mp.exp(2 * mp.pi * b * (y + cb)), q) / mp.qp(mp.exp(2 * mp.pi * (y - cb) / b), qt)

def phi0_neg_num(q, N=250):
    res = mp.mpc(0)
    poch = mp.mpc(1)
    for n in range(N):
        term = ((-1) ** n) * (q ** (n * n)) * poch
        res += term
        if n > 10 and abs(term) < mp.mpf('1e-35'):
            break
        poch *= (1 - q ** (2 * n + 1))
    return res

def phi1_neg_num(q, N=250):
    res = mp.mpc(0)
    poch = mp.mpc(1)
    for n in range(N):
        term = ((-1) ** (n + 1)) * (q ** ((n + 1) ** 2)) * poch
        res += term
        if n > 10 and abs(term) < mp.mpf('1e-35'):
            break
        poch *= (1 - q ** (2 * n + 1))
    return res

def psi0_num(q, N=200):
    # psi_0(q) = sum_{n>=0} q^{(n+1)(n+2)/2} (-q; q)_n
    res = mp.mpc(0)
    poch = mp.mpc(1)
    for n in range(N):
        term = (q ** ((n + 1) * (n + 2) // 2)) * poch
        res += term
        if n > 10 and abs(term) < mp.mpf('1e-35'):
            break
        poch *= (1 + q ** (n + 1))
    return res

def psi1_num(q, N=200):
    # psi_1(q) = sum_{n>=0} q^{n(n+1)/2} (-q; q)_n
    res = mp.mpc(0)
    poch = mp.mpc(1)
    for n in range(N):
        term = (q ** (n * (n + 1) // 2)) * poch
        res += term
        if n > 10 and abs(term) < mp.mpf('1e-35'):
            break
        poch *= (1 + q ** (n + 1))
    return res

# ---------------------------------------------------------------------------
# CHECK 1: Andrews (1986) Bailey pairs & double sums (6.4) and corrected (6.8)
# ---------------------------------------------------------------------------
print("\n[CHECK 1] Bailey pairs & Andrews double sums (6.4), corrected (6.8)")
q_sym = sp.Symbol('q')

def qpoch_sym(a, q, n):
    res = sp.Integer(1)
    for k in range(n):
        res *= (1 - a * q ** k)
    return res

def A0_andrews(r):
    s1 = sum((sp.Integer(1) if j % 2 == 0 else sp.Integer(-1)) * q_sym ** (-j * (3 * j + 1) // 2) for j in range(-r, r + 1))
    s2 = sum((sp.Integer(1) if j % 2 == 0 else sp.Integer(-1)) * q_sym ** (-j * (3 * j + 1) // 2) for j in range(-r + 1, r)) if r >= 1 else sp.Integer(0)
    return q_sym ** (r * r + r) * s1 - q_sym ** (r * r - r) * s2

def A1_andrews(r):
    s1 = sum((sp.Integer(1) if j % 2 == 0 else sp.Integer(-1)) * q_sym ** (-j * (3 * j + 1) // 2) for j in range(-r, r + 1))
    return q_sym ** (r * r) * (1 - q_sym ** (2 * r + 1)) / (1 - q_sym) * s1

for n in range(6):
    b0 = sp.simplify(sum(q_sym ** (r * r) * A0_andrews(r) / (qpoch_sym(q_sym, q_sym, n - r) * qpoch_sym(q_sym, q_sym, n + r)) for r in range(n + 1)))
    b1 = sp.simplify(sum(q_sym ** (r * r + r) * A1_andrews(r) / (qpoch_sym(q_sym, q_sym, n - r) * qpoch_sym(q_sym ** 2, q_sym, n + r)) for r in range(n + 1)))
    assert b0 == 1 and b1 == 1, f"Bailey pair check failed at n={n}: {b0}, {b1}"
print("  Bailey pair verification (alpha'_r, 1) for a=1 and a=q (n=0..5): EXACT")

# Power series verification to q^150 using exact integer coefficient arrays
N_MAX = 150

def poly_mul_trunc(a, b, N):
    res = [0] * (N + 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        lim = min(len(b), N + 1 - i)
        for j in range(lim):
            res[i + j] += ai * b[j]
    return res

psi_c = [0] * (N_MAX + 1)
k = 0
while k * (k + 1) // 2 <= N_MAX:
    psi_c[k * (k + 1) // 2] = 1
    k += 1

phi0_c = [0] * (N_MAX + 1)
phi1_c = [0] * (N_MAX + 1)
poch_c = [0] * (N_MAX + 1)
poch_c[0] = 1
n = 0
while n * n <= N_MAX:
    # add (-1)^n q^{n^2} poch_c to phi0_c
    sgn0 = (-1) ** n
    for d in range(N_MAX + 1 - n * n):
        phi0_c[d + n * n] += sgn0 * poch_c[d]
    # add (-1)^{n+1} q^{(n+1)^2} poch_c to phi1_c
    if (n + 1) ** 2 <= N_MAX:
        sgn1 = (-1) ** (n + 1)
        for d in range(N_MAX + 1 - (n + 1) ** 2):
            phi1_c[d + (n + 1) ** 2] += sgn1 * poch_c[d]
    # multiply poch_c by (1 - q^{2n+1})
    step = 2 * n + 1
    new_poch = list(poch_c)
    for d in range(N_MAX + 1 - step):
        new_poch[d + step] -= poch_c[d]
    poch_c = new_poch
    n += 1

lhs0_c = poly_mul_trunc(psi_c, phi0_c, N_MAX)
lhs1_c = poly_mul_trunc(psi_c, phi1_c, N_MAX)

rhs0_c = [0] * (N_MAX + 1)
rhs1_c = [0] * (N_MAX + 1)
n = 0
while 2 * n * n <= N_MAX + 20:
    for j in range(-n, n + 1):
        e0_1 = 5 * n * n + 2 * n - 3 * j * j - j
        e0_2 = e0_1 + 6 * n + 3
        sgn0 = (-1) ** (n + j)
        if 0 <= e0_1 <= N_MAX:
            rhs0_c[e0_1] += sgn0
        if 0 <= e0_2 <= N_MAX:
            rhs0_c[e0_2] += sgn0

        e1_1 = 5 * n * n + 4 * n + 1 - 3 * j * j - j
        e1_2 = e1_1 + 2 * n + 1
        sgn1 = (-1) ** (n + j + 1)
        if 0 <= e1_1 <= N_MAX:
            rhs1_c[e1_1] += sgn1
        if 0 <= e1_2 <= N_MAX:
            rhs1_c[e1_2] += sgn1
    n += 1

assert lhs0_c == rhs0_c, "Mismatch in Andrews (6.4) at -q!"
assert lhs1_c == rhs1_c, "Mismatch in corrected Andrews (6.8) at -q!"
print(f"  psi(q)*phi_0(-q) == double sum (Andrews 6.4): EXACT to q^{N_MAX}")
print(f"  psi(q)*phi_1(-q) == double sum (corrected Andrews 6.8): EXACT to q^{N_MAX}")

# Verify square-completion constants and 2D shift pairs
assert sp.Rational(1, 8) - (sp.Rational(1, 5) - sp.Rational(1, 12)) == sp.Rational(1, 120)
assert sp.Rational(49, 120) - sp.Rational(1, 8) == sp.Rational(1) - sp.Rational(4, 5) + sp.Rational(1, 12)
pairs_0 = [((11, 1), +1), ((29, 19), +1), ((41, 31), -1), ((59, 49), -1)]
pairs_1 = [((17, 7), +1), ((23, 13), +1), ((47, 37), -1), ((53, 43), -1)]
for name, pairs, chi in [("phi_0 (chi_A)", pairs_0, chi_A), ("-phi_1 (chi_B)", pairs_1, chi_B)]:
    assert sum(sgn for _, sgn in pairs) == 0
    # Check corner pair cancellation: (a, b, +1) paired with (60-b, 60-a, -1)
    pair_dict = {ab: sgn for ab, sgn in pairs}
    for (a, b), sgn in pairs:
        assert pair_dict[(60 - b, 60 - a)] == -sgn
    # Check union of coordinates matches chi exactly
    coords = {}
    for (a, b), sgn in pairs:
        coords[a] = sgn
        coords[b] = sgn
    for r in range(1, 60):
        assert coords.get(r, 0) == chi(r)
    print(f"  2D shift decomposition & corner symmetry for {name}: EXACT")

# ---------------------------------------------------------------------------
# CHECK 2: 2D Euler-Maclaurin Bernoulli formula vs phi_j(-e^{-s}), K_j, F(1; t)
# ---------------------------------------------------------------------------
print("\n[CHECK 2] 2D Euler-Maclaurin vs phi_0, phi_1, K_0, K_1, and F(1; t)")
s_sym = sp.Symbol('s')
M_ORD = 8

# Formal s-series of 2*e^{s/120}*phi_0(-e^{-s}) and -2*e^{49s/120}*phi_1(-e^{-s})
phi0_ser = sp.Integer(0)
phi1_ser = sp.Integer(0)
poch_s = sp.Integer(1)
for n in range(M_ORD + 1):
    t0 = sp.series(((-1) ** n) * sp.exp(-n * n * s_sym) * poch_s, s_sym, 0, M_ORD + 1).removeO()
    t1 = sp.series(((-1) ** (n + 1)) * sp.exp(-((n + 1) ** 2) * s_sym) * poch_s, s_sym, 0, M_ORD + 1).removeO()
    phi0_ser = sp.expand(phi0_ser + t0)
    phi1_ser = sp.expand(phi1_ser + t1)
    poch_s = sp.series(poch_s * (1 - sp.exp(-(2 * n + 1) * s_sym)), s_sym, 0, M_ORD + 1).removeO()

ser_phi0 = sp.Poly(sp.series(2 * sp.exp(s_sym / 120) * phi0_ser, s_sym, 0, M_ORD + 1).removeO(), s_sym)
ser_phi1 = sp.Poly(sp.series(-2 * sp.exp(49 * s_sym / 120) * phi1_ser, s_sym, 0, M_ORD + 1).removeO(), s_sym)

# Mordell kernel K_0(v), K_1(v)
v_sym = sp.Symbol('v')
K0_sym = 2 * sp.cosh(sp.Rational(9, 10) * v_sym) / (2 * sp.cosh(v_sym) - 1)
K1_sym = 2 * sp.cosh(sp.Rational(3, 10) * v_sym) / (2 * sp.cosh(v_sym) - 1)
K0_poly = sp.Poly(sp.series(K0_sym, v_sym, 0, 2 * M_ORD + 2).removeO(), v_sym)
K1_poly = sp.Poly(sp.series(K1_sym, v_sym, 0, 2 * M_ORD + 2).removeO(), v_sym)

for m in range(M_ORD + 1):
    c0_phi = ser_phi0.nth(m)
    c1_phi = ser_phi1.nth(m)
    c0_em = -sp.Rational(30 ** m, sp.factorial(m) * (2 * m + 1)) * sum(
        chi_A(a) * sp.bernoulli(2 * m + 1, sp.Rational(a, 60)) for a in range(1, 60) if chi_A(a) != 0
    )
    c1_em = -sp.Rational(30 ** m, sp.factorial(m) * (2 * m + 1)) * sum(
        chi_B(a) * sp.bernoulli(2 * m + 1, sp.Rational(a, 60)) for a in range(1, 60) if chi_B(a) != 0
    )
    c0_K = K0_poly.nth(2 * m) * sp.factorial(2 * m) / sp.factorial(m) * sp.Rational(5, 6) ** m
    c1_K = K1_poly.nth(2 * m) * sp.factorial(2 * m) / sp.factorial(m) * sp.Rational(5, 6) ** m
    assert c0_phi == c0_em == c0_K, f"Mismatch at m={m} (0): {c0_phi}, {c0_em}, {c0_K}"
    assert c1_phi == c1_em == c1_K, f"Mismatch at m={m} (1): {c1_phi}, {c1_em}, {c1_K}"
print(f"  Three-way exact match [phi_j(-e^{{-s}}) == 2D-EM Bernoulli == K_j^(2m)(0)] for m=0..{M_ORD}: EXACT")

# Check v33/v276 trivial series F(1; t) via L F = 1 (c_k(1) from v276 Lemma P376)
z_sym = sp.Symbol('z')
c_z = [sp.Integer(1) / (1 - 2 * z_sym)]
for k in range(1, M_ORD + 1):
    # (1 - 2z) c_k = z * sum_{j=1}^k ((-1)^j + (-2)^j)/j! * (D + 1)^j c_{k-j}
    rhs_k = sp.Integer(0)
    for j in range(1, k + 1):
        # Apply (z d/dz + 1)^j to c_{k-j}
        f = c_z[k - j]
        for _ in range(j):
            f = sp.simplify(z_sym * sp.diff(f, z_sym) + f)
        rhs_k += sp.Rational((-1) ** j + (-2) ** j, sp.factorial(j)) * f
    c_z.append(sp.simplify(z_sym * rhs_k / (1 - 2 * z_sym)))

F1_ser = sum(c_z[k].subs(z_sym, 1) * s_sym ** k for k in range(M_ORD + 1))
M1_from_F = sp.Poly(sp.series(-2 * sp.exp(-sp.Rational(11, 60) * s_sym) * F1_ser, s_sym, 0, M_ORD + 1).removeO(), s_sym)
for m in range(M_ORD + 1):
    c1_t = K1_poly.nth(2 * m) * sp.factorial(2 * m) / sp.factorial(m) * sp.Rational(5, 3) ** m
    assert M1_from_F.nth(m) == c1_t, f"Mismatch in -2 e^(-11t/60) F(1; t) at m={m}"
print(f"  -2*e^{{-11t/60}}*F(1; t) == B_1(t) formal series (m=0..{M_ORD}): EXACT")

# Numerical check of K_j(v) == sum chi_j(n) e^{-nv/10} and 1D Poisson for psi(e^{-s})
for v_test in [mp.mpf('0.7'), mp.mpf('2.3')]:
    sA = sum(chi_A(n) * mp.exp(-n * v_test / 10) for n in range(1, 1500) if chi_A(n) != 0)
    sB = sum(chi_B(n) * mp.exp(-n * v_test / 10) for n in range(1, 1500) if chi_B(n) != 0)
    assert abs(K0_fn(v_test) - sA) < mp.mpf('1e-28')
    assert abs(K1_fn(v_test) - sB) < mp.mpf('1e-28')
print("  K_0(v) = sum chi_A(n) e^{-nv/10}, K_1(v) = sum chi_B(n) e^{-nv/10}: <= 1e-28")

s_small = mp.mpf('0.05')
psi_val = sum(mp.exp(-s_small * k * (k + 1) / 2) for k in range(200))
psi_pois = mp.exp(s_small / 8) * mp.sqrt(mp.pi / (2 * s_small)) * (1 + 2 * sum(((-1) ** n) * mp.exp(-2 * mp.pi ** 2 * n * n / s_small) for n in range(1, 5)))
assert abs(psi_val - psi_pois) < mp.mpf('1e-28')
print(f"  1D Poisson summation for psi(e^{{-s}}) at s=0.05: diff = {mp.nstr(abs(psi_val - psi_pois), 5)}")

# Numerical check of I_even(X) = 1/2 * sqrt(pi/2) * exp(30 X^2)
for X_val in [mp.mpf('0.1'), mp.mpf('0.35')]:
    I_p = mp.quad(lambda Y: mp.exp(-2 * (X_val ** 2 + 8 * X_val * Y + Y ** 2)), [0, mp.inf])
    I_m = mp.quad(lambda Y: mp.exp(-2 * (X_val ** 2 - 8 * X_val * Y + Y ** 2)), [0, 5, mp.inf])
    I_even = 0.5 * (I_p + I_m)
    exact_even = 0.5 * mp.sqrt(mp.pi / 2) * mp.exp(30 * X_val ** 2)
    assert abs(I_even - exact_even) < mp.mpf('1e-28')
print("  Even-part Gaussian identity (I(X)+I(-X))/2 = (1/2)sqrt(pi/2)e^{30 X^2}: <= 1e-28")

# ---------------------------------------------------------------------------
# CHECK 3: Mordell integral B_j(t) contour rotation & Gevrey-1 bound
# ---------------------------------------------------------------------------
print("\n[CHECK 3] Mordell integral B_j(t) contour rotation & Gevrey-1 remainder")
# Compare original real-axis L(r, 10t) with rotated ray for Re t > 0
for t_val in [mp.mpf('0.2'), mp.mpc('0.15', '0.15'), mp.mpc('0.05', '-0.12')]:
    for j, r_val in [(0, mp.mpf(1) / 5), (1, mp.mpf(2) / 5)]:
        L_orig = mp.quad(lambda s: mp.exp(-15 * t_val * s * s) * 2 * mp.cosh(3 * (r_val - mp.mpf('0.5')) * 10 * t_val * s) / (2 * mp.cosh(10 * t_val * s) - 1), [0, 1, 5, mp.inf])
        B_orig = mp.sqrt(60 * t_val / mp.pi) * L_orig
        B_rot = B_mordell_rot(j, t_val)
        assert abs(B_orig - B_rot) < mp.mpf('1e-26'), f"Rotation diff: {abs(B_orig - B_rot)}"
print("  Contour rotation B_j(t) matches original L(r_j, 10t) on Re t > 0: <= 1e-26")

# Check Gevrey-1 remainder bound on |arg t| <= 162 deg (delta = 9 deg)
theta_0_deg = 162
delta = mp.mpf(180 - theta_0_deg) / 2 * mp.pi / 180  # 9 deg
r_disk = (mp.pi / 6) * mp.sin(delta)
# Compute empirical sup M_delta on the r_disk-neighborhood of |arg v| <= 81 deg
# Test Gevrey-1 remainder ratio at |t| = 0.02 across theta = 0, +45, -90, -155 deg
B0_coeffs = [mp.mpf(int(K0_poly.nth(2 * m).p)) / mp.mpf(int(K0_poly.nth(2 * m).q)) * mp.factorial(2 * m) / mp.factorial(m) * (mp.mpf(5) / 3) ** m for m in range(M_ORD + 1)]
B1_coeffs = [mp.mpf(int(K1_poly.nth(2 * m).p)) / mp.mpf(int(K1_poly.nth(2 * m).q)) * mp.factorial(2 * m) / mp.factorial(m) * (mp.mpf(5) / 3) ** m for m in range(M_ORD + 1)]

for th_deg in [0, 45, -90, -155]:
    t_test = mp.mpf('0.01') * mp.exp(1j * mp.mpf(th_deg) * mp.pi / 180)
    b0 = B_mordell_rot(0, t_test)
    b1 = B_mordell_rot(1, t_test)
    p0 = sum(B0_coeffs[m] * t_test ** m for m in range(6))
    p1 = sum(B1_coeffs[m] * t_test ** m for m in range(6))
    err0 = abs(b0 - p0)
    err1 = abs(b1 - p1)
    # First omitted term is c_6 * t^6
    lead0 = abs(B0_coeffs[6] * t_test ** 6)
    lead1 = abs(B1_coeffs[6] * t_test ** 6)
    ratio0 = err0 / lead0
    ratio1 = err1 / lead1
    assert 0.5 < ratio0 < 2.0 and 0.5 < ratio1 < 2.0
    print(f"  theta={th_deg:+4d} deg, |t|=0.01: |B_0-S_6|/|c_6 t^6| = {mp.nstr(ratio0, 5)}, |B_1-S_6|/|c_6 t^6| = {mp.nstr(ratio1, 5)}")

# ---------------------------------------------------------------------------
# CHECK 4: Shift identity & Patch D Gevrey-1 constants for M_0(t) from J(b+1/b)
# ---------------------------------------------------------------------------
print("\n[CHECK 4] Shift identity, Patch D constants & residue series for M_0(t)")

# Explicit Patch D constants for M_0(t)
kappa = mp.mpf('0.120')
t1_bound = mp.mpf('0.03')
kappa_prime = kappa - t1_bound  # 0.090
alpha_max = mp.mpf(82) * mp.pi / 180
d_val = min(mp.mpf(1), mp.pi * mp.cos(alpha_max) / 2)
c3_val = 2 * mp.exp(-d_val / 2) * mp.sin(d_val / 2)
L_d = 2 + 1 / c3_val
c1_val = mp.mpf('0.005')
nu_val = mp.log(2) - L_d * c1_val
c_T = mp.mpf('0.3')
lam_T = mp.exp(c_T) / (1 + mp.exp(-c_T) * mp.cos(c_T))
assert L_d * c1_val <= kappa_prime / 2
assert nu_val >= mp.log(2) / 2
assert c1_val < mp.pi * mp.cos(alpha_max) - d_val
assert lam_T < 1
print(f"  Patch D constants: kappa'={kappa_prime}, d={mp.nstr(d_val, 6)}, L(d)={mp.nstr(L_d, 6)}, c1={c1_val}, nu={mp.nstr(nu_val, 6)}, lam(0.3)={mp.nstr(lam_T, 6)}")

# Verify shift identity for J(b+1/b) at two points in Patch D (Block D-2 and Block D-1)
def tau_n_num(n, q):
    return (q ** (n * n + n)) / (2 * mp.qp(-q, q, n))

def D_N_num(w, t, N):
    res = mp.mpc(1)
    for j in range(1, N + 1):
        z = mp.exp(-w - t * (j - mp.mpf('0.5')))
        res *= z * z / (1 + z)
    return res

def compute_M_quad(x, gam_deg):
    b = mp.sqrt(x)
    t = -2j * mp.pi * x
    q = mp.exp(-t)
    C0 = mp.mpf(1) / mp.sqrt(2) * mp.exp(mp.pi ** 2 / (12 * t) + t / 24)
    gam = mp.mpf(gam_deg) * mp.pi / 180
    eg = mp.exp(-1j * gam)
    def H1(s):
        return -1j * C0 * mp.exp(0.5 * t * s * s + 2 * mp.pi * s) / (Phi_b(b * s, b) * (1 + mp.exp(2 * mp.pi * s)))
    pts = [-20, -4, 0, 4, 20]
    int1 = mp.quad(lambda r: H1(r * eg) * eg, pts)
    int0 = mp.quad(lambda r: H1(r * eg) * mp.exp(1j * t * r * eg) * eg, pts)
    M1 = -2 * mp.exp(-mp.mpf(11) / 60 * t) * mp.exp(t / 8) * int1
    M0 = -2 * mp.exp(-mp.mpf(29) / 60 * t) * mp.exp(t / 8) * int0
    return M0, M1, int0, H1, t, q, eg, pts

for x_pt, gam_deg in [(mp.mpc('0.08', '0.15'), 50), (mp.mpc('0.03', '0.18'), 75)]:
    M0_q, M1_q, int0, H1, t_pt, q_pt, eg, pts = compute_M_quad(x_pt, gam_deg)
    for N_sh in [1, 2]:
        lhs_sh = mp.exp(t_pt / 8) * int0
        rhs_res = sum((-mp.exp(t_pt / 2) * (q_pt ** (-n))) * tau_n_num(n, q_pt) for n in range(N_sh))
        rhs_int = (q_pt ** (-N_sh)) * mp.exp(t_pt / 8) * mp.quad(
            lambda r: H1(r * eg) * mp.exp(1j * t_pt * r * eg) * D_N_num(1j * t_pt * r * eg, t_pt, N_sh) * eg,
            pts
        )
        diff_sh = abs(lhs_sh - (rhs_res + rhs_int))
        assert diff_sh < mp.mpf('1e-24'), f"Shift identity failed: {diff_sh}"
    print(f"  x={x_pt} (gamma={gam_deg} deg): shift identity for J(b+1/b) (N=1,2) <= {mp.nstr(diff_sh, 5)}")

# Verify formal residue sum of M_0(t) = -2*e^{-29t/60} * sum_{n>=0} (-e^{t/2} q^{n^2}) / (2 (-q; q)_n) matches B_0(t)
# Compute Taylor coefficients of sum_{n>=0} tau_n^(0)(t) numerically via Cauchy circle? Better: exact symbolic via recurrence!
# Actually check exact sum_{n=0}^{80} [t^k] (-e^{t/2} q^{n^2} / (2 (-q;q)_n)) numerically to 25 digits!
def taylor_M0_from_residues(K_max=6, N_terms=140):
    # Compute Taylor series of -2*e^{-29t/60} * sum_{n=0}^{N_terms} (-e^{t/2} e^{-n^2 t} / (2 (-e^{-t}; e^{-t})_n))
    # by multiplying truncated power series in mpmath!
    def mul_tr(a, b, K):
        res = [mp.mpf(0)] * (K + 1)
        for i in range(K + 1):
            for j in range(K + 1 - i):
                res[i + j] += a[i] * b[j]
        return res
    def inv_tr(a, K):
        res = [mp.mpf(0)] * (K + 1)
        res[0] = 1 / a[0]
        for i in range(1, K + 1):
            s = sum(a[j] * res[i - j] for j in range(1, i + 1))
            res[i] = -s / a[0]
        return res
    def exp_tr(c, K):
        return [(c ** k) / mp.factorial(k) for k in range(K + 1)]

    total = [mp.mpf(0)] * (K_max + 1)
    # inv_poch_n = 1 / (-e^{-t}; e^{-t})_n
    inv_poch = [mp.mpf(0)] * (K_max + 1)
    inv_poch[0] = mp.mpf(1)
    for n in range(N_terms + 1):
        # term_n = -0.5 * exp((1/2 - n^2) t) * inv_poch
        num = exp_tr(mp.mpf('0.5') - n * n, K_max)
        prod = mul_tr(num, inv_poch, K_max)
        for k in range(K_max + 1):
            total[k] -= mp.mpf('0.5') * prod[k]
        # update inv_poch for n+1: divide by (1 + e^{-(n+1)t})
        fac = exp_tr(-(n + 1), K_max)
        fac[0] += 1
        inv_poch = mul_tr(inv_poch, inv_tr(fac, K_max), K_max)
    # multiply by -2 * exp(-29t/60)
    pref = exp_tr(-mp.mpf(29) / 60, K_max)
    M0_res = mul_tr(pref, total, K_max)
    return [-2 * x for x in M0_res]

M0_res_coeffs = taylor_M0_from_residues(K_max=6, N_terms=180)
max_res_err = max(abs(M0_res_coeffs[k] - B0_coeffs[k]) for k in range(7))
assert max_res_err < mp.mpf('1e-22'), f"Residue series mismatch: {max_res_err}"
print(f"  M_0(t) residue-series Taylor coeffs (k=0..6) vs B_0(t): max err = {mp.nstr(max_res_err, 5)}")

# ---------------------------------------------------------------------------
# CHECK 5: Exact involution M(t) = sqrt(pi/t) A_1 M(pi^2/t) & phi_0, phi_1 identity
# ---------------------------------------------------------------------------
print("\n[CHECK 5] Exact involution M(t) = sqrt(pi/t) A_1 M(pi^2/t) & phi_0, phi_1 identity")
s1 = mp.sin(mp.pi / 5)
s2 = mp.sin(2 * mp.pi / 5)
A1 = (2 / mp.sqrt(5)) * mp.matrix([[s1, s2], [s2, -s1]])

# Test at x = 0.25i (t = pi/2, t' = 2*pi, x' = i) and x = 0.08 + 0.15i
for x_pt, g1, g2 in [(mp.mpc('0', '0.25'), 60, 60), (mp.mpc('0.08', '0.15'), 50, 75)]:
    x_dual = -1 / (4 * x_pt)
    M0_a, M1_a, *_ = compute_M_quad(x_pt, g1)
    M0_b, M1_b, *_ = compute_M_quad(x_dual, g2)
    t_pt = -2j * mp.pi * x_pt
    M_vec = mp.matrix([M0_a, M1_a])
    M_dual_vec = mp.matrix([M0_b, M1_b])
    inv_diff = mp.norm(M_vec - mp.sqrt(mp.pi / t_pt) * A1 * M_dual_vec)
    assert inv_diff < mp.mpf('1e-24'), f"Involution failed: {inv_diff}"

    # Check exact identity M_0(t) = 2 e^{t/60} phi_0(-e^{-2t}) - 2 sqrt(pi/t) (2/sqrt(5)) (s1 q'^{-1/60} psi_0(q') + s2 q'^{11/60} psi_1(q'))
    q_prime = mp.exp(-mp.pi ** 2 / t_pt)
    p_prime = mp.exp(-2 * t_pt)
    ph0 = mp.exp(t_pt / 60) * phi0_neg_num(p_prime)
    ph1 = mp.exp(49 * t_pt / 60) * phi1_neg_num(p_prime)
    ps0 = mp.exp(mp.pi ** 2 / (60 * t_pt)) * psi0_num(q_prime)
    ps1 = mp.exp(-11 * mp.pi ** 2 / (60 * t_pt)) * psi1_num(q_prime)
    rhs_M0 = 2 * ph0 - 2 * mp.sqrt(mp.pi / t_pt) * (2 / mp.sqrt(5)) * (s1 * ps0 + s2 * ps1)
    rhs_M1 = -2 * ph1 - 2 * mp.sqrt(mp.pi / t_pt) * (2 / mp.sqrt(5)) * (s2 * ps0 - s1 * ps1)
    err_id = max(abs(M0_a - rhs_M0), abs(M1_a - rhs_M1))
    assert err_id < mp.mpf('1e-24'), f"Exact phi/psi identity failed: {err_id}"

    # Also check against Mordell integrals B_0, B_1
    err_B = max(abs(M0_a - B_mordell_rot(0, t_pt)), abs(M1_a - B_mordell_rot(1, t_pt)))
    assert err_B < mp.mpf('1e-24')
    print(f"  x={x_pt}: involution err={mp.nstr(inv_diff, 4)}, phi/psi id err={mp.nstr(err_id, 4)}, |M-B|={mp.nstr(err_B, 4)}")

# Check uniqueness parameters: phi_0 = 105 deg, rho = 9/10
phi0_deg = mp.mpf(105)
rho_u = mp.mpf(9) / 10
cos_prod = mp.cos(rho_u * phi0_deg * mp.pi / 180)
assert rho_u < 1 and cos_prod < 0
print(f"  Uniqueness sector: width=210 deg, phi_0=105 deg, rho=9/10, cos(rho*phi_0)={mp.nstr(cos_prod, 6)} < 0")

elapsed = time.time() - t_start
print("\n" + "=" * 72)
print(f"ALL 5 CHECK GROUPS PASSED in {elapsed:.2f} s")
print("=" * 72)
