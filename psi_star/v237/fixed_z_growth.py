"""Verification script for docs/addendum-v237.md (radial growth of the fixed-z function
F(zeta; zeta*e^{-t}) at 5 | m, h == +-1 (mod 5), answering v234 §6 item 3).

Run from repo root (with venv activated):
    python psi_star/v237/fixed_z_growth.py | tee psi_star/v237/run_log.txt

Checks:
  1. Lemma P316 (a)-(c): exact identities S_{m-1}(zeta^{-1}; zeta) = zeta*sqrt(5),
     x*S_m'(zeta^{-1}; zeta) + m/sqrt(5) = S_{m-1}'(1; zeta) = (1/phi)*sum (-1)^j zeta^{-j(j+1)/2} S_j S_{j+1},
     the differentiated Theorem 245(d) identity for z*dA/dz at z = zeta, and the simplified
     modulus formula |(2*pi*m^2/beta)^{1/2} * (g(y)/m^2) * z*dA/dz| = sqrt(pi/(5*m)) * phi^{1/m} * |S_{m-1}'(1; zeta)|
     across all odd 5 | m <= 35, h == +-1 (mod 5).
  2. Lemma P316 (d): m = 5 exact value S_4'(1; zeta) = zeta^{-1} - 1, |S_4'(1; zeta)| = 2*sin(pi/5).
  3. Theorem 249: exact complex asymptotic F(zeta; zeta*e^{-t}) against the closed-form prediction
     at 6 cusps (1/5, 4/5, 1/15, 4/15, 1/25, 6/25) and two values of m^2 t (0.016, 0.008), verifying
     both complex ratio -> 1 and error shrinking like O(t) (better than the proved O(t^{1/2})).
  4. Observation M99 (a): non-vanishing of S_{m-1}'(1; zeta) for ALL odd 5 | m <= 85, h == +-1 (mod 5),
     and exact p_5-adic valuations for m = 5, 15, 25, 35, 45, 55, 75 in F_5[z]/(Phi_m(z)).
  5. Observation M99 (b): mirror perturbation F(e^{-t}; zeta*e^{-t}) at 5 | m, h == +-2 (mod 5)
     (h/m = 2/5, 2/15, 7/15) growing at the same rate t^{1/2} * exp(pi^2/(60*m^2*t)).
"""
import time
from math import gcd
import mpmath as mp
import sympy as sp

t0 = time.time()
mp.mp.dps = 50

phi = (1 + mp.sqrt(5)) / 2
w = 1 / phi
beta = (1 + 2 * w) / (1 + w)  # = sqrt(5) / phi


def S_and_deriv(x, zeta, m):
    """Return S_m, S_{m-1}, S_m', S_{m-1}', and list [S_0, ..., S_m]."""
    Sp, Sc = mp.mpc(0), mp.mpc(1)
    dSp, dSc = mp.mpc(0), mp.mpc(0)
    S_list = [Sc]
    for k in range(1, m + 1):
        zk = zeta ** (k - 1)
        Sn = Sc + x * zk * Sp
        dSn = dSc + zk * Sp + x * zk * dSp
        Sp, Sc = Sc, Sn
        dSp, dSc = dSc, dSn
        S_list.append(Sc)
    return Sc, Sp, dSc, dSp, S_list


def g_and_zdAdz(h, m):
    """Compute g(y), z*dA/dz at z = zeta, A(h/m; 1), and A_tilde(h/m; zeta)."""
    zeta = mp.exp(2j * mp.pi * h / m)
    y = w ** (mp.mpf(1) / m)
    g_y = mp.sqrt(y)
    for rho in range(1, m + 1):
        g_y *= ((1 + (zeta ** rho) * y) / (1 + (zeta ** rho))) ** (mp.mpf(rho) / m - mp.mpf('0.5'))
    W1 = mp.mpc(0); B1 = mp.mpc(0); yA1p = mp.mpc(0)
    term = mp.mpc(1); ld = mp.mpc(0)
    for r in range(m):
        W1 += term
        B1 += r * term
        yA1p += (r + ld) * term
        rho = r + 1
        zry = (zeta ** rho) * y
        term *= (zeta * y) * (zeta ** rho) * (1 + zry)
        ld += zry / (1 + zry)
    assert abs(W1) < mp.mpf('1e-44')
    zdAdz = B1 - yA1p / beta

    # A(h/m; 1)
    A1 = mp.mpc(0); t1 = mp.mpc(1)
    for r in range(m):
        A1 += t1
        rho = r + 1
        t1 *= y * (zeta ** rho) * (1 + (zeta ** rho) * y)

    # A_tilde(h/m; zeta): same z = zeta, w, y, with zeta^{-1} in place of zeta
    Atilde = mp.mpc(0); tt = mp.mpc(1); zinv = 1 / zeta
    for r in range(m):
        Atilde += tt
        rho = r + 1
        tt *= (zeta * y) * (zinv ** rho) * (1 + (zinv ** rho) * y)

    return g_y, zdAdz, A1, Atilde


def F_z(z, q, N=45000):
    s = mp.mpc(0); p = mp.mpc(1); zn = mp.mpc(1)
    for n in range(N):
        term = zn * (q ** (n * (n + 1) // 2)) * p
        s += term
        if n > 50 and abs(term) < mp.mpf('1e-45') * max(1, abs(s)):
            break
        zn *= z
        p *= (1 + q ** (n + 1))
    return s


# =====================================================================
# CHECK 1: Lemma P316 (a)-(c) across all odd 5 | m <= 35, h == +-1 (mod 5)
# =====================================================================
max_e_conj = mp.mpf(0)
max_e_deriv = mp.mpf(0)
max_e_sum = mp.mpf(0)
max_e_Atilde = mp.mpf(0)
max_e_zdAdz = mp.mpf(0)
max_e_mod = mp.mpf(0)
n_checked = 0

for m in [5, 15, 25, 35]:
    for h in range(1, m):
        if gcd(h, m) != 1 or (h % 5 not in (1, 4)):
            continue
        n_checked += 1
        zeta = mp.exp(2j * mp.pi * h / m)
        y = w ** (mp.mpf(1) / m)
        x = 1 / zeta
        _, Sm1_x, dSm_x, _, _ = S_and_deriv(x, zeta, m)
        _, _, _, dSm1_1, S_list = S_and_deriv(mp.mpc(1), zeta, m)
        g_y, zdAdz, A1, Atilde = g_and_zdAdz(h, m)

        e_conj = abs(Sm1_x - zeta * mp.sqrt(5))
        e_deriv = abs((x * dSm_x + m / mp.sqrt(5)) - dSm1_1)
        s_sum = (1 / phi) * sum(((-1) ** j) * (zeta ** (-(j * (j + 1) // 2))) * S_list[j] * S_list[j + 1] for j in range(m - 1))
        e_sum = abs(dSm1_1 - s_sum)
        e_Atilde = abs(Atilde - y * mp.conj(A1))
        zdAdz_pred = -(m / ((1 + w) * zeta * y * y * (1 + y) * mp.conj(A1))) * dSm1_1
        e_zdAdz = abs(zdAdz - zdAdz_pred)
        mod_lhs = abs(mp.sqrt(2 * mp.pi * m * m / beta) * (g_y / (m * m)) * zdAdz)
        mod_rhs = mp.sqrt(mp.pi / (5 * m)) * (phi ** (mp.mpf(1) / m)) * abs(dSm1_1)
        e_mod = abs(mod_lhs - mod_rhs)

        max_e_conj = max(max_e_conj, e_conj)
        max_e_deriv = max(max_e_deriv, e_deriv)
        max_e_sum = max(max_e_sum, e_sum)
        max_e_Atilde = max(max_e_Atilde, e_Atilde)
        max_e_zdAdz = max(max_e_zdAdz, e_zdAdz)
        max_e_mod = max(max_e_mod, e_mod)

print(f"[Check 1] Lemma P316 (a)-(c) across {n_checked} fractions (odd 5|m <= 35, h == +-1 mod 5):")
print(f"  max |S_{{m-1}}(z^-1) - z*sqrt(5)| = {mp.nstr(max_e_conj, 5)}")
print(f"  max |x*S_m'(z^-1)+m/sqrt(5) - S_{{m-1}}'(1)| = {mp.nstr(max_e_deriv, 5)}")
print(f"  max |S_{{m-1}}'(1) - sum formula| = {mp.nstr(max_e_sum, 5)}")
print(f"  max |A_tilde(z) - y*conj(A(1))|   = {mp.nstr(max_e_Atilde, 5)}")
print(f"  max |z*dA/dz - formula|           = {mp.nstr(max_e_zdAdz, 5)}")
print(f"  max |modulus formula diff|        = {mp.nstr(max_e_mod, 5)}")
assert max(max_e_conj, max_e_deriv, max_e_sum, max_e_Atilde, max_e_zdAdz, max_e_mod) < mp.mpf('1e-44')

# =====================================================================
# CHECK 2: Lemma P316 (d) — m = 5 exact value S_4'(1; zeta) = zeta^{-1} - 1
# =====================================================================
for h in [1, 4]:
    zeta = mp.exp(2j * mp.pi * h / 5)
    _, _, _, dS4, _ = S_and_deriv(mp.mpc(1), zeta, 5)
    e5 = abs(dS4 - (1 / zeta - 1))
    assert e5 < mp.mpf('1e-48')
c5 = mp.sqrt(mp.pi / 25) * (phi ** (mp.mpf(1) / 5)) * 2 * mp.sin(mp.pi / 5)
print(f"[Check 2] Lemma P316 (d) m=5: S_4'(1; zeta) == zeta^-1 - 1 (exact); leading constant = {mp.nstr(c5, 12)}")

# =====================================================================
# CHECK 3: Theorem 249 — exact complex asymptotic of F(zeta; zeta*e^{-t})
# =====================================================================
print("[Check 3] Theorem 249 complex asymptotic at 6 cusps (m^2*t = 0.016 and 0.008):")
for m, h in [(5, 1), (5, 4), (15, 1), (15, 4), (25, 1), (25, 6)]:
    zeta = mp.exp(2j * mp.pi * h / m)
    g_y, zdAdz, _, _ = g_and_zdAdz(h, m)
    C_pred = mp.sqrt(2 * mp.pi * m * m / beta) * (g_y / (m * m)) * zdAdz
    errs = []
    for m2t in [mp.mpf('0.016'), mp.mpf('0.008')]:
        t = m2t / (m * m)
        val = F_z(zeta, zeta * mp.exp(-t))
        scale = mp.sqrt(t) * mp.exp(mp.pi ** 2 / (60 * m2t))
        rel_err = abs(val / (C_pred * scale) - 1)
        errs.append(rel_err)
    print(f"  h/m={h:2d}/{m:2d}: |C_pred|={mp.nstr(abs(C_pred), 10)}, rel_err(0.016)={mp.nstr(errs[0], 5)}, rel_err(0.008)={mp.nstr(errs[1], 5)}, ratio={mp.nstr(errs[0]/errs[1], 5)}")
    assert errs[1] < mp.mpf('2e-3') and errs[0] / errs[1] > mp.mpf('1.8')

# =====================================================================
# CHECK 4: Observation M99 (a) — non-vanishing for all odd 5|m <= 85, and p_5-adic valuations
# =====================================================================
min_abs = mp.mpf('1e9')
min_case = None
total_fracs = 0
for m in range(5, 86, 10):
    for h in range(1, m):
        if gcd(h, m) != 1 or (h % 5 not in (1, 4)):
            continue
        total_fracs += 1
        zeta = mp.exp(2j * mp.pi * h / m)
        _, _, _, dSm1_1, _ = S_and_deriv(mp.mpc(1), zeta, m)
        if abs(dSm1_1) < min_abs:
            min_abs = abs(dSm1_1)
            min_case = (h, m)
print(f"[Check 4a] Observation M99 (a): S_{{m-1}}'(1; zeta) != 0 at all {total_fracs} fractions (odd 5|m <= 85, h == +-1 mod 5); min |.| = {mp.nstr(min_abs, 10)} at {min_case[0]}/{min_case[1]}")
assert min_abs > mp.mpf('1.17')

# Exact p_5-adic valuations in F_5[z]/(Phi_m(z))
z_sym = sp.Symbol('z')
vals_p5 = {}
for m in [5, 15, 25, 35, 45, 55, 75]:
    phi_m = sp.Poly(sp.cyclotomic_poly(m, z_sym), z_sym, domain=sp.GF(5))
    z_poly = sp.Poly(z_sym, z_sym, domain=sp.GF(5))
    zpow = [sp.Poly(1, z_sym, domain=sp.GF(5))]
    for _ in range(1, m):
        zpow.append(sp.rem(zpow[-1] * z_poly, phi_m))
    Sp = sp.Poly(0, z_sym, domain=sp.GF(5))
    Sc = sp.Poly(1, z_sym, domain=sp.GF(5))
    dSp = sp.Poly(0, z_sym, domain=sp.GF(5))
    dSc = sp.Poly(0, z_sym, domain=sp.GF(5))
    for k in range(1, m):  # stop at k = m - 1 to get S_{m-1}'(1; z)!
        zk = zpow[(k - 1) % m]
        Sn = Sc + sp.rem(zk * Sp, phi_m)
        dSn = dSc + sp.rem(zk * Sp, phi_m) + sp.rem(zk * dSp, phi_m)
        Sp, Sc = Sc, Sn
        dSp, dSc = dSc, dSn
    M = m
    while M % 5 == 0:
        M //= 5
    phi_M = sp.Poly(sp.cyclotomic_poly(M, z_sym), z_sym, domain=sp.GF(5))
    v = 0; cur = dSc
    while cur != 0:
        q_div, r_div = sp.div(cur, phi_M)
        if r_div == 0:
            v += 1; cur = q_div
        else:
            break
    vals_p5[m] = v
print(f"[Check 4b] Exact v_{{p_5}}(S_{{m-1}}'(1; zeta)) in F_5[z]/(Phi_m): {vals_p5}")
assert all(vals_p5[m] == (1 if m % 25 else 9) for m in vals_p5)

# =====================================================================
# CHECK 5: Observation M99 (b) — mirror perturbation F(e^{-t}; zeta*e^{-t}) at 5|m, h == +-2
# =====================================================================
print("[Check 5] Observation M99 (b) mirror F(e^{-t}; zeta*e^{-t}) at 5|m, h == +-2 (mod 5):")
for m, h in [(5, 2), (15, 2), (15, 7)]:
    zeta = mp.exp(2j * mp.pi * h / m)
    c_vals = []
    for m2t in [mp.mpf('0.016'), mp.mpf('0.008')]:
        t = m2t / (m * m)
        val = abs(F_z(mp.exp(-t), zeta * mp.exp(-t)))
        scale = mp.sqrt(t) * mp.exp(mp.pi ** 2 / (60 * m2t))
        c_vals.append(val / scale)
    print(f"  h/m={h:2d}/{m:2d}: |F|/(sqrt(t)*e^(pi^2/60T)) at 0.016, 0.008 = {mp.nstr(c_vals[0], 8)}, {mp.nstr(c_vals[1], 8)}")
    assert abs(c_vals[0] / c_vals[1] - 1) < mp.mpf('0.02')

print(f"\nALL 5 CHECKS PASSED in {time.time() - t0:.2f}s.")
