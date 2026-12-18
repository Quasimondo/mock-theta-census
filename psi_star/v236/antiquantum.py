"""Verification script for docs/addendum-v236.md (antiquantum identities for the z-family
F(z; q), f1(z; q) on all bounded arcs and for all ten of Ramanujan's fifth-order mock
theta functions at odd roots of unity).

Run from repo root (with venv activated):
    python psi_star/v236/antiquantum.py | tee psi_star/v236/run_log.txt

Checks:
  1. Lemma P314: reversal identity f1(z; zeta)/(2z) = F_[m](z; zeta)/(2z^m - 1) and O(t)
     radial continuity across odd m <= 15 and z on |z| = 1 (including z = 1, zeta).
  2. Theorem 247: vertical-integral identity (1 + I_0^vert + I_+^vert + I_-^vert = 1/(1 - 2z^m))
     and O(t) convergence of F(z; zeta e^{-t}) -> F_[m](z; zeta)/(1 - 2z^m) plus exponential
     decay of B(z; zeta e^{-t}) on bounded arcs a_0 < |alpha| <= 1/2 (including alpha = 1/2).
  3. Lemma P315: exact S-transformation B(x) = sqrt(pi/t) * S * D(-1/x) at complex x in H,
     and exact decay asymptotics 4*sqrt(pi/(m*t))*exp(-71*pi^2/(60*m^2*t)) for 2*psi1+f1,
     2*psi0+f0 and 2*sqrt(pi/(m*t))*exp(-71*pi^2/(120*m^2*t)) for phi0+F0(-q)-1, phi1+q*F1(-q).
  4. Theorem 248: antiquantum radial limits for (psi1, f1), (psi0, f0), (phi0, F0), (phi1, F1)
     at odd roots with 5 | m (m = 5, 15, 25), plus reversal identities for F0(-omega), F1(-omega).
  5. Corollary 101: exact finite identities phi0(-zeta^2) = (1/2)f0(zeta) = (psi0)_[m](zeta)
     and phi1(-zeta^2) = -(zeta/2)f1(zeta) = -zeta*(psi1)_[m](zeta) for all primitive odd roots
     m <= 21, plus radial limits of F0, chi0 (5|m, k == +-2) and F1, chi1 (5|m, k == +-1).
"""
import time
from math import gcd
import mpmath as mp

t_start = time.time()
mp.mp.dps = 50


def F_z(z, q, N=15000, tol=mp.mpf('1e-45')):
    s = mp.mpc(0); p = mp.mpc(1); zn = mp.mpc(1)
    for n in range(N):
        term = zn * (q ** (n * (n + 1) // 2)) * p
        s += term
        if n > 30 and abs(term) < tol * max(1, abs(s)):
            break
        zn *= z
        p *= (1 + q ** (n + 1))
    return s


def f1_z(z, q, N=5000, tol=mp.mpf('1e-45')):
    s = mp.mpc(0); p = mp.mpc(1); zinv_n = mp.mpc(1); zinv = 1 / z
    for n in range(N):
        term = zinv_n * (q ** (n * n + n)) / p
        s += term
        if n > 30 and abs(term) < tol * max(1, abs(s)):
            break
        zinv_n *= zinv
        p *= (1 + q ** (n + 1))
    return s


def F_trunc(z, zeta, m):
    s = mp.mpc(0); p = mp.mpc(1); zn = mp.mpc(1)
    for n in range(m):
        s += zn * (zeta ** (n * (n + 1) // 2)) * p
        zn *= z
        p *= (1 + zeta ** (n + 1))
    return s


def psi1(q, N=15000):
    return F_z(mp.mpc(1), q, N=N)


def psi0(q, N=15000):
    return q * F_z(q, q, N=N)


def f1(q, N=5000):
    return f1_z(mp.mpc(1), q, N=N)


def f0(q, N=5000):
    return f1_z(q, q, N=N)


def phi0(q, N=15000):
    s = mp.mpc(0); p = mp.mpc(1)
    for n in range(N):
        term = (q ** (n * n)) * p
        s += term
        if n > 30 and abs(term) < mp.mpf('1e-45') * max(1, abs(s)):
            break
        p *= (1 + q ** (2 * n + 1))
    return s


def phi1(q, N=15000):
    s = mp.mpc(0); p = mp.mpc(1)
    for n in range(N):
        term = (q ** ((n + 1) ** 2)) * p
        s += term
        if n > 30 and abs(term) < mp.mpf('1e-45') * max(1, abs(s)):
            break
        p *= (1 + q ** (2 * n + 1))
    return s


def F0_mock(q, N=15000):
    s = mp.mpc(0); p = mp.mpc(1)
    for n in range(N):
        term = (q ** (2 * n * n)) / p
        s += term
        if n > 30 and abs(term) < mp.mpf('1e-45') * max(1, abs(s)):
            break
        p *= (1 - q ** (2 * n + 1))
    return s


def F1_mock(q, N=15000):
    s = mp.mpc(0); p = mp.mpc(1)
    for n in range(N):
        p *= (1 - q ** (2 * n + 1))
        term = (q ** (2 * n * n + 2 * n)) / p
        s += term
        if n > 30 and abs(term) < mp.mpf('1e-45') * max(1, abs(s)):
            break
    return s


def phi0_trunc(w, m):
    s = mp.mpc(0); p = mp.mpc(1)
    for n in range(m):
        s += (w ** (n * n)) * p
        p *= (1 + w ** (2 * n + 1))
    return s


def phi1_trunc(w, m):
    s = mp.mpc(0); p = mp.mpc(1)
    for n in range(m):
        s += (w ** ((n + 1) ** 2)) * p
        p *= (1 + w ** (2 * n + 1))
    return s


# =====================================================================
# CHECK 1: Lemma P314 — reversal identity & O(t) radial continuity of f1(z; q)
# =====================================================================
max_rev_err = mp.mpf(0)
for m in range(1, 16, 2):
    for h in range(m):
        if gcd(h, m) != 1:
            continue
        zeta = mp.exp(2j * mp.pi * h / m)
        for z in [mp.mpc(1), zeta, mp.mpc(-1), mp.exp(2j * mp.pi * mp.mpf('0.23'))]:
            # Exact convergent value of f1(z; zeta) from block ratio 1/(2z^m)
            s_m = mp.mpc(0); p = mp.mpc(1); zinv_n = mp.mpc(1); zinv = 1 / z
            for n in range(m):
                s_m += zinv_n * (zeta ** (n * n + n)) / p
                zinv_n *= zinv
                p *= (1 + zeta ** (n + 1))
            f1_at_zeta = s_m / (1 - 1 / (2 * (z ** m)))
            rhs = (2 * z / (2 * (z ** m) - 1)) * F_trunc(z, zeta, m)
            err = abs(f1_at_zeta - rhs)
            if err > max_rev_err:
                max_rev_err = err

# Check O(t) radial continuity at three (m, h, z) pairs
rc_ratios = []
for m, h, z in [(1, 0, mp.mpc(1)), (5, 2, mp.mpc(1)), (7, 3, mp.exp(2j * mp.pi * mp.mpf('0.11')))]:
    zeta = mp.exp(2j * mp.pi * h / m)
    lim = (2 * z / (2 * (z ** m) - 1)) * F_trunc(z, zeta, m)
    t1, t2 = mp.mpf('1e-3'), mp.mpf('5e-4')
    r1 = (f1_z(z, zeta * mp.exp(-t1)) - lim) / t1
    r2 = (f1_z(z, zeta * mp.exp(-t2)) - lim) / t2
    rc_ratios.append(abs(r1 - r2) / max(1, abs(r2)))

print(f"[Check 1] Lemma P314 reversal identity (odd m <= 15, 4 z each): max err = {mp.nstr(max_rev_err, 5)}")
print(f"[Check 1] Lemma P314 O(t) radial continuity slope stability: max rel diff = {mp.nstr(max(rc_ratios), 5)}")
assert max_rev_err < mp.mpf('1e-44') and max(rc_ratios) < mp.mpf('0.05')

# =====================================================================
# CHECK 2: Theorem 247 — vertical integral identity & bounded-arc radial limits
# =====================================================================
# 2a. Check Euler partial-fraction vertical-integral identity numerically
max_vert_err = mp.mpf(0)
for alpha in [mp.mpf('0.15'), mp.mpf('0.31'), mp.mpf('0.50')]:
    lam = mp.log(2) + 2j * mp.pi * alpha
    I0 = mp.quad(lambda u: mp.exp(lam * (mp.mpf('0.5') + 1j * u)) * 1j, [0, mp.inf])
    Ip = mp.quad(lambda u: mp.exp(lam * (mp.mpf('0.5') + 1j * u)) * (-mp.exp(-2 * mp.pi * u)) / (1 + mp.exp(-2 * mp.pi * u)) * 1j, [0, mp.inf])
    Im = mp.quad(lambda u: mp.exp(lam * (mp.mpf('0.5') - 1j * u)) * (-mp.exp(-2 * mp.pi * u)) / (1 + mp.exp(-2 * mp.pi * u)) * (-1j), [0, mp.inf])
    tot = 1 + I0 + Ip + Im
    target = 1 / (1 - 2 * mp.exp(2j * mp.pi * alpha))
    err = abs(tot - target)
    if err > max_vert_err:
        max_vert_err = err
print(f"[Check 2a] Theorem 247 vertical-integral identity: max err = {mp.nstr(max_vert_err, 5)}")
assert max_vert_err < mp.mpf('1e-35')

# 2b. Check F(z; zeta e^{-t}) -> F_[m]/(1-2z^m) with O(t) error and exponential decay of B(z; q)
mp.mp.dps = 80
print("[Check 2b] Theorem 247 bounded arcs (a0 < |alpha| <= 1/2):")
for m, h, a in [
    (1, 0, mp.mpf('0.25')),
    (1, 0, mp.mpf('0.50')),   # alpha = 1/2 (z = -1)
    (3, 1, mp.mpf('0.10')),   # alpha = 0.30
    (3, 1, mp.mpf('1') / 6),  # alpha = 1/2 (z^3 = -1, z != -1!)
    (5, 2, mp.mpf('0.07')),   # alpha = 0.35
    (7, 3, mp.mpf('-0.04')),  # alpha = -0.28 (negative alpha!)
]:
    zeta = mp.exp(2j * mp.pi * h / m)
    z = mp.exp(2j * mp.pi * a)
    lim = F_trunc(z, zeta, m) / (1 - 2 * (z ** m))
    t1 = mp.mpf('0.04') / (m * m)
    t2 = mp.mpf('0.02') / (m * m)
    q1, q2 = zeta * mp.exp(-t1), zeta * mp.exp(-t2)
    F1_v, F2_v = F_z(z, q1, tol=mp.mpf('1e-70')), F_z(z, q2, tol=mp.mpf('1e-70'))
    B1_v = F1_v + f1_z(z, q1, tol=mp.mpf('1e-70')) / (2 * z)
    B2_v = F2_v + f1_z(z, q2, tol=mp.mpf('1e-70')) / (2 * z)
    slope1 = (F1_v - lim) / t1
    slope2 = (F2_v - lim) / t2
    rel = abs(slope1 - slope2) / max(1, abs(slope2))
    print(f"  h/m={h}/{m}, a={float(a):+.4f}: |B(0.04)|={mp.nstr(abs(B1_v), 5):>10s}, |B(0.02)|={mp.nstr(abs(B2_v), 5):>10s}, slope rel diff={mp.nstr(rel, 4)}")
    assert abs(B2_v) < abs(B1_v) and rel < mp.mpf('0.08')

# =====================================================================
# CHECK 3: Lemma P315 — exact S-law for B(x) and exact exponential decay rates
# =====================================================================
mp.mp.dps = 50
s1 = mp.sin(mp.pi / 5); s2 = mp.sin(2 * mp.pi / 5)
S_mat = (2 / mp.sqrt(5)) * mp.matrix([[s2, s1], [s1, -s2]])
max_S_err = mp.mpf(0)
for x in [mp.mpc('0.17', '0.41'), mp.mpc('-0.23', '0.55'), mp.mpc('0.0', '0.35'), mp.mpc('0.31', '0.29')]:
    t = -2j * mp.pi * x
    q = mp.exp(2j * mp.pi * x)
    y = -1 / x
    p = mp.exp(1j * mp.pi * y)
    B = mp.matrix([
        mp.exp(2j * mp.pi * x * mp.mpf(11) / 60) * (2 * psi1(q) + f1(q)),
        mp.exp(2j * mp.pi * x * mp.mpf(-1) / 60) * (2 * psi0(q) + f0(q)),
    ])
    D = mp.matrix([
        mp.exp(1j * mp.pi * y * mp.mpf(-1) / 120) * 2 * (phi0(-p) + F0_mock(p) - 1),
        mp.exp(1j * mp.pi * y * mp.mpf(71) / 120) * 2 * (phi1(-p) / p - F1_mock(p)),
    ])
    rhs = mp.sqrt(mp.pi / t) * S_mat * D
    err = max(abs(B[0] - rhs[0]), abs(B[1] - rhs[1]))
    if err > max_S_err:
        max_S_err = err
print(f"[Check 3a] Lemma P315 S-law B(x) = sqrt(pi/t)*S*D(-1/x) (4 points in H): max err = {mp.nstr(max_S_err, 5)}")
assert max_S_err < mp.mpf('1e-46')

print("[Check 3b] Lemma P315 exact decay asymptotics at 5 | m:")
for label, h, m, fn, coeff, denom in [
    ("2psi1+f1",       2,  5, lambda q: 2 * psi1(q) + f1(q),       4,  60),
    ("2psi1+f1",       7, 15, lambda q: 2 * psi1(q) + f1(q),       4,  60),
    ("2psi1+f1",       3, 25, lambda q: 2 * psi1(q) + f1(q),       4,  60),
    ("2psi0+f0",       1,  5, lambda q: 2 * psi0(q) + f0(q),       4,  60),
    ("2psi0+f0",       4, 15, lambda q: 2 * psi0(q) + f0(q),       4,  60),
    ("2psi0+f0",       1, 25, lambda q: 2 * psi0(q) + f0(q),       4,  60),
    ("phi0+F0(-q)-1",  1,  5, lambda q: phi0(q) + F0_mock(-q) - 1, 2, 120),
    ("phi0+F0(-q)-1",  4, 15, lambda q: phi0(q) + F0_mock(-q) - 1, 2, 120),
    ("phi1+q*F1(-q)",  2,  5, lambda q: phi1(q) + q * F1_mock(-q), 2, 120),
    ("phi1+q*F1(-q)",  7, 15, lambda q: phi1(q) + q * F1_mock(-q), 2, 120),
]:
    zeta = mp.exp(2j * mp.pi * h / m)
    t = mp.mpf('0.25') / (m * m)
    val = abs(fn(zeta * mp.exp(-t)))
    pred = coeff * mp.sqrt(mp.pi / (m * t)) * mp.exp(-71 * mp.pi**2 / (denom * m * m * t))
    ratio = val / pred
    print(f"  {label:14s} at {h:2d}/{m:2d} (m^2 t=0.25): |val|={mp.nstr(val, 6)}, ratio val/pred={mp.nstr(ratio, 8)}")
    assert abs(ratio - 1) < mp.mpf('0.01')

# =====================================================================
# CHECK 4: Theorem 248 — F0(-omega), F1(-omega) reversals & all four antiquantum radial limits
# =====================================================================
max_F_rev = mp.mpf(0)
for m in range(1, 18, 2):
    for h in range(m):
        if gcd(h, m) != 1:
            continue
        om = mp.exp(2j * mp.pi * h / m)
        w = -om
        # Convergent values of F0(-om), F1(-om) with block ratio 1/2
        s0 = mp.mpc(0); p = mp.mpc(1)
        for n in range(m):
            s0 += (w ** (2 * n * n)) / p
            p *= (1 - w ** (2 * n + 1))
        F0_val = 2 * s0
        s1_v = mp.mpc(0); p = mp.mpc(1)
        for n in range(m):
            p *= (1 - w ** (2 * n + 1))
            s1_v += (w ** (2 * n * n + 2 * n)) / p
        F1_val = 2 * s1_v
        e0 = abs(F0_val - (1 + phi0_trunc(om, m)))
        e1 = abs(F1_val - (1 / om) * phi1_trunc(om, m))
        max_F_rev = max(max_F_rev, e0, e1)
print(f"[Check 4a] Theorem 248 reversals F0(-om)=1+phi0_[m](om), F1(-om)=om^-1*phi1_[m](om) (odd m<=17): max err = {mp.nstr(max_F_rev, 5)}")
assert max_F_rev < mp.mpf('1e-44')

# Check radial limits of psi1, psi0, phi0, phi1 against negative truncations at m = 5, 15
print("[Check 4b] Theorem 248 antiquantum radial limits at m^2 t = 0.02:")
for label, m, h, fn, target_fn in [
    ("psi1 -> -psi1_[m]", 5, 2, psi1, lambda z, m: -F_trunc(1, z, m)),
    ("psi1 -> -psi1_[m]", 15, 7, psi1, lambda z, m: -F_trunc(1, z, m)),
    ("psi0 -> -psi0_[m]", 5, 1, psi0, lambda z, m: -z * F_trunc(z, z, m)),
    ("psi0 -> -psi0_[m]", 15, 4, psi0, lambda z, m: -z * F_trunc(z, z, m)),
    ("phi0 -> -phi0_[m]", 5, 1, phi0, lambda z, m: -phi0_trunc(z, m)),
    ("phi0 -> -phi0_[m]", 15, 4, phi0, lambda z, m: -phi0_trunc(z, m)),
    ("phi1 -> -phi1_[m]", 5, 2, phi1, lambda z, m: -phi1_trunc(z, m)),
    ("phi1 -> -phi1_[m]", 15, 7, phi1, lambda z, m: -phi1_trunc(z, m)),
]:
    z = mp.exp(2j * mp.pi * h / m)
    t1 = mp.mpf('0.02') / (m * m)
    t2 = mp.mpf('0.01') / (m * m)
    lim = target_fn(z, m)
    d1 = abs(fn(z * mp.exp(-t1)) - lim)
    d2 = abs(fn(z * mp.exp(-t2)) - lim)
    print(f"  {label:18s} at {h:2d}/{m:2d}: |err(t1)|={mp.nstr(d1, 5)}, |err(t2)|={mp.nstr(d2, 5)}, ratio={mp.nstr(d1/d2, 5)}")
    assert abs(d1 / d2 - 2) < mp.mpf('0.15')

# =====================================================================
# CHECK 5: Corollary 101 — finite identities for phi0, phi1 at ALL odd m <= 21
#          and radial limits of F0, chi0, F1, chi1 at 5 | m
# =====================================================================
max_c0 = mp.mpf(0); max_c1 = mp.mpf(0)
for m in range(1, 22, 2):
    for h in range(m):
        if gcd(h, m) != 1:
            continue
        zeta = mp.exp(2j * mp.pi * h / m)
        w = -(zeta ** 2)
        # Terminating sums of length (m+1)/2
        ph0_val = mp.mpc(0); ph1_val = mp.mpc(0); p = mp.mpc(1)
        for n in range((m + 1) // 2):
            ph0_val += (w ** (n * n)) * p
            ph1_val += (w ** ((n + 1) ** 2)) * p
            p *= (1 + w ** (2 * n + 1))
        e0 = abs(ph0_val - zeta * F_trunc(zeta, zeta, m))
        e1 = abs(ph1_val + zeta * F_trunc(1, zeta, m))
        max_c0 = max(max_c0, e0)
        max_c1 = max(max_c1, e1)
print(f"[Check 5a] Corollary 101 finite identities (all primitive odd roots m<=21): max err = {mp.nstr(max_c0, 5)}, {mp.nstr(max_c1, 5)}")
assert max_c0 < mp.mpf('1e-44') and max_c1 < mp.mpf('1e-44')

# Check radial limits of F0, chi0 at omega = zeta^2 (5|m, h == +-1 => 2h == +-2)
# and F1, chi1 at omega = zeta^2 (5|m, h == +-2 => 2h == +-1)
print("[Check 5b] Corollary 101 radial limits of F0, chi0, F1, chi1 at 5 | m:")
for m, h in [(5, 1), (15, 4)]:
    zeta = mp.exp(2j * mp.pi * h / m)
    om = zeta ** 2
    t = mp.mpf('0.01') / (m * m)
    q_om = om * mp.exp(-2 * t)
    F0_v = F0_mock(q_om)
    chi0_v = 2 * F0_v - phi0(-q_om)
    tr0 = zeta * F_trunc(zeta, zeta, m)
    eF0 = abs(F0_v - (1 - tr0))
    echi0 = abs(chi0_v - (2 - 3 * tr0))
    print(f"  omega=e^(2pi i*{2*h%m}/{m}) (from h={h}): |F0-(1-psi0_[m])|={mp.nstr(eF0, 5)}, |chi0-(2-3psi0_[m])|={mp.nstr(echi0, 5)}")
    assert eF0 < mp.mpf('1e-2') and echi0 < mp.mpf('3e-2')

for m, h in [(5, 2), (15, 7)]:
    zeta = mp.exp(2j * mp.pi * h / m)
    om = zeta ** 2
    t = mp.mpf('0.01') / (m * m)
    q_om = om * mp.exp(-2 * t)
    F1_v = F1_mock(q_om)
    chi1_v = 2 * F1_v + phi1(-q_om) / q_om
    tr1 = F_trunc(1, zeta, m)
    eF1 = abs(F1_v + tr1 / zeta)
    echi1 = abs(chi1_v + 3 * tr1 / zeta)
    print(f"  omega=e^(2pi i*{2*h%m}/{m}) (from h={h}): |F1+psi1_[m]/z|={mp.nstr(eF1, 5)}, |chi1+3psi1_[m]/z|={mp.nstr(echi1, 5)}")
    assert eF1 < mp.mpf('1e-2') and echi1 < mp.mpf('3e-2')

print(f"\nALL 5 CHECKS PASSED in {time.time() - t_start:.2f}s.")
