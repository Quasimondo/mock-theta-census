#!/usr/bin/env python3
r"""
Verification script for Addendum v247:
Complete unconditional proofs of both parts of Observation M101 (v245):
  - Theorem 269: Exact Q(sqrt(10)) Hecke-Rogers identities for
      theta_4(0, q) * phi_{10,even}(q) and theta_4(0, q) * psi_{10,even}(q),
    proved via Zwegers completion + pole-clearing on
      Gamma' = Gamma_0(80) \cap {d = +-1 mod 5} (index 288, weight 3/2, bound 36).
  - Corollary 110: Vanishing classes and mod-8 representations of Phi_6 and Psi_0.
  - Lemma P336: Exact integrality and mod-2 Hurwitz congruence for the
      weight-2 Eisenstein combination E_B in M_2(Gamma_0(80), chi_40) on D = 3 mod 8.
  - Theorem 270: Exact integer formula for 3*c_D(F_10) on D = 3 mod 8,
      mod-2 congruence 3*c_D(F_10) == 3*H(D) (mod 2) via Sturm's theorem mod 2
      on h^2 in M_4(Gamma_0(160)) (bound 96, threshold D <= 48), and
      unconditional proof of the odd-j Hurwitz parity identity of M101(2).
  - Corollary 111: Extension of v245 Theorem 266 mod-8 Hurwitz congruence
      to n = 8k + 2 (phi_10) and n = 8k + 4 (psi_10).

Run:
    source /home/mario/venvs/general/bin/activate && python psi_star/v247/proof_m101.py
"""

import math
import time
import mpmath as mp
from sympy import divisors

t0 = time.time()


def chi8(d):
    d = int(d)
    if d % 2 == 0:
        return 0
    return 1 if d % 8 in (1, 7) else -1


def chi5(d):
    return (0, 1, -1, -1, 1)[int(d) % 5]


def chi40(d):
    return chi8(d) * chi5(d)


def chi_pm(d):
    r = d % 5
    if r == 1:
        return 1
    if r == 4:
        return -1
    raise ValueError(f"d={d} not +-1 mod 5")


def eps_d(d):
    return 1 if d % 4 == 1 else 1j


def jacobi_sym(a, n):
    """Exact Kronecker/Jacobi symbol (a/n) for odd positive n."""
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


def compute_phi_psi_10(M):
    """Exact coefficients of phi_10(q) and psi_10(q) up to q^M."""
    phi = [0] * (M + 1)
    psi = [0] * (M + 1)
    term = [0] * (M + 1)
    term[0] = 1
    n = 0
    while True:
        step = 2 * n + 1
        for k in range(step, M + 1):
            term[k] += term[k - step]
        sh_phi = n * (n + 1) // 2
        sh_psi = (n + 1) * (n + 2) // 2
        if sh_phi > M:
            break
        for k in range(0, M + 1 - sh_phi):
            phi[k + sh_phi] += term[k]
        if sh_psi <= M:
            for k in range(0, M + 1 - sh_psi):
                psi[k + sh_psi] += term[k]
        n += 1
    return phi, psi


def mul_series(a, b, N):
    out = [0] * (N + 1)
    for i in range(N + 1):
        ai = a[i]
        if ai == 0:
            continue
        for j in range(N + 1 - i):
            bj = b[j]
            if bj:
                out[i + j] += ai * bj
    return out


def compute_12H_exact(N):
    """Exact values of 12*H(d) for 0 <= d <= N by reduced binary quadratic forms."""
    H12 = [0] * (N + 1)
    H12[0] = -1
    for a in range(1, math.isqrt(N // 3) + 1):
        for c in range(a, N // (4 * a) + 1):
            d = 4 * a * c
            H12[d] += 6 if a == c else 12
        for b in range(1, a):
            cmax = (N + b * b) // (4 * a)
            for c in range(a, cmax + 1):
                d = 4 * a * c - b * b
                H12[d] += 12 if a == c else 24
        cmax = (N + a * a) // (4 * a)
        for c in range(a, cmax + 1):
            d = 4 * a * c - a * a
            H12[d] += 4 if a == c else 12
    return H12


def nh5(D):
    """sum_{20k^2 - x^2 = D, k > 0, 0 < x < 4k} (5k - x)."""
    # 20k^2 - x^2 > 4k^2 => k <= sqrt(D / 4)
    total = 0
    for k in range(1, math.isqrt(D // 4) + 2):
        x2 = 20 * k * k - D
        if x2 > 0:
            x = math.isqrt(x2)
            if x * x == x2 and 0 < x < 4 * k:
                total += 5 * k - x
    return total


def nh10_times3(D):
    """sum_{5j^2 - 2m^2 = D, j > 0 odd, 0 < 2m < 3j} (5j - 3m)/2 for D = 3 mod 8."""
    # 5j^2 - 2m^2 > 1/2 j^2 => j < sqrt(2D)
    total = 0
    for j in range(1, math.isqrt(2 * D) + 2, 2):
        val = 5 * j * j - D
        if val > 0 and val % 2 == 0:
            m2 = val // 2
            m = math.isqrt(m2)
            if m * m == m2 and 0 < 2 * m < 3 * j:
                assert (5 * j - 3 * m) % 2 == 0
                total += (5 * j - 3 * m) // 2
    return total


print("=" * 72)
print("ADDENDUM v247 VERIFICATION (Closing Observation M101 of v245)")
print("=" * 72)

# ---------------------------------------------------------------------------
# CHECK 1: Theorem 269 & Corollary 110 — Exact q-series to M = 1000
# ---------------------------------------------------------------------------
M_full = 3000
M_even = 1000
phi, psi = compute_phi_psi_10(M_full)
phi_even_long = [phi[2 * m] for m in range(M_full // 2 + 1)]
psi_even_long = [psi[2 * m] for m in range(M_full // 2 + 1)]
phi_even = phi_even_long[:M_even + 1]
psi_even = psi_even_long[:M_even + 1]

t4 = [0] * (M_even + 1)
t3 = [0] * (M_even + 1)
t4[0] = t3[0] = 1
k = 1
while k * k <= M_even:
    t4[k * k] = 2 * ((-1) ** k)
    t3[k * k] = 2
    k += 1

lhs_phi = mul_series(t4, phi_even, M_even)
lhs_psi = mul_series(t4, psi_even, M_even)

rhs_phi = [0] * (M_even + 1)
rhs_psi = [0] * (M_even + 1)
# x^2 - 10y^2 > x^2 - (9/10)x^2 = x^2 / 10 => x <= sqrt(10*(10*M_even + 1))
xmax = math.isqrt(100 * M_even + 10) + 2
for x in range(1, xmax + 1):
    r = x % 10
    if r not in (1, 3, 7, 9):
        continue
    ymax = (3 * x - 1) // 10
    for y in range(-ymax, ymax + 1):
        val = x * x - 10 * y * y
        sgn_y = 1 if y % 2 == 0 else -1
        if r in (1, 9):
            m = (val - 1) // 10
            if 0 <= m <= M_even:
                rhs_phi[m] += sgn_y * (1 if r == 1 else -1)
        else:
            m = (val + 1) // 10
            if 0 <= m <= M_even:
                rhs_psi[m] += sgn_y * (1 if r == 7 else -1)

assert lhs_phi == rhs_phi, "Theorem 269 phi_even mismatch!"
assert lhs_psi == rhs_psi, "Theorem 269 psi_even mismatch!"

# Verify vanishing classes & parity of A_{phi,3}, A_{psi,0} & Corollary 110 mod-8 reps
for m in range(M_even + 1):
    if m % 4 in (1, 2):
        assert rhs_phi[m] == 0
    if m % 4 in (2, 3):
        assert rhs_psi[m] == 0

K4 = M_even // 4
A_phi3 = [rhs_phi[4 * k + 3] for k in range(K4)]
A_psi0 = [rhs_psi[4 * k] for k in range(K4)]
assert all(v % 2 == 0 for v in A_phi3)
assert all(v % 2 == 0 for v in A_psi0)

t3_small = [0] * K4
t3_small[0] = 1
k = 1
while k * k < K4:
    t3_small[k * k] = 2
    k += 1

pred_phi6 = mul_series(t3_small, A_phi3, K4 - 1)
pred_psi0 = mul_series(t3_small, A_psi0, K4 - 1)
for k in range(K4):
    assert (phi[8 * k + 6] - pred_phi6[k]) % 8 == 0
    assert (psi[8 * k] - pred_psi0[k]) % 8 == 0

print(f"[Check 1 PASS] Theorem 269 exact q-series match to M = {M_even} "
      f"(> 27x valence bound 36 on Gamma');")
print(f"               Corollary 110 vanishing classes and mod-8 reps "
      f"Phi_6 == theta_3*A_{{phi,3}}, Psi_0 == theta_3*A_{{psi,0}} (mod 8) verified to k < {K4}.")

# ---------------------------------------------------------------------------
# CHECK 2: Theorem 269 — mpmath shadow cancellation & Gamma' modularity
# ---------------------------------------------------------------------------
mp.mp.dps = 30


def eval_theta4(tau):
    q = mp.exp(2 * mp.pi * 1j * tau)
    s = mp.mpf(1)
    n = 1
    while True:
        t = 2 * ((-1) ** n) * (q ** (n * n))
        s += t
        if abs(t) < mp.mpf('1e-34'):
            break
        n += 1
    return s


def eval_phihat_even(tau, Mmax=1490):
    q = mp.exp(2 * mp.pi * 1j * tau)
    v = mp.im(tau)
    hol = mp.exp(2 * mp.pi * 1j * tau / 10) * sum(phi_even_long[m] * (q ** m) for m in range(Mmax + 1))
    nh = mp.mpf(0)
    for s in range(-80, 81):
        u = 10 * s + 3
        sgn = 1 if u > 0 else -1
        z = abs(u) * mp.sqrt(2 * mp.pi * v / 5)
        if z > 18:
            continue
        nh += sgn * mp.erfc(z) * mp.exp(-2 * mp.pi * 1j * tau * mp.mpf(u * u) / 10)
    return hol + nh


def eval_psihat_even(tau, Mmax=1490):
    q = mp.exp(2 * mp.pi * 1j * tau)
    v = mp.im(tau)
    hol = mp.exp(-2 * mp.pi * 1j * tau / 10) * sum(psi_even_long[m] * (q ** m) for m in range(Mmax + 1))
    nh = mp.mpf(0)
    for s in range(-80, 81):
        u = 10 * s - 1
        sgn = 1 if u > 0 else -1
        z = abs(u) * mp.sqrt(2 * mp.pi * v / 5)
        if z > 18:
            continue
        nh -= sgn * mp.erfc(z) * mp.exp(-2 * mp.pi * 1j * tau * mp.mpf(u * u) / 10)
    return hol + nh


def eval_RHShat_indef(tau, kind="phi", Xmax=300):
    """Direct Zwegers completion of RHS_phi (kind='phi') or RHS_psi (kind='psi')."""
    v = mp.im(tau)
    c_scale = mp.sqrt(2 * mp.pi * v / 5)
    total = mp.mpf(0)
    # x = 10*k + r0, r0 = 1 (phi) or r0 = -3 (psi)
    # Wait: for psi, x = 7 mod 10 (chi=+1) and x = 3 mod 10 (chi=-1) -> x = 10*k - 3 gives
    # x > 0 => x = 7 mod 10 (+1), x < 0 => -x = 3 mod 10 (-1)!
    r0 = 1 if kind == "phi" else -3
    kmax = Xmax // 10 + 1
    for k in range(-kmax, kmax + 1):
        x = 10 * k + r0
        # Dominant y range: |10y| near 3|x|; for |3x +- 10y| * c_scale > 16, erf = +-1.
        # Compute directly for |y| <= (3*|x|)//10 + pad
        pad = int(16 / (10 * c_scale)) + 4
        ymax = (3 * abs(x)) // 10 + pad
        for y in range(-ymax, ymax + 1):
            u1 = 3 * x - 10 * y
            u2 = 3 * x + 10 * y
            z1 = abs(u1) * c_scale
            z2 = abs(u2) * c_scale
            s1 = 1 if u1 > 0 else -1
            s2 = 1 if u2 > 0 else -1
            if s1 == s2:
                w = s1 * (2 - mp.erfc(z1) - mp.erfc(z2))
            else:
                w = s1 * (mp.erfc(z2) - mp.erfc(z1))
            if w == 0:
                continue
            Qval = mp.mpf(x * x - 10 * y * y) / 10
            if float(2 * mp.pi * v * Qval) > 85:
                continue
            sgn_y = 1 if y % 2 == 0 else -1
            total += mp.mpf('0.5') * w * sgn_y * mp.exp(2 * mp.pi * 1j * tau * Qval)
    return total


# 2a) Shadow cancellation at generic tau
test_taus = [mp.mpc('0.13', '0.42'), mp.mpc('-0.27', '0.51')]
max_shad_phi = mp.mpf(0)
max_shad_psi = mp.mpf(0)
for tau in test_taus:
    t4v = eval_theta4(tau)
    e_phi = abs(t4v * eval_phihat_even(tau, Mmax=200) - eval_RHShat_indef(tau, "phi", Xmax=220))
    e_psi = abs(t4v * eval_psihat_even(tau, Mmax=200) - eval_RHShat_indef(tau, "psi", Xmax=220))
    max_shad_phi = max(max_shad_phi, e_phi)
    max_shad_psi = max(max_shad_psi, e_psi)
assert max_shad_phi < mp.mpf('1e-26') and max_shad_psi < mp.mpf('1e-26')

# 2b) Weight-3/2 modularity of L_phi = theta_4^2 * phihat_even and L_psi = theta_4^2 * psihat_even
# on Gamma' = Gamma_0(80) \cap {d = +-1 mod 5}, covering all d mod 20 in {1, 9, 11, 19} AND both (2/d) = +-1!
mats_gamma_prime = [
    (1, 0, 80, 1),    # d=1 mod 20, (2/d)=+1
    (9, 1, 80, 9),    # d=9 mod 20, (2/d)=+1
    (51, 7, 80, 11),  # 51*11 - 7*80 = 561 - 560 = 1; d=11 mod 20, (2/d)=-1 !!
    (59, 14, 80, 19), # 59*19 - 14*80 = 1121 - 1120 = 1; d=19 mod 20, (2/d)=-1 !!
    (31, 12, 80, 31), # d=11 mod 20, (2/d)=+1
    (21, 16, 80, 61), # 21*61 - 16*80 = 1281 - 1280 = 1; d=1 mod 20, (2/d)=-1 !!
]
max_mod_phi = mp.mpf(0)
max_mod_psi = mp.mpf(0)
for a, b, c, d in mats_gamma_prime:
    assert a * d - b * c == 1 and c % 80 == 0 and d % 5 in (1, 4)
    # Balanced point with Im(tau) = Im(gt) = 1/c = 0.0125, plus small shift for genericity
    tau = (-d + 1j) / c + mp.mpc('0.0003', '0.0002')
    gt = (a * tau + b) / (c * tau + d)
    j32 = (c * tau + d) ** mp.mpf('1.5')
    # Predicted multiplier: e^{+- 2*pi*i * b*d / 10} * (2c / d) * eps_d(d)^{-1} * chi_pm(d)
    base_mult = jacobi_sym(2 * c, d) * (1 / eps_d(d)) * chi_pm(d)
    nu_phi = mp.exp(2 * mp.pi * 1j * mp.mpf(b * d) / 10) * base_mult
    nu_psi = mp.exp(-2 * mp.pi * 1j * mp.mpf(b * d) / 10) * base_mult

    Lp_gt = (eval_theta4(gt) ** 2) * eval_phihat_even(gt, Mmax=1490)
    Lp_t = (eval_theta4(tau) ** 2) * eval_phihat_even(tau, Mmax=1490)
    err_p = abs(Lp_gt - nu_phi * j32 * Lp_t) / abs(Lp_gt)

    Ls_gt = (eval_theta4(gt) ** 2) * eval_psihat_even(gt, Mmax=1490)
    Ls_t = (eval_theta4(tau) ** 2) * eval_psihat_even(tau, Mmax=1490)
    err_s = abs(Ls_gt - nu_psi * j32 * Ls_t) / abs(Ls_gt)

    max_mod_phi = max(max_mod_phi, err_p)
    max_mod_psi = max(max_mod_psi, err_s)

assert max_mod_phi < mp.mpf('1e-12') and max_mod_psi < mp.mpf('1e-12')
print(f"[Check 2 PASS] Theorem 269 mpmath shadow cancellation: "
      f"max_err(phi)={mp.nstr(max_shad_phi, 4)}, max_err(psi)={mp.nstr(max_shad_psi, 4)};")
print(f"               weight-3/2 modularity on Gamma' (6 matrices incl. (2/d)=-1): "
      f"max_rel_err(phi)={mp.nstr(max_mod_phi, 4)}, max_rel_err(psi)={mp.nstr(max_mod_psi, 4)}.")

# ---------------------------------------------------------------------------
# CHECK 3 & 4: Lemma P336 & Theorem 270 — Exact Hurwitz + Eisenstein to D <= 6000
# ---------------------------------------------------------------------------
D_MAX = 6000
H12 = compute_12H_exact(D_MAX)
assert H12[3] == 4 and H12[4] == 6 and H12[7] == 12 and H12[11] == 12 and H12[27] == 16


def e1_c(n): return sum(chi40(int(d)) * int(d) for d in divisors(n))
def e2_c(n): return sum(chi40(n // int(d)) * int(d) for d in divisors(n))
def e3_c(n): return sum(chi8(n // int(d)) * chi5(int(d)) * int(d) for d in divisors(n))
def e4_c(n): return sum(chi5(n // int(d)) * chi8(int(d)) * int(d) for d in divisors(n))


# Verify odd-projected Eisenstein series vanish identically on even n <= 1000
for k in range(1, 501):
    assert e1_c(2 * k) - e1_c(k) == 0
    assert e2_c(2 * k) - 2 * e2_c(k) == 0
    assert e3_c(2 * k) + 2 * e3_c(k) == 0
    assert e4_c(2 * k) + e4_c(k) == 0

# Verify E_B vanishes identically on D = 1, 7 mod 8 up to 1000
for D in range(1, 1001, 2):
    if D % 8 in (1, 7):
        assert 3 * e1_c(D) - e2_c(D) - 3 * e3_c(D) + e4_c(D) == 0

# Check Lemma P336 and Theorem 270 for ALL D = 3 mod 8 up to D_MAX = 6000
cnt_all3 = 0
cnt_plus1 = 0
max_pell_err = mp.mpf(0)
eps_inv = 19 - 6 * mp.sqrt(10)
pell_denom = 2 * (1 - eps_inv)

F10_3_table = {}
EB_table = {}

for D in range(3, D_MAX + 1, 8):
    cnt_all3 += 1
    # 1) Exact 3*H(D)
    assert H12[D] % 4 == 0
    H3 = H12[D] // 4

    # 2) Exact 3*S_odd(D) + 3*nh_10(D)
    s12 = 0
    j = 1
    while 5 * j * j <= D:
        s12 += H12[(D - 5 * j * j) // 2]
        j += 2
    assert s12 % 4 == 0
    S_odd3 = s12 // 4
    nh10_3 = nh10_times3(D)
    F3 = S_odd3 + nh10_3
    F10_3_table[D] = F3

    # Verify exact integer formula for 3*nh_10(D) against direct Pell orbit sum for D <= 400
    if D <= 400:
        nh_mp = mp.mpf(0)
        jmax = math.isqrt((361 * D) // 5) + 2
        for jj in range(1, jmax + 1, 2):
            val = 5 * jj * jj - D
            if val > 0 and val % 2 == 0:
                m2 = val // 2
                mm = math.isqrt(m2)
                if mm * mm == m2 and mm >= 1 and 19 * mm <= 30 * jj:
                    nh_mp += (mp.mpf(jj) * mp.sqrt(mp.mpf(5) / 2) - mm) / pell_denom
        err_p = abs(3 * nh_mp - nh10_3)
        max_pell_err = max(max_pell_err, err_p)
        assert err_p < mp.mpf('1e-24')

    # 3) Lemma P336 formula for E_B[D]
    a = 0
    M = D
    while M % 5 == 0:
        M //= 5
        a += 1
    sigM = sum(chi40(int(d)) * int(d) for d in divisors(M))
    num = (3 + ((-5) ** a) * chi5(M)) * sigM
    assert num % 8 == 0
    eb = num // 8
    EB_table[D] = eb
    if D <= 1000:
        comb = 3 * e1_c(D) - e2_c(D) - 3 * e3_c(D) + e4_c(D)
        assert comb == 2 * num

    # Lemma P336 parity & Theorem 270 parity
    assert eb % 2 == H3 % 2, f"Lemma P336 fail at D={D}"
    assert F3 % 2 == eb % 2, f"Theorem 270 fail at D={D}"
    assert F3 % 2 == H3 % 2

    # When (D/5) = +1: nh10_3 == 0, nh5(D) is even, and Observation M101(2) holds!
    if chi5(D) == 1:
        cnt_plus1 += 1
        assert nh10_3 == 0
        nh5_val = nh5(D)
        assert nh5_val % 2 == 0
        assert H12[D] % 12 == 0
        HD = H12[D] // 12
        assert S_odd3 % 2 == (HD + nh5_val) % 2

print(f"[Check 3 PASS] Lemma P336 verified for all {cnt_all3} values D = 3 mod 8, D <= {D_MAX} "
      f"(integrality & E_B[D] == 3*H(D) mod 2, 0 mismatches).")
print(f"[Check 4 PASS] Theorem 270 exact integer formula for 3*c_D(F_10) matches Pell sum "
      f"(max_err={mp.nstr(max_pell_err, 4)} for D <= 400);")
print(f"               3*c_D(F_10) == E_B[D] == 3*H(D) (mod 2) verified for all {cnt_all3} values D <= {D_MAX} "
      f"(125x threshold D <= 48 from Sturm bound 96 on h^2 in M_4(Gamma_0(160)));")
print(f"               M101(2) Hurwitz parity identity & evenness of nh_5(D) verified for all {cnt_plus1} values with (D/5)=+1.")

# ---------------------------------------------------------------------------
# CHECK 5: Theorem 270 — mpmath modularity of h in M_2(Gamma_0(160), chi_40)
# ---------------------------------------------------------------------------
# Build exact coefficients of h(tau) = sum_{D = 3 mod 8} (3*F_10[D] - E_B[D]) q^D up to D <= 1000
h_coeffs = {D: F10_3_table[D] - EB_table[D] for D in range(3, 1200, 8)}
assert all(v % 2 == 0 for v in h_coeffs.values())


def eval_h(tau):
    q = mp.exp(2 * mp.pi * 1j * tau)
    return sum(val * (q ** D) for D, val in h_coeffs.items())


mats160 = [
    (1, 0, 160, 1),    # chi40(1)=+1
    (107, 2, 160, 3),  # 107*3 - 320 = 1, chi40(3)=+1
    (23, 1, 160, 7),   # 23*7 - 160 = 1, chi40(7)=-1
    (89, 5, 160, 9),   # 89*9 - 800 = 1, chi40(9)=+1
    (131, 9, 160, 11), # 131*11 - 1440 = 1, chi40(11)=-1
]
max_h_err = mp.mpf(0)
max_h2_err = mp.mpf(0)
for a, b, c, d in mats160:
    assert a * d - b * c == 1 and c == 160
    tau = (-d + 1j) / c + mp.mpc('0.0002', '0.0003')
    gt = (a * tau + b) / (c * tau + d)
    h_gt = eval_h(gt)
    h_t = eval_h(tau)
    err_h = abs(h_gt - chi40(d) * ((c * tau + d) ** 2) * h_t) / abs(h_gt)
    err_h2 = abs(h_gt ** 2 - ((c * tau + d) ** 4) * (h_t ** 2)) / abs(h_gt ** 2)
    max_h_err = max(max_h_err, err_h)
    max_h2_err = max(max_h2_err, err_h2)

assert max_h_err < mp.mpf('1e-12') and max_h2_err < mp.mpf('1e-12')
print(f"[Check 5 PASS] Modularity of h in M_2(Gamma_0(160), chi_40) and h^2 in M_4(Gamma_0(160)):")
print(f"               max_rel_err(h)={mp.nstr(max_h_err, 4)}, max_rel_err(h^2)={mp.nstr(max_h2_err, 4)}.")

# ---------------------------------------------------------------------------
# CHECK 6: Corollary 111 — Extension of v245 Theorem 266 to D = 3 mod 8
# ---------------------------------------------------------------------------
t4_full = [0] * (M_full + 1)
t4_full[0] = 1
k = 1
while k * k <= M_full:
    t4_full[k * k] = 2 * ((-1) ** k)
    k += 1

t4_phi_full = mul_series(t4_full, phi, M_full)
t4_psi_full = mul_series(t4_full, psi, M_full)

# Need H12 up to 5*M_full + 1 = 12001 -> check n <= 1200 so D <= 6001 (covered by H12!)
N_cor = 1200
cnt_phi2 = 0
cnt_psi4 = 0
for n in range(2, N_cor, 8):
    D = 5 * n + 1
    assert D % 8 == 3 and chi5(D) == 1 and D <= D_MAX
    HD = H12[D] // 12
    sig5 = sum(chi5(int(d)) * int(d) for d in divisors(D))
    assert sig5 % 4 == 0
    rhs_mod8 = (2 * HD + (sig5 // 2) + 2 * nh5(D) + t4_phi_full[n]) % 8
    assert phi[n] % 8 == rhs_mod8, f"Cor 111 phi fail at n={n}"
    cnt_phi2 += 1

for n in range(4, N_cor, 8):
    D = 5 * n - 1
    assert D % 8 == 3 and chi5(D) == 1 and D <= D_MAX
    HD = H12[D] // 12
    sig5 = sum(chi5(int(d)) * int(d) for d in divisors(D))
    assert sig5 % 4 == 0
    rhs_mod8 = (2 * HD + (sig5 // 2) + 2 * nh5(D) + t4_psi_full[n]) % 8
    assert psi[n] % 8 == rhs_mod8, f"Cor 111 psi fail at n={n}"
    cnt_psi4 += 1

print(f"[Check 6 PASS] Corollary 111 mod-8 Hurwitz congruence verified on "
      f"{cnt_phi2} values n=8k+2 (phi_10) and {cnt_psi4} values n=8k+4 (psi_10), 0 mismatches.")
print("=" * 72)
print(f"ALL 6 CHECKS PASSED in {time.time() - t0:.2f} s.")
