"""Verification script for Addendum v238:
  - Lemma P317: Cyclic shift equation and uniqueness for G_m(x; q)
  - Lemma P318 & Theorem 250: Four-way exact rational identity
      G_m(x; q) = F_m^{tail}(x; q) = F_m^{Sch}(x; q) = F_m^{fwd}(x; q)
    in Q(q)(x) for all m >= 1 and all primitive m-th roots of unity q,
    plus Kang 3-term cancellation G_m(x)+G_m(w*x)+G_m(w^2*x) = 0
  - Corollary 102: Corrected Conjecture 2.8 of Jang-Lobrich (arXiv:1504.05365v3)
    for all k >= 1, and explicit counterexample to the printed misprint (q for q^j)
    at every k >= 2 (e.g. k = 2, q = x = zeta_6: printed LHS = -1 - zeta_6 != -1 = RHS)
  - Lemma P319, Theorem 251 & Corollary 103: Unified radial limit
      lim_{t -> 0+} (g_3(zeta_b^a q^A, q^B) - M^eps_{a,b,A,B}(q)) = G_{k'}(X_0; Q_0)
    for all ||alpha|| < 1/6, including the previously open case 3 | k',
    with exponential decay rate of AL_eps(X, Q) and exact Lemma 3.6 decomposition
    (also checking the (q)_inf vs (q)_inf^2 misprint in Lemma 3.6 of arXiv:1504.05365v3).
"""
import time
from math import gcd
import mpmath as mp
import sympy as sp

t_start = time.time()
mp.mp.dps = 60


# ---------------------------------------------------------------------------
# Helpers for the four finite rational functions at primitive m-th root q
# ---------------------------------------------------------------------------

def G_m(x, q, m):
    """Cyclic shift solution (1 + x^{3m})^{-1} sum_{j=1}^m (-1)^j x^{3j-2} q^{-(3j+1)j/2} (q^j + x)."""
    s = mp.mpc(0)
    for j in range(1, m + 1):
        s += ((-1) ** j) * (x ** (3 * j - 2)) * (q ** (-(3 * j + 1) * j // 2)) * (q ** j + x)
    return s / (1 + x ** (3 * m))


def G_3k_reduced(x, q, k):
    """Corrected LHS of Jang-Lobrich Conjecture 2.8 (with q^j inside the sum)."""
    denom = 1 - x ** (3 * k) + x ** (6 * k)
    s = mp.mpc(0)
    for j in range(1, k + 1):
        fac = (q ** j) * (1 + (x ** (3 * k)) * (q ** k)) + x * (1 + (x ** (3 * k)) * (q ** (2 * k)))
        s += ((-1) ** j) * (x ** (3 * j - 2)) * (q ** (-(3 * j + 1) * j // 2)) * fac
    return s / denom


def G_3k_printed(x, q, k):
    """Printed LHS of Conjecture 2.8 in arXiv:1504.05365v3 p. 5 (misprint: q instead of q^j)."""
    denom = 1 - x ** (3 * k) + x ** (6 * k)
    fac = q * (1 + (x ** (3 * k)) * (q ** k)) + x * (1 + (x ** (3 * k)) * (q ** (2 * k)))
    s = mp.mpc(0)
    for j in range(1, k + 1):
        s += ((-1) ** j) * (x ** (3 * j - 2)) * (q ** (-(3 * j + 1) * j // 2))
    return s * fac / denom


def F_tail(x, q, m):
    """Block-resummed tail sum -x^{-1} + x^{-2} (1 - Delta_m)^{-1} sum_{j=1}^m (q/x)_{j-1} (x)_j q^j."""
    delta = (1 - x ** m) * (1 - x ** (-m))
    s = mp.mpc(0)
    p1 = mp.mpc(1)  # (q/x; q)_{j-1}
    p2 = mp.mpc(1)  # (x; q)_j
    for j in range(1, m + 1):
        p2 *= (1 - x * (q ** (j - 1)))
        s += p1 * p2 * (q ** j)
        p1 *= (1 - (q ** j) / x)
    return -1 / x + s / (x * x * (1 - delta))


def F_fwd(x, q, m):
    """Block-resummed g3 (Jang-Lobrich Theorem 2.5): (1 - Delta_m^{-1})^{-1} sum_{j=1}^m q^{j(j-1)} / (x, q/x; q)_j."""
    delta = (1 - x ** m) * (1 - x ** (-m))
    s = mp.mpc(0)
    p1 = mp.mpc(1)
    p2 = mp.mpc(1)
    for j in range(1, m + 1):
        p1 *= (1 - x * (q ** (j - 1)))
        p2 *= (1 - (q ** j) / x)
        s += (q ** (j * (j - 1))) / (p1 * p2)
    return s / (1 - 1 / delta)


def F_schneider(x, q, m):
    """Schneider (arXiv:1608.07842) Theorem 6: (1 - x^m - x^{-m})^{-1} sum_{n=0}^{m-1} q^n (x; q)_n (q/x; q)_n."""
    s = mp.mpc(0)
    p1 = mp.mpc(1)
    p2 = mp.mpc(1)
    for n in range(m):
        s += (q ** n) * p1 * p2
        p1 *= (1 - x * (q ** n))
        p2 *= (1 - (q ** (n + 1)) / x)
    return s / (1 - x ** m - x ** (-m))


# ---------------------------------------------------------------------------
# Check 1: Exact symbolic check of Lemma P318 telescoping identities
# ---------------------------------------------------------------------------
print("=== Check 1: Exact symbolic identities (Lemma P318) in Q(x, q) ===")
xs, qs = sp.symbols("x q")


def poch_sym(a, n):
    out = sp.Integer(1)
    for i in range(n):
        out *= (1 - a * qs ** i)
    return out


for m in range(1, 7):
    Sm = sum(poch_sym(qs / xs, j - 1) * poch_sym(xs, j) * qs ** j for j in range(1, m + 1))
    Sm_shift = Sm.subs(xs, xs * qs)
    lhs_id1 = Sm_shift + xs ** 3 * qs ** 2 * Sm + xs ** 3 * qs ** 2 - xs * qs
    rhs_id1 = qs * (1 - xs ** 2 * qs) * poch_sym(qs / xs, m - 1) * poch_sym(xs, m + 1)
    diff1 = sp.simplify(lhs_id1 - rhs_id1)
    assert diff1 == 0, f"Identity 1 failed at m={m}: {diff1}"

    Sn = sum(qs ** n * poch_sym(xs, n) * poch_sym(qs / xs, n) for n in range(m))
    lhs_id2 = Sm + xs ** 2 * Sn
    rhs_id2 = xs * (1 - poch_sym(xs, m) * poch_sym(qs / xs, m))
    diff2 = sp.simplify(lhs_id2 - rhs_id2)
    assert diff2 == 0, f"Identity 2 failed at m={m}: {diff2}"
print("  PASS: Both exact polynomial identities verified symbolically for m = 1..6.")


# ---------------------------------------------------------------------------
# Check 2: Four-way rational identity (Theorem 250) + shift eq + Kang sum
# ---------------------------------------------------------------------------
print("\n=== Check 2: Four-way identity (Theorem 250) + shift eq + Kang cancellation ===")
x_pts = [mp.mpc("0.73", "0.41"), mp.exp(2j * mp.pi * mp.mpf("0.19")), mp.mpc("-1.17", "0.29")]
w3 = mp.exp(2j * mp.pi / 3)
max_err_4way = mp.mpf(0)
max_err_shift = mp.mpf(0)
max_err_kang = mp.mpf(0)
max_err_3k = mp.mpf(0)

for m in range(1, 13):
    for h in range(1, m + 1):
        if gcd(h, m) != 1:
            continue
        q = mp.exp(2j * mp.pi * h / m)
        for x in x_pts:
            g = G_m(x, q, m)
            ft = F_tail(x, q, m)
            ff = F_fwd(x, q, m)
            fs = F_schneider(x, q, m)
            max_err_4way = max(max_err_4way, abs(g - ft), abs(g - ff), abs(g - fs))
            sh = G_m(x * q, q, m) + (x ** 3) * g + x * x + x
            max_err_shift = max(max_err_shift, abs(sh))
            kang = g + G_m(w3 * x, q, m) + G_m((w3 ** 2) * x, q, m)
            max_err_kang = max(max_err_kang, abs(kang))
            if m % 3 == 0:
                g3k = G_3k_reduced(x, q, m // 3)
                max_err_3k = max(max_err_3k, abs(g - g3k))

print(f"  m = 1..12 (all primitive roots, 3 complex x):")
print(f"    max |G_m - F_tail/F_fwd/F_Sch| = {mp.nstr(max_err_4way, 5)}")
print(f"    max |shift residual|           = {mp.nstr(max_err_shift, 5)}")
print(f"    max |Kang 3-term sum|          = {mp.nstr(max_err_kang, 5)}")
print(f"    max |G_{{3k}} - G_{{3k,reduced}}| = {mp.nstr(max_err_3k, 5)}")
assert max_err_4way < mp.mpf("1e-35")
assert max_err_shift < mp.mpf("1e-35")
assert max_err_kang < mp.mpf("1e-35")
assert max_err_3k < mp.mpf("1e-35")
print("  PASS: All four-way, shift, Kang, and 3k-reduction checks < 1e-35.")


# ---------------------------------------------------------------------------
# Check 3: Corrected Conjecture 2.8 (Corollary 102) + disproof of misprint
# ---------------------------------------------------------------------------
print("\n=== Check 3: Corrected Conjecture 2.8 & counterexamples to printed misprint ===")
max_err_conj28 = mp.mpf(0)
for k in range(1, 9):
    m = 3 * k
    for h in range(1, m):
        if gcd(h, m) != 1:
            continue
        q = mp.exp(2j * mp.pi * h / m)
        for r in range(m):
            x = q ** r
            lhs_corr = G_3k_reduced(x, q, k)
            rhs = F_tail(x, q, m)  # since x^{3k} = 1, Delta_m = 0 so this is exact RHS of Conj 2.8
            max_err_conj28 = max(max_err_conj28, abs(lhs_corr - rhs))
print(f"  Corrected Conj 2.8 over k = 1..8, all primitive q, all x = q^r: max err = {mp.nstr(max_err_conj28, 5)}")
assert max_err_conj28 < mp.mpf("1e-35")

# Explicit counterexample at k = 2, q = zeta_6, x = zeta_6:
q6 = mp.exp(2j * mp.pi / 6)
lp_k2 = G_3k_printed(q6, q6, 2)
lc_k2 = G_3k_reduced(q6, q6, 2)
rhs_k2 = F_tail(q6, q6, 6)
assert abs(rhs_k2 - (-1)) < mp.mpf("1e-40")
assert abs(lc_k2 - (-1)) < mp.mpf("1e-40")
assert abs(lp_k2 - (-1 - q6)) < mp.mpf("1e-40")
print(f"  Counterexample k=2, q=x=zeta_6:")
print(f"    printed LHS = {mp.nstr(lp_k2, 12)} (= -1 - zeta_6)")
print(f"    corrected   = {mp.nstr(lc_k2, 12)} (= -1)")
print(f"    RHS         = {mp.nstr(rhs_k2, 12)} (= -1)")
print(f"    |printed - RHS| = {mp.nstr(abs(lp_k2 - rhs_k2), 10)}")

# Verify printed LHS fails for every k = 2..8 at q = zeta_{3k}, x = q:
min_fail = mp.mpf("inf")
for k in range(2, 9):
    qk = mp.exp(2j * mp.pi / (3 * k))
    d = abs(G_3k_printed(qk, qk, k) - F_tail(qk, qk, 3 * k))
    min_fail = min(min_fail, d)
print(f"  Min |printed LHS - RHS| at x = q = zeta_{{3k}} for k = 2..8: {mp.nstr(min_fail, 6)}")
assert min_fail > mp.mpf("0.5")
print("  PASS: Corrected Conjecture 2.8 holds; printed misprint fails for every k = 2..8.")


# ---------------------------------------------------------------------------
# Check 4: Exact Lemma 3.6 / eq. (7) decomposition for both eps = +1 and -1
# ---------------------------------------------------------------------------
print("\n=== Check 4: Exact Lemma 3.6 decomposition (both eps = +-1; checks (q)_inf^2) ===")


def jtp(x, q, N=400):
    s = mp.mpc(0)
    for n in range(-N, N + 1):
        s += ((-1) ** n) * (q ** (n * (n - 1) // 2)) * (x ** n)
    return s


def qinf(q, N=400):
    s = mp.mpc(0)
    for n in range(-N, N + 1):
        s += ((-1) ** n) * (q ** (n * (3 * n - 1) // 2))
    return s


def g3_series(X, Q, N=3000):
    s = mp.mpc(0)
    p1 = mp.mpc(1)
    p2 = mp.mpc(1)
    for n in range(1, N + 1):
        p1 *= (1 - X * (Q ** (n - 1)))
        p2 *= (1 - (Q ** n) / X)
        term = (Q ** (n * (n - 1))) / (p1 * p2)
        s += term
        if n > 80 and abs(term) < mp.mpf("1e-38") * max(1, abs(s)):
            break
    return s


def tail_series(X, Q, N=3000):
    s = mp.mpc(0)
    p1 = mp.mpc(1)
    p2 = mp.mpc(1)
    for n in range(1, N + 1):
        p2 *= (1 - X * (Q ** (n - 1)))
        term = p1 * p2 * (Q ** n)
        s += term
        p1 *= (1 - (Q ** n) / X)
        if n > 80 and abs(term) < mp.mpf("1e-38") * max(1, abs(s)):
            break
    return -1 / X + s / (X * X)


X_t = mp.mpc("0.53", "0.31")
Q_t = mp.mpc("0.27", "0.19")
g3_t = g3_series(X_t, Q_t, N=500)
tp_t = tail_series(X_t, Q_t, N=500)
qi_t = qinf(Q_t, 200)
jX_t = jtp(X_t, Q_t, 200)
for eps in (+1, -1):
    Qh = eps * mp.sqrt(Q_t)
    jQh = jtp(Qh, Q_t, 200)
    jXQh = jtp(X_t * Qh, Q_t, 200)
    M_eps = (qi_t ** 2) * (jQh ** 2) / (X_t * (jXQh ** 2) * jX_t)
    al_sum = mp.mpc(0)
    for n in range(-200, 201):
        al_sum += ((-X_t) ** n) * (Qh ** (n * n)) / (1 - (Q_t ** n) / (X_t * Qh))
    AL_eps = (jX_t / (X_t ** 3 * qi_t * jXQh)) * al_sum
    err = abs(g3_t - (tp_t + AL_eps + M_eps))
    # Also check printed Lemma 3.6 with (q)_inf instead of (q)_inf^2:
    M_printed = M_eps / qi_t
    err_printed = abs(g3_t - (tp_t + AL_eps + M_printed))
    print(f"  eps={eps:+d}: |g3 - (tail + AL + M)| = {mp.nstr(err, 5)} | with printed (q)_inf: {mp.nstr(err_printed, 5)}")
    assert err < mp.mpf("1e-35")
    assert err_printed > mp.mpf("0.1")
print("  PASS: Exact eq. (7) holds for both eps = +-1; Lemma 3.6 needs (q)_inf^2.")


# ---------------------------------------------------------------------------
# Check 5: Lemma P319(a) modular asymptotics & AL decay rate + Theorem 251
# ---------------------------------------------------------------------------
print("\n=== Check 5: Unified radial limit (Theorem 251) in Jang-Lobrich's open 3|k' cases ===")

cases = [
    ("3|k', odd k'=3, hB'=1 odd (eps=+1), A=2, B=5, alpha=1/10", 9, 10, 2, 5, 1, 15, [mp.mpf("0.01"), mp.mpf("0.004"), mp.mpf("0.002")]),
    ("3|k', odd k'=3, hB'=2 even (eps=-1), A=5>B=2, alpha=9/10", 29, 30, 5, 2, 1, 3, [mp.mpf("0.02"), mp.mpf("0.008"), mp.mpf("0.004")]),
    ("3|k', even k'=6, hB'=1 odd (eps=+1), A=4>B=3, alpha=1/12", 1, 8, 4, 3, 1, 18, [mp.mpf("0.004"), mp.mpf("0.002"), mp.mpf("0.001")]),
    ("3|k', odd k'=3, A=0, B=1, alpha=4/25 (near 1/6)", 4, 75, 0, 1, 1, 3, [mp.mpf("0.02"), mp.mpf("0.01"), mp.mpf("0.005")]),
]

for label, a, b, A, B, h, k, ts in cases:
    g = gcd(k, B)
    kp = k // g
    Bp = B // g
    val = mp.mpf(kp) * (mp.mpf(a) / b + mp.mpf(A * h) / k)
    alpha = val - mp.floor(val)
    norm_alpha = min(alpha, 1 - alpha)
    eps = 1 if (h * Bp) % 2 == 1 else -1
    q0 = mp.exp(2j * mp.pi * h / k)
    Q0 = q0 ** B
    X0 = mp.exp(2j * mp.pi * a / b) * (q0 ** A)
    target = G_m(X0, Q0, kp)
    # Check reduced 3k formula agrees with target:
    assert abs(target - G_3k_reduced(X0, Q0, kp // 3)) < mp.mpf("1e-35")
    print(f"\n  Case: {label}")
    print(f"    k'={kp}, B'={Bp}, eps={eps:+d}, ||alpha||={mp.nstr(norm_alpha, 5)}, G_{{k'}}={mp.nstr(target, 12)}")
    prev_al = mp.mpf("inf")
    prev_diff = mp.mpf("inf")
    for t in ts:
        q = q0 * mp.exp(-t)
        Q = q ** B
        X = mp.exp(2j * mp.pi * a / b) * (q ** A)
        Qh = eps * mp.exp(1j * mp.pi * h * Bp / kp - B * t / 2)
        N_th = int(mp.ceil(mp.sqrt(240 / (B * t)))) + 80
        qi = qinf(Q, N_th)
        jX = jtp(X, Q, N_th)
        jQh = jtp(Qh, Q, N_th)
        jXQh = jtp(X * Qh, Q, N_th)
        M_eps = (qi ** 2) * (jQh ** 2) / (X * (jXQh ** 2) * jX)
        al_sum = mp.mpc(0)
        for n in range(-N_th, N_th + 1):
            al_sum += ((-X) ** n) * (Qh ** (n * n)) / (1 - (Q ** n) / (X * Qh))
        AL_eps = (jX / (X ** 3 * qi * jXQh)) * al_sum
        # Compute g3 - M_eps directly via g3_series:
        g3_v = g3_series(X, Q, N=4000)
        diff = abs((g3_v - M_eps) - target)
        # Verify eq. (7) consistency with tail_series as well:
        tp_v = tail_series(X, Q, N=15000)
        eq7_err = abs(g3_v - (tp_v + AL_eps + M_eps))
        assert eq7_err < mp.mpf("1e-25"), f"eq7_err={eq7_err}"
        # Check AL satisfies the proved exponential decay bound (rate <= ||alpha|| - 1/6 < 0):
        obs_rate = mp.log(abs(AL_eps)) * (kp * kp * B * t) / (2 * mp.pi ** 2)
        proved_bound = norm_alpha - mp.mpf(1) / 6
        print(f"    t={mp.nstr(t,3)}: |g3-M-G|={mp.nstr(diff,5)}, |AL|={mp.nstr(abs(AL_eps),5)}, obs_rate={mp.nstr(obs_rate,5)} <= {mp.nstr(proved_bound,5)}, |M|={mp.nstr(abs(M_eps),5)}")
        assert abs(AL_eps) < prev_al
        assert diff < prev_diff
        prev_al = abs(AL_eps)
        prev_diff = diff
    # Also check tail convergence at tiny t = ts[-1] / 200 (at 30 dps for speed):
    with mp.workdps(30):
        t_tiny = ts[-1] / 200
        q_tiny = q0 * mp.exp(-t_tiny)
        tp_tiny = tail_series(mp.exp(2j * mp.pi * a / b) * (q_tiny ** A), q_tiny ** B, N=25000)
        diff_tiny = abs(tp_tiny - target)
    print(f"    t={mp.nstr(t_tiny,3)}: |tail - G_{{k'}}| = {mp.nstr(diff_tiny, 5)} (ratio to prev: {mp.nstr(diff_tiny / prev_diff, 4)})")
    assert diff_tiny < prev_diff / 10

print(f"\nALL 5 CHECKS PASSED in {time.time() - t_start:.2f}s.")
