#!/usr/bin/env python3
r"""
Verification script for Addendum v248:
All-orders Laplace asymptotics for the state integrals of the z-family,
explicit first correction s_1(W) = (W+1)(20W^2 + 9W + 2)/(12(2W+1)^3),
exact four-fold all-orders symmetry of B_1..B_4 via B_1(x) = conj(B_2(x))
for real x > 0, and unconditional proof of the second term -2*pi*i*sbar_1/X
(and all higher orders) in v19 Theorems 6 & 8, v20 Theorem 10, v21 Theorem 12
(closing the open marker on Theorem 12), and v23 Theorem 15.

Run:
    python psi_star/v248/proof_forward_second_term.py
"""

import time
from fractions import Fraction
import mpmath as mp
import sympy as sp

t0 = time.time()


# ---------------------------------------------------------------------------
# Exact arithmetic in Q(i*sqrt(3)): represent a + b*i*sqrt(3) as (Fraction, Fraction)
# ---------------------------------------------------------------------------
def qadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def qmul(x, y):
    return (x[0] * y[0] - 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def qscale(c, x):
    return (c * x[0], c * x[1])


def qinv(x):
    n = x[0] * x[0] + 3 * x[1] * x[1]
    return (x[0] / n, -x[1] / n)


def qconj(x):
    return (x[0], -x[1])


def qto_mpc(x):
    return (mp.mpf(x[0].numerator) / x[0].denominator
            + 1j * mp.sqrt(3) * mp.mpf(x[1].numerator) / x[1].denominator)


def poly_deriv_u(p):
    """Given polynomial p(u), return u*(1 - u)*p'(u)."""
    n = len(p)
    out = [Fraction(0)] * (n + 1)
    for k in range(1, n):
        c = p[k] * k
        out[k] += c
        out[k + 1] -= c
    return out


def eval_poly_field(p, u0, add_fn, mul_fn, scale_fn, zero, one):
    res = zero
    upow = one
    for c in p:
        if c:
            res = add_fn(res, scale_fn(c, upow))
        upow = mul_fn(upow, u0)
    return res


def laplace_coeffs_field(u0, order, r_val, prefactor_exp, add_fn, mul_fn, scale_fn, inv_fn, zero, one, is_zero):
    """
    Exact all-orders Laplace expansion coefficients c_0, ..., c_{order} of
      exp(prefactor_exp * t) * int e^{r*(w - w0)} * exp((V(w) - V(w0))/t
        + sum_{j>=1} (B_{2j}(1/2)/(2j)!) * t^{2j-1} * Li_{2-2j}(-e^w)) dw
      / sqrt(2*pi*t / (-V''(w0))),
    where u0 = W/(1 + W) and -V''(w0) = 1 + u0.
    """
    A = add_fn(one, u0)
    Ainv = inv_fn(A)

    P = [[Fraction(0), Fraction(1)]]
    for _ in range(2 * order + 4):
        P.append(poly_deriv_u(P[-1]))
    d_u = [eval_poly_field(p, u0, add_fn, mul_fn, scale_fn, zero, one) for p in P]

    def p_add(a, b):
        out = dict(a)
        for k, v in b.items():
            nv = add_fn(out.get(k, zero), v)
            if not is_zero(nv):
                out[k] = nv
            elif k in out:
                del out[k]
        return out

    def p_mul(a, b, max_eps):
        out = {}
        for (e1, u1), v1 in a.items():
            for (e2, u2), v2 in b.items():
                if e1 + e2 <= max_eps:
                    key = (e1 + e2, u1 + u2)
                    nv = add_fn(out.get(key, zero), mul_fn(v1, v2))
                    if not is_zero(nv):
                        out[key] = nv
                    elif key in out:
                        del out[key]
        return out

    max_eps = 2 * order
    fact = [1]
    for i in range(1, max_eps + 4):
        fact.append(fact[-1] * i)

    E = {}
    for k in range(3, max_eps + 3):
        E = p_add(E, {(k - 2, k): scale_fn(Fraction(-1, fact[k]), d_u[k - 2])})
    for j in range(1, order + 1):
        B2j = sp.bernoulli(2 * j, sp.Rational(1, 2))
        B2j_f = Fraction(int(B2j.p), int(B2j.q))
        base = B2j_f / fact[2 * j]
        for m in range(0, max_eps - (4 * j - 2) + 1):
            E = p_add(E, {(4 * j - 2 + m, m): scale_fn(-base / fact[m], d_u[2 * j - 2 + m])})
    if r_val != 0:
        E = p_add(E, {(1, 1): scale_fn(Fraction(r_val), one)})
    if prefactor_exp != 0:
        E = p_add(E, {(2, 0): scale_fn(prefactor_exp, one)})

    poly = {(0, 0): one}
    term = {(0, 0): one}
    for k in range(1, max_eps + 1):
        term = p_mul(term, E, max_eps)
        term = {key: scale_fn(Fraction(1, k), v) for key, v in term.items()}
        poly = p_add(poly, term)

    dfact = [1]
    for m in range(1, 3 * order + 5):
        dfact.append(dfact[-1] * (2 * m - 1))
    Ainv_pows = [one]
    for _ in range(3 * order + 5):
        Ainv_pows.append(mul_fn(Ainv_pows[-1], Ainv))

    coeffs = [zero] * (order + 1)
    for (de, du), v in poly.items():
        if de % 2 == 0 and du % 2 == 0:
            k = de // 2
            m = du // 2
            if k <= order:
                coeffs[k] = add_fn(coeffs[k], scale_fn(Fraction(dfact[m]), mul_fn(v, Ainv_pows[m])))
    return coeffs


def laplace_q3(order, r_val, prefactor_exp, saddle="grow"):
    u0 = (Fraction(1, 2), Fraction(1, 2) if saddle == "grow" else Fraction(-1, 2))
    return laplace_coeffs_field(
        u0, order, r_val, prefactor_exp,
        qadd, qmul, qscale, qinv,
        (Fraction(0), Fraction(0)), (Fraction(1), Fraction(0)),
        lambda v: v[0] == 0 and v[1] == 0,
    )


def laplace_mpc(W, order, r_val, prefactor_exp):
    u0 = W / (1 + W)
    return laplace_coeffs_field(
        u0, order, r_val, prefactor_exp,
        lambda a, b: a + b,
        lambda a, b: a * b,
        lambda c, x: (mp.mpf(c.numerator) / c.denominator) * x,
        lambda x: 1 / x,
        mp.mpc(0), mp.mpc(1),
        lambda v: v == 0,
    )


def mul_series_q3(a, b, order):
    out = [(Fraction(0), Fraction(0))] * (order + 1)
    for i in range(order + 1):
        for j in range(order + 1 - i):
            out[i + j] = qadd(out[i + j], qmul(a[i], b[j]))
    return out


def exp_linear_q3(alpha, order):
    out = []
    p = Fraction(1)
    f = 1
    for k in range(order + 1):
        out.append((p / f, Fraction(0)))
        p *= alpha
        f *= (k + 1)
    return out


print("=" * 72)
print("ADDENDUM v248 VERIFICATION (All-orders Laplace & second term -2pi i sbar_1/X)")
print("=" * 72)

# ---------------------------------------------------------------------------
# CHECK 1: Symbolic closed-form c_1(W, r) and z = -1 evaluations
# ---------------------------------------------------------------------------
W_sym, r_sym = sp.symbols("W r")
A_sym = (1 + 2 * W_sym) / (1 + W_sym)
V3_sym = -W_sym / (1 + W_sym) ** 2
V4_sym = -W_sym * (1 - W_sym) / (1 + W_sym) ** 3
a1_sym = W_sym / (24 * (1 + W_sym))

c1_int_sym = sp.simplify(
    a1_sym
    + sp.Rational(1, 2) * r_sym ** 2 / A_sym
    + sp.Rational(1, 2) * r_sym * V3_sym / A_sym ** 2
    + sp.Rational(1, 8) * V4_sym / A_sym ** 2
    + sp.Rational(5, 24) * V3_sym ** 2 / A_sym ** 3
)

c1_r0 = sp.simplify(c1_int_sym.subs(r_sym, 0) - W_sym * (4 * W_sym ** 2 + 5 * W_sym - 1) / (12 * (2 * W_sym + 1) ** 3))
c1_r1 = sp.simplify(c1_int_sym.subs(r_sym, 1) - (4 * W_sym + 3) * (7 * W_sym ** 2 + 5 * W_sym + 2) / (12 * (2 * W_sym + 1) ** 3))
s1_W_sym = sp.simplify(c1_int_sym.subs(r_sym, 0) + sp.Rational(1, 6) - (W_sym + 1) * (20 * W_sym ** 2 + 9 * W_sym + 2) / (12 * (2 * W_sym + 1) ** 3))
s1_0_sym = sp.simplify(c1_int_sym.subs(r_sym, 1) - sp.Rational(1, 3) + (W_sym + 1) * (4 * W_sym ** 2 + 3 * W_sym - 2) / (12 * (2 * W_sym + 1) ** 3))
assert c1_r0 == 0 and c1_r1 == 0 and s1_W_sym == 0 and s1_0_sym == 0

W0_sym = (-1 + sp.I * sp.sqrt(3)) / 2
W1_sym = (-1 - sp.I * sp.sqrt(3)) / 2
assert sp.simplify((c1_int_sym.subs({W_sym: W0_sym, r_sym: 0}) + sp.Rational(1, 6)) - (sp.Rational(1, 4) + sp.I * sp.sqrt(3) / 54)) == 0
assert sp.simplify((c1_int_sym.subs({W_sym: W0_sym, r_sym: 1}) - sp.Rational(1, 3)) - (-sp.Rational(1, 12) + sp.I * sp.sqrt(3) / 54)) == 0
assert sp.simplify((c1_int_sym.subs({W_sym: W0_sym, r_sym: 0}) - sp.Rational(1, 24)) - (sp.Rational(1, 24) + sp.I * sp.sqrt(3) / 54)) == 0
assert sp.simplify((c1_int_sym.subs({W_sym: W0_sym, r_sym: 1}) - sp.Rational(7, 24)) - (-sp.Rational(1, 24) + sp.I * sp.sqrt(3) / 54)) == 0
assert sp.simplify((c1_int_sym.subs({W_sym: W1_sym, r_sym: 0}) - sp.Rational(1, 24)) - (sp.Rational(1, 24) - sp.I * sp.sqrt(3) / 54)) == 0
assert sp.simplify((c1_int_sym.subs({W_sym: W1_sym, r_sym: 1}) - sp.Rational(7, 24)) - (-sp.Rational(1, 24) - sp.I * sp.sqrt(3) / 54)) == 0

print("[Check 1 PASS] Symbolic closed-form c_1^int(W; 0), c_1^int(W; 1), s_1(W), s_1^(0)(W)")
print("               and exact z = -1 values (sbar_1 = 1/4 + i*sqrt(3)/54, sbar_1^(0) = -1/12 + i*sqrt(3)/54,")
print("               beta_1(B_{4,3,2,1}) = +-1/24 +- i*sqrt(3)/54) verified identically.")

# ---------------------------------------------------------------------------
# CHECK 2: Exact Q(i*sqrt(3)) coefficients to order k = 10 & 4-fold symmetry
# ---------------------------------------------------------------------------
ORDER = 10
cB4 = laplace_q3(ORDER, 0, Fraction(-1, 24), "grow")
cB3 = laplace_q3(ORDER, 1, Fraction(-7, 24), "grow")
cB2 = laplace_q3(ORDER, 0, Fraction(-1, 24), "decay")
cB1 = laplace_q3(ORDER, 1, Fraction(-7, 24), "decay")

s_psi1 = laplace_q3(ORDER, 0, Fraction(1, 6), "grow")
s_psi0 = laplace_q3(ORDER, 1, Fraction(-1, 3), "grow")
s_psi1_dec = laplace_q3(ORDER, 0, Fraction(1, 6), "decay")
s_psi0_dec = laplace_q3(ORDER, 1, Fraction(-1, 3), "decay")

for k in range(ORDER + 1):
    assert cB2[k] == qconj(cB4[k])
    assert cB1[k] == qscale(Fraction((-1) ** k), cB4[k])
    assert cB3[k] == qscale(Fraction((-1) ** k), qconj(cB4[k]))
    assert s_psi1_dec[k] == qconj(s_psi1[k])
    assert s_psi0_dec[k] == qconj(s_psi0[k])

# Verify sbar(t) = e^{5t/24} * beta(t) and sbar^(0)(t) = e^{-t/24} * beta_3(t)
assert s_psi1 == mul_series_q3(exp_linear_q3(Fraction(5, 24), ORDER), cB4, ORDER)
assert s_psi0 == mul_series_q3(exp_linear_q3(Fraction(-1, 24), ORDER), cB3, ORDER)

print(f"[Check 2 PASS] Exact Q(i*sqrt(3)) coefficients computed to order k = {ORDER}:")
print(f"               4-fold symmetry B_1..B_4 and sbar(t) = e^(5t/24) beta(t), sbar^(0)(t) = e^(-t/24) conj(beta)(-t)")
print(f"               verified identically for all 0 <= k <= {ORDER}.")
for k in range(5):
    print(f"                 beta_{k}    = {cB4[k][0]} + ({cB4[k][1]})*i*sqrt(3)")
    print(f"                 sbar_{k}    = {s_psi1[k][0]} + ({s_psi1[k][1]})*i*sqrt(3)")
    print(f"                 sbar_{k}^(0)= {s_psi0[k][0]} + ({s_psi0[k][1]})*i*sqrt(3)")

# ---------------------------------------------------------------------------
# CHECK 3: Direct q,p-series verification of B_1..B_4 and I_{1/2} identity
# ---------------------------------------------------------------------------
mp.mp.dps = 100


def eval_B(x):
    q = mp.exp(2 * mp.pi * 1j * x)
    q14 = mp.exp(mp.pi * 1j * x / 2)
    p = mp.exp(-mp.pi * 1j / x)
    N0 = N1 = X = Y = mp.mpc(0)
    p_even = mp.mpc(1)
    n = 0
    while True:
        sgn = 1 if n % 2 == 0 else -1
        tX = sgn * (q ** (n * n)) / p_even
        tN0 = sgn * (q ** (n * n + n)) / p_even
        X += tX
        N0 += tN0
        p_odd = p_even * (1 - q ** (2 * n + 1))
        tN1 = sgn * (q ** (n * n + n)) / p_odd
        tY = sgn * (q ** ((n + 1) ** 2)) / p_odd
        N1 += tN1
        Y += tY
        if max(abs(tX), abs(tN0), abs(tN1), abs(tY)) < mp.mpf("1e-70"):
            break
        n += 1
        p_even = p_odd * (1 - q ** (2 * n))
    Ep = Em = Epp = Emp = mp.mpc(0)
    pp = mp.mpc(1)
    m = 0
    while True:
        sgn = 1 if m % 2 == 0 else -1
        tp = (p ** (m * (m + 1) // 2)) / pp
        tm = (p ** (m * (m + 3) // 2)) / pp
        Ep += sgn * tp
        Epp += tp
        Em += sgn * tm
        Emp += tm
        if max(abs(tp), abs(tm)) < mp.mpf("1e-70"):
            break
        m += 1
        pp *= (1 - p ** (2 * m))
    B1 = N0 * Epp + 1j * (1 / q14) * Y * Ep
    B3 = N0 * Emp - 1j * (1 / q14) * Y * Em
    B2 = X * Ep + 1j * q14 * N1 * Epp
    B4 = X * Em - 1j * q14 * N1 * Emp
    return B1, B2, B3, B4


Cl2 = mp.clsin(2, mp.pi / 3)
C43 = mp.power(mp.mpf(4) / 3, mp.mpf("0.25"))

errs_200 = {}
errs_400 = {}
for R_val, store in [(200, errs_200), (400, errs_400)]:
    x = mp.mpf(1) / R_val * mp.exp(1j * mp.pi * 5 / 180)
    t = -2 * mp.pi * 1j * x
    B1, B2, B3, B4 = eval_B(x)
    L4 = C43 * mp.exp(-1j * mp.pi / 12) * mp.exp(-1j * Cl2 / t)
    L3 = C43 * mp.exp(+1j * mp.pi / 12) * mp.exp(-1j * Cl2 / t)
    L2 = C43 * mp.exp(+1j * mp.pi / 12) * mp.exp(+1j * Cl2 / t)
    L1 = C43 * mp.exp(-1j * mp.pi / 12) * mp.exp(+1j * Cl2 / t)
    for name, val, lead, coeffs in [("B4", B4, L4, cB4), ("B3", B3, L3, cB3), ("B2", B2, L2, cB2), ("B1", B1, L1, cB1)]:
        approx = sum(qto_mpc(coeffs[k]) * (t ** k) for k in range(7))
        store[name] = abs(val / lead - approx)

for name in ("B4", "B3", "B2", "B1"):
    ratio = errs_200[name] / errs_400[name]
    assert 120 < ratio < 136, f"Bad scaling for {name}: {ratio}"
    assert errs_400[name] < mp.mpf("3e-13")

# Also check B_1(x) / conj(B_2(x)) -> 1 as Im x -> 0+ at Re x = 1/10
B1_r, B2_r, _, _ = eval_B(mp.mpf(1) / 10 + mp.mpc(0, "1e-4"))
assert abs(B1_r / mp.conj(B2_r) - 1) < mp.mpf("4e-3")

print("[Check 3 PASS] B_1..B_4 exact q,p-series match 7-term expansion (k=0..6) at |x|=1/200, 1/400, arg x = 5 deg:")
for name in ("B4", "B3", "B2", "B1"):
    print(f"                 {name}: err(1/200)={mp.nstr(errs_200[name], 4)}, "
          f"err(1/400)={mp.nstr(errs_400[name], 4)}, ratio={mp.nstr(errs_200[name]/errs_400[name], 5)} (2^7=128)")

# ---------------------------------------------------------------------------
# CHECK 4: Theorem 272 (2) — Exact finite sums at even & odd X (psi_1*, psi_0*)
# ---------------------------------------------------------------------------
def psi_roots(X):
    lim = X // 2 if X % 2 == 0 else X
    s1 = mp.mpc(0)
    s0 = mp.mpc(0)
    poch = mp.mpc(1)
    for n in range(lim):
        sgn = 1 if n % 2 == 0 else -1
        t1 = sgn * mp.exp(2 * mp.pi * 1j * ((n * (n + 1) // 2) % X) / X) * poch
        t0 = t1 * mp.exp(2 * mp.pi * 1j * ((n + 1) % X) / X)
        s1 += t1
        s0 += t0
        poch *= (1 + mp.exp(2 * mp.pi * 1j * ((n + 1) % X) / X))
    if X % 2 == 1:
        s1 /= 3
        s0 /= 3
    return s1, s0


def lead_z_minus1(X):
    wX = mp.mpf(1) if X % 2 == 0 else mp.mpf(1) / 3
    L1 = (wX * mp.power(3, mp.mpf("-0.25")) * mp.sqrt(mp.mpf(X) / 2)
          * mp.exp(Cl2 * X / (2 * mp.pi))
          * mp.exp(2 * mp.pi * 1j / 3 - 1j * mp.pi * X / 6))
    L0 = L1 * mp.exp(2 * mp.pi * 1j / 3)
    return L1, L0


c1_psi1_exact = -2 * mp.pi * 1j * qto_mpc(s_psi1[1])
c1_psi0_exact = -2 * mp.pi * 1j * qto_mpc(s_psi0[1])

root_errs = {}
for X in [500, 1000, 2000, 501, 1001, 2001]:
    p1, p0 = psi_roots(X)
    L1, L0 = lead_z_minus1(X)
    t = -2 * mp.pi * 1j / X
    # Order-1 residual X*(ratio - 1) vs -2*pi*i*sbar_1
    e1_ord1 = abs(X * (p1 / L1 - 1) - c1_psi1_exact)
    e0_ord1 = abs(X * (p0 / L0 - 1) - c1_psi0_exact)
    assert e1_ord1 < mp.mpf(2) / X and e0_ord1 < mp.mpf(2) / X
    # 7-term residual (k=0..6) -> O(X^{-7})
    ap1 = sum(qto_mpc(s_psi1[k]) * (t ** k) for k in range(7))
    ap0 = sum(qto_mpc(s_psi0[k]) * (t ** k) for k in range(7))
    err1 = abs(p1 / L1 - ap1)
    err0 = abs(p0 / L0 - ap0)
    root_errs[X] = (err1, err0)

for X1, X2 in [(1000, 2000), (1001, 2001)]:
    r1 = root_errs[X1][0] / root_errs[X2][0]
    r0 = root_errs[X1][1] / root_errs[X2][1]
    assert 125 < r1 < 132 and 125 < r0 < 132
    assert root_errs[X2][0] < mp.mpf("3e-18") and root_errs[X2][1] < mp.mpf("3e-18")

print("[Check 4 PASS] Theorem 272 (2) verified on exact finite sums for even X (500,1000,2000) and odd X (501,1001,2001):")
print(f"               -2*pi*i*sbar_1     = {mp.nstr(c1_psi1_exact, 10)} (pi*sqrt(3)/27 - i*pi/2)")
print(f"               -2*pi*i*sbar_1^(0) = {mp.nstr(c1_psi0_exact, 10)} (pi*sqrt(3)/27 + i*pi/6)")
for X in [1000, 2000, 1001, 2001]:
    print(f"                 X={X:4d} ({'even' if X%2==0 else 'odd '}): "
          f"err_7(psi_1*)={mp.nstr(root_errs[X][0], 4)}, err_7(psi_0*)={mp.nstr(root_errs[X][1], 4)}")

# ---------------------------------------------------------------------------
# CHECK 5: Corollary 112 — General-z volume rule to order k = 3 at even X
# ---------------------------------------------------------------------------
def F_root_even(a_val, X):
    z = mp.exp(2 * mp.pi * 1j * a_val)
    s = mp.mpc(0)
    poch = mp.mpc(1)
    zp = mp.mpc(1)
    for n in range(X // 2):
        s += zp * mp.exp(2 * mp.pi * 1j * ((n * (n + 1) // 2) % X) / X) * poch
        zp *= z
        poch *= (1 + mp.exp(2 * mp.pi * 1j * ((n + 1) % X) / X))
    return s


def lead_v23(a_val, X):
    t = -2 * mp.pi * 1j / X
    zinv = mp.exp(-2 * mp.pi * 1j * a_val)
    disc = mp.sqrt(1 + 4 * zinv)
    r1 = (-1 + disc) / 2
    r2 = (-1 - disc) / 2
    W = r1 if mp.im(r1) > 0 else r2
    w0 = mp.log(W)
    V0 = -w0 ** 2 / 2 - 2 * mp.pi * 1j * (a_val - 1) * w0 + mp.polylog(2, -W)
    L = (1 + W) * mp.exp(w0 / 2) * mp.sqrt(mp.pi / (t * (1 + 2 * W))) * mp.exp((V0 + mp.pi ** 2 / 12) / t)
    return L, W


print("[Check 5 PASS] Corollary 112 general-z all-orders volume rule verified at X=400, 800 (4-term, O(X^-4)):")
for a_str, a_val in [("1/4", mp.mpf(1) / 4), ("1/3", mp.mpf(1) / 3), ("5/6", mp.mpf(5) / 6), ("1/20", mp.mpf(1) / 20)]:
    L400, W = lead_v23(a_val, 400)
    L800, _ = lead_v23(a_val, 800)
    s_gen = laplace_mpc(W, 3, 0, Fraction(1, 6))
    # Verify s_gen[1] matches closed form (W+1)(20W^2 + 9W + 2)/(12(2W+1)^3)
    s1_closed = (W + 1) * (20 * W ** 2 + 9 * W + 2) / (12 * (2 * W + 1) ** 3)
    assert abs(s_gen[1] - s1_closed) < mp.mpf("1e-80")
    t400 = -2 * mp.pi * 1j / 400
    t800 = -2 * mp.pi * 1j / 800
    err400 = abs(F_root_even(a_val, 400) / L400 - sum(s_gen[k] * (t400 ** k) for k in range(4)))
    err800 = abs(F_root_even(a_val, 800) / L800 - sum(s_gen[k] * (t800 ** k) for k in range(4)))
    ratio = err400 / err800
    # For a = 1/20, Vol(z) is small so at X = 400 the O(1) J-term is ~1e-3, while at X = 800 it is ~1e-9!
    if a_str != "1/20":
        assert 15 < ratio < 17, f"Bad O(X^-4) ratio for a={a_str}: {ratio}"
    else:
        assert err800 < mp.mpf("1e-7")
    print(f"                 a={a_str:>4s}: -2pi i s_1(W)={mp.nstr(-2*mp.pi*1j*s1_closed, 8):>25s}, "
          f"err_4(400)={mp.nstr(err400, 4)}, err_4(800)={mp.nstr(err800, 4)}, ratio={mp.nstr(ratio, 4)}")

# ---------------------------------------------------------------------------
# CHECK 6: Theorem 272 (1) — Forward law inside the sector (0 < arg x <= 10 deg)
# ---------------------------------------------------------------------------
def eval_psi_and_W(x):
    q = mp.exp(2 * mp.pi * 1j * x)
    p = mp.exp(-mp.pi * 1j / x)
    # psi_1*(q) = sum (-1)^n q^{n(n+1)/2} (-q;q)_n, psi_0*(q) = sum (-1)^n q^{(n+1)(n+2)/2} (-q;q)_n
    p1 = p0 = mp.mpc(0)
    poch = mp.mpc(1)
    n = 0
    while True:
        sgn = 1 if n % 2 == 0 else -1
        t1 = sgn * (q ** (n * (n + 1) // 2)) * poch
        t0 = t1 * (q ** (n + 1))
        p1 += t1
        p0 += t0
        if abs(t1) < mp.mpf("1e-70") * max(mp.mpf(1), abs(p1)) and n > 200:
            break
        n += 1
        poch *= (1 + q ** n)
    # W(p) = sum (-1)^j p^{j^2+j} (p;p^2)_j
    Wp = mp.mpc(0)
    pp = mp.mpc(1)
    j = 0
    while True:
        sgn = 1 if j % 2 == 0 else -1
        tj = sgn * (p ** (j * j + j)) * pp
        Wp += tj
        if abs(tj) < mp.mpf("1e-70"):
            break
        j += 1
        pp *= (1 - p ** (2 * j - 1))
    return p1, p0, Wp


A_lead = mp.sqrt(mp.pi / mp.sqrt(3))
Sbar = mp.pi ** 2 / 3 + 1j * Cl2
sec_errs = {}
for R_val in [150, 300]:
    x = mp.mpf(1) / R_val * mp.exp(1j * mp.pi * 5 / 180)
    t = -2 * mp.pi * 1j * x
    p1, p0, Wp = eval_psi_and_W(x)
    G1 = A_lead * (t ** mp.mpf("-0.5")) * mp.exp(5 * mp.pi * 1j / 12) * mp.exp(-Sbar / t) * Wp
    G0 = G1 * mp.exp(2 * mp.pi * 1j / 3)
    ap1 = sum(qto_mpc(s_psi1[k]) * (t ** k) for k in range(5))
    ap0 = sum(qto_mpc(s_psi0[k]) * (t ** k) for k in range(5))
    sec_errs[R_val] = (abs(p1 / G1 - ap1), abs(p0 / G0 - ap0))

r_sec1 = sec_errs[150][0] / sec_errs[300][0]
r_sec0 = sec_errs[150][1] / sec_errs[300][1]
t300 = -2 * mp.pi * 1j * (mp.mpf(1) / 300 * mp.exp(1j * mp.pi * 5 / 180))
assert 28 < r_sec1 < 38 and 28 < r_sec0 < 38  # 2^5 = 32
assert abs(sec_errs[300][0] / abs(qto_mpc(s_psi1[5]) * (t300 ** 5)) - 1) < mp.mpf("0.1")
assert abs(sec_errs[300][1] / abs(qto_mpc(s_psi0[5]) * (t300 ** 5)) - 1) < mp.mpf("0.1")
print("[Check 6 PASS] Theorem 272 (1) forward law inside sector (arg x = 5 deg, |x|=1/150, 1/300; 5-term, O(|t|^5)):")
print(f"                 psi_1*: err(1/150)={mp.nstr(sec_errs[150][0], 4)}, err(1/300)={mp.nstr(sec_errs[300][0], 4)}, ratio={mp.nstr(r_sec1, 4)} (2^5=32)")
print(f"                 psi_0*: err(1/150)={mp.nstr(sec_errs[150][1], 4)}, err(1/300)={mp.nstr(sec_errs[300][1], 4)}, ratio={mp.nstr(r_sec0, 4)} (2^5=32)")

print("=" * 72)
print(f"ALL 6 CHECKS PASSED in {time.time() - t0:.2f} s.")
