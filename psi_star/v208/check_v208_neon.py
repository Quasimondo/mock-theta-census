"""Independent check of addendum v208 (Gemini Neon (high), 10 Dec 2026).
Own code (python-flint, exact integer polynomials and truncated power series);
nothing copied from sqrt5.py.

Checks:
 1. Notation: single-formula U_n against the Gaussian-binomial sum definition (n <= 32).
 2. Lemma P234 (i), (ii): checked directly from the Bailey pair definition (not via inversion)
    as exact power series below x^250 for n <= 25, plus rational-function check of (1 - x) alpha_n.
 3. Lemma P235 (i), (ii): q-Gauss b -> inf limit, inner sums (r <= 14) below x^250, and a direct
    test of Lemma P235 (i) and (ii) on arbitrary synthetic Bailey pairs.
 4. Theorem 218: G_0, G_1, G_2 from their q-hypergeometric definitions against both the U_n sums
    and the explicit (n, b) double sums, plus the Durfee identity for D, below x^500.
 5. Lemma P236 & Corollary 71:
    (a) Direct O_K orbit test: enumerate norms |N(gamma)| <= 250, group into associate classes
        mod +-epsilon^k, verify unique representative in domains (i) and (ii) and count == r(M).
    (b) Fundamental-domain sums (with exact inequalities -a <= b < a and -c/5 <= b < c/5) against
        G_0, G_1, G_2 below x^500.
    (c) Corollary 71: r(m), r(5m-1), r(5m+1), Lambert series for -G_0, and 5-dissection below x^500.
 6. Section 4 & "What did not work":
    (a) T_3(Q) identity below Q^500, leading coefficients, nonzero counts below Q^400 (350; G_2: 157).
    (b) Row 2 (rho_1 = Q, rho_2 -> inf): Bailey identity & leading coefficients 1, 0, 1, -1, 2, 0, 1, -1, 3, -2.
    (c) Row 3 (pair of F_2 moved to a = 1): verify denominators 1 - x^{2n+1} do not divide out.
"""
import time
from flint import fmpz_poly

T0 = time.time()
ALL_OK = True

def report(msg, ok):
    global ALL_OK
    ALL_OK = ALL_OK and bool(ok)
    print(f"{'ok  ' if ok else 'FAIL'} {msg}", flush=True)

ONE = fmpz_poly([1])
ZERO = fmpz_poly(0)

def mono(e, c=1):
    if e < 0 or c == 0:
        return ZERO
    return fmpz_poly([0] * e + [c])

def trunc(p, L):
    if p.degree() < L:
        return p
    return fmpz_poly(p.coeffs()[:L])

def mul_tr(a, b, L):
    return trunc(trunc(a, L) * trunc(b, L), L)

def inv_series(p, L):
    """Exact inverse of p in Z[[x]] / (x^L) using Newton iteration (p(0) = +-1)."""
    c0 = int(p[0])
    assert c0 in (1, -1)
    g = fmpz_poly([c0])
    m = 1
    while m < L:
        m2 = min(2 * m, L)
        pm = trunc(p, m2)
        g = trunc(g * (fmpz_poly([2]) - trunc(pm * g, m2)), m2)
        m = m2
    return g

def geom_tr(step, L):
    """1 / (1 - x^step) mod x^L."""
    coeffs = [0] * L
    for e in range(0, L, step):
        coeffs[e] = 1
    return fmpz_poly(coeffs)

# ----------------------------------------------------------------------
# 1. Notation: U_n definition vs single closed form (n <= 32)
# ----------------------------------------------------------------------
N_POLY = 34
# Build (x; x)_n exactly as polynomials
POCH_EXACT = [ONE]
for k in range(1, 2 * N_POLY + 4):
    POCH_EXACT.append(POCH_EXACT[-1] * (ONE - mono(k)))

def qbinom_exact(N, M):
    if M < 0 or N < 0 or M > N:
        return ZERO
    q, rem = divmod(POCH_EXACT[N], POCH_EXACT[M] * POCH_EXACT[N - M])
    assert rem == ZERO
    return q

def U_def(n):
    s = ZERO
    for j in range(1, n + 1):
        sign = 1 if (n - j) % 2 == 0 else -1
        exp = (n - j) * (n - j - 1) // 2
        s += sign * mono(exp) * qbinom_exact(n + j - 1, 2 * j - 1) * POCH_EXACT[j - 1]
    return s

def U_closed(n):
    if n == 0:
        return ZERO
    sign = 1 if (n - 1) % 2 == 0 else -1
    s = ZERO
    for b in range(-(n - 1), n, 2):
        num = 3 * n * n - 4 * n + 1 - b * b
        assert num % 4 == 0 and num >= 0
        s += mono(num // 4, sign)
    return s

Us = [U_def(n) for n in range(N_POLY)]
ok_notation = all(Us[n] == U_closed(n) for n in range(33))
report("1. Notation: single-formula U_n == Gaussian-binomial definition for 0 <= n <= 32", ok_notation)

# ----------------------------------------------------------------------
# 2. Lemma P234 (i), (ii): direct Bailey pair definition (no inversion)
# ----------------------------------------------------------------------
L2 = 250
P2 = [ONE]
for k in range(1, 60):
    P2.append(mul_tr(P2[-1], ONE - mono(k), L2))
iP2 = [inv_series(p, L2) for p in P2]

# (i) Pair of F_1 relative to a = 1:
#     alpha_0 = 0, alpha_n = (1 - x^{2n}) U_n; beta_0 = 0, beta_n = (x)_{n-1}/(x)_{2n-1}
alpha_F1 = [ZERO] + [(ONE - mono(2 * n)) * Us[n] for n in range(1, 27)]
ok_p234_i = True
for n in range(0, 26):
    beta_lhs = ZERO if n == 0 else mul_tr(P2[n - 1], iP2[2 * n - 1], L2)
    rhs = ZERO
    for r in range(0, n + 1):
        term = mul_tr(trunc(alpha_F1[r], L2), mul_tr(iP2[n - r], iP2[n + r], L2), L2)
        rhs += term
    ok_p234_i &= (trunc(rhs, L2) == beta_lhs)

# (ii) Pair of F_2 relative to a = x:
#      alpha_n = (U_{n+1} - x^{2n} U_n) / (1 - x); beta_n = (x)_n / (x)_{2n+1}
#      Note (x^2; x)_{n+r} = (x; x)_{n+r+1} / (1 - x).
inv_1mx = geom_tr(1, L2)
alpha_F2_num = [Us[n + 1] - mono(2 * n) * Us[n] for n in range(27)]
alpha_F2 = [mul_tr(trunc(p, L2), inv_1mx, L2) for p in alpha_F2_num]
ok_p234_ii = True
for n in range(0, 26):
    beta_lhs = mul_tr(P2[n], iP2[2 * n + 1], L2)
    rhs = ZERO
    for r in range(0, n + 1):
        # 1 / ((x)_{n-r} (x^2)_{n+r}) = (1 - x) / ((x)_{n-r} (x)_{n+r+1})
        denom_inv = mul_tr(ONE - mono(1), mul_tr(iP2[n - r], iP2[n + r + 1], L2), L2)
        rhs += mul_tr(alpha_F2[r], denom_inv, L2)
    ok_p234_ii &= (trunc(rhs, L2) == beta_lhs)

# Also verify (U_{n+1} - x^{2n} U_n)(1) == (-1)^n (2n + 1) != 0 (so alpha_n is a series, not poly)
ok_pole = all(sum(int(c) for c in alpha_F2_num[n].coeffs()) == (1 if n % 2 == 0 else -1) * (2 * n + 1)
              for n in range(26))
report("2. Lemma P234 (i) & (ii) directly from Bailey pair definition (n <= 25, below x^250)",
       ok_p234_i and ok_p234_ii and ok_pole)

# ----------------------------------------------------------------------
# 3. Lemma P235 (i), (ii): q-Gauss limit, inner sums, and synthetic pairs
# ----------------------------------------------------------------------
# 3a. q-Gauss b -> inf limit: sum_{i>=0} (A)_i (-1)^i x^{C(i,2)} (C/A)^i / ((x)_i (C)_i) == (C/A)_inf / (C)_inf
def poch_inf_tr(shift, L):
    """(x^shift; x)_inf mod x^L for integer shift >= 1."""
    r = ONE
    for k in range(shift, L):
        r = mul_tr(r, ONE - mono(k), L)
    return r

def poch_finite_tr(shift, i, L):
    """(x^shift; x)_i mod x^L."""
    r = ONE
    for k in range(i):
        if shift + k < L:
            r = mul_tr(r, ONE - mono(shift + k), L)
    return r

ok_qgauss = True
for (ea, ec) in [(1, 2), (2, 5), (3, 7), (4, 9)]:
    lhs = ZERO
    i = 0
    while i * (i - 1) // 2 + i * (ec - ea) < L2:
        sign = 1 if i % 2 == 0 else -1
        num = mul_tr(poch_finite_tr(ea, i, L2), mono(i * (i - 1) // 2 + i * (ec - ea), sign), L2)
        den = mul_tr(P2[i], poch_finite_tr(ec, i, L2), L2)
        lhs += mul_tr(num, inv_series(den, L2), L2)
        i += 1
    rhs = mul_tr(poch_inf_tr(ec - ea, L2), inv_series(poch_inf_tr(ec, L2), L2), L2)
    ok_qgauss &= (trunc(lhs, L2) == rhs)

# 3b. Inner sums for r <= 14 below x^250
D2 = ZERO
for k in range(1, L2):
    D2 += mul_tr(mono(k), geom_tr(k, L2), L2)

ok_inner_i = True
for r in range(0, 15):
    tot = ZERO
    n = r
    while n * (n + 1) // 2 < L2:
        sign = 1 if n % 2 == 0 else -1
        term = mul_tr(P2[n], mul_tr(iP2[n - r], iP2[n + r + 1], L2), L2)
        term = mul_tr(term, ONE - mono(1), L2)
        term = mul_tr(term, mono(n * (n + 1) // 2, sign), L2)
        tot += term
        n += 1
    expected = mul_tr(ONE - mono(1), mono(r * (r + 1) // 2, 1 if r % 2 == 0 else -1), L2)
    ok_inner_i &= (trunc(tot, L2) == expected)

ok_inner_ii = True
# r = 0
tot0 = ZERO
n = 1
while n * (n + 1) // 2 < L2:
    sign = 1 if n % 2 == 0 else -1
    term = mul_tr(iP2[n], geom_tr(n, L2), L2)
    tot0 += mul_tr(term, mono(n * (n + 1) // 2, sign), L2)
    n += 1
ok_inner_ii &= (trunc(tot0, L2) == -D2)

for r in range(1, 15):
    tot = ZERO
    n = r
    while n * (n + 1) // 2 < L2:
        sign = 1 if n % 2 == 0 else -1
        term = mul_tr(P2[n - 1], mul_tr(iP2[n - r], iP2[n + r], L2), L2)
        tot += mul_tr(term, mono(n * (n + 1) // 2, sign), L2)
        n += 1
    expected = mul_tr(mono(r * (r + 1) // 2, 1 if r % 2 == 0 else -1), geom_tr(r, L2), L2)
    ok_inner_ii &= (trunc(tot, L2) == expected)

# 3c. Synthetic non-trivial Bailey pairs test of Lemma P235 (i) and (ii)
#     Choose arbitrary power series alpha_r = (3r + 2) / (1 - (-1)^r x^{r+1}) (with alpha_0 = 2 + x + ...)
N_SYN = 24  # since 24*25/2 = 300 > L2 = 250
alpha_syn = [mul_tr(fmpz_poly([3 * r + 2, -r, 1]), inv_series(ONE - ((-1) ** r) * mono(r + 1), L2), L2)
             for r in range(N_SYN)]

# Relative to a = x:
lhs_syn_i = ZERO
for n in range(N_SYN):
    if n * (n + 1) // 2 >= L2:
        break
    beta_n = ZERO
    for r in range(n + 1):
        denom_inv = mul_tr(ONE - mono(1), mul_tr(iP2[n - r], iP2[n + r + 1], L2), L2)
        beta_n += mul_tr(alpha_syn[r], denom_inv, L2)
    sign = 1 if n % 2 == 0 else -1
    lhs_syn_i += mul_tr(mul_tr(P2[n], trunc(beta_n, L2), L2), mono(n * (n + 1) // 2, sign), L2)
rhs_syn_i = ZERO
for n in range(N_SYN):
    if n * (n + 1) // 2 >= L2:
        break
    sign = 1 if n % 2 == 0 else -1
    rhs_syn_i += mul_tr(alpha_syn[n], mono(n * (n + 1) // 2, sign), L2)
rhs_syn_i = mul_tr(ONE - mono(1), trunc(rhs_syn_i, L2), L2)

# Relative to a = 1:
lhs_syn_ii = ZERO
for n in range(1, N_SYN):
    if n * (n + 1) // 2 >= L2:
        break
    beta_n = ZERO
    for r in range(n + 1):
        denom_inv = mul_tr(iP2[n - r], iP2[n + r], L2)
        beta_n += mul_tr(alpha_syn[r], denom_inv, L2)
    sign = 1 if n % 2 == 0 else -1
    lhs_syn_ii += mul_tr(mul_tr(P2[n - 1], trunc(beta_n, L2), L2), mono(n * (n + 1) // 2, sign), L2)
rhs_syn_ii = -mul_tr(alpha_syn[0], D2, L2)
for n in range(1, N_SYN):
    if n * (n + 1) // 2 >= L2:
        break
    sign = 1 if n % 2 == 0 else -1
    rhs_syn_ii += mul_tr(mul_tr(alpha_syn[n], geom_tr(n, L2), L2), mono(n * (n + 1) // 2, sign), L2)

report("3. Lemma P235: q-Gauss limit, inner sums (r <= 14), and synthetic Bailey pairs (below x^250)",
       ok_qgauss and ok_inner_i and ok_inner_ii and
       trunc(lhs_syn_i, L2) == rhs_syn_i and trunc(lhs_syn_ii, L2) == trunc(rhs_syn_ii, L2))

# ----------------------------------------------------------------------
# 4. Theorem 218 below x^500 (three representations + Durfee identity)
# ----------------------------------------------------------------------
L = 500
N_MAX = 0
while N_MAX * (N_MAX + 1) // 2 < L:
    N_MAX += 1
P = [ONE]
for k in range(1, 2 * N_MAX + 4):
    P.append(mul_tr(P[-1], ONE - mono(k), L))
iP = [inv_series(p, L) for p in P]

# Defining q-hypergeometric series
G0 = ZERO
G1 = ZERO
G2 = ZERO
for n in range(0, N_MAX + 1):
    tri = n * (n + 1) // 2
    if tri >= L:
        break
    sign = 1 if n % 2 == 0 else -1
    G2 += mul_tr(mul_tr(P[n], P[n], L), mul_tr(iP[2 * n + 1], mono(tri, sign), L), L)
    if n >= 1:
        G1 += mul_tr(mul_tr(P[n - 1], P[n - 1], L), mul_tr(iP[2 * n - 1], mono(tri, sign), L), L)
        G0 += mul_tr(mul_tr(P[n - 1], P[n], L), mul_tr(iP[2 * n], mono(tri, sign), L), L)
G0, G1, G2 = trunc(G0, L), trunc(G1, L), trunc(G2, L)

# Durfee identity check: D = sum x^{n^2} + 2 sum x^{n(n+1)}/(1 - x^n)
D_big = ZERO
for k in range(1, L):
    D_big += mul_tr(mono(k), geom_tr(k, L), L)
durfee_rhs = ZERO
n = 1
while n * n < L:
    durfee_rhs += mono(n * n)
    if n * (n + 1) < L:
        durfee_rhs += 2 * mul_tr(mono(n * (n + 1)), geom_tr(n, L), L)
    n += 1
ok_durfee = (trunc(D_big, L) == trunc(durfee_rhs, L))

# Representation 2: sums with U_n
def U_tr(n, L):
    if n == 0:
        return ZERO
    sign = 1 if (n - 1) % 2 == 0 else -1
    c = [0] * L
    for b in range(-(n - 1), n, 2):
        e = (3 * n * n - 4 * n + 1 - b * b) // 4
        if e < L:
            c[e] += sign
    return fmpz_poly(c)

G2_u = ZERO
G1_u = ZERO
G0_u = ZERO
n = 1
while (n * (n - 1) // 2) < L:
    u = U_tr(n, L)
    s_nm1 = 1 if (n - 1) % 2 == 0 else -1
    s_n = -s_nm1
    G2_u += mul_tr(mul_tr(u, ONE + mono(3 * n), L), mono(n * (n - 1) // 2, s_nm1), L)
    if n * (n + 1) // 2 < L:
        G1_u += mul_tr(mul_tr(u, ONE + mono(n), L), mono(n * (n + 1) // 2, s_n), L)
    if n * (n + 7) // 2 + 1 < L:
        G0_u += mul_tr(u, mono(n * (n + 7) // 2 + 1, s_n), L)
    if n * n < L:
        G0_u -= mono(n * n)
    n += 1

# Representation 3: explicit double sums over (n, b)
c0_dbl = [0] * L
c1_dbl = [0] * L
c2_dbl = [0] * L
n = 1
while (5 * n * n - 6 * n + 1 - (n - 1) ** 2) // 4 < L:
    if n * n < L:
        c0_dbl[n * n] -= 1
    for b in range(-(n - 1), n, 2):
        e2a = (5 * n * n - 6 * n + 1 - b * b) // 4
        e2b = (5 * n * n + 6 * n + 1 - b * b) // 4
        e1a = (5 * n * n - 2 * n + 1 - b * b) // 4
        e1b = (5 * n * n + 2 * n + 1 - b * b) // 4
        e0 = (5 * (n + 1) ** 2 - b * b) // 4
        if e2a < L: c2_dbl[e2a] += 1
        if e2b < L: c2_dbl[e2b] += 1
        if e1a < L: c1_dbl[e1a] -= 1
        if e1b < L: c1_dbl[e1b] -= 1
        if e0 < L: c0_dbl[e0] -= 1
    n += 1

ok_t218 = (
    ok_durfee
    and G2 == trunc(G2_u, L) == fmpz_poly(c2_dbl)
    and G1 == trunc(G1_u, L) == fmpz_poly(c1_dbl)
    and G0 == trunc(G0_u, L) == fmpz_poly(c0_dbl)
)
report("4. Theorem 218: G_0, G_1, G_2 == U_n sums == (n,b) double sums, and Durfee identity (below x^500)", ok_t218)

# ----------------------------------------------------------------------
# 5. Lemma P236 (direct O_K associate-class test) & Corollary 71
# ----------------------------------------------------------------------
def chi5(d):
    r = d % 5
    return 0 if r == 0 else (1 if r in (1, 4) else -1)

def r_ideal(M):
    s = 0
    d = 1
    while d * d <= M:
        if M % d == 0:
            s += chi5(d)
            if d * d != M:
                s += chi5(M // d)
        d += 1
    return s

# 5a. Direct associate-class verification of Lemma P236 for 1 <= M <= 250
#     Represent gamma = (x + y sqrt(5)) / 2 with x == y (mod 2).
#     Multiplication by eps = (1 + sqrt(5))/2: (x, y) -> ((x + 5y)/2, (x + y)/2)
#     Multiplication by eps^{-1} = (-1 + sqrt(5))/2: (x, y) -> ((-x + 5y)/2, (x - y)/2)
def mul_eps(x, y):
    return ((x + 5 * y) // 2, (x + y) // 2)

def mul_eps_inv(x, y):
    return ((-x + 5 * y) // 2, (x - y) // 2)

def in_dom_neg(x, y):
    # gamma = (b + a sqrt 5)/2 with N < 0, a >= 1, -a <= b < a
    return (x * x - 5 * y * y) < 0 and y >= 1 and -y <= x < y

def in_dom_pos(x, y):
    # gamma = (c + b sqrt 5)/2 with N > 0, c >= 1, -c/5 <= b < c/5  <=>  -c <= 5b < c
    return (x * x - 5 * y * y) > 0 and x >= 1 and -x <= 5 * y < x

def canonical_orbit_reps(x, y):
    """Apply +-eps^k for k in -12..12 and find all reps in dom_neg and dom_pos."""
    neg_reps = set()
    pos_reps = set()
    for sgn in (1, -1):
        cx, cy = sgn * x, sgn * y
        # walk forward
        fx, fy = cx, cy
        for _ in range(15):
            if in_dom_neg(fx, fy): neg_reps.add((fx, fy))
            if in_dom_pos(fx, fy): pos_reps.add((fx, fy))
            fx, fy = mul_eps(fx, fy)
        # walk backward
        bx, by = mul_eps_inv(cx, cy)
        for _ in range(15):
            if in_dom_neg(bx, by): neg_reps.add((bx, by))
            if in_dom_pos(bx, by): pos_reps.add((bx, by))
            bx, by = mul_eps_inv(bx, by)
    return neg_reps, pos_reps

M_ORBIT = 250
# Collect all elements in O_K with |N(gamma)| <= M_ORBIT inside a generous box
# Inside dom_neg: 5a^2 - b^2 <= 4M, |b| <= a => 4a^2 <= 4M => a <= sqrt(M)
# Inside dom_pos: c^2 - 5b^2 <= 4M, 5|b| <= c => (4/5)c^2 <= 4M => c <= sqrt(5M)
# Take a box 4x larger to sample many associates outside the fundamental domains too.
classes_by_M = {M: set() for M in range(1, M_ORBIT + 1)}
ok_p236_unique = True
for y in range(-80, 81):
    # (x^2 - 5y^2)/4 in [-M_ORBIT, M_ORBIT] => x^2 in [5y^2 - 4M, 5y^2 + 4M]
    lo2 = max(0, 5 * y * y - 4 * M_ORBIT)
    hi2 = 5 * y * y + 4 * M_ORBIT
    x_lo = int(lo2 ** 0.5)
    while x_lo * x_lo < lo2: x_lo += 1
    x_hi = int(hi2 ** 0.5)
    for ax in range(x_lo, x_hi + 1):
        if (ax - y) % 2 != 0:
            continue
        for x in (ax, -ax) if ax != 0 else (0,):
            N4 = x * x - 5 * y * y
            if N4 == 0:
                continue
            M = abs(N4) // 4
            if 1 <= M <= M_ORBIT:
                neg_reps, pos_reps = canonical_orbit_reps(x, y)
                if len(neg_reps) != 1 or len(pos_reps) != 1:
                    ok_p236_unique = False
                else:
                    classes_by_M[M].add((next(iter(neg_reps)), next(iter(pos_reps))))

ok_p236_count = all(len(classes_by_M[M]) == r_ideal(M) for M in range(1, M_ORBIT + 1))
report("5a. Lemma P236: direct O_K associate-class check (uniqueness in both domains & count == r(M), M <= 250)",
       ok_p236_unique and ok_p236_count)

# 5b. Fundamental-domain sums with exact inequalities (-a <= b < a and -c <= 5b < c) below x^500
dom0 = [0] * L
a = 1
while a * a < L:  # min of (5a^2 - b^2)/4 for -a <= b < a is a^2
    for b in range(-a, a):
        if (b - a) % 2 == 0:
            e = (5 * a * a - b * b) // 4
            if e < L:
                dom0[e] += 1
    a += 1

dom1 = [0] * L
dom2 = [0] * L
c = 1
# min of (c^2 - 5b^2)/4 for -c <= 5b < c is >= (c^2 - c^2/5)/4 = c^2/5
while c * c <= 5 * (5 * L + 5):
    b_min = -((c) // 5)  # floor(-c/5) >= -c/5 iff 5*b_min >= -c; verify exact inequality below
    b_max = c // 5
    for b in range(b_min - 1, b_max + 2):
        if not (-c <= 5 * b < c):
            continue
        if (c - b) % 2 != 0:
            continue
        N = (c * c - 5 * b * b) // 4
        if N % 5 == 4:
            e = (N + 1) // 5
            if e < L:
                dom1[e] += 1
        elif N % 5 == 1:
            e = (N - 1) // 5
            if e < L:
                dom2[e] += 1
    c += 1

ok_dom = (G0 == -fmpz_poly(dom0) and G1 == -fmpz_poly(dom1) and G2 == fmpz_poly(dom2))
report("5b. Fundamental-domain sums with exact boundary inequalities == G_0, G_1, G_2 (below x^500)", ok_dom)

# 5c. Corollary 71: r(m), r(5m-1), r(5m+1), Lambert series, 5-dissection below x^500
r_vec = [0] * (5 * L + 6)
for d in range(1, 5 * L + 6):
    cd = chi5(d)
    if cd:
        for m in range(d, 5 * L + 6, d):
            r_vec[m] += cd

lam = ZERO
for d in range(1, L):
    cd = chi5(d)
    if cd:
        lam += mul_tr(mono(d, cd), geom_tr(d, L), L)

def subst_x5_shift(p, shift, L):
    out = [0] * L
    for m, v in enumerate(p.coeffs()):
        e = 5 * m + shift
        if 0 <= e < L:
            out[e] = int(v)
    return fmpz_poly(out)

ok_c71 = (
    G0 == fmpz_poly([0] + [-r_vec[m] for m in range(1, L)])
    and G0 == -trunc(lam, L)
    and G1 == fmpz_poly([0] + [-r_vec[5 * m - 1] for m in range(1, L)])
    and G2 == fmpz_poly([r_vec[5 * m + 1] for m in range(L)])
    and G0 == subst_x5_shift(G0, 0, L) + subst_x5_shift(G1, -1, L) - subst_x5_shift(G2, 1, L)
)
report("5c. Corollary 71: r(m), r(5m-1), r(5m+1), Lambert series, and 5-dissection (below x^500)", ok_c71)

# ----------------------------------------------------------------------
# 6. Section 4 (T_3) and "What did not work" table
# ----------------------------------------------------------------------
# 6a. T_3(Q) below Q^500
def subst_Q2(p, L):
    out = [0] * L
    for e, v in enumerate(p.coeffs()):
        if 2 * e < L:
            out[2 * e] = int(v)
    return fmpz_poly(out)

T3_lhs = ZERO
num_q2 = ONE   # (Q^2; Q^2)_n
den_mq = ONE   # (-Q; Q)_{2n+1}
for n in range(L):
    if n >= 1 and 2 * n < L:
        num_q2 = mul_tr(num_q2, ONE - mono(2 * n), L)
        den_mq = mul_tr(den_mq, ONE + mono(2 * n), L)
    if 2 * n + 1 < L:
        den_mq = mul_tr(den_mq, ONE + mono(2 * n + 1), L)
    term = mul_tr(num_q2, inv_series(den_mq, L), L)
    term = mul_tr(term, geom_tr(2 * n + 1, L), L)
    T3_lhs += mul_tr(term, mono(n), L)
T3_lhs = trunc(T3_lhs, L)

T3_rhs = ZERO
n = 0
while True:
    # ord(U_{n+1}(Q^2)) = 2 * ((n+1)^2 - 1)/2 approx n^2/2? Actually min exp of U_m is (3m^2 - 4m + 1 - (m-1)^2)/4 = m(m-1)/2.
    # So ord(U_{n+1}(Q^2)) = (n+1)*n, and with Q^n it is n^2 + 2n.
    if n * n + 2 * n >= L and n * (n - 1) + 5 * n >= L:
        break
    u_np1 = subst_Q2(U_tr(n + 1, (L + 1) // 2 + 1), L)
    u_n = subst_Q2(U_tr(n, (L + 1) // 2 + 1), L)
    diff = u_np1 - mul_tr(mono(4 * n), u_n, L)
    T3_rhs += mul_tr(mul_tr(diff, mono(n), L), geom_tr(2 * n + 1, L), L)
    n += 1
T3_rhs = trunc(T3_rhs, L)

t3_c = [int(T3_lhs[k]) for k in range(L)]
g2_c = [int(G2[k]) for k in range(L)]
nz_t3_400 = sum(1 for v in t3_c[:400] if v != 0)
nz_g2_400 = sum(1 for v in g2_c[:400] if v != 0)
nz_t3_500 = sum(1 for v in t3_c[:500] if v != 0)
expected_t3_head = [1, 1, 1, -1, 1, 0, -1, 1, 2]
ok_t3 = (
    T3_lhs == T3_rhs
    and t3_c[:len(expected_t3_head)] == expected_t3_head
    and nz_t3_400 == 350
    and nz_g2_400 == 157
)
report(f"6a. Section 4: T_3(Q) identity below Q^500; nonzero below Q^400: T_3={nz_t3_400}, G_2={nz_g2_400} (T_3 below Q^500: {nz_t3_500})",
       ok_t3)

# 6b. "What did not work" row 2: rho_1 = Q, rho_2 -> inf with pair of F_2 in base Q^2
#     LHS: sum_{n>=0} (-1)^n Q^{n^2 + 2n} / ((-Q)_{2n+1} (1 - Q^{2n+1}))
#     RHS from Bailey's lemma: sum_{n>=0} (-1)^n Q^{n^2 + 2n} (U_{n+1}(Q^2) - Q^{4n} U_n(Q^2)) / (1 - Q^{2n+1})
L6 = 200
W2_lhs = ZERO
den_mq = ONE
n = 0
while n * n + 2 * n < L6:
    if n >= 1 and 2 * n < L6:
        den_mq = mul_tr(den_mq, ONE + mono(2 * n), L6)
    if 2 * n + 1 < L6:
        den_mq = mul_tr(den_mq, ONE + mono(2 * n + 1), L6)
    sign = 1 if n % 2 == 0 else -1
    term = mul_tr(inv_series(den_mq, L6), geom_tr(2 * n + 1, L6), L6)
    W2_lhs += mul_tr(term, mono(n * n + 2 * n, sign), L6)
    n += 1
W2_lhs = trunc(W2_lhs, L6)

W2_rhs = ZERO
n = 0
while n * n + 2 * n < L6:
    sign = 1 if n % 2 == 0 else -1
    u_np1 = subst_Q2(U_tr(n + 1, L6), L6)
    u_n = subst_Q2(U_tr(n, L6), L6)
    diff = u_np1 - mul_tr(mono(4 * n), u_n, L6)
    W2_rhs += mul_tr(mul_tr(diff, mono(n * n + 2 * n, sign), L6), geom_tr(2 * n + 1, L6), L6)
    n += 1
# Bailey's lemma prefactor for a=p=Q^2, rho_1=Q, rho_2->inf is (Q^3;Q^2)_inf/(Q^4;Q^2)_inf;
# combined with (1-Q)/(1-Q^2) from (Q;Q^2)_n/(Q^3;Q^2)_n and 1/(1-Q^2) in alpha_n, it is (Q;Q^2)_inf/(Q^2;Q^2)_inf.
pref_w2 = ONE
for k in range(1, L6, 2):
    pref_w2 = mul_tr(pref_w2, ONE - mono(k), L6)
den_w2 = ONE
for k in range(2, L6, 2):
    den_w2 = mul_tr(den_w2, ONE - mono(k), L6)
W2_rhs = mul_tr(mul_tr(pref_w2, inv_series(den_w2, L6), L6), trunc(W2_rhs, L6), L6)

w2_head = [int(W2_lhs[k]) for k in range(10)]
expected_w2_head = [1, 0, 1, -1, 2, 0, 1, -1, 3, -2]
ok_w2 = (W2_lhs == W2_rhs and w2_head == expected_w2_head)
report(f"6b. 'What did not work' row 2 (rho_1=Q, rho_2->inf): Bailey sum below Q^{L6}, head={w2_head}", ok_w2)

# 6c. "What did not work" row 3: moving pair of F_2 to a = 1 (beta_n = (x)_n / (x)_{2n+1})
#     By the partial fraction 1/((x)_{n-r}(x)_{n+r+1}) = (1/(1-x^{2r+1})) * [1/((x)_{n-r}(x)_{n+r}) - x^{2r+1}/((x)_{n-r-1}(x)_{n+r+1})],
#     the moved pair relative to a = 1 has alpha_0^(a=1) = 1/(1-x) and for n >= 1:
#     alpha_n^(a=1) = (U_{n+1} - x^{2n} U_n)/(1 - x^{2n+1}) - x^{2n-1} (U_n - x^{2n-2} U_{n-1})/(1 - x^{2n-1}).
L6c = 120
alpha_moved = [inv_series(ONE - mono(1), L6c)]
for n in range(1, 8):
    s = ZERO
    for j in range(0, n + 1):
        sign = 1 if (n - j) % 2 == 0 else -1
        exp = (n - j) * (n - j - 1) // 2
        num = mul_tr(P2[n + j - 1], P2[j], L6c)
        den_inv = mul_tr(iP2[n - j], iP2[2 * j + 1], L6c)
        s += mul_tr(mul_tr(num, den_inv, L6c), mono(exp, sign), L6c)
    alpha_moved.append(mul_tr(ONE - mono(2 * n), trunc(s, L6c), L6c))

ok_move_formula = True
ok_not_poly = True
for n in range(1, 8):
    t1 = mul_tr(trunc(alpha_F2_num[n], L6c), geom_tr(2 * n + 1, L6c), L6c)
    t2 = mul_tr(mul_tr(mono(2 * n - 1), trunc(alpha_F2_num[n - 1], L6c), L6c), geom_tr(2 * n - 1, L6c), L6c)
    rhs = trunc(t1 - t2, L6c)
    ok_move_formula &= (alpha_moved[n] == rhs)
    # Check non-polynomiality: alpha_moved[n] has nonzero coefficients past degree 90
    ok_not_poly &= any(int(alpha_moved[n][k]) != 0 for k in range(90, L6c))

report("6c. 'What did not work' row 3 (pair of F_2 moved to a=1): 1/(1 - x^{2n+1}) formula holds & not polynomial",
       ok_move_formula and ok_not_poly)

print(f"time {time.time() - T0:.1f} s")
print("ALL OK" if ALL_OK else "SOME FAILED")
