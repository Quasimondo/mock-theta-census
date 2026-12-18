"""Independent check of addendum v239 (Claude Opus, 18 Dec 2026). Own code; nothing from cyclotomic_irrationality.py,
no sympy. Exact integer polynomials in q with python-flint (fmpz_poly), exact rationals (Fraction), mpmath for sizes.

A. Lemma P320 (a), (b): the series G_a(z; Q) is built from its definition; Q_M G_a - P_M is expanded term by term at
   exact rational points (q, a) and compared with 0 for m <= 2M and with the closed form r_m for 2M+1 <= m <= 2M+6.
B. The q-difference iteration (2.1): my own recursion for W_k, U_k, V_k (derived again from Lemma P320 (a), with my
   own signs), and B xi - A = W_k R_M(z_k) at q = 1/b, where xi comes from the original series or product (Euler's
   product, Cohen's sigma*, W_2 and L from their v206 definitions), not from G_a.
C. Lemma P321 (a), P322 (b): the multiplicity of every Phi_d in B and A by repeated exact division, against N_d and
   n_0(p); the full gcd(B, A) and its cyclotomic part.
D. Theorems 252, 253, 254: q_M = b^D B(1/b)/g_M(b) and p_M are integers; L_M != 0; observed exponents
   1 + log|q_M| / (-log|L_M|) for M up to 30 (Euler), 24 (sigma*), 16 (W_2, L) and b = 2, 3, 10.
E. The constants: deg g_M / M^2 by direct summation at M = 20000 against 9/8 - 15/(4 pi^2), 9/4 - 811/(50 pi^2),
   4/3 - 80/(9 pi^2), 1 - 6/pi^2, and the closed forms of the four exponents.
"""
from fractions import Fraction as Fr
from math import comb
import flint
from flint import fmpz_poly as P
from mpmath import mp, mpf, log, pi, nstr
N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)

# ---------- A. Lemma P320 at exact rational points ----------
def poch(a, Q, n):
    r = Fr(1)
    for i in range(n): r *= 1 - a * Q**i
    return r
def qbin(n, k, Q):
    if k < 0 or k > n: return Fr(0)
    return poch(Q, Q, n) / (poch(Q, Q, k) * poch(Q, Q, n - k))
print("A. Lemma P320")
wrong = 0; tested = 0
for (Qv, av) in [(Fr(2, 7), Fr(-3, 5)), (Fr(-3, 11), Fr(5, 13)), (Fr(5, 9), Fr(0)), (Fr(1, 3), Fr(-1, 27))]:
    # (a) the q-difference equation, coefficientwise
    c = [poch(Qv, Qv, n) / poch(av, Qv, n) for n in range(40)]
    for n in range(1, 30):
        lhs = c[n] - c[n-1]
        rhs = av / Qv * Qv**n * c[n] - Qv * Qv**(n-1) * c[n-1]
        wrong += lhs != rhs; tested += 1
    for M in range(1, 7):
        e = [(-1)**j * qbin(M, j, Qv) * Qv**comb(j, 2) * poch(Qv**(M+2-j), Qv, j) * poch(av, Qv, 2*M-j) for j in range(M+1)]
        p = [sum((-1)**j * qbin(M, j, Qv) * Qv**comb(j, 2) * poch(Qv**(M+2-j), Qv, j) * poch(Qv, Qv, m-j)
                 * poch(av * Qv**(m-j), Qv, 2*M-m) for j in range(m+1)) for m in range(M+1)]
        for m in range(2*M + 7):
            coef = sum(e[j] * c[m-j] for j in range(M+1) if m - j >= 0) - (p[m] if m <= M else 0)
            if m <= 2*M: want = Fr(0)
            else:
                want = Qv**(M*(M+1)-1) * (Qv - av) * poch(Qv, Qv, m-M) * poch(Qv, Qv, m-M-1) / poch(Qv, Qv, m-2*M-1) \
                       * poch(av, Qv, M-1) / poch(av * Qv**M, Qv, m-M)
            wrong += coef != want; tested += 1
ok(wrong == 0, "P320 (a), (b): %d exact coefficient identities at 4 rational points (Q, a), M <= 6, m <= 2M+6" % tested)

# ---------- polynomial machinery ----------
qq = P([0, 1])
def mono(k): return P([0]*k + [1])
def qpoch_poly(start_exp, step, n, sign):   # prod_{t<n} (1 - sign*q^(start+step*t))
    r = P([1])
    for t in range(n): r *= P([1]) - sign * mono(start_exp + step*t)
    return r
def qbin_poly(n, k, dl):   # [n k]_{q^dl} by Pascal
    rows = [[P([1])]]
    for nn in range(1, n+1):
        prev = rows[-1]; row = []
        for kk in range(nn+1):
            a = prev[kk-1] if kk >= 1 else P([0])
            b = prev[kk] if kk < nn else P([0])
            row.append(a + mono(dl*kk) * b)
        rows.append(row)
    return rows[n][k]
def pade(M, dl, s):
    """e_j, p_m of Lemma P320 (b) for Q = q^dl, a = 0 (s None) or a = -q^s."""
    def apoch(shift, n):   # (a Q^shift; Q)_n
        if s is None: return P([1])
        return qpoch_poly(s + dl*shift, dl, n, -1)
    bins = [qbin_poly(M, j, dl) for j in range(M+1)]
    common = [(-1)**j * bins[j] * mono(dl*comb(j, 2)) * qpoch_poly(dl*(M+2-j), dl, j, 1) for j in range(M+1)]
    e = [common[j] * apoch(0, 2*M-j) for j in range(M+1)]
    p = [sum((common[j] * qpoch_poly(dl, dl, m-j, 1) * apoch(m-j, 2*M-m) for j in range(m+1)), P([0])) for m in range(M+1)]
    return e, p
def BA(M, k, dl, s):
    e, p = pade(M, dl, s)
    zk = dl*k + 1
    QM = sum((e[j] * mono(zk*j) for j in range(M+1)), P([0]))
    PM = sum((p[m] * mono(zk*m) for m in range(M+1)), P([0]))
    # my recursion: from (1-z)G(z) = alpha + (beta - Qz)G(Qz):  G(z_{i+1}) = ((1-z_i)G(z_i) - alpha)/(beta - Q z_i)
    alpha = P([1]) if s is None else P([1]) + mono(s - dl)          # 1 - a/Q
    beta = P([0]) if s is None else -mono(s - dl)                    # a/Q
    W, U, V = P([1]), P([0]), P([1])
    for i in range(k):
        zi = mono(dl*i + 1)
        W, U, V = (beta - mono(dl) * zi) * W, (P([1]) - zi) * U - alpha * W, (P([1]) - zi) * V
    return QM * V, W * PM - QM * U, W, QM, PM
def mult(f, d, cyc={}):
    if d not in cyc: cyc[d] = P(flint.fmpz_poly.cyclotomic(d))
    n = 0
    while f != 0:
        qt, r = divmod(f, cyc[d])
        if r != 0: break
        f = qt; n += 1
    return n
def evalb(f, b, D):   # b^D f(1/b) as an integer
    cs = f.coeffs()
    return sum(int(c) * b**(D - i) for i, c in enumerate(cs))

# ---------- the four cases ----------
def Nd_list(M, k, dl, odd_only):
    out = {}
    for d in range(1, 2*M + 2):
        if odd_only and d % 2 == 0: continue
        nu = k // d if dl == 1 else (2*k + d) // (2*d)
        out[d] = min((M+1)//d + M//d, nu)
    return out
def g0_list(M, s):   # Lemma P322 (b): n_0(p) for Phi_{2p}
    out = {}
    ps = range(1, M+1, 2) if s == 3 else range(2, M+1, 2)
    for p in ps: out[2*p] = max(M//p, 2*M//p - 2)
    return out
def xi_value(case, b):
    q = mpf(1) / b
    if case == 'euler':
        prod = mpf(1); n = 1
        while True:
            t = q**n
            if t < mpf(10)**(-mp.dps - 5): break
            prod *= 1 - t; n += 1
        return (1 - prod) / q                              # (q;q)_inf = 1 - q G_0(q; q)
    if case == 'sigma':
        s = mpf(0); den = mpf(1); n = 1
        while True:
            den *= 1 - q**(2*n - 1)
            t = (-1)**n * q**(n*n) / den
            s += t
            if abs(t) < mpf(10)**(-mp.dps - 5): break
            n += 1
        return 2*s / (-2*q)                               # sigma* = -2 q G_0(q; q^2)
    if case == 'W2':
        s = mpf(0); num = mpf(1); den = mpf(1); n = 1
        while True:
            num *= 1 + q**(2*(n-1)); den *= 1 - q**(2*n - 1)
            t = num * (-q)**n / den
            s += t
            if abs(t) < mpf(10)**(-mp.dps - 5): break
            n += 1
        return s * (1 + q) / (-2*q)
    if case == 'L':
        s = mpf(0); num = mpf(1); den = mpf(1); n = 1
        while True:
            if n > 1: num *= 1 - q**(2*(n-1))
            den *= 1 + q**(2*n)
            t = num * q**n / den
            s += t
            if abs(t) < mpf(10)**(-mp.dps - 5): break
            n += 1
        return s * (1 + q*q) / q
def R_value(M, k, dl, s, b):
    q = mpf(1) / b; Q = q**dl; a = 0 if s is None else -q**s
    def po(x, n):
        r = mpf(1)
        for i in range(n): r *= 1 - x * Q**i
        return r
    zk = q**(dl*k + 1); tot = mpf(0); m = 2*M + 1
    while True:
        r = Q**(M*(M+1)-1) * (Q - a) * po(Q, m-M) * po(Q, m-M-1) / po(Q, m-2*M-1) * po(a, M-1) / po(a*Q**M, m-M)
        t = r * zk**m; tot += t
        if abs(t) < abs(tot) * mpf(10)**(-30): break
        m += 1
    return tot

CASES = {   # name: (dl, s, k(M), odd_only for g^(1), D formula, claimed mu)
    'euler': (1, None, lambda M: 3*M//2, False, lambda M, k: M*(M+k+2) + k*(k+3)//2),
    'sigma': (2, None, lambda M: 3*M//2, True, lambda M, k: 2*M*M + 2*M*k + k*k + 3*M + 2*k),
    'W2':    (2, 3, lambda M: M, True, lambda M, k: 6*M*M + 5*M),
    'L':     (2, 4, lambda M: M, True, lambda M, k: 6*M*M + 6*M + 1),
}
MU = {'euler': 41*pi**2/(21*pi**2 - 30), 'sigma': 1025*pi**2/(525*pi**2 - 1622),
      'W2': 54*pi**2/(21*pi**2 - 134), 'L': 54*pi**2/(21*pi**2 - 134)}

print("B-D. Theorems 252-254")
for name, Ms, bs in [('euler', [4, 8, 12, 16, 20, 24, 30], [2, 3, 10]), ('sigma', [4, 8, 12, 16, 20, 24], [2, 3]),
                     ('W2', [4, 8, 12, 16], [2, 3]), ('L', [4, 8, 12, 16], [2, 3])]:
    dl, s, kf, odd_only, Df = CASES[name]
    print("  --", name)
    idbad = 0; divbad = 0; degbad = 0; gcd_extra = []; obs = []; szbad = []
    for M in Ms:
        k = kf(M)
        B, A, W, QM, PM = BA(M, k, dl, s)
        D = Df(M, k)
        degbad += max(B.degree(), A.degree()) > D
        g = Nd_list(M, k, dl, odd_only)
        if s is not None: g.update(g0_list(M, s))
        for d, n in g.items():
            if n and (mult(B, d) < n or mult(A, d) < n): divbad += 1
        gpoly = P([1])
        for d, n in g.items(): gpoly *= P(flint.fmpz_poly.cyclotomic(d))**n
        G = B.gcd(A)
        qt, r = divmod(G, gpoly)
        # cyclotomic part of the remaining factor
        rest = qt; extra = 0
        for d in range(1, 8*M + 8):
            mm = mult(rest, d)
            if mm:
                rest = divmod(rest, P(flint.fmpz_poly.cyclotomic(d))**mm)[0]; extra += mm * flint.fmpz_poly.cyclotomic(d).degree()
        gcd_extra.append((M, r == 0, qt.degree(), extra, rest.degree()))
        for b in bs:
            gb = int(gpoly(b))
            Bi, Ai = evalb(B, b, D), evalb(A, b, D)
            divbad += (Bi % gb != 0) or (Ai % gb != 0)
            qM, pM = Bi // gb, Ai // gb
            mp.dps = int(1.2 * (D + 2*M*M + 50) * float(log(b, 10))) + 60
            xi = xi_value(name, b)
            Wv = sum(int(c) * mpf(1)/b**i for i, c in enumerate(W.coeffs()))
            WR = Wv * R_value(M, k, dl, s, b)
            Bv = sum(int(c) * mpf(1)/b**i for i, c in enumerate(B.coeffs()))
            Av = sum(int(c) * mpf(1)/b**i for i, c in enumerate(A.coeffs()))
            lhs = Bv * xi - Av
            idbad += not (abs(lhs - WR) <= abs(WR) * mpf(10)**(-20))
            L = qM * xi - pM
            Lw = mpf(b)**D * WR / gb
            idbad += not (abs(L - Lw) <= abs(Lw) * mpf(10)**(-15))
            if L == 0: idbad += 1
            mu_obs = 1 + log(abs(qM)) / (-log(abs(L)))
            E = D + (dl*k + 1)*(M + 1) if s is None else 6*M*M + (s + 4)*M + 1
            lgB = float(log(abs(Bv), b)); lgWR = float(log(abs(WR), b)) + E
            szbad.append((M, b, round(lgB, 2), round(lgWR, 2)))
            lg = float(log(gb, b))
            mu_pred = 1 + (D - lg) / (E - D + lg)
            obs.append((M, b, float(mu_obs), mu_pred))
            mp.dps = 30
    ok(idbad == 0, "%s: B xi - A = W_k R_M(z_k) and L_M = b^D W R / g_M(b) != 0, xi from the original definition" % name)
    ok(degbad == 0, "%s: deg B, deg A <= D (3.1) / D_s (P322 (a))" % name)
    ok(divbad == 0, "%s: Phi_d^N_d (and Phi_2p^n_0(p)) divide B and A; g_M(b) divides b^D B(1/b), b^D A(1/b)" % name)
    print("     gcd(B,A) / g_M: (M, divisible, extra degree, of which cyclotomic, non-cyclotomic degree):", gcd_extra)
    print("     log_b|B(1/b)| and log_b|W R| + E (both should stay bounded):", szbad)
    print("     observed exponent vs exponent predicted by D, E, log_b g_M(b) (M, b, obs, pred):",
          [(M, b, round(x, 4), round(y, 4)) for (M, b, x, y) in obs])
    print("     claimed limit:", nstr(MU[name], 12))
    ok(all(abs(x - y) < 0.5 / M for (M, b, x, y) in obs) and all(abs(u) < 4 + log(M, b) and abs(v) < 4 for (M, b, u, v) in szbad)
       and all(t[1] for t in gcd_extra),
       "%s: |B(1/b)| = O(M), |W R| = Theta(b^-E); observed exponents within 0.5/M of the predicted ones; g_M | gcd(B, A)" % name)

# ---------- E. constants by direct summation ----------
print("E. constants")
MM = 20000
phi = list(range(2*MM + 3))
for i in range(2, len(phi)):
    if phi[i] == i:
        for j in range(i, len(phi), i): phi[j] -= phi[j] // i
def degsum(M, k, dl, odd_only):
    return sum(phi[d] * n for d, n in Nd_list(M, k, dl, odd_only).items())
dE = degsum(MM, 3*MM//2, 1, False) / MM**2
dS = degsum(MM, 3*MM//2, 2, True) / MM**2
d1 = degsum(MM, MM, 2, True) / MM**2
g03 = sum(phi[2*p] * max(MM//p, 2*MM//p - 2) for p in range(1, MM+1, 2)) / MM**2
g04 = sum(phi[2*p] * max(MM//p, 2*MM//p - 2) for p in range(2, MM+1, 2)) / MM**2
cE, cS = 9/8 - 15/(4*float(pi)**2), 9/4 - 811/(50*float(pi)**2)
c0, c1 = 4/3 - 80/(9*float(pi)**2), 1 - 6/float(pi)**2
print("   Euler %.6f vs %.6f; sigma* %.6f vs %.6f; g1 %.6f vs %.6f; g0(s=3) %.6f, g0(s=4) %.6f vs %.6f" % (dE, cE, dS, cS, d1, c1, g03, g04, c0))
ok(max(abs(dE - cE), abs(dS - cS), abs(d1 - c1), abs(g03 - c0), abs(g04 - c0)) < 2e-3,
   "deg g_M / M^2 at M = 20000 agrees with the four constants to 2e-3")
for name, (D2, E2, C) in {'euler': (29/8, 41/8, cE), 'sigma': (29/4, 41/4, cS), 'W2': (6, 6, c0 + c1)}.items():
    mu = 1 + (D2 - C) / (E2 - D2 + C)
    ok(abs(mu - float(MU[name])) < 1e-12, "%s: 1 + alpha/beta = %.12f equals the closed form" % (name, mu))
# leading coefficients of D and E at k = floor(3M/2), from (3.1)-(3.2) as stated
for dl, D2, E2 in [(1, 29/8, 41/8), (2, 29/4, 41/4)]:
    M = 10**8; k = 3*M//2
    D = dl*M*(M+1) + (dl*k+1)*M + dl*comb(k+1, 2) + k
    E = dl*M*(M+1) + (dl*k+1)*(2*M+1) + dl*comb(k+1, 2) + k
    ok(abs(D/M**2 - D2) < 1e-5 and abs(E/M**2 - E2) < 1e-5, "delta = %d: D/M^2 -> %.4f, E/M^2 -> %.4f" % (dl, D2, E2))
# M100 (c) value as printed in v239 vs the closed form
v = 54*float(pi)**2/(21*float(pi)**2 - 126)
print("   54 pi^2/(21 pi^2 - 126) = %.10f (v239 M100 (c) prints 6.5585134045; v240 prints 6.55854710587825)" % v)
ok(abs(v - 6.55854710587825) < 1e-12 and abs(v - 6.5585134045) > 1e-5, "M100 (c): the decimal printed in v239 is off in the fifth place")
print("\n%d of %d checks passed" % (N_OK, N_ALL))
