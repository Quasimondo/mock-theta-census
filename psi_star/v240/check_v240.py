"""Independent check of addendum v240 (Claude Opus, 18 Dec 2026). Own code; nothing from mock_theta_irrationality.py,
no sympy. Exact integer polynomials with python-flint (fmpz_poly), exact rationals (Fraction), mpmath for sizes.

A. Lemma P323 (a): Q_M H - P_M expanded from the definition of H at exact rational points (q, u_0), against 0 for
   m <= 2M and the closed form r_m for 2M+1 <= m <= 2M+6.
B. Step 1 of Theorem 255 and the false theta forms of Theorem 256: psi, phi, nu at q = +-1/b and Psi_3(1/b) from
   their own definitions (and Psi_3 from its theta series), against the H_{u_0}(z_0; q^2) expressions.
C. Lemma P323 (b1), (b2) and Theorems 255, 256: B, A built with my own recursion; B xi - A = W R at q = 1/b with xi
   from B; deg <= D(M); |B(1/b)| = O(M) and |W R| = Theta(b^-E(M)); multiplicity of each Phi_d in B and A against
   the claimed g_M; gcd(B, A) against g_M; observed exponents against those predicted by D, E, log_b g_M(b).
D. Lemma P324: (i) the inequality v >= floor(2M/p) - 1 for every summand of p_m by counting the factors one by one
   (no floor formulas), for every p <= 17 and M <= 3p + 2; (ii) the multiplicity of Phi_2p in the actual polynomials
   e_j, p_m of v239 for M <= 16, against n_0^sharp(p); (iii) Theorem 257: observed exponents for W_2, L with
   g^(0,sharp) g^(1), and the constant by direct summation at M = 20000.
E. The degree identities: S(M) = sum_{n<=M} odd(n) against M^2/3, deg g_M = M^2 exactly for Psi_3.
"""
from fractions import Fraction as Fr
from math import comb, gcd
import flint
from flint import fmpz_poly as P
from mpmath import mp, mpf, log, pi, nstr
N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)

def poch(a, Q, n):
    r = Fr(1)
    for i in range(n): r *= 1 - a * Q**i
    return r
def qbin(n, k, Q):
    if k < 0 or k > n: return Fr(0)
    return poch(Q, Q, n) / (poch(Q, Q, k) * poch(Q, Q, n - k))

print("A. Lemma P323 (a)")
wrong = tested = 0
for Qv, uv in [(Fr(2, 7), Fr(-3, 5)), (Fr(-3, 11), Fr(5, 13)), (Fr(4, 9), Fr(1, 3))]:
    c = [poch(uv, Qv, n) for n in range(40)]
    for n in range(1, 30):
        wrong += (c[n] - c[n-1]) != (-uv * Qv**(n-1) * c[n-1]); tested += 1
    for M in range(1, 7):
        e = [(-1)**j * qbin(M, j, Qv) * Qv**comb(j, 2) * poch(uv * Qv**(M+1-j), Qv, j) for j in range(M+1)]
        p = [sum(e[j] * c[m-j] for j in range(m+1)) for m in range(M+1)]
        for m in range(2*M + 7):
            coef = sum(e[j] * c[m-j] for j in range(M+1) if m >= j) - (p[m] if m <= M else 0)
            want = Fr(0) if m <= 2*M else uv**M * Qv**(M*M) * poch(Qv**(m-2*M), Qv, M) * poch(uv, Qv, m-M)
            wrong += coef != want; tested += 1
ok(wrong == 0, "P323 (a): %d exact coefficient identities at 3 rational points, M <= 6" % tested)

# ---------- B. series identifications ----------
print("B. series identifications")
mp.dps = 120
def Hval(us, up, zs, zp, q):
    u0 = us * q**up; z0 = zs * q**zp; Q = q*q
    s = mpf(0); t = mpf(1); n = 0
    while True:
        s += t * z0**n
        if abs(t * z0**n) < mpf(10)**(-mp.dps - 5) and n > 5: break
        t *= 1 - u0 * Q**n; n += 1
    return s
def psi3(q):   # sum q^{n^2} / (q; q^2)_n, n >= 1
    s = mpf(0); den = mpf(1); n = 1
    while True:
        den *= 1 - q**(2*n - 1); t = q**(n*n) / den; s += t
        if abs(t) < mpf(10)**(-mp.dps - 5): return s
        n += 1
def phi3(q):
    s = mpf(1); den = mpf(1); n = 1
    while True:
        den *= 1 + q**(2*n); t = q**(n*n) / den; s += t
        if abs(t) < mpf(10)**(-mp.dps - 5): return s
        n += 1
def nu3(q):
    s = mpf(0); den = mpf(1); n = 0
    while True:
        den *= 1 + q**(2*n + 1); t = q**(n*n + n) / den; s += t
        if abs(t) < mpf(10)**(-mp.dps - 5): return s
        n += 1
def Psi3_theta(q):
    s = mpf(0); k = 0
    while True:
        t = (-1)**k * (q**(k*(3*k+2)) + q**((k+1)*(3*k+1))); s += t
        if abs(t) < mpf(10)**(-mp.dps - 5): return s
        k += 1
# name: (u_sign, u_pow, z_sign, z_pow, xi -> value, value function at q=1/b)
CASES = {
    'psi(+1/b)': (-1, 2, 1, 1, lambda b: psi3(mpf(1)/b) / (mpf(1)/b)),
    'psi(-1/b)': (-1, 2, -1, 1, lambda b: psi3(-mpf(1)/b) / (-mpf(1)/b)),
    'phi(+1/b)': (1, 1, -1, 2, lambda b: (phi3(mpf(1)/b) - 1) / (mpf(1)/b)),
    'phi(-1/b)': (-1, 1, -1, 2, lambda b: (phi3(-mpf(1)/b) - 1) / (-mpf(1)/b)),
    'nu(+1/b)':  (1, 1, -1, 1, lambda b: nu3(mpf(1)/b)),
    'nu(-1/b)':  (-1, 1, 1, 1, lambda b: nu3(-mpf(1)/b)),
    'Psi3(1/b)': (1, 1, 1, 1, lambda b: Psi3_theta(mpf(1)/b)),
}
wid = 0
for name, (us, up, zs, zp, val) in CASES.items():
    for b in (2, 3, 7):
        wid = max(wid, abs(Hval(us, up, zs, zp, mpf(1)/b) - val(b)))
ok(wid < mpf(10)**-100, "the seven values (six third-order mock theta values, Psi_3 by its theta series) equal "
   "the H_{u0}(z0; q^2) forms at b = 2, 3, 7: %s" % nstr(wid, 3))

# ---------- C. polynomials ----------
def mono(k, sgn=1): return P([0]*k + [sgn])
def prodpoly(terms):   # prod (1 - sgn q^e)
    r = P([1])
    for sgn, ex in terms: r *= P([1]) - mono(ex, sgn)
    return r
def qbin_poly(n, k, dl):
    rows = [[P([1])]]
    for nn in range(1, n+1):
        prev = rows[-1]
        rows.append([(prev[kk-1] if kk >= 1 else P([0])) + mono(dl*kk) * (prev[kk] if kk < nn else P([0])) for kk in range(nn+1)])
    return rows[n][k]
def BA_H(M, us, up, zs, zp):
    bins = [qbin_poly(M, j, 2) for j in range(M+1)]
    def upoch(shift, n):   # (u0 q^{2 shift}; q^2)_n
        return prodpoly([(us, up + 2*(shift + t)) for t in range(n)])
    e = [(-1)**j * bins[j] * mono(2*comb(j, 2)) * upoch(M+1-j, j) for j in range(M+1)]
    p = [sum((e[j] * upoch(0, m-j) for j in range(m+1)), P([0])) for m in range(M+1)]
    # z_M = q^{2M} z0 = zs q^{2M+zp}
    QM = sum((e[j] * mono((2*M + zp)*j, zs**j) for j in range(M+1)), P([0]))
    PM = sum((p[m] * mono((2*M + zp)*m, zs**m) for m in range(M+1)), P([0]))
    W, U, V = P([1]), P([0]), P([1])
    for i in range(M):
        zi = mono(2*i + zp, zs)
        W, U, V = mono(up, us) * zi * W, W - (P([1]) - zi) * U, -(P([1]) - zi) * V
    return QM * V, W * PM - QM * U, W, e, p
def mult(f, d, cyc={}):
    if d not in cyc: cyc[d] = P(flint.fmpz_poly.cyclotomic(d))
    n = 0
    while f != 0:
        qt, r = divmod(f, cyc[d])
        if r != 0: break
        f = qt; n += 1
    return n
def peval(f, x): return sum(int(c) * x**i for i, c in enumerate(f.coeffs()))
def evalb(f, b, D): return sum(int(c) * b**(D - i) for i, c in enumerate(f.coeffs()))
def R_H(M, us, up, zs, zp, b):
    q = mpf(1)/b; Q = q*q; u0 = us * q**up; zM = zs * q**(2*M + zp)
    def po(x, n):
        r = mpf(1)
        for i in range(n): r *= 1 - x * Q**i
        return r
    tot = mpf(0); m = 2*M + 1
    while True:
        t = u0**M * Q**(M*M) * po(Q**(m - 2*M), M) * po(u0, m - M) * zM**m; tot += t
        if abs(t) < abs(tot) * mpf(10)**-30: return tot
        m += 1
def gM(name, M):
    us, up, zs, zp, _ = CASES[name]
    if name == 'Psi3(1/b)': return {d: (2*M + d)//(2*d) for d in range(1, 2*M, 2)}
    if zp == 1 and zs == 1: return {p: M//p for p in range(1, M+1, 2)}
    if zp == 1 and zs == -1: return {2*p: M//p for p in range(1, M+1, 2)}
    return {2*p: M//p for p in range(2, M+1, 2)}

print("C. Lemma P323 (b), Theorems 255, 256")
for name in CASES:
    us, up, zs, zp, val = CASES[name]
    bad_id = bad_deg = bad_div = 0; rows = []; gex = []
    for M in (4, 8, 12, 16, 20):
        B, A, W, e, p = BA_H(M, us, up, zs, zp)
        D = 5*M*M + (2*up + 2*zp - 1)*M; E = 7*M*M + (2*up + 3*zp + 1)*M + zp
        bad_deg += max(B.degree(), A.degree()) > D
        g = gM(name, M)
        for d, n in g.items():
            if n and (mult(B, d) < n or mult(A, d) < n): bad_div += 1
        gp = P([1])
        for d, n in g.items(): gp *= P(flint.fmpz_poly.cyclotomic(d))**n
        G = B.gcd(A); qt, r = divmod(G, gp); bad_div += r != 0
        gex.append(qt.degree())
        for b in (2, 3):
            mp.dps = int(1.2 * (E + 50) * float(log(b, 10))) + 60
            xi = val(b)
            Bv, Av, Wv = peval(B, mpf(1)/b), peval(A, mpf(1)/b), peval(W, mpf(1)/b)
            WR = Wv * R_H(M, us, up, zs, zp, b)
            bad_id += not (abs(Bv*xi - Av - WR) <= abs(WR) * mpf(10)**-20)
            gb = int(gp(b)); Bi, Ai = evalb(B, b, D), evalb(A, b, D)
            bad_div += (Bi % gb != 0) or (Ai % gb != 0)
            qM, pM = Bi // gb, Ai // gb
            L = qM * xi - pM
            bad_id += L == 0
            lg = float(log(gb, b))
            rows.append((M, b, round(float(log(abs(Bv), b)), 2), round(float(log(abs(WR), b)) + E, 2),
                         round(float(1 + log(abs(qM)) / -log(abs(L))), 4), round(1 + (D - lg)/(E - D + lg), 4)))
            mp.dps = 30
    print("  --", name, "  extra gcd degree beyond g_M:", gex)
    print("     (M, b, log_b|B|, log_b|WR| + E, mu observed, mu predicted):", rows)
    ok(bad_id == 0 and bad_deg == 0 and bad_div == 0, "%s: B xi - A = W R, L != 0, deg <= D(M), g_M | B, A and g_M(b) | integers" % name)
    ok(all(abs(r[2]) < 4 + log(r[0], r[1]) and abs(r[3]) < 4 and abs(r[4] - r[5]) < 0.5/r[0] for r in rows),
       "%s: |B(1/b)| = O(M), |W R| = Theta(b^-E), observed exponent within 0.5/M of the predicted one" % name)

print("E. degree identities")
def odd(n):
    while n % 2 == 0: n //= 2
    return n
MM = 20000
phi = list(range(4*MM + 3))
for i in range(2, len(phi)):
    if phi[i] == i:
        for j in range(i, len(phi), i): phi[j] -= phi[j] // i
bad = 0
for M in list(range(1, 200)) + [MM]:
    S = sum(odd(n) for n in range(1, M+1))
    d1 = sum(phi[p] * (M//p) for p in range(1, M+1, 2))
    d2 = sum(phi[2*p] * (M//p) for p in range(1, M+1, 2))
    d3 = sum(phi[2*p] * (M//p) for p in range(2, M+1, 2))
    d4 = sum(phi[d] * ((2*M + d)//(2*d)) for d in range(1, 2*M, 2))
    bad += (d1 != S) or (d2 != S) or (d3 != 2*(M*(M+1)//2 - S)) or (d4 != M*M)
ok(bad == 0, "deg g_M = S(M), S(M), 2(M(M+1)/2 - S(M)) for the three classes and = M^2 for Psi_3, M < 200 and M = 20000")
S = sum(odd(n) for n in range(1, MM+1))
ok(abs(S / MM**2 - 1/3) < 1e-4, "S(M)/M^2 at M = 20000: %.6f" % (S / MM**2))
ok(1 + (5 - 1/3)/(2 + 1/3) == 3 and abs(1 + 4/3 - 7/3) < 1e-15, "1 + (14/3)/(7/3) = 3 and 1 + 4/3 = 7/3")

print("D. Lemma P324 and Theorem 257")
def v_summand(p, s, M, j, m):
    # Phi_{2p}-valuation of the j-th summand of p_m, factor by factor, using the root zeta of order 2p:
    # zeta^n = 1 iff 2p | n; zeta^n = -1 iff n = p (mod 2p)
    def one_minus(n): return 1 if n % (2*p) == 0 else 0
    def one_plus(n): return 1 if n % (2*p) == p else 0
    v = sum(one_minus(2*k) for k in range(1, M+1)) - sum(one_minus(2*k) for k in range(1, j+1)) \
        - sum(one_minus(2*k) for k in range(1, M-j+1))                                 # [M j]_{q^2}
    v += sum(one_minus(2*(M+2-j+t)) for t in range(j))                               # (q^{2(M+2-j)}; q^2)_j
    v += sum(one_minus(2*k) for k in range(1, m-j+1))                                 # (q^2; q^2)_{m-j}
    v += sum(one_plus(s + 2*(m-j) + 2*t) for t in range(2*M - m))                    # (-q^{s+2(m-j)}; q^2)_{2M-m}
    return v
bad = cnt = 0
for s, ps in ((3, range(1, 18, 2)), (4, range(2, 18, 2))):
    for p in ps:
        for M in range(1, 3*p + 3):
            need = max(M//p, 2*M//p - 1)
            for m in range(M+1):
                for j in range(m+1):
                    cnt += 1
                    if v_summand(p, s, M, j, m) < 2*M//p - 1: bad += 1
ok(bad == 0, "P324: every summand of p_m has Phi_2p-valuation >= floor(2M/p) - 1 (%d summands, p <= 17, M <= 3p+2)" % cnt)
# the polynomials themselves (v239 Lemma P320 (b) coefficients for a = -q^s, Q = q^2)
def pade_G(M, s):
    bins = [qbin_poly(M, j, 2) for j in range(M+1)]
    def apoch(shift, n): return prodpoly([(-1, s + 2*(shift + t)) for t in range(n)])
    def qp(start, n): return prodpoly([(1, 2*(start + t)) for t in range(n)])
    common = [(-1)**j * bins[j] * mono(2*comb(j, 2)) * qp(M+2-j, j) for j in range(M+1)]
    e = [common[j] * apoch(0, 2*M - j) for j in range(M+1)]
    pm = [sum((common[j] * qp(1, m-j) * apoch(m-j, 2*M-m) for j in range(m+1)), P([0])) for m in range(M+1)]
    return e, pm
bad = 0; sharp_hits = 0
for s in (3, 4):
    for M in range(1, 17):
        e, pm = pade_G(M, s)
        for p in (range(1, M+1, 2) if s == 3 else range(2, M+1, 2)):
            need = max(M//p, 2*M//p - 1)
            vmin = min(min(mult(f, 2*p) for f in e), min(mult(f, 2*p) for f in pm))
            bad += vmin < need
            sharp_hits += vmin == need
ok(bad == 0, "P324: Phi_2p^{n_0^sharp(p)} divides every e_j and p_m, s = 3, 4, M <= 16 (bound attained in %d cases)" % sharp_hits)
# Theorem 257: exponents with the sharp window divisor (the W_2 / L polynomials from v239's construction)
def BA_G(M, s):
    e, pm = pade_G(M, s); zk = 2*M + 1
    QM = sum((e[j] * mono(zk*j) for j in range(M+1)), P([0])); PM = sum((pm[m] * mono(zk*m) for m in range(M+1)), P([0]))
    alpha, beta = P([1]) + mono(s - 2), -mono(s - 2)
    W, U, V = P([1]), P([0]), P([1])
    for i in range(M):
        zi = mono(2*i + 1)
        W, U, V = (beta - mono(2) * zi) * W, (P([1]) - zi) * U - alpha * W, (P([1]) - zi) * V
    return QM * V, W * PM - QM * U
rows = []; bad = 0
for s in (3, 4):
    for M in (8, 12, 16):
        B, A = BA_G(M, s)
        g = {d: min((M+1)//d + M//d, (2*M + d)//(2*d)) for d in range(1, 2*M + 2, 2)}
        for p in (range(1, M+1, 2) if s == 3 else range(2, M+1, 2)): g[2*p] = max(M//p, 2*M//p - 1)
        gp = P([1])
        for d, n in g.items(): gp *= P(flint.fmpz_poly.cyclotomic(d))**n
        bad += divmod(B, gp)[1] != 0 or divmod(A, gp)[1] != 0
        D = 6*M*M + (s + 2)*M + (s - 3); E = 6*M*M + (s + 4)*M + 1
        lg = float(log(int(gp(2)), 2))
        rows.append((s, M, round(1 + (D - lg)/(E - D + lg), 4)))
print("   (s, M, exponent predicted with g^(0,sharp) g^(1), b = 2):", rows)
ok(bad == 0, "Theorem 257: g^(0,sharp) g^(1) divides B and A for W_2 (s = 3) and L (s = 4), M = 8, 12, 16")
g0s3 = sum(phi[2*p] * max(MM//p, 2*MM//p - 1) for p in range(1, MM+1, 2)) / MM**2
g0s4 = sum(phi[2*p] * max(MM//p, 2*MM//p - 1) for p in range(2, MM+1, 2)) / MM**2
g1 = sum(phi[d] * min((MM+1)//d + MM//d, (2*MM + d)//(2*d)) for d in range(1, 2*MM + 2, 2)) / MM**2
c0 = 4/3 - 8/float(pi)**2; c1 = 1 - 6/float(pi)**2
print("   g0 sharp: %.6f (s=3), %.6f (s=4) vs %.6f; g1: %.6f vs %.6f" % (g0s3, g0s4, c0, g1, c1))
mu = 6 / (c0 + c1)
ok(max(abs(g0s3 - c0), abs(g0s4 - c0), abs(g1 - c1)) < 2e-3 and abs(mu - 18*float(pi)**2/(7*(float(pi)**2 - 6))) < 1e-12
   and abs(mu - 6.55854710587825) < 1e-12, "Theorem 257: constants at M = 20000 and 6/C_tot = 18 pi^2/(7(pi^2 - 6)) = %.12f" % mu)
print("\n%d of %d checks passed" % (N_OK, N_ALL))
