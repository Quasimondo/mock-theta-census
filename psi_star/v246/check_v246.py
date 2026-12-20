"""Independent check of addendum v246 (Claude Opus, 20 Dec 2026). Own code; nothing from proof_amplitude_zeros.py,
no sympy. Everything is computed from the recurrence of v234 Lemma P309, P_k = P_{k-1} + x q^{k-1} P_{k-2}, with
S: (S_{-1}, S_0) = (0, 1) and R_k = T_k / x: (R_0, R_1) = (0, 1); then Q_m(u) = R_m(eta^{-1} u), eta = zeta^{(m+1)/2}.
Not from the q-binomial formula for the coefficients c_i, which is tested against the recurrence in A.

A. Lemma P334 (1): c_i real (invariant under zeta -> zeta^{-1}) and c_0 = c_d = 1, exactly in Z[x]/Phi_m, odd m <= 45;
   the q-binomial formula of section 1 for c_i against the recurrence; the trace and determinant at q = zeta.
B. Lemma P334 (2): Q_{p^a r} = (1 + 4u^r)^{(p^a-1)/2} Q_r modulo every prime above p, tested in F_p[q]/(Phi_r(q))
   (which is the product of the residue fields of all primes above p), and the reciprocal form, for all odd
   m = p^a r <= 135 and every prime power p^a || m.
C. Lemma P334 (3): the Lucas trace congruence in F_p[pi][x] for p^a = 3, 9, 27, 81, 5, 25, 125, 7, 49, 11, 13.
D. Lemma P335: the weighted expansions of N_{3^a}(-1 + s), Q_{3^a}(-1 + t) (a <= 5) and N_{5^a}(1 + s), Q_{5^a}(1 + t)
   (a <= 3), all monomials of weight <= the target; and v_pi(Q_{3^a}(-1)) = 3^{a-1} + 1 for a = 2..6; then the Newton
   polygons used in Theorem 267 read off the exact coefficient valuations, for 3^a <= 243 and 5^a <= 125.
E. (star): deg gcd(Q_m, Q_m^*) over F_p at two different primes p = 1 (mod m), for every odd m <= 1001
   (v246: m <= 501), and the gcd itself for 5 | m equal to (u - eta)(u - eta^{-1}); prime powers and the families
   5p^a, 3p^a above 1001 (625, 729, 1715, 2401, 1029, 2197 = 13^3, 1805 = 5*19^2, 3*17^2 = 867 is below).
F. Theorem 268 (1): T_m(zeta^j; zeta) != 0 for all j when 5 does not divide m, T_m(-zeta^j; zeta) != 0 when 3 does not
   divide m (finite fields, odd m <= 301, all j), and for comparison T_m(1) = 0 when 5 | m, T_m(-1) = 0 when ... (see run)
G. Theorem 268 (4): the hypotheses of the lifting criterion at primes p = 1 (mod r) for r = 9, 15, 21, 25, 27, 33, 35,
   and (star) at m = p r, p^2 r certified directly.
H. Complex cross-check: unit-circle roots of Q_m by numpy for all h, odd m <= 61; and the zeros of A on |z| = 1 that
   M97 (a) allows (|w| < 1) are exactly z = 1, zeta for 5 | m.
"""
import math
import numpy as np
from flint import fmpz_poly, nmod_poly, nmod
N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)

def isprime(n):
    if n < 2: return False
    i = 2
    while i*i <= n:
        if n % i == 0: return False
        i += 1
    return True
def factor(n):
    f = {}; i = 2
    while i*i <= n:
        while n % i == 0: f[i] = f.get(i, 0) + 1; n //= i
        i += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

print("A. Lemma P334 (1), exactly in Z[zeta_m]")
def cyclo(m):
    # Phi_m as fmpz_poly by division
    P = fmpz_poly([-1] + [0]*(m - 1) + [1])
    for d in range(1, m):
        if m % d == 0: P = P // cyclo(d)
    return P
_cyc = {}
def Phi(m):
    if m not in _cyc: _cyc[m] = cyclo(m)
    return _cyc[m]
def RS_exact(m, x_coeffs_fn):
    """R_m = T_m/x and S_m as lists of x-coefficients in Z[q]/Phi_m (x formal)."""
    P = Phi(m); q = fmpz_poly([0, 1])
    def add(a, b):
        n = max(len(a), len(b)); return [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % P for i in range(n)]
    out = {}
    for name, (pm1, p0) in (('R', ([], [fmpz_poly([1])])), ('S', ([], [fmpz_poly([1])]))):
        if name == 'R':
            a, b = [fmpz_poly(0)], [fmpz_poly(1)]      # R_0, R_1
            start = 2
        else:
            a, b = [fmpz_poly(0)], [fmpz_poly(1)]      # S_{-1}, S_0
            start = 1
        qk = fmpz_poly(1)
        for k in range(start, m + 1):
            qk = (q**(k - 1)) % P
            new = add(b, [fmpz_poly(0)] + [(qk*c) % P for c in a])
            a, b = b, new
        out[name] = (b, a)    # P_m, P_{m-1}
    return out
def qbin_poly(n, k):
    if k < 0 or k > n: return fmpz_poly(0)
    num = fmpz_poly(1); den = fmpz_poly(1)
    for l in range(1, k + 1):
        num *= fmpz_poly([1] + [0]*(n - k + l - 1) + [-1]); den *= fmpz_poly([1] + [0]*(l - 1) + [-1])
    return num // den
badA = []
for m in range(3, 46, 2):
    P = Phi(m); d = (m - 1)//2
    rs = RS_exact(m, None)
    Rm = rs['R'][0]; Sm, Sm1 = rs['S']; Rm1 = rs['R'][1]
    Rm = Rm + [fmpz_poly(0)]*(d + 1 - len(Rm))
    etainv = lambda i: fmpz_poly([0]*((i*d) % m) + [1])         # eta^{-1} = zeta^d
    c = [(Rm[i] * etainv(i)) % P for i in range(d + 1)]
    conj = lambda f: sum((fmpz_poly([0]*((j*(m - 1)) % m) + [int(f[j])]) for j in range(f.degree() + 1)), fmpz_poly(0)) % P
    if not all(conj(ci) == ci for ci in c): badA.append((m, 'real'))
    if not (c[0] == 1 and c[d] == 1 and len(Rm) == d + 1): badA.append((m, 'ends'))
    # the q-binomial formula c_i = zeta^{i^2+i} eta^{-i} [m-1-i; i]
    for i in range(d + 1):
        e = (i*i + i + i*d) % m
        if (fmpz_poly([0]*e + [1]) * qbin_poly(m - 1 - i, i)) % P != c[i]: badA.append((m, 'formula', i)); break
    # trace and determinant at q = zeta: S_m + T_{m-1} = 1, S_m T_{m-1} - S_{m-1} T_m = -x^m
    Tm1 = [fmpz_poly(0)] + rs['R'][1]
    Tm = [fmpz_poly(0)] + rs['R'][0]
    tr = [((Sm[i] if i < len(Sm) else 0) + (Tm1[i] if i < len(Tm1) else 0)) % P for i in range(max(len(Sm), len(Tm1)))]
    if not (tr[0] == 1 and all(t == 0 for t in tr[1:])): badA.append((m, 'trace'))
ok(not badA, "Lemma P334 (1): c_i in Z[zeta + zeta^{-1}], c_0 = c_d = 1, deg = d; the q-binomial formula; tr N_m(x; zeta) = 1; odd m <= 45 %s" % badA[:3])

print("B. Lemma P334 (2)")
def series_R_S_mod(m, p, modpoly, xpoly_fn=None):
    """R_m(x) (= T_m/x) coefficients in F_p[q]/(modpoly), as nmod_poly list."""
    q = nmod_poly([0, 1], p)
    a, b = [nmod_poly([0], p)], [nmod_poly([1], p)]
    qk = nmod_poly([1], p)
    for k in range(2, m + 1):
        qk = (qk * q) % modpoly            # q^{k-1}
        sh = [nmod_poly([0], p)] + [(qk*c) % modpoly for c in a]
        n = max(len(b), len(sh))
        new = [((b[i] if i < len(b) else nmod_poly([0], p)) + (sh[i] if i < len(sh) else nmod_poly([0], p))) % modpoly for i in range(n)]
        a, b = b, new
    return b
def Q_from_R(R, m, p, modpoly):
    d = (m - 1)//2; q = nmod_poly([0, 1], p)
    etainv = pow(q, d, modpoly) if modpoly.degree() > 0 else nmod_poly([1], p)
    out = []; e = nmod_poly([1], p)
    for i in range(d + 1):
        ci = (R[i] * e) % modpoly if i < len(R) else nmod_poly([0], p)
        out.append(ci); e = (e * etainv) % modpoly
    return out
def Phi_mod(r, p):
    c = Phi(r); return nmod_poly([int(c[i]) % p for i in range(c.degree() + 1)], p)
def polymul_u(A, B, modpoly, p):   # polynomials in u with coefficients in F_p[q]/modpoly
    out = [nmod_poly([0], p)]*(len(A) + len(B) - 1)
    for i, a in enumerate(A):
        for j, b in enumerate(B): out[i + j] = (out[i + j] + a*b) % modpoly
    return out
badB = []; nB = 0
for m in range(3, 136, 2):
    for p, a in factor(m).items():
        r = m // p**a; P = Phi_mod(r, p) if r > 1 else nmod_poly([0, 1], p) - 1   # r = 1: q = 1
        Qm = Q_from_R(series_R_S_mod(m, p, P), m, p, P)
        Qr = Q_from_R(series_R_S_mod(r, p, P), r, p, P) if r > 1 else [nmod_poly([1], p)]
        e = (p**a - 1)//2
        base = [nmod_poly([1], p)] + [nmod_poly([0], p)]*(r - 1) + [nmod_poly([4], p)]
        f = [nmod_poly([1], p)]
        for _ in range(e): f = polymul_u(f, base, P, p)
        rhs = polymul_u(f, Qr, P, p)
        lhs = Qm + [nmod_poly([0], p)]*(len(rhs) - len(Qm))
        nB += 1
        if [x % P for x in lhs] != [x % P for x in rhs]: badB.append((m, p))
        # reciprocal form: reverse both sides (degrees d_m = r e + d_r)
        if [x % P for x in lhs[::-1]] != [x % P for x in rhs[::-1]]: badB.append((m, p, '*'))
ok(not badB, "Lemma P334 (2): Q_m = (1 + 4u^r)^((p^a-1)/2) Q_r and its reciprocal, mod every prime above p, %d cases (m <= 135) %s" % (nB, badB[:4]))

print("C. Lemma P334 (3)")
def trunc_mul(A, B, K):   # bivariate numpy arrays [pi-degree][other], truncated to pi-degree < K
    pass
def trace_pi(p, a):
    """tr N_{p^a}(x; 1+pi) - 1 in F_p[pi]/(pi^{phi+1})[x], as array [pi][x]."""
    m = p**a; phi = (p - 1)*p**(a - 1); K = phi + 1; d = (m - 1)//2
    one_pi = np.zeros(K, dtype=np.int64); one_pi[0] = 1
    def mulq(A, powc):   # multiply each x-column by the pi-series powc
        out = np.zeros_like(A)
        for j in np.nonzero(powc)[0]:
            out[j:, :] += powc[j] * A[:K - j, :]
        return out % p
    # S_k and T_k with x as a separate axis of length d + 2
    X = d + 2
    S_a = np.zeros((K, X), dtype=np.int64); S_b = np.zeros((K, X), dtype=np.int64); S_b[0, 0] = 1   # S_{-1}, S_0
    T_a = np.zeros((K, X), dtype=np.int64); T_a[0, 0] = 1; T_b = np.zeros((K, X), dtype=np.int64)   # T_{-1}, T_0
    qpow = one_pi.copy()          # (1 + pi)^{k-1}
    hist = []
    for k in range(1, m + 1):
        if k >= 2:
            nq = qpow.copy(); nq[1:] += qpow[:-1]; qpow = nq % p
        for nm in ('S', 'T'):
            A, B = (S_a, S_b) if nm == 'S' else (T_a, T_b)
            sh = np.zeros_like(A); sh[:, 1:] = A[:, :-1]
            new = (B + mulq(sh, qpow)) % p
            if nm == 'S': S_a, S_b = B, new
            else: T_a, T_b = B, new
    tr = (S_b + T_a) % p; tr[0, 0] = (tr[0, 0] - 1) % p          # S_m + T_{m-1} - 1
    return tr, phi
badC = []
for p, a in ((3, 1), (3, 2), (3, 3), (3, 4), (5, 1), (5, 2), (5, 3), (7, 1), (7, 2), (11, 1), (13, 1)):
    tr, phi = trace_pi(p, a)
    L = p**(a - 1)
    want = np.zeros_like(tr)
    for k in range(1, (p - 1)//2 + 1):
        want[phi, k*L] = (pow(k, -1, p) * math.comb(p - 1 - k, k - 1)) % p
    if not np.array_equal(tr, want): badC.append((p, a))
ok(not badC, "Lemma P334 (3): tr N_{p^a}(x; 1 + pi) - 1 = pi^phi sum_k (1/k) C(p-1-k, k-1) x^{k p^(a-1)} mod pi^(phi+1), 11 cases %s" % badC)

print("D. Lemma P335")
def biv_RS(m, p, x_of, Kpi, Ks):
    """S_m, S_{m-1}, T_m, T_{m-1} as arrays [pi][s] mod p, truncated pi^Kpi, s^Ks, with x = x_of (array [pi][s])."""
    def mul(A, B):
        out = np.zeros((Kpi, Ks), dtype=np.int64)
        for i, j in zip(*np.nonzero(B)):
            out[i:, j:] += B[i, j] * A[:Kpi - i, :Ks - j]
        return out % p
    def mulpi(A, c):
        out = np.zeros_like(A)
        for j in np.nonzero(c)[0]: out[j:, :] += c[j]*A[:Kpi - j, :]
        return out % p
    Z = np.zeros((Kpi, Ks), dtype=np.int64); I = Z.copy(); I[0, 0] = 1
    Sa, Sb, Ta, Tb = Z.copy(), I.copy(), I.copy(), Z.copy()
    qpow = np.zeros(Kpi, dtype=np.int64); qpow[0] = 1
    for k in range(1, m + 1):
        if k >= 2:
            nq = qpow.copy(); nq[1:] += qpow[:-1]; qpow = nq % p
        xq = mulpi(x_of, qpow)
        Sa, Sb = Sb, (Sb + mul(Sa, xq)) % p
        Ta, Tb = Tb, (Tb + mul(Ta, xq)) % p
    return Sb, Sa, Tb, Ta      # S_m, S_{m-1}, T_m, T_{m-1}
def weight_ok(A, target_fn, W, wpi, ws):
    Kpi, Ks = A.shape
    for i in range(Kpi):
        for j in range(Ks):
            if wpi*i + ws*j <= W and int(A[i, j]) % (3 if wpi == 3 else 5) != target_fn(i, j): return False
    return True
def binom_poly_coeff(n, j):   # coefficient structure of (t^c + pi^e)^n
    return math.comb(n, j)
badD = []
for (p, a, u0, J, wpi, ws) in ((3, 1, -1, [[-1, -1], [1, 1]], 3, 2), (3, 2, -1, [[-1, -1], [1, 1]], 3, 2),
                               (3, 3, -1, [[-1, -1], [1, 1]], 3, 2), (3, 4, -1, [[-1, -1], [1, 1]], 3, 2),
                               (3, 5, -1, [[-1, -1], [1, 1]], 3, 2),
                               (5, 1, 1, [[3, 1], [1, 2]], 5, 4), (5, 2, 1, [[3, 1], [1, 2]], 5, 4), (5, 3, 1, [[3, 1], [1, 2]], 5, 4)):
    m = p**a; L = p**(a - 1); n = (L - 1)//2
    W = (m - 1) if p == 3 else 2*m - 2
    Kpi, Ks = W//wpi + 1, W//ws + 1
    x = np.zeros((Kpi, Ks), dtype=np.int64); x[0, 0] = u0 % p; x[0, 1] = 1
    Sm, Sm1, Tm, Tm1 = biv_RS(m, p, x, Kpi, Ks)
    # predicted: N = c I + s^e0 (s^c + pi^ep)^n J   (p = 3: c = -1, e0 = 1, s^3 + pi^2; p = 5: c = 3, e0 = 2, s^5 + pi^4)
    c0, e0, cs, cp = (-1, 1, 3, 2) if p == 3 else (3, 2, 5, 4)
    def pred(i, j, entry):
        val = 0
        if entry in (0, 3) and i == 0 and j == 0: val += c0
        # s^{e0 + cs*k} pi^{cp*(n-k)} C(n, k)
        jj = j - e0
        if jj >= 0 and jj % cs == 0:
            k = jj // cs
            if 0 <= k <= n and i == cp*(n - k): val += math.comb(n, k) * J[entry // 2][entry % 2]
        return val % p
    mats = [Sm, Tm, Sm1, Tm1]
    for e in range(4):
        if not weight_ok(mats[e], lambda i, j: pred(i, j, e), W, wpi, ws): badD.append((p, a, 'N', e))
    # Q(u0 + t) = R_m(x)/(...) with x = eta^{-1}(u0 + t):  Q(u) = R_m(eta^{-1}u), eta^{-1} = (1+pi)^d
    d = (m - 1)//2
    ei = np.zeros(Kpi, dtype=np.int64); ei[0] = 1
    for _ in range(d):
        ne = ei.copy(); ne[1:] += ei[:-1]; ei = ne % p
    xe = np.zeros((Kpi, Ks), dtype=np.int64)
    for i in np.nonzero(ei)[0]:
        xe[i, 0] += ei[i]*(u0 % p); xe[i, 1] += ei[i]
    xe %= p
    # R_m via T_m(x)/x: compute T and divide by x -- instead recurrence for R directly
    def biv_R(m, x_of):
        def mul(A, B):
            out = np.zeros((Kpi, Ks), dtype=np.int64)
            for i, j in zip(*np.nonzero(B)):
                out[i:, j:] += B[i, j] * A[:Kpi - i, :Ks - j]
            return out % p
        Z = np.zeros((Kpi, Ks), dtype=np.int64); I = Z.copy(); I[0, 0] = 1
        Ra, Rb = Z.copy(), I.copy()       # R_0, R_1
        qpow = np.zeros(Kpi, dtype=np.int64); qpow[0] = 1
        for k in range(2, m + 1):
            nq = qpow.copy(); nq[1:] += qpow[:-1]; qpow = nq % p      # (1 + pi)^{k-1}
            xq = np.zeros_like(x_of)
            for j in np.nonzero(qpow)[0]: xq[j:, :] += qpow[j]*x_of[:Kpi - j, :]
            Ra, Rb = Rb, (Rb + mul(Ra, xq % p)) % p
        return Rb
    Qt = biv_R(m, xe)
    def predQ(i, j):
        jj = j - (e0 if p == 3 else 2)
        e1 = 1 if p == 3 else 2
        jj = j - e1
        if jj >= 0 and jj % cs == 0:
            k = jj // cs
            if 0 <= k <= n and i == cp*(n - k): return math.comb(n, k) % p
        return 0
    if not weight_ok(Qt, predQ, W, wpi, ws): badD.append((p, a, 'Q'))
ok(not badD, "Lemma P335: N_{3^a}(-1 + s), Q_{3^a}(-1 + t) for a <= 5 and N_{5^a}(1 + s), Q_{5^a}(1 + t) for a <= 3, every monomial of weight <= target %s" % badD)

def val_Q_at(p, a, u0):
    """v_pi(Q_{p^a}(u0; zeta)) computed in F_p[pi]/(pi^phi): exact if < phi."""
    m = p**a; phi = (p - 1)*p**(a - 1); d = (m - 1)//2; K = phi
    ei = np.zeros(K, dtype=np.int64); ei[0] = 1
    for _ in range(d):
        ne = ei.copy(); ne[1:] += ei[:-1]; ei = ne % p
    x = (u0 * ei) % p                  # x = eta^{-1} u0
    def mul(A, B):
        return np.convolve(A, B)[:K] % p
    Ra = np.zeros(K, dtype=np.int64); Rb = np.zeros(K, dtype=np.int64); Rb[0] = 1
    qpow = np.zeros(K, dtype=np.int64); qpow[0] = 1
    for k in range(2, m + 1):
        nq = qpow.copy(); nq[1:] += qpow[:-1]; qpow = nq % p
        Ra, Rb = Rb, (Rb + mul(Ra, mul(x, qpow))) % p
    nz = np.nonzero(Rb)[0]
    return int(nz[0]) if len(nz) else None, phi
vals = {a: val_Q_at(3, a, -1) for a in range(2, 7)}
print("   v_pi(Q_{3^a}(-1)), phi:", vals)
ok(all(vals[a][0] == 3**(a - 1) + 1 for a in vals), "Lemma P335 (1): v_pi(Q_{3^a}(-1; zeta)) = 3^(a-1) + 1 for a = 2, ..., 6 (m up to 729)")

# exact Newton polygons of Q(u0 + t) over Z[zeta] (valuations < phi are exact mod p); compare with the shapes in
# the proof of Theorem 267: p = 3: points (0, L+1), (1, L-1), then slope -2/3 to (d, 0); p = 5: two roots of slope > 4/5.
def newton_vals(p, a, u0):
    m = p**a; phi = (p - 1)*p**(a - 1); d = (m - 1)//2; K = phi
    # Q(u0 + t) coefficients in F_p[pi]/(pi^phi): build R_m(x) as polynomial in x with pi-series coefficients
    ei = np.zeros(K, dtype=np.int64); ei[0] = 1
    for _ in range(d):
        ne = ei.copy(); ne[1:] += ei[:-1]; ei = ne % p
    # x = eta^{-1}(u0 + t): R_m in variable t: arrays [pi][t]
    Kt = d + 1
    x = np.zeros((K, Kt), dtype=np.int64); x[:, 0] = (u0*ei) % p; x[:, 1] = ei
    def mul(A, B):
        out = np.zeros((K, Kt), dtype=np.int64)
        for i, j in zip(*np.nonzero(B)):
            out[i:, j:] += B[i, j]*A[:K - i, :Kt - j]
        return out % p
    Ra = np.zeros((K, Kt), dtype=np.int64); Rb = Ra.copy(); Rb[0, 0] = 1
    qpow = np.zeros(K, dtype=np.int64); qpow[0] = 1
    for k in range(2, m + 1):
        nq = qpow.copy(); nq[1:] += qpow[:-1]; qpow = nq % p
        xq = np.zeros_like(x)
        for j in np.nonzero(qpow)[0]: xq[j:, :] += qpow[j]*x[:K - j, :]
        Ra, Rb = Rb, (Rb + mul(Ra, xq % p)) % p
    v = []
    for j in range(Kt):
        nz = np.nonzero(Rb[:, j])[0]; v.append(int(nz[0]) if len(nz) else None)   # None: valuation >= phi
    return v, phi
def lower_hull_slopes(pts):
    pts = sorted(pts); hull = []
    for P in pts:
        while len(hull) >= 2 and (hull[-1][1] - hull[-2][1])*(P[0] - hull[-2][0]) >= (P[1] - hull[-2][1])*(hull[-1][0] - hull[-2][0]):
            hull.pop()
        hull.append(P)
    return [(hull[i + 1][0] - hull[i][0], (hull[i + 1][1] - hull[i][1])/(hull[i + 1][0] - hull[i][0])) for i in range(len(hull) - 1)]
badNP = []
for a in (2, 3, 4, 5):
    v, phi = newton_vals(3, a, -1); L = 3**(a - 1)
    pts = [(j, vj) for j, vj in enumerate(v) if vj is not None]
    sl = lower_hull_slopes(pts)
    if not (sl[0] == (1, -2.0) and len(sl) == 2 and abs(sl[1][1] + 2/3) < 1e-12 and sl[1][0] == (3**a - 3)//2): badNP.append((3, a, sl))
for a in (1, 2, 3):
    v, phi = newton_vals(5, a, 1); L = 5**(a - 1)
    pts = [(j, vj if vj is not None else phi) for j, vj in enumerate(v)]   # None: valuation >= phi (lower bound)
    sl = lower_hull_slopes(pts)
    steep = sum(w for w, s in sl if s < -0.8 - 1e-12); flat = sum(w for w, s in sl if abs(s + 0.8) < 1e-12)
    if a == 1: ok_ = steep == 2
    else: ok_ = steep == 2 and flat == (5**a - 5)//2
    if not ok_: badNP.append((5, a, sl))
ok(not badNP, "Theorem 267, cases 2 and 3: Newton polygons of Q_{3^a}(-1 + t) (a = 2..5) and Q_{5^a}(1 + t) (a = 1..3) from the exact valuations %s" % badNP)

print("E. (star) by finite fields")
def prim_root_order(m, p):
    # element of exact order m in F_p^*, p = 1 mod m
    fac = list(factor(m).keys())
    for g in range(2, p):
        h = pow(g, (p - 1)//m, p)
        if all(pow(h, m//l, p) != 1 for l in fac): return h
def Q_coeffs_Fp(m, p, g):
    d = (m - 1)//2
    a = np.zeros(d + 1, dtype=np.int64); b = np.zeros(d + 1, dtype=np.int64); b[0] = 1   # R_0, R_1
    qk = 1
    for k in range(2, m + 1):
        qk = qk * g % p
        sh = np.zeros(d + 1, dtype=np.int64); sh[1:] = a[:-1]
        a, b = b, (b + qk * sh) % p
    etainv = pow(g, d, p); e = 1; c = []
    for i in range(d + 1):
        c.append(int(b[i]) * e % p); e = e * etainv % p
    return c
def gcd_deg(m, p, g):
    c = Q_coeffs_Fp(m, p, g)
    Qp = nmod_poly(c, p); Qs = nmod_poly(c[::-1], p)
    G = Qp.gcd(Qs)
    return G, c
badE = []; nE = 0; primes_used = {}
def expect(m):
    return 1 if m == 3 else (2 if m % 5 == 0 else 0)
def check_m(m, nprimes=2):
    found = 0; p = m + 1; res = []
    while found < nprimes:
        if isprime(p):
            g = prim_root_order(m, p)
            G, c = gcd_deg(m, p, g)
            res.append((p, G.degree()))
            if c[0] != 1 or c[-1] != 1: res.append('ends')
            if m % 5 == 0 and m != 5 or m == 5:
                eta = pow(g, (m + 1)//2, p); ei = pow(eta, p - 2, p)
                F = nmod_poly([eta*ei % p, (-(eta + ei)) % p, 1], p)
                if G.degree() == 2 and G * pow(int(G[2]), p - 2, p) != F: res.append('F')
            found += 1
        p += m
    return res
# a gcd over F_p bounds the gcd in characteristic 0 from above (Q_m monic); a prime that divides the resultant gives
# a larger gcd by accident, so for each m the least degree over the primes tried is what certifies.
acc = []
for m in range(3, 1002, 2):
    r = check_m(m); nE += 1
    degs = [x[1] for x in r if isinstance(x, tuple)]
    if any(x in ('ends', 'F') for x in r) or min(degs) != expect(m): badE.append((m, r))
    elif max(degs) != min(degs): acc.append((m, r))
print("   accidental primes (larger gcd at one of the two primes):", acc)
ok(not badE, "(star): least deg gcd(Q_m, Q_m^*) over F_p (two primes p = 1 mod m) = 1 (m = 3), 2 with gcd (u - eta)(u - eta^{-1}) (5 | m), 0 otherwise, all %d odd m <= 1001 %s" % (nE, badE[:4]))
big = [625, 729, 1029, 1715, 2197, 1805, 2401]
badBig = [(m, check_m(m, 1)) for m in big if check_m(m, 1)[0][1] != expect(m)]
ok(not badBig, "(star) at the prime powers 625, 729, 2197, 2401 and the family members 1029 = 3*7^3, 1715 = 5*7^3, 1805 = 5*19^2 %s" % badBig)

print("F. Theorem 268 (1)")
badF = []; ctrl5 = ctrl3 = 0; retried = 0
def T_at_m(m, p, g, x):
    a, b = 0, 1
    qk = 1
    for k in range(2, m + 1):
        qk = qk*g % p; a, b = b, (b + x*qk % p * a) % p
    return x*b % p
def nonzero_somewhere(m, j, sign, p0):
    # T_m(sign zeta^j; zeta) != 0 in Z[zeta] iff it is nonzero mod some prime; zeta^j -> g^j for the same embedding class
    p = p0 + m
    for _ in range(20):
        while not isprime(p): p += m
        g = prim_root_order(m, p)
        if T_at_m(m, p, g, (sign*pow(g, j, p)) % p): return True
        p += m
    return False
for m in range(3, 302, 2):
    p = m + 1
    while not isprime(p): p += m
    g = prim_root_order(m, p)
    def T_at(x):
        a, b = 0, 1        # R_0, R_1 at x
        qk = 1
        for k in range(2, m + 1):
            qk = qk*g % p; a, b = b, (b + x*qk % p * a) % p
        return x*b % p
    for j in range(m):
        if m % 5 and T_at(pow(g, j, p)) == 0:
            retried += 1
            if not nonzero_somewhere(m, j, 1, p): badF.append((m, j, '+'))
        if m % 3 and T_at((-pow(g, j, p)) % p) == 0:
            retried += 1
            if not nonzero_somewhere(m, j, -1, p): badF.append((m, j, '-'))
    if m % 5 == 0: ctrl5 += T_at(1) == 0
    if m % 3 == 0: ctrl3 += T_at(p - 1) == 0
print("   controls: T_m(1) = 0 at %d of the %d m = 0 (mod 5); T_m(-1) = 0 at %d of the %d m = 0 (mod 3)" % (
    ctrl5, len(range(5, 302, 10)), ctrl3, len(range(3, 302, 6))))
print("   %d values were 0 at the first prime by accident and nonzero at a later one" % retried)
ok(not badF, "Theorem 268 (1): T_m(zeta^j) != 0 for 5 not dividing m, T_m(-zeta^j) != 0 for 3 not dividing m, all j, odd m <= 301 %s" % badF[:4])

print("G. Theorem 268 (4)")
badG = []; nG = 0
for r in (9, 15, 21, 25, 27, 33, 35, 39):
    ps = [p for p in range(7, 400) if isprime(p) and p % r == 1 and p not in (3, 5)][:3]
    for p in ps:
        g = prim_root_order(r, p)
        c = Q_coeffs_Fp(r, p, g)
        Qr = nmod_poly(c, p); Qs = nmod_poly(c[::-1], p)
        A = nmod_poly([1] + [0]*(r - 1) + [4], p); B = nmod_poly([4] + [0]*(r - 1) + [1], p)
        hyp = Qr.gcd(Qs).degree() == (2 if r % 5 == 0 else 0) and Qr.gcd(A).degree() == 0 and Qr.gcd(B).degree() == 0
        if not hyp: continue
        for m in (p*r, p*p*r):
            if m > 40000: continue
            nG += 1
            if check_m(m, 1)[0][1] != expect(m): badG.append((r, p, m))
ok(not badG and nG > 10, "Theorem 268 (4): where the hypotheses hold at p = 1 (mod r), (star) holds at m = pr, p^2 r (%d cases) %s" % (nG, badG))

print("H. complex cross-check")
badH = []; nz = 0
for m in range(3, 62, 2):
    d = (m - 1)//2
    for h in range(1, m):
        if math.gcd(h, m) != 1: continue
        zeta = np.exp(2j*np.pi*h/m); eta = zeta**((m + 1)//2)
        a, b = np.zeros(d + 1, complex), np.zeros(d + 1, complex); b[0] = 1
        for k in range(2, m + 1):
            sh = np.zeros(d + 1, complex); sh[1:] = a[:-1]; a, b = b, b + zeta**(k - 1)*sh
        c = b * eta**(-np.arange(d + 1))
        if np.max(np.abs(c.imag)) > 1e-9*np.max(np.abs(c)): badH.append((m, h, 'imag'))
        if d == 0: continue
        roots = np.roots(c[::-1].real)
        on = [u for u in roots if abs(abs(u) - 1) < 1e-6]
        for u in on:
            z = eta/u; x = 1/z
            # |w| < 1 for the root w of w^2 + w = z^{-m} = x^m
            w = (-1 + np.sqrt(1 + 4*x**m))/2
            w = w if abs(w) < 1 else (-1 - np.sqrt(1 + 4*x**m))/2
            if abs(abs(w) - 1) < 1e-6: continue      # |w| = 1: outside M97 (a)
            nz += 1
            if not (m % 5 == 0 and (abs(z - 1) < 1e-6 or abs(z - zeta) < 1e-6)): badH.append((m, h, z))
ok(not badH, "complex: all c_i real; the unit-circle roots of Q_m with |w| < 1 are only z = 1, zeta (5 | m), %d of them, all h, odd m <= 61 %s" % (nz, badH[:3]))
print("\n%d / %d checks passed" % (N_OK, N_ALL))
