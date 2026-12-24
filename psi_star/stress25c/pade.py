# 25c, Priority 1: the q-Pade constructions of v239 (Lemmas P320-P322) and v240 (Lemma P323), built from
# the texts with python-flint fmpz_poly (own code), and the checks of the brief:
#   (1) the Pade identities exactly (at random rational points (a, Q), u0, and as polynomials in the specialised cases);
#   (2) the claimed cyclotomic divisor g_M divides A_M and B_M exactly; the true common content
#       (valuations of every Phi_d, d <= 4M + 4, and the gcd of A/g, B/g modulo a prime);
#   (3) deg A, deg B <= D (needed for q_M, p_M to be integers);
#   (4) the linear forms at q = 1/b, computed directly with xi to enough digits: nonvanishing, and
#       |L_M| b^{E - D} g_M(b) = Theta(1), |q_M| g_M(b) / b^D = O(M), deg g_M / M^2 against the constant C.
import math, sys, time
from fractions import Fraction
from flint import fmpz_poly, fmpz, nmod_poly, fmpq
import mpmath as mp

qq = fmpz_poly([0, 1]); ONE = fmpz_poly([1]); ZERO = fmpz_poly([0])

def X(e):  # q^e
    return qq**e

def poch_list(base_fn, n):
    """[prod_{i<j} (1 - base_fn(i)) for j = 0..n] as fmpz_poly"""
    out = [ONE]
    for i in range(n):
        out.append(out[-1] * (1 - base_fn(i)))
    return out

def qbinom_table(M, delta):
    """[M; j]_{q^delta} for j = 0..M"""
    f = poch_list(lambda i: X(delta * (i + 1)), M)
    return [f[M] // (f[j] * f[M - j]) for j in range(M + 1)]

_cyc = {}
def cyclo(d):
    if d not in _cyc:
        P = qq**d - 1
        for e in range(1, d):
            if d % e == 0: P = P // cyclo(e)
        _cyc[d] = P
    return _cyc[d]

# ---------------- Lemma P320 / P321 / P322: G_a(z; Q) ----------------
def build_G(M, delta, s, k):
    """A_{M,k}, B_{M,k} for G_a with Q = q^delta, a = 0 (s = None) or a = -q^s (delta = 2), z_k = q^{delta k + 1}"""
    Qp = lambda e: X(delta * e)
    def a_poch_shift(shift, n):          # (a Q^shift; Q)_n
        if s is None: return ONE
        r = ONE
        for i in range(n): r = r * (1 + X(s + delta * (shift + i)))
        return r
    gb = qbinom_table(M, delta)
    QQ = poch_list(lambda i: Qp(i + 1), 2 * M + 2)   # (Q;Q)_n
    def poch_Qshift(start, n):           # (Q^start; Q)_n
        r = ONE
        for i in range(n): r = r * (1 - Qp(start + i))
        return r
    zk = delta * k + 1
    e = []
    for j in range(M + 1):
        c = gb[j] * Qp(j * (j - 1) // 2) * poch_Qshift(M + 2 - j, j) * a_poch_shift(0, 2 * M - j)
        e.append(-c if j % 2 else c)
    Qz = ZERO
    for j in range(M + 1): Qz += e[j] * X(zk * j)
    Pz = ZERO
    for m in range(M + 1):
        pm = ZERO
        for j in range(m + 1):
            c = gb[j] * Qp(j * (j - 1) // 2) * poch_Qshift(M + 2 - j, j) * QQ[m - j] * a_poch_shift(m - j, 2 * M - m)
            pm += (-c if j % 2 else c)
        Pz += pm * X(zk * m)
    W, U, V = ONE, ZERO, ONE
    for i in range(k):
        if s is None:
            W, U, V = X(delta * (i + 1) + 1) * W, W - (1 - X(delta * i + 1)) * U, -(1 - X(delta * i + 1)) * V
        else:
            W, U, V = (-X(s - 2) - X(2 * i + 3)) * W, -(1 + X(s - 2)) * W + (1 - X(2 * i + 1)) * U, (1 - X(2 * i + 1)) * V
    B = Qz * V
    A = W * Pz - Qz * U
    return A, B, W

# ---------------- Lemma P323: H_{u0}(z; Q) ----------------
def build_H(M, usg, upw, zsg, zpw):
    """A_{M,M}, B_{M,M} for H_{u0}(z0; q^2), u0 = usg q^upw, z0 = zsg q^zpw"""
    Qp = lambda e: X(2 * e)
    u0 = usg * X(upw); z0 = zsg * X(zpw)
    gb = qbinom_table(M, 2)
    def u0poch(shift, n):               # (u0 Q^shift; Q)_n
        r = ONE
        for i in range(n): r = r * (1 - u0 * Qp(shift + i))
        return r
    U0 = [ONE]
    for i in range(2 * M + 2): U0.append(U0[-1] * (1 - u0 * Qp(i)))
    e = []
    for j in range(M + 1):
        c = gb[j] * Qp(j * (j - 1) // 2) * u0poch(M + 1 - j, j)
        e.append(-c if j % 2 else c)
    zz = X(2 * M) * z0
    Qz = ZERO; Pz = ZERO; zpow = ONE
    for m in range(M + 1):
        Qz += e[m] * zpow
        pm = ZERO
        for j in range(m + 1): pm += e[j] * U0[m - j]
        Pz += pm * zpow
        zpow = zpow * zz
    W, U, V = ONE, ZERO, ONE
    for i in range(M):
        zi = X(2 * i) * z0
        W, U, V = (u0 * zi) * W, W - (1 - zi) * U, -(1 - zi) * V
    return W * Pz - Qz * U, Qz * V, W

# ---------------- the claimed divisors ----------------
def g_P321(M, k, delta, odd_only):
    g = ONE; mult = {}
    for d in range(1, 2 * M + 2):
        if odd_only and d % 2 == 0: continue
        nu = k // d if delta == 1 else (2 * k + d) // (2 * d)     # floor(k/d) or floor(k/d + 1/2)
        N = min((M + 1) // d + M // d, nu)
        if N > 0: g = g * cyclo(d)**N; mult[d] = N
    return g, mult

def g0_P322(M, s):
    g = ONE; mult = {}
    rng = [r for r in range(1, M + 1) if r % 2 == 1] if s == 3 else [e for e in range(2, M + 1) if e % 2 == 0]
    for r in rng:
        n0 = max(M // r, (2 * M) // r - 2)
        if n0 > 0: g = g * cyclo(2 * r)**n0; mult[2 * r] = n0
    return g, mult

def g_T255(M, zclass):
    g = ONE; mult = {}
    if zclass in ("q", "-q"):
        for p in range(1, M + 1, 2):
            d = p if zclass == "q" else 2 * p
            g = g * cyclo(d)**(M // p); mult[d] = M // p
    else:
        for p in range(2, M + 1, 2):
            g = g * cyclo(2 * p)**(M // p); mult[2 * p] = M // p
    return g, mult

def g_T256(M):
    g = ONE; mult = {}
    for d in range(1, 2 * M + 1, 2):
        N = (2 * M + d) // (2 * d)
        if N > 0: g = g * cyclo(d)**N; mult[d] = N
    return g, mult

def valuation(P, d, cap=10**6):
    v = 0; C = cyclo(d)
    while v < cap and P != 0:
        Qt, R = divmod(P, C)
        if R != 0: break
        P = Qt; v += 1
    return v

def deg(P): return P.degree()

def content_report(A, B, g, mult, M):
    """divisibility by g, and the extra common content"""
    divA = (A % g == 0); divB = (B % g == 0)
    extra = {}
    Ag, Bg = A // g, B // g
    for d in range(1, 4 * M + 5):
        va = valuation(Ag, d, 50); vb = valuation(Bg, d, 50)
        if min(va, vb) > 0: extra[d] = min(va, vb)
    # remaining common factor modulo a prime
    p = 2**31 - 1
    Ga = nmod_poly([int(c) % p for c in Ag.coeffs()], p); Gb = nmod_poly([int(c) % p for c in Bg.coeffs()], p)
    for d, v in extra.items():
        Cd = nmod_poly([int(c) % p for c in (cyclo(d)**v).coeffs()], p)
        Ga = Ga // Cd; Gb = Gb // Cd
    rest = Ga.gcd(Gb).degree()
    return divA, divB, extra, rest

def reversed_value(P, Dg, b):
    """b^D P(1/b) for deg P <= D: sum c_i b^{D - i}"""
    cs = P.coeffs()
    v = 0
    bb = int(b)
    for i in range(len(cs)):                 # from c_0 (times b^D) down to c_deg (times b^{D-deg})
        v = v * bb + int(cs[i])
    v *= bb ** (Dg - (len(cs) - 1))
    return v
