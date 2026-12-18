#!/usr/bin/env python3
"""Addendum v234: the cyclic system behind the amplitude A(h/m; z) of Theorem 241 (v231).

  c_0 = 1, c_{r+1} = c_r z y zeta^{r+1} (1 + zeta^{r+1} y),  W_j = sum_{r mod m} c_r zeta^{jr},  A = W_0,
  V_j = (zy)^j zeta^{j(j+1)/2} W_j:   V_j = V_{j+1} + x zeta^{-(j+1)} V_{j+2}  (x = 1/z),  V_{j+m} = V_j/(1+w).

Parts: A the system (Lemma P308); B the operator, the projector and the monodromy matrix (Lemma P309,
Theorem 245); C Schur's polynomials at roots of unity (Lemma P310); D the size of A at z = 1
(Corollary 99) and the product formula; E zeros and the reflection.
mpmath, numpy; about one minute.
"""
import math, random, sys, time
import mpmath as mp
import numpy as np

mp.mp.dps = 34
t0 = time.time()
ok_all = True
def check(name, cond, info=""):
    global ok_all
    ok_all = ok_all and bool(cond)
    print("[%s] %s %s" % ("ok" if cond else "FAIL", name, info)); sys.stdout.flush()

phi = (1 + mp.sqrt(5)) / 2
wg = 1 / phi

def saddles(z, m):
    """the two roots of w^2 + w = z^-m, the one of smaller modulus first"""
    r = mp.sqrt(1 + 4 * z ** (-m))
    a, b = (-1 + r) / 2, (-1 - r) / 2
    return (a, b) if abs(a) <= abs(b) else (b, a)

def root(w, m):
    return mp.e ** (mp.log(w) / m)          # principal m-th root; for w < 0 not real (see yneg)

def yneg(w, m):
    return -mp.e ** (mp.log(-w) / m)        # the real m-th root of a negative w (m odd)

def cseq(m, zeta, z, y, lo=0, hi=None):
    """c_r for lo <= r < hi by the recurrence in both directions"""
    hi = m if hi is None else hi
    c = {0: mp.mpc(1)}
    for r in range(0, hi):
        c[r + 1] = c[r] * z * y * zeta ** (r + 1) * (1 + zeta ** (r + 1) * y)
    for r in range(0, lo, -1):
        c[r - 1] = c[r] / (z * y * zeta ** r * (1 + zeta ** r * y))
    return c

def Wvec(m, zeta, z, y):
    c = cseq(m, zeta, z, y)
    return [mp.fsum(c[r] * zeta ** (j * r) for r in range(m)) for j in range(m)]

def W0(m, zeta, z, y):
    c = cseq(m, zeta, z, y)
    return mp.fsum(c[r] for r in range(m))

def ST(m, zeta, x):
    """S_k(x), T_k(x) for 0 <= k <= m at q = zeta:  P_k = P_{k-1} + x q^{k-1} P_{k-2}"""
    s0, s1, t0_, t1 = mp.mpc(0), mp.mpc(1), mp.mpc(1), mp.mpc(0)
    S, T = [s1], [t1]
    for k in range(1, m + 1):
        s0, s1 = s1, s1 + x * zeta ** (k - 1) * s0
        t0_, t1 = t1, t1 + x * zeta ** (k - 1) * t0_
        S.append(s1); T.append(t1)
    return S, T

def V(m, zeta, z, y, j, Wv):
    return (z * y) ** j * zeta ** (j * (j + 1) // 2) * Wv[j % m]

fracs = lambda M: [(h, m) for m in range(1, M + 1, 2) for h in range(1, m + 1) if math.gcd(h, m) == 1]
random.seed(234)
def randz(unit):
    a = random.random()
    return mp.e ** (2j * mp.pi * a) * (1 if unit else mp.mpf(random.uniform(0.6, 1.5)))

# ---------------------------------------------------------------- A. the system (Lemma P308)
print("A. The cyclic system (Lemma P308)")
wa = wb = wc = wd = 0
cases = [(3, 1), (5, 2), (7, 3), (9, 2), (11, 4), (15, 7), (21, 5)]
for (m, h) in cases:
    for unit in (True, True, False):
        z = randz(unit); zeta = mp.e ** (2j * mp.pi * h / m)
        for w in saddles(z, m):
            y = root(w, m)
            c = cseq(m, zeta, z, y, lo=-m, hi=2 * m)
            wa = max(wa, max(abs(c[r + m] - c[r]) / abs(c[r]) for r in range(-m, m)))
            Wv = Wvec(m, zeta, z, y)
            wb = max(wb, max(abs(Wv[j] - z * y * zeta ** (j + 1) * Wv[(j + 1) % m] - z * y * y * zeta ** (j + 2) * Wv[(j + 2) % m]) for j in range(m)))
            x = 1 / z
            Vj = lambda j: V(m, zeta, z, y, j, Wv)
            wc = max(wc, max(abs(Vj(j) - Vj(j + 1) - x * zeta ** (-(j + 1)) * Vj(j + 2)) / (abs(Vj(j)) + abs(Vj(j + 1))) for j in range(-m, m)))
            wc = max(wc, max(abs(Vj(j + m) - Vj(j) / (1 + w)) / (abs(Vj(j)) + 1e-30) for j in range(0, 3)))
            S, T = ST(m, zeta, x)
            mu = 1 / (1 + w)
            wd = max(wd, abs(Vj(0) - mu * (S[m] * Vj(0) + T[m] * Vj(1))), abs(Vj(1) - mu * (S[m - 1] * Vj(0) + T[m - 1] * Vj(1))))
check("A1 c_{r+m} = c_r (7 pairs (m, h), 3 values of z each, both saddles)", wa < 1e-28, "largest relative defect %s" % mp.nstr(wa, 3))
check("A2 W_j = z y zeta^{j+1} W_{j+1} + z y^2 zeta^{j+2} W_{j+2}", wb < 1e-28, "largest defect %s" % mp.nstr(wb, 3))
check("A3 V_j = V_{j+1} + x zeta^{-(j+1)} V_{j+2} and V_{j+m} = V_j/(1+w)", wc < 1e-27, "largest defect %s" % mp.nstr(wc, 3))
check("A4 (V_0, V_1) = (1+w)^{-1} N (V_0, V_1) with N = [[S_m, T_m], [S_{m-1}, T_{m-1}]]", wd < 1e-27, "largest defect %s" % mp.nstr(wd, 3))

# ---------------------------------------------------------------- B. the operator and the monodromy (Lemma P309, Theorem 245)
print("B. The operator, the projector, the matrix N (Lemma P309, Theorem 245)")
wq = wm = wp = wl = 0; ranks = []
for (m, h) in [(3, 2), (5, 1), (7, 2), (9, 4), (13, 5)]:
    z = randz(False); zeta = mp.e ** (2j * mp.pi * h / m)
    w = saddles(z, m)[0]; y = root(w, m)
    X = mp.zeros(m, m); Y = mp.zeros(m, m)
    for j in range(m):
        X[j, (j + 1) % m] = z * y * zeta ** (j + 1)
        Y[j, (j + 2) % m] = z * y * y * zeta ** (j + 2)
    wq = max(wq, mp.mnorm(Y * X - zeta * X * Y, 1))
    Aop = X + Y
    P = mp.eye(m); Pi = mp.zeros(m, m)
    for d in range(m):
        Pi += P; P = P * Aop
    wm = max(wm, mp.mnorm(P - mp.eye(m), 1))                         # A^m = 1
    Wv = Wvec(m, zeta, z, y); Wt = Wvec(m, 1 / zeta, z, y)           # Wt_j = sum c~_r zeta^{-jr}
    ell = [zeta ** k * Wt[(-k) % m] for k in range(m)]
    lW = mp.fsum(ell[k] * Wv[k] for k in range(m))
    wl = max(wl, abs(lW - m * m / (z * y * (1 + y))) / abs(lW))
    wp = max(wp, max(abs(Pi[i, k] - m * Wv[i] * ell[k] / lW) for i in range(m) for k in range(m)))
    S, T = ST(m, zeta, 1 / z)
    wp = max(wp, abs(Pi[0, 0] - (w + S[m]) / (1 + w)))
    sv = mp.svd_c(Aop - mp.eye(m), compute_uv=False)
    ranks.append(sum(1 for s in sv if s > 1e-20))
check("B1 YX = zeta XY and (X + Y)^m = 1 (m = 3, 5, 7, 9, 13)", wq < 1e-28 and wm < 1e-24, "defects %s, %s" % (mp.nstr(wq, 3), mp.nstr(wm, 3)))
check("B2 rank of (X + Y) - 1 is m - 1", ranks == [2, 4, 6, 8, 12], str(ranks))
check("B3 Pi = m W l/(l W), l_k = zeta^k W~_{-k}; l W = m^2/(z y (1+y)); Pi_00 = (w + S_m)/(1 + w)", wp < 1e-24 and wl < 1e-28, "defects %s, %s" % (mp.nstr(wp, 3), mp.nstr(wl, 3)))
wt = wdet = 0
for m in range(1, 42, 2):
    for h in range(1, m + 1):
        if math.gcd(h, m) != 1 or random.random() > 0.3: continue
        zeta = mp.e ** (2j * mp.pi * h / m); x = mp.mpc(random.uniform(-1.5, 1.5), random.uniform(-1.5, 1.5))
        S, T = ST(m, zeta, x)
        wt = max(wt, abs(S[m] + T[m - 1] - 1) / (1 + abs(S[m])))
        wdet = max(wdet, abs(S[m] * T[m - 1] - S[m - 1] * T[m] + x ** m) / (1 + abs(x) ** m + abs(S[m] * T[m - 1])))
check("B4 trace N = 1 and det N = -x^m at random complex x (odd m <= 41)", wt < 1e-24 and wdet < 1e-22, "defects %s, %s" % (mp.nstr(wt, 3), mp.nstr(wdet, 3)))

# ---------------------------------------------------------------- C. Schur's polynomials (Lemma P310)
print("C. Schur's polynomials at roots of unity (Lemma P310)")
def qbin(n, k, q):
    if k < 0 or k > n: return mp.mpc(0)
    r = mp.mpc(1)
    for l in range(1, k + 1):
        r *= (1 - q ** (n - k + l)) / (1 - q ** l)
    return r
q0 = mp.mpc("0.37", "0.21"); ws = 0
S, T = ST(60, q0, 1)
for L in range(0, 61):
    X0 = mp.fsum((-1) ** n * q0 ** (n * (5 * n + 1) // 2) * qbin(L, (L - 5 * n) // 2, q0) for n in range(-L, L + 1))
    X1 = mp.fsum((-1) ** n * q0 ** (n * (5 * n - 3) // 2) * qbin(L, (L - 5 * n) // 2 + 1, q0) for n in range(-L, L + 1))
    ws = max(ws, abs(X0 - S[L]) / abs(S[L]), abs(X1 - T[L]) / (abs(T[L]) + 1e-30))
check("C1 S_L(1) = X_0(L), T_L(1) = X_1(L) of Lemma P88 (v107) at q = 0.37 + 0.21i, L <= 60", ws < 1e-25, "largest relative defect %s" % mp.nstr(ws, 3))
bad = 0; n_fr = 0; wv = 0
vals = {}
for (h, m) in fracs(75):
    zeta = mp.e ** (2j * mp.pi * h / m); S, T = ST(m, zeta, 1); n_fr += 1
    if m % 5 == 0:
        eS = phi if h % 5 in (1, 4) else -wg; okT = abs(T[m]) < 1e-22
        okd = abs(S[m - 1]) < 1e-22                                  # N is diagonal
    else:
        eS = 1 if m % 5 in (1, 4) else 0; okT = abs(abs(T[m]) - 1) < 1e-22; okd = True
    wv = max(wv, abs(S[m] - eS))
    if abs(S[m] - eS) > 1e-22 or not okT or not okd: bad += 1
check("C2 S_m(1; zeta) = 1, 0, phi, -1/phi and T_m(1; zeta) = unit monomial or 0; N diagonal for 5 | m (all %d fractions, odd m <= 75)" % n_fr, bad == 0, "largest defect of S_m %s" % mp.nstr(wv, 3))

# ---------------------------------------------------------------- D. the size of A (Corollary 99) and the product formula
print("D. The size of A at z = 1 (Corollary 99); the product formula (Theorem 245 (c))")
wA = wg2 = w98 = 0; nz = []; n_fr = 0; table = {}
for (h, m) in fracs(45):
    zeta = mp.e ** (2j * mp.pi * h / m); y = root(wg, m); n_fr += 1
    A = W0(m, zeta, 1, y); S, T = ST(m, zeta, 1)
    wA = max(wA, abs(abs(A) ** 2 - m * wg * (wg + S[m]) / (y * (1 + y))))
    g = mp.sqrt(y)
    for rho in range(1, m + 1):
        g *= ((1 + zeta ** rho * y) / (1 + zeta ** rho)) ** (mp.mpf(rho) / m - mp.mpf(1) / 2)
    wg2 = max(wg2, abs(abs(g) ** 2 - y * (1 + y) / 2))
    cls = ("m=+-1" if m % 5 in (1, 4) else "m=+-2") if m % 5 else ("5|m,h=+-1" if h % 5 in (1, 4) else "5|m,h=+-2")
    pred = {"m=+-1": 1, "m=+-2": wg ** 2, "5|m,h=+-1": mp.sqrt(5) * wg, "5|m,h=+-2": 0}[cls]
    w98 = max(w98, abs(abs(g * A) ** 2 - m * pred / 2))
    table.setdefault(cls, []).append(abs(g * A) / mp.sqrt(mp.mpf(m) / 2))
    if abs(A) < 1e-20: nz.append((h, m))
check("D1 |A(h/m; 1)|^2 = m w (w + S_m)/(y (1 + y)) at all %d fractions with odd m <= 45" % n_fr, wA < 1e-27, "largest defect %s" % mp.nstr(wA, 3))
check("D2 |g(y)|^2 = y (1 + y)/2 and |g A|^2 = (m/2) (1, w^2, sqrt5 w, 0): Corollary 98 (a) of v233", wg2 < 1e-28 and w98 < 1e-27, "defects %s, %s" % (mp.nstr(wg2, 3), mp.nstr(w98, 3)))
for k in ("m=+-1", "m=+-2", "5|m,h=+-1", "5|m,h=+-2"):
    v = table[k]; print("      %-10s |g A|/(m/2)^(1/2) between %s and %s (%d fractions)" % (k, mp.nstr(min(v), 12), mp.nstr(max(v), 12), len(v)))
check("D3 A(h/m; 1) = 0 exactly for 5 | m, h = +-2 (mod 5)", all(m % 5 == 0 and h % 5 in (2, 3) for (h, m) in nz) and len(nz) == sum(1 for (h, m) in fracs(45) if m % 5 == 0 and h % 5 in (2, 3)), "%d zeros" % len(nz))
wpf = 0; npf = 0
for (m, h) in cases + [(25, 7), (33, 10)]:
    for unit in (True, True, False, False):
        z = randz(unit); zeta = mp.e ** (2j * mp.pi * h / m)
        for w in saddles(z, m):
            y = root(w, m); S, T = ST(m, zeta, 1 / z)
            lhs = W0(m, zeta, z, y) * W0(m, 1 / zeta, z, y)
            rhs = m * (w + S[m]) / ((1 + w) * z * y * (1 + y))
            wpf = max(wpf, abs(lhs - rhs) / abs(rhs)); npf += 1
check("D4 A(zeta) A(1/zeta) = m (w + S_m(1/z; zeta))/((1 + w) z y (1 + y)) (%d cases, both saddles, |z| = 1 and not)" % npf, wpf < 1e-26, "largest relative defect %s" % mp.nstr(wpf, 3))

# ---------------------------------------------------------------- E. zeros and the reflection
print("E. Zeros of A; the reflection j -> 1 - j")
def polyST(m, zeta):
    s0, s1, t0_, t1 = [mp.mpc(0)], [mp.mpc(1)], [mp.mpc(1)], [mp.mpc(0)]
    def step(p0, p1, k):
        out = [mp.mpc(0)] * max(len(p1), len(p0) + 1)
        for i, c in enumerate(p1): out[i] += c
        for i, c in enumerate(p0): out[i + 1] += zeta ** (k - 1) * c
        return p1, out
    for k in range(1, m + 1):
        s0, s1 = step(s0, s1, k); t0_, t1 = step(t0_, t1, k)
    return s1, t1
found = []; crit_ok = True; nroots = 0
mp.mp.dps = 50
for m in range(3, 28, 2):
    for h in range(1, m):
        if math.gcd(h, m) != 1: continue
        zeta = mp.e ** (2j * mp.pi * h / m)
        Sp, Tp = polyST(m, zeta)
        g = [c for c in Tp[1:]]
        while abs(g[-1]) < 1e-40: g.pop()
        if len(g) != (m + 1) // 2: crit_ok = False
        for x in mp.polyroots(g[::-1], maxsteps=3000, extraprec=600):
            nroots += 1
            if abs(abs(x) - 1) > 1e-10: continue
            z = 1 / x; w = saddles(z, m)[0]; y = root(w, m)
            second = abs(mp.polyval(Sp[::-1], x) + w) < 1e-12
            A = W0(m, zeta, z, y)
            if second != (abs(A) < 1e-12): crit_ok = False
            if second:
                ma = (mp.arg(z) / (2 * mp.pi) * m) % m
                found.append((m, h, mp.nstr(ma, 8), mp.nstr(abs(w), 6)))
mp.mp.dps = 34
expected = True
for (m, h, ma, aw) in found:
    mav = float(ma)
    is0 = min(mav, m - mav) < 1e-6; is1 = abs(mav - h) < 1e-6
    if abs(float(aw) - 1) < 1e-5: continue                          # |w| = 1: alpha = 1/2, outside Theorem 241 (a)
    if not (m % 5 == 0 and ((is0 and h % 5 in (2, 3)) or (is1 and h % 5 in (1, 4)))): expected = False
n5 = sum(1 for (m, h, ma, aw) in found if m % 5 == 0)
want5 = sum(1 for m in (5, 15, 25) for h in range(1, m) if math.gcd(h, m) == 1)
check("E1 the criterion T_m(1/z) = 0, S_m(1/z) = -w against A at the %d roots of T_m(x)/x, odd 3 <= m <= 27" % nroots, crit_ok)
check("E2 zeros of A(h/m; z) on |z| = 1 with |w| < 1, odd 3 <= m <= 27: only z = 1 (5 | m, h = +-2) and z = zeta (5 | m, h = +-1)", expected and n5 == want5, "%d zeros, all with 5 | m; with |w| = 1 (alpha = 1/2): %s" % (n5, [f for f in found if f[0] % 5]))
wr = 0
for (m, h) in [(5, 1), (5, 2), (7, 3), (9, 2), (15, 4), (15, 7), (21, 8)]:
    for z in (mp.mpf(1), randz(True), randz(False)):
        zeta = mp.e ** (2j * mp.pi * h / m)
        w, w2 = saddles(z, m)
        y = root(w, m); y2 = yneg(w2, m) if (mp.im(w2) == 0 and w2 < 0) else root(w2, m)
        Wv = Wvec(m, zeta, z, y); Wv2 = Wvec(m, 1 / zeta, z, y2)
        U = [(-z) ** j * zeta ** (-(j * (j - 1) // 2)) * V(m, zeta, z, y, 1 - j, Wv) for j in range(0, 4)]
        V2 = [V(m, 1 / zeta, z, y2, j, Wv2) for j in range(0, 4)]
        i0 = max(range(4), key=lambda i: abs(V2[i])); lam = U[i0] / V2[i0]
        wr = max(wr, max(abs(U[i] - lam * V2[i]) for i in range(4)) / max(abs(u) for u in U))
check("E3 (-z)^j zeta^{-j(j-1)/2} V_{1-j}(zeta; w) is proportional to V_j(1/zeta; w') (7 pairs, 3 values of z)", wr < 1e-24, "largest defect %s" % mp.nstr(wr, 3))
z1 = []; wrat = 0
for (h, m) in fracs(45):
    zeta = mp.e ** (2j * mp.pi * h / m); y = root(wg, m)
    Wv = Wvec(m, zeta, 1, y)
    if abs(Wv[1 % m]) < 1e-20 and m > 1: z1.append((h, m))
    if m % 5 and m > 1:
        r = abs(y * Wv[1] / Wv[0])                                   # |V_1/V_0|
        wrat = max(wrat, abs(r - (wg if m % 5 in (1, 4) else phi)))
check("E4 A(h/m; zeta) = W_1 = 0 exactly for 5 | m, h = +-1 (mod 5); |V_1/V_0| = 1/phi (m = +-1), phi (m = +-2) (odd m <= 45)",
      all(m % 5 == 0 and h % 5 in (1, 4) for (h, m) in z1) and len(z1) == sum(1 for (h, m) in fracs(45) if m % 5 == 0 and h % 5 in (1, 4)) and wrat < 1e-26, "%d zeros; ratio defect %s" % (len(z1), mp.nstr(wrat, 3)))
# z^m = 1: all W_j, double precision
small = []; nfr = 0; mn = 1e9
for (h, m) in fracs(99):
    if m < 3: continue
    nfr += 1
    zeta = np.exp(2j * np.pi * h / m); y = float(wg) ** (1.0 / m)
    r = np.arange(1, m)
    fac = y * zeta ** r * (1 + zeta ** r * y)
    c = np.concatenate(([1.0 + 0j], np.cumprod(fac)))
    Wj = np.array([np.sum(c * zeta ** (j * np.arange(m))) for j in range(m)])
    for j in range(m):
        if abs(Wj[j]) < 1e-7: small.append((h, m, j))
        else: mn = min(mn, abs(Wj[j]))
exp_small = all(m % 5 == 0 and ((j == 0 and h % 5 in (2, 3)) or (j == 1 and h % 5 in (1, 4))) for (h, m, j) in small)
check("E5 z = zeta^j: A(h/m; zeta^j) = W_j vanishes only for j = 0, 1 as above (all %d fractions, odd 3 <= m <= 99, all j; double precision)" % nfr, exp_small and len(small) == sum(1 for (h, m) in fracs(99) if m % 5 == 0), "%d zeros; smallest other |W_j| = %.3g" % (len(small), mn))

print("constants: w = 1/phi = %s, sqrt5 w = %s, (sqrt5 w)^(1/2) = %s" % (mp.nstr(wg, 12), mp.nstr(mp.sqrt(5) * wg, 12), mp.nstr(mp.sqrt(mp.sqrt(5) * wg), 12)))
print("time %.0f s" % (time.time() - t0))
print("all checks passed:", ok_all)
