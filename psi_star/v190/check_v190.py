"""Independent check of docs/addendum-v190.md (Claude Opus, second instance).

Own code from the text; nothing from recipe.py, orders.py, probe.py or v45/formal.py. The coefficient lists printed in
recipe_log.txt are read as data only, for the comparison in part A.
Parts:
  A  the recipe (R) in exact arithmetic in Q(sqrt5), Q(sqrt-3) (own implementation, graded exponential);
     a_j, b_j for j <= 20 against the values printed in the text and in recipe_log.txt
  B  the recipe against the functions: g_1, g_i in the sector at small t, the remainder after J terms against the
     term J (Lemma P192), and Corollary 50 on the radius
  C  Lemma P191 (the product to the orders K = 1, 2, 3), inside and on the unit circle
  D  Lemma P194: the Bessel terms (series, Bessel function, Hankel contour) and the constants of (b), (c)
  E  Theorems 197, 198 against exact OE(n): the arc integral M*(n) against 1..6 Bessel terms (n = 900, 1600, 1601);
     OE - M* against W at n = 1600, 1601; OE - (20 terms of M) against 1..10 terms of W at n = 6400, 6401;
     the case J = 1 against Theorem 195
"""
import sys, time, math, re
from fractions import Fraction as Fr
import mpmath as mp

T0 = time.time()
results = []
def check(name, ok, info=''):
    results.append(bool(ok))
    print(f"   [{'ok' if ok else 'FAIL'}] {name}" + (f"  ({info})" if info else ''), flush=True)

# ---------------------------------------------------------------- A
print("Part A. The recipe (R), exact")
class QD:
    """a + b*sqrt(d), a, b rational."""
    __slots__ = ('a', 'b', 'd')
    def __init__(s, a, b=0, d=5): s.a = Fr(a); s.b = Fr(b); s.d = d
    def __add__(s, o): o = s._c(o); return QD(s.a + o.a, s.b + o.b, s.d)
    __radd__ = __add__
    def __sub__(s, o): o = s._c(o); return QD(s.a - o.a, s.b - o.b, s.d)
    def __neg__(s): return QD(-s.a, -s.b, s.d)
    def __mul__(s, o):
        o = s._c(o); return QD(s.a * o.a + s.d * s.b * o.b, s.a * o.b + s.b * o.a, s.d)
    __rmul__ = __mul__
    def inv(s):
        n = s.a * s.a - s.d * s.b * s.b; return QD(s.a / n, -s.b / n, s.d)
    def _c(s, o): return o if isinstance(o, QD) else QD(o, 0, s.d)
    def iszero(s): return s.a == 0 and s.b == 0
    def __eq__(s, o): o = s._c(o); return s.a == o.a and s.b == o.b
    def c(s):  # complex value
        r = mp.sqrt(abs(s.d)) * (1 if s.d > 0 else 1j)
        return mp.mpf(s.a.numerator) / s.a.denominator + mp.mpf(s.b.numerator) / s.b.denominator * r

def bernoulli(N):
    B = [Fr(0)] * (N + 1); B[0] = Fr(1)
    for m in range(1, N + 1):
        B[m] = -sum(Fr(math.comb(m + 1, k)) * B[k] for k in range(m)) / (m + 1)
    return B

def recipe(y0, Jmax):
    """c_j(w0), j <= Jmax, of the recipe (R); y0 = w0/(1 - w0) in the field."""
    d = y0.d
    W2 = 2 * Jmax                          # weights in half units: tau^a X^b has weight 2a + b
    KL = W2 + 6
    pw = [QD(1, 0, d)]
    for _ in range(KL + 3): pw.append(pw[-1] * y0)
    # Li_{-k}(w0) = D^k y at y0, D = y(1+y) d/dy, on integer polynomials in y
    poly = [0, 1]; Li = []                 # Li[k] = Li_{-k}
    for k in range(KL):
        Li.append(sum((pw[i] * c for i, c in enumerate(poly)), QD(0, 0, d)))
        der = [i * poly[i] for i in range(1, len(poly))]
        new = [0] * (len(der) + 2)
        for i, c in enumerate(der): new[i + 1] += c; new[i + 2] += c
        poly = new
    def LiN(n):                            # Li_n for n <= 0
        return Li[-n]
    B = bernoulli(2 * Jmax + 4)
    S = {}                                 # (a, b) -> coefficient
    def add(key, val):
        S[key] = S.get(key, QD(0, 0, d)) + val
    for m in range(3, W2 + 3):             # (1/tau) 1/2 Li_{2-m} X^m/m!, weight m - 2
        add((-1, m), LiN(2 - m) * Fr(1, 2 * math.factorial(m)))
    add((0, 1), Fr(1, 2))                  # X/2
    for m in range(1, W2 + 1):             # 1/2 Li_{1-m} X^m/m!
        add((0, m), LiN(1 - m) * Fr(1, 2 * math.factorial(m)))
    add((1, 0), Fr(1, 8))                  # tau/8
    k = 1
    while 2 * (2 * k - 1) <= W2:           # B_2k (2 tau)^{2k-1}/(2k)! sum_m Li_{2-2k-m} X^m/m!
        for m in range(0, W2 - 2 * (2 * k - 1) + 1):
            add((2 * k - 1, m), LiN(2 - 2 * k - m) * (B[2 * k] * 2**(2 * k - 1) / math.factorial(2 * k) / math.factorial(m)))
        k += 1
    Sw = {}
    for (a, b), v in S.items():
        w = 2 * a + b
        assert w >= 1
        if w <= W2 and not v.iszero(): Sw.setdefault(w, []).append(((a, b), v))
    # E = exp(S) graded: w E_w = sum_u u S_u E_{w-u}
    E = {0: {(0, 0): QD(1, 0, d)}}
    for w in range(1, W2 + 1):
        acc = {}
        for u in range(1, w + 1):
            for (a1, b1), v1 in Sw.get(u, []):
                for (a2, b2), v2 in E[w - u].items():
                    key = (a1 + a2, b1 + b2)
                    acc[key] = acc.get(key, QD(0, 0, d)) + v1 * v2 * u
        E[w] = {kk: vv * Fr(1, w) for kk, vv in acc.items()}
    Phi2inv = (QD(-1, 0, d) - y0 * Fr(1, 2)).inv()
    out = []
    for j in range(Jmax + 1):
        cj = QD(0, 0, d)
        for (a, b), v in E[2 * j].items():
            if b % 2: continue
            df = 1
            for i in range(b - 1, 0, -2): df *= i
            p = QD(1, 0, d)
            for _ in range(b // 2): p = p * Phi2inv
            cj = cj + v * df * p
        out.append(cj)
    return out
def y0_pow(y0, i):
    p = QD(1, 0, y0.d)
    for _ in range(i): p = p * y0
    return p

JM = 20
a = recipe(QD(Fr(1, 2), Fr(1, 2), 5), JM)          # y0 = phi
b = recipe(QD(Fr(-1, 2), Fr(1, 2), -3), JM)        # y0 = e^{2 pi i/3} = (-1 + sqrt(-3))/2
print(f"   a_0..a_4 = " + ", ".join(f"{x.a} + {x.b}*sqrt5" for x in a[:5]))
print(f"   b_0..b_4 = " + ", ".join(f"{x.a} + {x.b}*sqrt(-3)" for x in b[:5]))
txt_a = [QD(1), QD(0, Fr(-1, 40)), QD(Fr(69, 3200)), QD(0, Fr(-1669, 384000)), QD(Fr(155187, 20480000))]
txt_b = [QD(1, 0, -3), QD(0, Fr(-17, 216), -3), QD(Fr(-4321, 31104), 0, -3), QD(0, Fr(16874869, 100776960), -3),
         QD(Fr(25218124997, 29023764480), 0, -3)]
check("a_0..a_4, b_0..b_4 as printed in §0 item 5 (b_1 = -(17 sqrt3/216) i = -17/216 sqrt(-3))",
      all(x == y for x, y in zip(a, txt_a)) and all(x == y for x, y in zip(b, txt_b)))
# the values printed in recipe_log.txt (data): Lemma P193 (ii) says they are the alpha_j, beta_j of v45
def read_log(path, letter, rad):
    vals = {}
    for line in open(path):
        m = re.match(rf"\s*{letter}_(\d+) = (-?\d+(?:/\d+)?)(\*sqrt\({re.escape(rad)}\))?\s*$", line)
        if m:
            q = Fr(m.group(2)); j = int(m.group(1))
            vals[j] = (Fr(0), q) if m.group(3) else (q, Fr(0))
    return vals
la = read_log('recipe_log.txt', 'a', '5'); lb = read_log('recipe_log.txt', 'b', '-3')
check("a_j, b_j (own recipe) = the 21 + 21 exact values printed in recipe_log.txt (= alpha_j, beta_j of v45 by Lemma P193 (ii))",
      len(la) == 21 and len(lb) == 21 and all((a[j].a, a[j].b) == la[j] for j in range(21)) and all((b[j].a, b[j].b) == lb[j] for j in range(21)))
check("parity pattern for j <= 20: a_j rational for even j, rational * sqrt5 for odd j; the same for b_j with sqrt(-3)",
      all((x.b == 0) if j % 2 == 0 else (x.a == 0) for j, x in enumerate(a)) and all((x.b == 0) if j % 2 == 0 else (x.a == 0) for j, x in enumerate(b)))
# the alpha_j, beta_j of v45 as printed (6 digits, j <= 14) in ../v45/run_log.txt, the output of v45's formal expansion (data)
import ast
lines = open('../v45/run_log.txt').read().split('\n')
al = [float(x) for x in ast.literal_eval([l for l in lines if l.startswith('alpha_j:')][0][len('alpha_j:'):].strip())]
be = [complex(x.replace(' ', '')) for x in ast.literal_eval([l for l in lines if l.startswith('beta_j:')][0][len('beta_j:'):].strip())]
mp.mp.dps = 30
dev = max(max(abs(complex(a[j].c()) - al[j]) / abs(al[j]) for j in range(15)), max(abs(complex(b[j].c()) - be[j]) / abs(be[j]) for j in range(15)))
check("a_j, b_j (own recipe) = alpha_j, beta_j of v45 as printed in ../v45/run_log.txt, j <= 14 (6 digits)", dev < 1e-5, f"max rel. deviation {dev:.1e}")
A0 = mp.pi**2 / 20
print(f"   [{time.time()-T0:.0f} s]")

# ---------------------------------------------------------------- B
print("Part B. The recipe against g_1, g_i (Lemma P192, Corollary 50)")
def consts():
    # every constant at the working precision (pattern C: A0 at 30 digits put an error of 1e20 into M at n = 6400)
    global V, LAM, A0, A1, ac, bc
    V = mp.clsin(2, mp.pi / 3); LAM = mp.sqrt(15); A0 = mp.pi**2 / 20; A1 = 1j * V / 2
    ac = [x.c() for x in a]; bc = [x.c() for x in b]
def g(c, tau):
    dps = 30 + int(mp.pi**2 / 12 / mp.re(tau) / 2.3)
    with mp.workdps(dps):
        c = mp.mpc(c); tau = mp.mpc(tau); q = mp.exp(-tau); Q = q * q
        s = 0; term = mp.mpc(1); n = 0; Qn = mp.mpf(1); qn = mp.mpf(1)
        tol = mp.mpf(10)**-(dps - 5)
        while True:
            s += term
            if n > 5 and abs(term) < tol * abs(s): break
            n += 1; qn *= q; Qn *= Q
            term = term * c * qn / (1 - Qn)       # c^n q^{n(n+1)/2}/(Q;Q)_n
        return +s
mp.mp.dps = 40; consts()
worst = {}
for name, cfun, coeffs, pref, A, sigmas in (
        ('g_i', 1j, bc, mp.sqrt(2 / mp.sqrt(3)), A1, (0, 0.5, 1, 2, 3.8)),
        ('g_1', 1, ac, mp.sqrt(2 / mp.sqrt(5)), A0, (0, 0.5, -0.5, 1, -1))):
    ratios = []
    for sig in sigmas:
        for t in (mp.mpf('0.01'), mp.mpf('0.004')):
            tau = t * (1 + 1j * sig)
            F = g(cfun, tau) * mp.exp(-A / tau) / pref
            for J in range(1, 7):
                rem = F - mp.fsum(coeffs[j] * tau**j for j in range(J))
                ratios.append(abs(rem / (coeffs[J] * tau**J) - 1) / abs(tau))
    worst[name] = max(ratios)
    print(f"      {name}: max over sigma, t = 0.01, 0.004, J = 1..6 of |remainder/(term J) - 1|/|tau| = {mp.nstr(worst[name], 3)}")
check("Lemma P192 (a), (b): the remainder after J terms is the term J times 1 + O(|tau|), J = 1..6, in the sector",
      worst['g_i'] < 15 and worst['g_1'] < 3)
# higher orders on the radius: J = 7..14 at t = 0.002 for g_1, the same for g_i
hi = []
mp.mp.dps = 90; consts()
for cfun, coeffs, pref, A in ((1, ac, mp.sqrt(2 / mp.sqrt(5)), A0), (1j, bc, mp.sqrt(2 / mp.sqrt(3)), A1)):
    tau = mp.mpf('0.002')
    with mp.workdps(80):
        F = g(cfun, tau) * mp.exp(-A / tau) / pref
        for J in range(7, 15):
            rem = F - mp.fsum(coeffs[j] * tau**j for j in range(J))
            hi.append(abs(rem / (coeffs[J] * tau**J) - 1))
check("the recipe to order 14 on the radius: at t = 0.002 the remainder after J terms is the term J to within 6 per cent, J = 7..14, both functions",
      max(hi) < 0.06, f"max deviation {mp.nstr(max(hi), 3)}")
mp.mp.dps = 40; consts()
# Corollary 50 on the radius, from the functions (O(-e^{-t}) = Re[(1+i) g_i(t)])
c50 = []
for t in (mp.mpf('0.04'), mp.mpf('0.02'), mp.mpf('0.01')):
    O = mp.re((1 + 1j) * g(1j, t))
    for J in range(1, 6):
        main = mp.sqrt(2 / mp.sqrt(3)) * mp.re((1 + 1j) * mp.exp(1j * V / (2 * t)) * mp.fsum(bc[j] * t**j for j in range(J)))
        c50.append(abs(O - main) / (mp.sqrt(2) * mp.sqrt(2 / mp.sqrt(3)) * abs(bc[J]) * t**J))
check("Corollary 50: |sum (-1)^n OE(n) e^{-nt} - J terms| <= 1.1 x sqrt2 sqrt(2/sqrt3) |b_J| t^J, t = 0.04, 0.02, 0.01, J = 1..5",
      max(c50) < 1.1, f"quotients between {mp.nstr(min(c50), 3)} and {mp.nstr(max(c50), 3)}")
print(f"   [{time.time()-T0:.0f} s]")

# ---------------------------------------------------------------- C
print("Part C. Lemma P191")
mp.mp.dps = 40
def logprod(z, Q):
    s = 0; Qj = mp.mpf(1)
    while True:
        w = z * Qj; s -= mp.log(1 - w)
        if abs(w) < mp.mpf(10)**-38: return s
        Qj *= Q
def LiNeg(k, z):                           # Li_{-k}(z), k >= 0, from (z d/dz)^k z/(1-z)
    return mp.polylog(-k, z)
Bn = bernoulli(10)
rows = []
for sig in (0, 1, -2, 3.8):
    for zz in (mp.exp(0.7j), mp.exp(2.0j), mp.exp(mp.pi * 1j / 3), mp.mpf('0.6'), 0.8 * mp.exp(-1.2j)):
        t = mp.mpf('0.002') if sig == 3.8 else mp.mpf('0.01')
        tau = t * (1 + 1j * sig); Q = mp.exp(-2 * tau)
        base = logprod(zz, Q) - mp.polylog(2, zz) / (2 * tau) + mp.log(1 - zz) / 2
        for K in (1, 2, 3):
            corr = mp.fsum(mp.mpf(Bn[2 * k].numerator) / Bn[2 * k].denominator * (2 * tau)**(2 * k - 1) * LiNeg(2 * k - 2, zz) / mp.factorial(2 * k) for k in range(1, K))
            RK = base - corr
            nxt = mp.mpf(Bn[2 * K].numerator) / Bn[2 * K].denominator * (2 * tau)**(2 * K - 1) * LiNeg(2 * K - 2, zz) / mp.factorial(2 * K)
            rows.append(abs(RK / nxt - 1) / abs(tau))
check("Lemma P191: R_K = (term K)(1 + O(|tau|)), K = 1, 2, 3, five z (three on |z| = 1), sigma = 0, 1, -2 (t = 0.01), 3.8 (t = 0.002)",
      max(rows) < 1, f"max |R_K/term - 1|/|tau| = {mp.nstr(max(rows), 3)}")
print(f"   [{time.time()-T0:.0f} s]")

# ---------------------------------------------------------------- D
print("Part D. Lemma P194")
mp.mp.dps = 40
def bess_series(j, A, n):
    A = mp.mpc(A); s = 0; m = 0
    term = A**(j + 1) / mp.factorial(j + 1)
    while True:
        s += term
        if m > 10 and abs(term) < mp.mpf(10)**-35 * abs(s): return s
        m += 1; term = term * A * n / (m * (m + j + 1))
ok = True
for j in (0, 1, 3):
    for A, n in ((A0, 50), (A1, 50), (mp.mpc(0.3, -0.7), 20)):
        s1 = bess_series(j, A, n)
        s2 = (A / n)**(mp.mpf(j + 1) / 2) * mp.besseli(j + 1, 2 * mp.sqrt(A * n))
        # Hankel contour: circle |tau| = r around 0 suffices (the integrand is entire apart from 0)
        r = mp.mpf(0.5)
        s3 = mp.quad(lambda th: mp.exp(A / (r * mp.exp(1j * th)) + n * r * mp.exp(1j * th)) * (r * mp.exp(1j * th))**(j + 1), [0, mp.pi / 2, mp.pi, 3 * mp.pi / 2, 2 * mp.pi]) / (2 * mp.pi)
        ok &= abs(s1 - s2) < 1e-25 * abs(s1) and abs(s1 - s3) < 1e-20 * abs(s1)
check("Lemma P194 (a): the series of B_j(A, n) = (A/n)^{(j+1)/2} I_{j+1}(2 sqrt(An)) = (1/2 pi i) closed contour integral of e^{A/tau + n tau} tau^j", ok)
c_b = (1 + LAM / 8) / 2; c_c = 1.5 * mp.pi / mp.sqrt(20)
check("Lemma P194 (b), (c): (1 + lambda/8)/2 = 0.74206 (and 1 - 4/lambda^3 >= 1/2), (3/2) pi/sqrt20 = 1.05372 < pi/sqrt5",
      abs(c_b - mp.mpf('0.74206')) < 5e-6 and 1 - 4 / LAM**3 >= 0.5 and abs(c_c - mp.mpf('1.05372')) < 5e-6 and c_c < mp.pi / mp.sqrt(5))
# (b) numerically: the integral over the segment from t to t(1 + i lambda) against B_j, n = 400
n = 400; t = mp.sqrt(V / (4 * n))
dd = []
for j in (0, 2):
    seg = mp.quad(lambda s: mp.exp(A1 / (t * (1 + 1j * s)) + n * t * (1 + 1j * s)) * (t * (1 + 1j * s))**j * (1j * t), mp.linspace(0, LAM, 30)) / (2j * mp.pi)
    full = bess_series(j, A1, n)
    dd.append(abs(seg - full) / abs(full))
    print(f"      j = {j}: |segment - B_j|/|B_j| = {mp.nstr(dd[-1], 3)}, e^{{(0.7421-1) sqrt(Vn)}} = {mp.nstr(mp.exp((0.7421 - 1) * mp.sqrt(V * n)), 3)}")
check("Lemma P194 (b) at n = 400: the segment differs from B_j(A_1, n) by less than e^{(0.7421 - 1) sqrt(Vn)} relative (times a power)",
      all(x < 50 * mp.exp((0.7421 - 1) * mp.sqrt(V * n)) for x in dd))
print(f"   [{time.time()-T0:.0f} s]")

# ---------------------------------------------------------------- E
print("Part E. Theorems 197, 198 against exact OE(n)")
def oe_series(N):
    tot = [0] * (N + 1); inv = [0] * (N + 1); inv[0] = 1; m = 0
    while m * (m + 1) // 2 <= N:
        if m > 0:
            s = 2 * m
            for k in range(s, N + 1): inv[k] += inv[k - s]
        e = m * (m + 1) // 2
        for k in range(0, N + 1 - e): tot[k + e] += inv[k]
        m += 1
    return tot
OE = oe_series(6401)
def count(n):
    def rec(rem, last, parity):
        if rem == 0: return 1
        return sum(rec(rem - p, p, 1 - parity) for p in range(last + 1, rem + 1) if p % 2 == parity)
    return rec(n, 0, 1)
check("OE(n) from the series = direct count of the odd-even partitions, n <= 30", all(OE[n] == count(n) for n in range(31)))
mp.mp.dps = 80; consts()
import numpy as np
def O_val(q, tol):
    Q = q * q; s = 0; term = mp.mpf(1); Qm = mp.mpf(1); qm = mp.mpf(1); m = 0
    while True:
        s += term
        if m > 3 and abs(term) < tol * abs(s): return s
        m += 1; qm *= q; Qm *= Q; term = term * qm / (1 - Qm)
def arcM(n, npan=80, deg=32):            # M*(n), as in check_v189.py
    t = mp.sqrt(V / (4 * n)); aa = LAM * t
    xs, ws = np.polynomial.legendre.leggauss(deg); tot = 0
    for p in range(npan):
        lo = -aa + 2 * aa * p / npan; hi_ = lo + 2 * aa / npan
        for x, w in zip(xs, ws):
            th = (lo + hi_) / 2 + (hi_ - lo) / 2 * mp.mpf(x)
            tot += mp.mpf(w) * (hi_ - lo) / 2 * O_val(mp.exp(-t + 1j * th), mp.mpf(10)**-55) * mp.exp(n * (t - 1j * th))
    return (tot / (2 * mp.pi)).real
def Mterm(j, n): return (mp.sqrt(2 / mp.sqrt(5)) * ac[j] * bess_series(j, A0, n)).real
def Wterm(j, n): return mp.re((1 + 1j) * mp.sqrt(2 / mp.sqrt(3)) * bc[j] * bess_series(j, A1, n))
C0 = (V / (6 * mp.pi**2))**mp.mpf(0.25)
Mstar = {}
okM = True
for n in (900, 1600, 1601):
    Mstar[n] = arcM(n)
    qs = [(Mstar[n] - mp.fsum(Mterm(j, n) for j in range(J))) / Mterm(J, n) for J in range(1, 7)]
    print(f"      n = {n}: (M* - sum_{{j<J}})/(term J), J = 1..6: " + ", ".join(mp.nstr(x, 5) for x in qs) + f"   [{time.time()-T0:.0f} s]")
    okM &= all(abs(x - 1) < 0.03 for x in qs[:4])
    if n > 1000: okM &= all(abs(x - 1) < 0.03 for x in qs)
check("Theorem 198: (M*(n) - J terms)/(term J) = 1 + O(n^{-1/2}) for J = 1..4 at n = 900, J = 1..6 at n = 1600, 1601", okM)
amp = lambda n: C0 * mp.mpf(n)**-0.75 * mp.exp(mp.sqrt(V * n))
w1 = []
for n in (1600, 1601):
    R = (-1)**n * (OE[n] - Mstar[n])
    qs = [(R - mp.fsum(Wterm(j, n) for j in range(J))) / (amp(n) * abs(bc[J]) * (V / (2 * n))**(mp.mpf(J) / 2)) for J in (1, 2, 3)]
    w1.append(qs)
    print(f"      n = {n}: (R - sum_{{j<J}} W)/(amp |b_J| (V/2n)^{{J/2}}), J = 1, 2, 3: " + ", ".join(mp.nstr(x, 4) for x in qs))
check("Theorem 197 with M = M*: the quotient for J = 1, 2 at n = 1600, 1601 is below 1.05 in modulus (J = 3 is hidden by the roots of order 4)",
      all(abs(q[0]) < 1.05 and abs(q[1]) < 1.05 for q in w1))
w2 = []
for n in (6400, 6401):
    M20 = mp.fsum(Mterm(j, n) for j in range(20))
    R = (-1)**n * (OE[n] - M20)
    qs = [(R - mp.fsum(Wterm(j, n) for j in range(J))) / (amp(n) * abs(bc[J]) * (V / (2 * n))**(mp.mpf(J) / 2)) for J in range(1, 11)]
    w2.append(qs)
    rest14 = (OE[n] - M20 - (-1)**n * mp.fsum(Wterm(j, n) for j in range(14))) / amp(n)   # OE - M - (-1)^n W, not signed
    print(f"      n = {n}, M = 20 Bessel terms: J = 1..10: " + ", ".join(mp.nstr(x, 3) for x in qs) + f";  OE - M - (-1)^n (14 terms of W) = {mp.nstr(rest14, 3)} amp")
check("Theorem 197 with M replaced by 20 terms of the series M (the unproved replacement): ten orders of W seen at n = 6400, 6401, quotients below 1 in modulus",
      all(abs(x) < 1 for q in w2 for x in q))
jj = []
for n in (1600, 6400):
    lead = (1 + 1j) * mp.sqrt(2 / mp.sqrt(3)) * bess_series(0, A1, n)
    target = C0 * mp.mpf(n)**-0.75 * mp.exp(mp.sqrt(V * n)) * mp.exp(1j * (mp.sqrt(V * n) + 3 * mp.pi / 8))
    jj.append(abs(lead / target - 1) * mp.sqrt(n))
check("J = 1 is Theorem 195: (1+i) sqrt(2/sqrt3) B_0(A_1, n) = C0 n^{-3/4} e^{(1+i) sqrt(Vn) + 3 pi i/8} (1 + O(n^{-1/2}))",
      max(jj) < 1, f"|ratio - 1| sqrt n = {', '.join(mp.nstr(x, 3) for x in jj)}")
print(f"all checks passed: {all(results)}  ({len(results)} checks, {time.time()-T0:.0f} s)")
