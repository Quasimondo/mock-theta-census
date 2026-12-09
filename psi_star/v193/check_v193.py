"""Independent check of docs/addendum-v193.md (Claude Opus, second instance). Own code from the text; nothing from quantum.py.

The series over k of Theorem 202 and of Lambda converge slowly (like sum sin(pi k/3)/k); they are summed to K terms and
the tail is replaced by the first three terms of the asymptotic expansion of F (resp. of e^{w^2} erfc w), whose sums
over k > K are L_p minus partial sums (L_1, L_3, L_5 are themselves checked).
"""
import time, math
import mpmath as mp

T0 = time.time()
results = []
def check(name, ok, info=''):
    results.append(bool(ok))
    print(f"   [{'ok' if ok else 'FAIL'}] {name}" + (f"  ({info})" if info else ''), flush=True)

mp.mp.dps = 40
s = lambda k: mp.sin(mp.pi * k / 3)
def P(z, i):
    p = mp.mpc(1)
    for k in range(1, i + 1): p *= 1 + z**k
    return p
def psi_sum(q):                      # sum_m a_m(q)
    t = mp.mpc(1); S = 0; m = 0
    while True:
        S += t
        if m > 5 and abs(t) < mp.mpf(10)**-(mp.mp.dps + 3): return S
        m += 1; t = -t * q**m / (1 + q**m)
def psi_theta(q):                    # sum_n sgn(n + 1/6) q^{n(3n+1)/2}
    S = 0; n = 0
    while True:
        a = q**(n * (3 * n + 1) // 2); b = q**((n + 1) * (3 * n + 2) // 2)   # n >= 0 and m = -n-1
        S += a - b
        if abs(a) < mp.mpf(10)**-(mp.mp.dps + 3): return S
        n += 1

# ---------------------------------------------------------------- Lemma P200
print("Lemma P200 and the Rogers-Fine identity")
def qp(a, q, n):
    p = mp.mpc(1)
    for i in range(n): p *= 1 - a * q**i
    return p
ok = True
for a, b, q, T in ((mp.mpc(0.3, 0.2), mp.mpc(-0.4, 0.1), mp.mpc(0.5, 0.3), mp.mpc(0.2, -0.3)),
                   (mp.mpc(1.7, -0.6), mp.mpc(0.6, 0.6), mp.mpc(-0.3, 0.55), mp.mpc(-0.45, 0.1))):
    L = mp.fsum(qp(a, q, n) * T**n / qp(b, q, n) for n in range(400))
    R = mp.fsum(qp(a, q, n) * qp(a * T * q / b, q, n) * b**n * T**n * q**(n * n - n) * (1 - a * T * q**(2 * n)) / (qp(b, q, n) * qp(T, q, n + 1)) for n in range(120))
    ok &= abs(L - R) < 1e-30
check("the Rogers-Fine identity at two sets of complex parameters", ok)
check("Lemma P200: sum a_m(q) = sum_n sgn(n + 1/6) q^{n(3n+1)/2} at three points", all(abs(psi_sum(q) - psi_theta(q)) < 1e-35 for q in (mp.mpc(0.4, 0.3), mp.mpc(-0.7, 0.2), mp.mpc(0.1, -0.85))))

# ---------------------------------------------------------------- L_p and Theorem 202
print("Theorem 202")
K = 3000
def Lp(p):                           # sum_k s_k/k^p over the residues mod 6: Hurwitz zeta (p > 1), digamma (p = 1)
    cr = {1: 1, 2: 1, 4: -1, 5: -1}
    if p == 1: return -(mp.sqrt(3) / 2) / 6 * mp.fsum(c * mp.digamma(mp.mpf(r) / 6) for r, c in cr.items())
    return (mp.sqrt(3) / 2) * mp.mpf(6)**-p * mp.fsum(c * mp.zeta(p, mp.mpf(r) / 6) for r, c in cr.items())
L = {1: mp.pi / 3, 3: 5 * mp.pi**3 / 162, 5: 17 * mp.pi**5 / 5832}
part = {p: mp.fsum(s(k) / mp.mpf(k)**p for k in range(1, K + 1)) for p in (1, 3, 5)}
check("L_1 = pi/3, L_3 = 5 pi^3/162, L_5 = 17 pi^5/5832 (from digamma and Hurwitz zeta over the residues mod 6)",
      all(abs(Lp(p) - L[p]) < 1e-35 for p in (1, 3, 5)))
def F(x): return mp.sqrt(mp.pi) / 2 * mp.exp(-x * x) * mp.erfi(x)
def dawson_sum(alpha):
    sa = mp.sqrt(alpha)
    head = mp.fsum(s(k) * F(mp.pi * k / sa) for k in range(1, K + 1))
    # F(x) ~ 1/(2x) + 1/(4x^3) + 3/(8x^5): tails sum_{k>K} s_k x_k^{-p} = (sqrt(alpha)/pi)^p (L_p - partial)
    tail = sum(c * (sa / mp.pi)**p * (L[p] - part[p]) for c, p in ((mp.mpf(1) / 2, 1), (mp.mpf(1) / 4, 3), (mp.mpf(3) / 8, 5)))
    return 4 / sa * (head + tail)
devs = []
for tau in (mp.mpc('0.3', '0.2'), mp.mpc('0.05', '0.4'), mp.mpc('0.8', '-0.5'), mp.mpf('0.02')):
    q = mp.exp(-tau); lhs = mp.exp(-tau / 24) * psi_theta(q)
    devs.append(abs(lhs - dawson_sum(3 * tau / 2)))
check("Theorem 202: q^{1/24} Psi(q) = (4/sqrt(alpha)) sum_k sin(pi k/3) F(pi k/sqrt(alpha)) at tau = 0.3+0.2i, 0.05+0.4i, 0.8-0.5i, 0.02",
      max(devs) < 1e-15, f"differences {', '.join(mp.nstr(d, 2) for d in devs)}")
# the integral form (not used in the proof)
tau = mp.mpc('0.3', '0.2'); q = mp.exp(-tau)
f = lambda u: mp.exp(-u * u / (6 * tau)) * mp.sin(u / 3) / mp.sin(u / 2) if abs(mp.sin(u / 2)) > 1e-30 else mp.exp(-u * u / (6 * tau)) * mp.mpf(2) / 3
# the poles of sin(u/3)/sin(u/2) at u = 2 pi k with k not divisible by 3 are simple and odd around the pole: principal value
pts = [2 * mp.pi * j for j in range(-12, 13)]
pv = 0
for j in range(-12, 12):
    a_, b_ = pts[j + 12], pts[j + 13]; eps = mp.mpf(10)**-12
    pv += mp.quad(f, [a_ + eps, (a_ + b_) / 2, b_ - eps])
pv /= mp.sqrt(6 * mp.pi * tau)
check("Theorem 202, the integral form: (6 pi tau)^{-1/2} PV int e^{-u^2/(6 tau)} sin(u/3)/sin(u/2) du at tau = 0.3 + 0.2i",
      abs(pv - mp.exp(-tau / 24) * psi_theta(q)) < 1e-8, f"difference {mp.nstr(abs(pv - mp.exp(-tau / 24) * psi_theta(q)), 2)}")
print(f"   [{time.time()-T0:.0f} s]")

# ---------------------------------------------------------------- Theorem 203
print("Theorem 203, Corollary 54")
def G(N, h):
    return -mp.fsum(r * s(r) * mp.exp(2j * mp.pi * N * r * r / (6 * h)) for r in range(1, 6 * h + 1)) / (6 * h)
KL = 800
partL = {p: mp.fsum(s(k) / mp.mpf(k)**p for k in range(1, KL + 1)) for p in (1, 3, 5)}
_lamcache = {}
def Lam(y):
    key = (mp.mp.dps, mp.nstr(y, 30))
    if key not in _lamcache: _lamcache[key] = _Lam(y)
    return _lamcache[key]
def _Lam(y):
    c = mp.sqrt(mp.pi * y / 3) * mp.exp(1j * mp.pi / 4)
    head = mp.fsum(s(k) * mp.exp((k * c)**2) * mp.erfc(k * c) for k in range(1, KL + 1))
    # e^{w^2} erfc(w) ~ (1/(w sqrt pi)) (1 - 1/(2w^2) + 3/(4w^4))
    tail = sum(co / (mp.sqrt(mp.pi) * c**p) * (L[p] - partL[p]) for co, p in ((1, 1), (-mp.mpf(1) / 2, 3), (mp.mpf(3) / 4, 5)))
    return 2 * mp.exp(1j * mp.pi / 4) * mp.sqrt(y / 3) * (head + tail)
def psi_root_formula(N, h):
    y = mp.mpf(N) / h
    return (-2 * mp.exp(1j * mp.pi / 4) * mp.sqrt(y / 3) * G(N, h) + Lam(y)) / mp.exp(-2j * mp.pi * h / (24 * N))
def psi_root_finite(N, h):           # the limits of Theorems 199, 200 of v191
    with mp.workdps(40 + int(0.08 * N)):
        z = mp.exp(-2j * mp.pi * h / N)
        if N % 2 == 0: return +(2 * mp.fsum((-1)**i * P(z, i) for i in range(N // 2)))
        return +(mp.mpf(2) / 3 * mp.fsum((-1)**i * P(z, i) for i in range(N)))
worst = 0; cnt = 0
for N in list(range(1, 25)) + [31, 40, 57, 64, 101]:
    for h in range(1, 9):
        if math.gcd(N, h) != 1 or (N > 24 and h > 3): continue
        worst = max(worst, abs(psi_root_formula(N, h) - psi_root_finite(N, h))); cnt += 1
check(f"Theorem 203 against the finite sums of v191 at {cnt} roots e(-h/N), N <= 101, h <= 8", worst < 1e-15, f"largest difference {mp.nstr(worst, 2)}")
# radial limit directly at two roots (not through v191)
dr = []
for N, h in ((7, 2), (10, 3)):
    z = mp.exp(-2j * mp.pi * h / N)
    with mp.workdps(60):
        vals = [psi_theta(z * mp.exp(-mp.mpf(t))) for t in ('1e-4', '2.5e-5')]
    dr.append([abs(v - psi_root_formula(N, h)) for v in vals])
check("Theorem 203: Psi(zeta e^{-t}) from the theta series tends to the formula (t = 1e-4, 2.5e-5, the difference falls by about 4: O(t))",
      all(d[1] < d[0] / 3 for d in dr), "; ".join(", ".join(mp.nstr(x, 2) for x in d) for d in dr))
y = mp.mpf(640)
lam = Lam(y)
r2 = (lam - mp.mpf(2) / 3 - 5j * mp.pi / 54 / y) * y**2
check("Lambda(y) = 2/3 + (5 pi i/54)/y - (17 pi^2/432)/y^2 + ...: at y = 640 the y^{-2} coefficient", abs(r2 + 17 * mp.pi**2 / 432) < 5e-3, f"{mp.nstr(r2, 6)} against {mp.nstr(-17 * mp.pi**2 / 432, 6)}")
# the general m-th term (2/pi)(2m-1)!! L_{2m+1} (3i/(2 pi y))^m: first three as printed
terms = [2 / mp.pi * L[1], 2 / mp.pi * L[3] * 3j / (2 * mp.pi), 2 / mp.pi * 3 * L[5] * (3j / (2 * mp.pi))**2]
check("the first three coefficients of Lambda: 2/3, 5 pi i/54, -17 pi^2/432", abs(terms[0] - mp.mpf(2) / 3) < 1e-30 and abs(terms[1] - 5j * mp.pi / 54) < 1e-30 and abs(terms[2] + 17 * mp.pi**2 / 432) < 1e-30)
ok = all(abs(G(N, 1) - mp.sqrt(3) / 6 * mp.exp(2j * mp.pi * N / 6) * (2 + (-1)**N)) < 1e-30 for N in range(1, 41))
ok &= all(abs(mp.fsum(s(r) * mp.exp(2j * mp.pi * N * r * r / (6 * h)) for r in range(1, 6 * h + 1))) < 1e-30 for N in range(1, 30) for h in range(1, 6) if math.gcd(N, h) == 1)
check("Corollary 54 (a): G(N, 1) = (sqrt3/6) e(N/6)(2 + (-1)^N) for N <= 40; the mean of sigma is 0", ok)
rows = []
for N in (101, 100, 1001, 1000, 10001, 10000):
    v = psi_root_finite(N, 1) if N <= 1001 else psi_root_formula(N, 1)
    rows.append((N, v * mp.exp(-1j * mp.pi * N / 3) / mp.sqrt(N)))
print("      Psi(e(-1/N)) e^{-i pi N/3}/N^{1/2}: " + "; ".join(f"N = {N}: {mp.nstr(x, 4)}" for N, x in rows))
const = lambda N: -(mp.mpf(1) / 3) * (2 + (-1)**N) * mp.exp(1j * mp.pi / 4)
check("Corollary 54 (a): the quotients tend to -(1/3)e^{i pi/4} (odd N) and -e^{i pi/4} (even N), with |difference| <= (2/3 + 0.01) N^{-1/2}",
      all(abs(x - const(N)) <= (mp.mpf(2) / 3 + 0.01) / mp.sqrt(N) for N, x in rows))
ok = True
for N in (12, 40, 101, 63):
    z = mp.exp(-2j * mp.pi / N); zz = mp.exp(-2j * mp.pi / (24 * N))
    with mp.workdps(60):
        if N % 2 == 0:
            lhs = mp.fsum((-1)**i * P(z, i) for i in range(N // 2)); rhs = (-mp.exp(1j * mp.pi / 4) * mp.sqrt(N) * mp.exp(1j * mp.pi * N / 3) + Lam(mp.mpf(N))) / (2 * zz)
        else:
            lhs = mp.fsum((-1)**i * P(z, i) for i in range(N)); rhs = 1.5 * (-(mp.mpf(1) / 3) * mp.exp(1j * mp.pi / 4) * mp.sqrt(N) * mp.exp(1j * mp.pi * N / 3) + Lam(mp.mpf(N))) / zz
    ok &= abs(lhs - rhs) < 1e-15
check("Corollary 54 (b), (c): the alternating sums of products in closed form, N = 12, 40 (even), 63, 101 (odd)", ok)
print(f"all checks passed: {all(results)}  ({len(results)} checks, {time.time()-T0:.0f} s)")
