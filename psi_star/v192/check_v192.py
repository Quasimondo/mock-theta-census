"""Independent check of docs/addendum-v192.md (Claude Opus, second instance).

Own code from the text; nothing from theta.py or v190/recipe.py. The coefficients b_j come from my own implementation of
the recipe (R) in ../v190/check_v190.py (the class QD and the function recipe are executed from there).
"""
import time, math
import mpmath as mp
from fractions import Fraction as Fr

T0 = time.time()
results = []
def check(name, ok, info=''):
    results.append(bool(ok))
    print(f"   [{'ok' if ok else 'FAIL'}] {name}" + (f"  ({info})" if info else ''), flush=True)

src = open('../v190/check_v190.py').read()
exec(src[src.index('class QD:'):src.index('JM = 20')])          # QD, bernoulli, recipe, y0_pow (my own code)
b = recipe(QD(Fr(-1, 2), Fr(1, 2), -3), 16)

# ---------------------------------------------------------------- the integers
print("The integers c(n), V_1(n), p(n)")
N = 6401
def series_div(f, k, sign, N):     # f / (1 + sign q^k), in place
    for i in range(k, N + 1): f[i] -= sign * f[i - k]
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
OE = oe_series(N)
th4 = [0] * (N + 1)
k = 0
while k * k <= N:
    th4[k * k] += (-1)**k * (1 if k == 0 else 2); k += 1
sq = [i for i in range(N + 1) if th4[i]]
c = [sum(th4[i] * OE[n - i] for i in sq if i <= n) for n in range(N + 1)]
print("   c(0..9) =", c[:10])
check("c(n) = sum_j (-1)^j OE(n - j^2) begins 1, -1, -2, 2, -2, 4, -3, 5, -5, 3 (as in the text)", c[:10] == [1, -1, -2, 2, -2, 4, -3, 5, -5, 3])
# v1(q) = sum_m q^{m(m+1)/2}/(-q^2; q^2)_m and P(q) = sum_{m>=1} (-1)^{m-1} q^{2m^2}/(-q; q^2)_{2m}
v1 = [0] * (N + 1); inv = [0] * (N + 1); inv[0] = 1; m = 0
while m * (m + 1) // 2 <= N:
    if m > 0: series_div(inv, 2 * m, 1, N)
    e = m * (m + 1) // 2
    for i in range(0, N + 1 - e): v1[i + e] += inv[i]
    m += 1
Pq = [0] * (N + 1); inv = [0] * (N + 1); inv[0] = 1; m = 1; made = 0
while 2 * m * m <= N:
    while made < 2 * m:            # (-q; q^2)_{2m} = prod_{k=1}^{2m} (1 + q^{2k-1})
        made += 1; series_div(inv, 2 * made - 1, 1, N)
    e = 2 * m * m
    for i in range(0, N + 1 - e): Pq[i + e] += (-1)**(m - 1) * inv[i]
    m += 1
check("(L1) Ramanujan's identity theta_4 O = v_1(-q) - 2P: c(n) = (-1)^n V_1(n) - 2 p(n) for n <= 6401",
      all(c[n] == (-1)**n * v1[n] - 2 * Pq[n] for n in range(N + 1)))
rates = {n: math.log(abs(v1[n])) / math.sqrt(n) for n in (1600, 3200, 6400)}
check("(L2) as seen: |V_1(n)| < e^{0.52 sqrt n} for 400 <= n <= 6401; log|V_1(n)|/sqrt n at n = 1600, 3200, 6400 below sqrt(V)/2 = 0.5037",
      all(v1[n] == 0 or math.log(abs(v1[n])) < 0.52 * math.sqrt(n) for n in range(400, N + 1)) and all(r < 0.5037 for r in rates.values()),
      ", ".join(f"{r:.3f}" for r in rates.values()))
print(f"   [{time.time()-T0:.0f} s]")

# ---------------------------------------------------------------- Lemma P198, P199
print("Lemmas P198, P199")
mp.mp.dps = 120
ok = True
for tau in (mp.mpf('0.5'), mp.mpc('0.25', '0.6'), mp.mpc('0.3', '-1.0')):
    q = mp.exp(-tau)
    t3 = mp.fsum(q**(k * k) for k in range(-200, 201)); t4 = mp.fsum((-1)**k * q**(k * k) for k in range(-200, 201))
    r3 = mp.sqrt(mp.pi / tau) * mp.fsum(mp.exp(-mp.pi**2 * k**2 / tau) for k in range(-30, 31))
    r4 = mp.sqrt(mp.pi / tau) * mp.fsum(mp.exp(-mp.pi**2 * (k + mp.mpf(1) / 2)**2 / tau) for k in range(-30, 31))
    ok &= abs(t3 - r3) < 1e-100 and abs(t4 - r4) < 1e-100 * max(1, abs(t4))
    y = mp.re(1 / tau)
    if y >= 1:
        ok &= abs(t3 / mp.sqrt(mp.pi / tau) - 1) <= 3 * mp.exp(-mp.pi**2 * y) and abs(t4) <= 3 * abs(mp.pi / tau)**0.5 * mp.exp(-mp.pi**2 * y / 4)
check("Lemma P198: Jacobi's transformation for theta_3, theta_4 (three tau, 100 digits) and the two bounds where Re(1/tau) >= 1", ok)
mp.mp.dps = 60
V = mp.clsin(2, mp.pi / 3); LAM = mp.sqrt(15); A1 = 1j * V / 2
def Bh(j, A, n):                    # sum_m A^m n^{m-j-1/2}/(m! Gamma(m - j + 1/2))
    A = mp.mpc(A); s = 0; m = 0; big = 0
    while True:
        term = A**m * mp.mpf(n)**(m - j - mp.mpf(1) / 2) / (mp.factorial(m) * mp.gamma(m - j + mp.mpf(1) / 2))
        s += term; big = max(big, abs(term))
        if m > 20 and abs(term) < mp.mpf(10)**-(mp.mp.dps - 5) * big: return s
        m += 1
ok = True
for j in (0, 1, 4):
    for A, n in ((A1, 100), (mp.mpc(0.4, 0.3), 30)):
        s1 = Bh(j, A, n)
        s2 = (A / n)**(mp.mpf(2 * j + 1) / 4) * mp.besseli(-j - mp.mpf(1) / 2, 2 * mp.sqrt(A * n))
        ok &= abs(s1 - s2) < 1e-40 * abs(s1)
ok &= all(abs(Bh(0, A, n) - mp.cosh(2 * mp.sqrt(A * n)) / mp.sqrt(mp.pi * n)) < 1e-40 for A, n in ((A1, 100), (mp.mpc(2, -1), 7)))
x = 2 * mp.sqrt(A1 * 400)
ok &= all(abs(Bh(j, A1, 400) - (A1 / 400)**(mp.mpf(2 * j + 1) / 4) * mp.besseli(j + mp.mpf(1) / 2, x)
              - (2 / mp.pi) * (-1)**j * (A1 / 400)**(mp.mpf(2 * j + 1) / 4) * mp.besselk(j + mp.mpf(1) / 2, x)) < 1e-35 for j in (0, 1, 3))
check("Lemma P199 (a), (c): the series = (A/n)^{(2j+1)/4} I_{-j-1/2}(2 sqrt(An)); B_0 = cosh(2 sqrt(An))/sqrt(pi n); I_{-nu} - I_nu = (2/pi) sin(nu pi) K_nu", ok)
n = 100; t = mp.sqrt(V / (4 * n)); devs = []
for j in (0, 2, 5):
    seg = mp.quad(lambda s: mp.exp(A1 / (t * (1 + 1j * s)) + n * t * (1 + 1j * s)) * (t * (1 + 1j * s))**(j - mp.mpf(1) / 2) * (1j * t), mp.linspace(0, LAM, 40)) / (2j * mp.pi)
    devs.append(abs(seg - Bh(j, A1, n)) / mp.exp(mp.sqrt(V * n)))
check("Lemma P199 (b) at n = 100: |segment - B_j|/e^{sqrt(Vn)} below e^{(0.7422 - 1) sqrt(Vn)} = 0.074 (j = 0, 2, 5)", all(d < mp.exp((0.7422 - 1) * mp.sqrt(V * n)) for d in devs),
      ", ".join(mp.nstr(d, 3) for d in devs))
print(f"   [{time.time()-T0:.0f} s]")

# ---------------------------------------------------------------- the arc at q = 1 and the constants
print("The arc at q = 1; the constants of the proof")
mp.mp.dps = 40
def O_val(q, tol=mp.mpf(10)**-35):
    Q = q * q; s = 0; term = mp.mpf(1); Qm = mp.mpf(1); qm = mp.mpf(1); m = 0
    while True:
        s += term
        if m > 3 and abs(term) < tol * abs(s): return s
        m += 1; qm *= q; Qm *= Q; term = term * qm / (1 - Qm)
worst = -1e9
for tt in (mp.mpf('0.04'), mp.mpf('0.02')):
    for sig in (0, 0.5, 1, 1.5, 2, 3, float(LAM), -1, -3):
        tau = tt * (1 + 1j * sig)
        # theta_4 by Jacobi's transformation (the direct sum cancels to e^{-pi^2/(4t)})
        t4 = mp.sqrt(mp.pi / tau) * mp.fsum(mp.exp(-mp.pi**2 * (k + mp.mpf(1) / 2)**2 / tau) for k in range(-6, 6))
        with mp.workdps(40 + int(0.25 / tt)):
            o = O_val(mp.exp(-tau))
        worst = max(worst, float(tt * mp.log(abs(t4 * o))))
check("arc at q = 1: t log|theta_4 O| < 0 at sigma = 0 ... lambda, t = 0.04, 0.02 (the main term of OE(n) is gone)", worst < 0, f"max {worst:.3f}")
sv = math.sqrt(float(V))
consts = [abs((0.5 + math.pi**2 / (24 * float(V))) * sv / sv - 0.9053) < 1e-3,
          math.pi**2 / 20 > 0.482, abs(math.pi**2 / 64 - 0.1542) < 1e-4, abs(0.305 - math.pi**2 / 64 - 0.151) < 1e-3,
          abs((0.305 - math.pi**2 / 64 + float(V) / 4) * 2 / float(V) - 0.798) < 2e-3,
          abs((1 + float(LAM) / 8) / 2 - 0.74206) < 1e-5, 0.411 < 0.482 and math.pi**2 / 12 / 2 < 0.482]
check("constants: 0.9053, pi^2/20 = 0.4935 > 0.482, pi^2/64 = 0.1542, 0.151, (0.151 + V/4)/t = 0.798 sqrt(Vn), 0.74206", all(consts))
# the inner bound 0.482 for 1 <= |s| <= 2 and 0.305 for 2 <= |s| <= lambda (from the proof of Lemma P187 (d)), on a grid
import numpy as np
us = np.linspace(-12, 12, 6001)
def reLi2(x):
    y = np.mod(x, 2 * np.pi); return np.pi**2 / 6 - y * (2 * np.pi - y) / 4
cx = np.linspace(0, 2 * np.pi, 20001); ct = np.array([float(mp.clsin(2, x)) for x in cx])
cl2 = lambda x: np.interp(np.mod(x, 2 * np.pi), cx, ct)
reP = -us**2 / 2 + reLi2(us) / 2; imP = cl2(us) / 2
m12 = max(np.max(reP - s * imP) / (1 + s * s) for s in list(np.linspace(1, 2, 200)) + list(np.linspace(-2, -1, 200)))
m2l = max(np.max(reP - s * imP) / (1 + s * s) for s in list(np.linspace(2, float(LAM), 200)) + list(np.linspace(-float(LAM), -2, 200)))
check("the bounds used for g_1: (Re Phi_1 - s Im Phi_1)/(1 + s^2) <= 0.482 for 1 <= |s| <= 2 and <= 0.305 for 2 <= |s| <= lambda", m12 <= 0.482 and m2l <= 0.305,
      f"max {m12:.4f}, {m2l:.4f}")
print(f"   [{time.time()-T0:.0f} s]")

# ---------------------------------------------------------------- Theorem 201, Corollaries 52, 53
print("Theorem 201 and Corollaries 52, 53 against the integers")
mp.mp.dps = 90
V = mp.clsin(2, mp.pi / 3); A1 = 1j * V / 2
bc = [x.c() for x in b]
def term(j, n): return (-1)**n * mp.sqrt(mp.pi) * mp.re((1 + 1j) * mp.sqrt(2 / mp.sqrt(3)) * bc[j] * Bh(j, A1, n))
amp = lambda n: mp.mpf(3)**-0.25 * mp.mpf(n)**-0.5 * mp.exp(mp.sqrt(V * n))
ok1 = True; okJ = True
for n in (100, 101, 400, 401, 1600, 1601, 6400, 6401):
    r1 = (c[n] / ((-1)**n * amp(n)) - mp.cos(mp.sqrt(V * n) + mp.pi / 4)) * mp.sqrt(n)
    Jmax = {100: 1, 101: 1, 400: 3, 401: 3, 1600: 4, 1601: 4, 6400: 10, 6401: 10}[n]
    terms = [term(j, n) for j in range(Jmax + 1)]
    qs = [(c[n] - mp.fsum(terms[:J])) / (amp(n) * abs(bc[J]) * (V / (2 * n))**(mp.mpf(J) / 2)) for J in range(1, Jmax + 1)]
    ok1 &= abs(r1) < 0.2
    okJ &= all(abs(x) < 1.05 for x in qs)
    print(f"      n = {n}: c(n) = {mp.nstr(c[n], 11)}, (c/((-1)^n amp) - cos)*sqrt n = {mp.nstr(r1, 3)}; J = 1..{Jmax}: " + ", ".join(mp.nstr(x, 2) for x in qs))
check("Theorem 201, J = 1: c(n) = (-1)^n 3^{-1/4} n^{-1/2} e^{sqrt(Vn)} [cos(sqrt(Vn) + pi/4) + r], |r| sqrt n < 0.2 (n = 100 ... 6401)", ok1)
check("Theorem 201: (c(n) - J terms)/(amp |b_J| (V/2n)^{J/2}) below 1.05 in modulus, ten orders at n = 6400, 6401", okJ)
lr = max(math.log(abs(c[n])) / math.sqrt(n) for n in range(6000, 6402))
check("Corollary 52 (a), as seen: max log|c(n)|/sqrt n over 6000 <= n <= 6401 is near sqrt V = 1.0074 (from below, by the powers n^{-1/2})", 0.9 < lr < float(mp.sqrt(V)),
      f"{lr:.4f}")
signs = [(-1)**n * c[n] > 0 for n in range(2000, 6402)]
changes = sum(1 for i in range(1, len(signs)) if signs[i] != signs[i - 1])
pred = (float(mp.sqrt(V)) * (math.sqrt(6401) - math.sqrt(2000))) / math.pi
check("Corollary 52 (b): (-1)^n c(n) changes sign about sqrt(V) (sqrt n2 - sqrt n1)/pi times between n = 2000 and 6401", abs(changes - pred) <= 2,
      f"{changes} changes, predicted {pred:.1f}")
c53 = []
for n in (1600, 1601, 3200, 6400, 6401):
    C14 = mp.fsum(term(j, n) for j in range(14))
    c53.append(((c[n] - C14) / ((-1)**n * v1[n]), (-2 * Pq[n] - C14) / amp(n), abs(v1[n]) / amp(n)))
print("      n = 1600, 1601, 3200, 6400, 6401: (c - C_14)/((-1)^n V_1) = " + ", ".join(mp.nstr(x[0], 6) for x in c53))
print("      (-2p - C_14)/amp = " + ", ".join(mp.nstr(x[1], 2) for x in c53) + ";  |V_1|/amp = " + ", ".join(mp.nstr(x[2], 2) for x in c53))
check("Corollary 53, as seen: c - C_14 = (-1)^n V_1(n) to within 1 per cent, and -2p(n) - C_14 is far below |V_1(n)|",
      all(abs(x[0] - 1) < 0.01 for x in c53) and all(abs(x[1]) < 1e-2 * x[2] for x in c53))
print(f"all checks passed: {all(results)}  ({len(results)} checks, {time.time()-T0:.0f} s)")
