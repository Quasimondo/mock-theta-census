"""Independent check of docs/addendum-v189.md (Claude Opus, second instance).

Own code from the text of the addendum; nothing taken from wobble.py.
Parts:
  A  exact OE(n) (integer power series) and a direct count for small n
  B  Lemma P184 (integral against series), the splitting of O(-e^{-tau}), Lemma P185 (a), (b)
  C  Lemma P186: the majorant S(t, beta) against (a), (b); |O(q)| outside the two arcs against (c)
  D  Lemma P187: the identities at the saddles and the inequalities on grids
  E  Lemma P189 and Corollary 49
  F  the constants of the proofs of Theorems 195, 196 (exponents, C0, the phase)
  G  Theorems 195, 196: the arc integrals M*(n), W*(n) by Gauss-Legendre quadrature, OE(n) exactly,
     n = 100, 101, 400, 401, 900, 901, 1600, 1601, 2500, 2501; M* with lambda' = 5 in place of sqrt 15
"""
import time, math
import mpmath as mp

import sys
T0 = time.time()
PARTS = sys.argv[1] if len(sys.argv) > 1 else 'ABCDEFG'
results = []
def check(name, ok, info=''):
    results.append(bool(ok))
    print(f"   [{'ok' if ok else 'FAIL'}] {name}" + (f"  ({info})" if info else ''))

mp.mp.dps = 30
V = mp.clsin(2, mp.pi / 3)           # Cl2(pi/3)
LAM = mp.sqrt(15)
PHI = (1 + mp.sqrt(5)) / 2
L = mp.log(PHI)
C0 = (V / (6 * mp.pi**2))**mp.mpf(0.25)

# ---------------------------------------------------------------- A
print("Part A. OE(n) exactly")
NMAX = 6000
def oe_series(N):
    # O(q) = sum_m q^{m(m+1)/2} / (q^2; q^2)_m ; build 1/(q^2;q^2)_m incrementally
    tot = [0] * (N + 1)
    inv = [0] * (N + 1); inv[0] = 1          # 1/(q^2;q^2)_m
    m = 0
    while m * (m + 1) // 2 <= N:
        if m > 0:                            # multiply by 1/(1 - q^{2m})
            s = 2 * m
            for k in range(s, N + 1): inv[k] += inv[k - s]
        e = m * (m + 1) // 2
        for k in range(0, N + 1 - e): tot[k + e] += inv[k]
        m += 1
    return tot
OE = oe_series(NMAX)
print("   OE(0..15) =", OE[:16])
def count(n):
    # parts alternate in parity starting with an odd smallest part; list parts increasing
    def rec(rem, last, parity):
        if rem == 0: return 1
        c = 0; p = last + 1
        while p <= rem:
            if p % 2 == parity: c += rec(rem - p, p, 1 - parity)
            p += 1
        return c
    return rec(n, 0, 1)
check("OE(n) from the series equals the direct count of odd-even partitions, n <= 30",
      all(OE[n] == count(n) for n in range(31)))

Vf = float(V)
# ---------------------------------------------------------------- B
print("Part B. Lemmas P184, P185")
def qpinf(z, Q, tol=mp.mpf(10)**-28):
    p = mp.mpf(1); Qj = mp.mpf(1)
    while True:
        term = z * Qj
        p *= (1 - term)
        if abs(term) < tol: return p
        Qj *= Q
def g_series(c, tau):
    c = mp.mpc(c); Q = mp.exp(-2 * tau); s = 0; den = mp.mpf(1); n = 0
    while True:
        term = c**n * mp.exp(-tau * n * (n + 1) / 2) / den
        s += term
        if n > 5 and abs(term) < mp.mpf(10)**-25 * max(1, abs(s)): return s
        n += 1; den *= (1 - Q**n)
def g_integral(c, tau):
    Q = mp.exp(-2 * tau)
    f = lambda u: mp.exp(-u**2 / (2 * tau)) / qpinf(c * mp.exp(-tau / 2 + 1j * u), Q)
    w = mp.sqrt(abs(tau)**2 / mp.re(tau)) * 12
    return mp.quad(f, mp.linspace(-w, w, 41)) / mp.sqrt(2 * mp.pi * tau)
mp.mp.dps = 20
errs = []
for c in (1, 1j, -1j, mp.exp(0.7j)):
    for tau in (mp.mpf('0.3'), mp.mpc('0.25', '-0.6'), mp.mpc('0.4', '1.1'), mp.mpc('0.2', '0.5')):
        a, b = g_series(c, tau), g_integral(c, tau)
        errs.append(abs(a - b) / abs(a))
check("Lemma P184: series = (2 pi tau)^{-1/2} * integral, 16 pairs (c, tau)", max(errs) < 1e-12, f"max rel. diff {mp.nstr(max(errs), 3)}")
mp.mp.dps = 30
# splitting O(-e^{-tau}) = (1+i)/2 g_i + (1-i)/2 g_{-i}, and g_{-i}(tau) = conj g_i(conj tau)
tau = mp.mpc('0.11', '0.23')
lhs = g_series(-1, 0) if False else None
q = -mp.exp(-tau); Q = q**2
Ominus = 0; den = mp.mpf(1)
for m in range(400):
    if m: den *= (1 - Q**m)
    Ominus += q**(m * (m + 1) // 2) / den
rhs = (1 + 1j) / 2 * g_series(1j, tau) + (1 - 1j) / 2 * g_series(-1j, tau)
check("O(-e^{-tau}) = (1+i)/2 g_i + (1-i)/2 g_{-i}, and g_{-i}(tau) = conj g_i(conj tau)",
      abs(Ominus - rhs) < 1e-20 and abs(g_series(-1j, tau) - mp.conj(g_series(1j, mp.conj(tau)))) < 1e-20)
# P185 (a): log 1/(z;Q) = sum z^m/(m(1-Q^m))
z, Q = mp.mpc('0.5', '0.6'), mp.mpc('0.7', '0.2')
s = mp.nsum(lambda m: z**m / (m * (1 - Q**m)), [1, mp.inf])
check("Lemma P185 (a): log(1/(z;Q)_inf) = sum z^m/(m(1 - Q^m))", abs(mp.exp(s) - 1 / qpinf(z, Q)) < 1e-20)
# P185 (b): R(z, tau) = log(1/(z;Q)) - Li2(z)/(2 tau) + log(1-z)/2, with log(1/(z;Q)) = -sum_j log(1 - z Q^j)
# (principal logs; this is the branch of the series of (a), also on |z| = 1); bounds |R| <= C for |z| <= e^{-t/2}
# and |R| <= C |tau|/|1 - z| for |z| <= 1
def logprod(z, Q):
    s = 0; Qj = mp.mpf(1)
    while True:
        w = z * Qj; s -= mp.log(1 - w)
        if abs(w) < mp.mpf(10)**-25: return s
        Qj *= Q
def Rval(z, tau):
    return logprod(z, mp.exp(-2 * tau)) - mp.polylog(2, z) / (2 * tau) + mp.log(1 - z) / 2
mp.mp.dps = 25
worst1 = 0; worst2 = 0
for t in (mp.mpf('0.05'), mp.mpf('0.02'), mp.mpf('0.01')):
    for sig in (-LAM, -2, 0, 1, LAM):
        tau = t * (1 + 1j * sig)
        for ang in (0.003, -0.003, 0.03, 0.3, 1.0, 2.0, 3.1, -1.5):
            for r in (mp.exp(-t / 2), mp.mpf(1)):
                z = r * mp.exp(1j * ang)
                R = Rval(z, tau)
                if r < 1: worst1 = max(worst1, abs(R))
                worst2 = max(worst2, abs(R) * abs(1 - z) / abs(tau))
check("Lemma P185 (b): |R| bounded for |z| = e^{-t/2}, and |R||1-z|/|tau| bounded for |z| = 1, in the sector",
      worst1 < 3 and worst2 < 3, f"max |R| = {mp.nstr(worst1, 3)}, max |R||1-z|/|tau| = {mp.nstr(worst2, 3)} (t = 0.05 ... 0.01, |sigma| <= lambda)")
tau = mp.mpc('0.03', '0.05'); z = mp.exp(-tau.real / 2) * mp.exp(0.4j)
rfun = lambda y: 1 / (1 - mp.exp(-y)) - 1 / y - mp.mpf(1) / 2
Rs = mp.fsum(z**m * rfun(2 * m * tau) / m for m in range(1, 6000))
check("Lemma P185 (b): R(z, tau) = sum z^m r(2 m tau)/m", abs(Rs - Rval(z, tau)) < 1e-15, f"difference {mp.nstr(abs(Rs - Rval(z, tau)), 3)}")

# ---------------------------------------------------------------- C
print("Part C. Lemma P186")
import numpy as np
def S_np(t, beta, M=None):
    if M is None: M = int(60 / t)
    m = np.arange(1, M + 1)
    return np.sum(np.exp(-m * t / 2) / (m * np.abs(1 - np.exp(-2 * m * t + 1j * m * beta))))
def dirichlet(t, beta):
    N = int(math.floor(t**-0.5)); a = beta / (2 * math.pi)
    for k in range(1, N + 1):
        h = round(a * k)
        if abs(a - h / k) <= 1 / (k * N) + 1e-15: return h, k, N
    raise RuntimeError
rows = []
okA = okB = True
for t in (0.02, 0.005, 0.002):
    lt = math.sqrt(t)**-1 * math.log(1 / t)
    worst = -1e9; worstB = -1e9
    for beta in np.linspace(0, 2 * math.pi, 2001)[1:-1]:
        h, k, N = dirichlet(t, beta)
        S = S_np(t, beta)
        if k >= 2:
            worst = max(worst, (S - math.pi**2 / (12 * k * k * t)) / lt)
        else:
            b0 = beta - 2 * math.pi * h
            worstB = max(worstB, (S - math.pi**2 / (6 * abs(complex(2 * t, -b0)))) / lt)
    rows.append((t, worst, worstB))
for t, a, b in rows: print(f"      t = {t}: max (S - main term)/(t^-1/2 log 1/t): k >= 2 {a:.3f}, k = 1 {b:.3f}")
check("Lemma P186 (a), (b): S minus the main term, in units of t^{-1/2} log(1/t), stays bounded (does not grow as t -> 0)",
      max(r[1] for r in rows) < 2 and max(r[2] for r in rows) < 2 and rows[-1][1] <= rows[0][1] + 0.2)
# (c): t log|O(q)| outside the arcs, against pi^2/48 and V/4
def O_val(q, tol=1e-30):
    Q = q * q; s = 0; term = mp.mpf(1); Qm = mp.mpf(1); qm = mp.mpf(1); m = 0
    while True:                                   # term_m = q^{m(m+1)/2}/(Q;Q)_m
        s += term
        if m > 3 and abs(term) < tol * abs(s): return s
        m += 1; qm *= q; Qm *= Q
        term = term * qm / (1 - Qm)
mp.mp.dps = 20
out = []
for t in (mp.mpf('0.02'), mp.mpf('0.01'), mp.mpf('0.005')):
    best = -1e9
    for th in mp.linspace(LAM * t, mp.pi - LAM * t, 1501):
        best = max(best, float(t * mp.log(abs(O_val(mp.exp(-t + 1j * th))))))
    out.append((t, best))
    print(f"      t = {t}: max over the circle outside the arcs of t log|O(q)| = {best:.4f}  (pi^2/48 = {float(mp.pi**2/48):.4f}, V/4 = {float(V/4):.4f})")
check("Lemma P186 (c): t log|O(q)| outside the two arcs is below pi^2/48 + (small terms), and below V/4",
      all(b < float(mp.pi**2 / 48) + 0.04 and b < float(V / 4) for t, b in out))
check("lambda = sqrt 15: (1 + lambda^2)^{1/2} = 4, so both cases give pi^2/(48 t)",
      abs(mp.sqrt(1 + LAM**2) - 4) < 1e-25 and abs(mp.pi**2 / (6 * 8) - mp.pi**2 / (12 * 4)) < 1e-25)

# ---------------------------------------------------------------- D
print("Part D. Lemma P187")
mp.mp.dps = 30
Phi = lambda c, u: -u**2 / 2 + mp.polylog(2, c * mp.exp(1j * u)) / 2
Cl2 = lambda x: mp.clsin(2, x)
u0 = -mp.pi / 6
d1 = mp.diff(lambda u: Phi(1j, u), u0); d2 = mp.diff(lambda u: Phi(1j, u), u0, 2)
check("P187 (a): Phi_i(-pi/6) = iV/2, Phi_i' = 0, Phi_i'' = -(sqrt3/2) e^{i pi/6}",
      abs(Phi(1j, u0) - 1j * V / 2) < 1e-25 and abs(d1) < 1e-15 and abs(d2 + mp.sqrt(3) / 2 * mp.exp(1j * mp.pi / 6)) < 1e-15)
uL = 1j * L
d1 = mp.diff(lambda u: Phi(1, u), uL); d2 = mp.diff(lambda u: Phi(1, u), uL, 2)
check("P187 (c): Phi_1(iL) = pi^2/20, Phi_1' = 0, Phi_1'' = -(1 + phi/2); Li2(1/phi) = pi^2/10 - L^2",
      abs(Phi(1, uL) - mp.pi**2 / 20) < 1e-25 and abs(d1) < 1e-15 and abs(d2 + 1 + PHI / 2) < 1e-15
      and abs(mp.polylog(2, 1 / PHI) - (mp.pi**2 / 10 - L**2)) < 1e-25)
mp.mp.dps = 15
us = np.linspace(-12, 12, 4801)
# fast real-line values: Re Li2(e^{ix}) = pi^2/6 - x(2pi - x)/4 on [0, 2pi] (periodic), Im = Cl2(x)
def reLi2(x):
    y = np.mod(x, 2 * np.pi); return np.pi**2 / 6 - y * (2 * np.pi - y) / 4
cl_tab_x = np.linspace(0, 2 * np.pi, 20001)
cl_tab = np.array([float(Cl2(x)) for x in cl_tab_x])
def cl2(x): return np.interp(np.mod(x, 2 * np.pi), cl_tab_x, cl_tab)
reP = -us**2 / 2 + reLi2(us + np.pi / 2) / 2
imP = cl2(us + np.pi / 2) / 2
a_ok = np.all(reP <= -(3 / 8) * (us + np.pi / 6)**2 + 1e-12)
inside = (us >= -np.pi / 2) & (us <= 3 * np.pi / 2)
a_eq = np.max(np.abs(reP[inside] + (3 / 8) * (us[inside] + np.pi / 6)**2)) < 1e-12
check("P187 (a): Re Phi_i <= -(3/8)(u + pi/6)^2, equality on [-pi/2, 3pi/2]; |Im Phi_i| <= V/2",
      a_ok and a_eq and np.max(np.abs(imP)) <= Vf / 2 + 1e-9)
bmax = max(np.max(reP - s * imP) / (1 + s * s) for s in np.linspace(0, float(LAM), 400))
check("P187 (b): max over u and 0 <= s <= lambda of (Re Phi_i - s Im Phi_i)/(1 + s^2) <= V/8",
      bmax <= Vf / 8, f"max {bmax:.4f}, V/8 = {Vf/8:.4f}")
# (c) on v + iL, |s| <= 1
Lf = float(L); r = 1 / float(PHI)
vs = np.linspace(-8, 8, 3201)
kk = np.arange(1, 400)
w = r**kk[:, None] * np.exp(1j * np.outer(kk, vs)) / kk[:, None]**2
Li = w.sum(axis=0)
Pc = -(vs + 1j * Lf)**2 / 2 + Li / 2
p20 = math.pi**2 / 20
okc = True
for s in np.linspace(-1, 1, 81):
    F = Pc.real - s * Pc.imag - p20
    a1 = np.abs(vs) <= 1; a2 = (np.abs(vs) >= 1) & (np.abs(vs) <= 3); a3 = np.abs(vs) >= 3
    okc &= np.all(F[a1] <= -0.14 * vs[a1]**2 + 1e-12) and np.all(F[a2] <= -0.24) and np.all(F[a3] <= -vs[a3]**2 / 4)
check("P187 (c): F <= pi^2/20 - 0.14 v^2 (|v| <= 1), - 0.24 (1 <= |v| <= 3), - v^2/4 (|v| >= 3), |s| <= 1", okc)
# (d) Phi_1 on the real line, 1 <= |s| <= lambda
reP1 = -us**2 / 2 + reLi2(us) / 2; imP1 = cl2(us) / 2
dmax = max(np.max(reP1 - s * imP1) / (1 + s * s) for s in list(np.linspace(1, float(LAM), 300)) + list(np.linspace(-float(LAM), -1, 300)))
far = np.abs(us) >= 2 * np.pi
dfar = all(np.all(reP1[far] - s * imP1[far] <= -us[far]**2 / 4) for s in np.linspace(-float(LAM), float(LAM), 61))
check("P187 (d): (Re Phi_1 - s Im Phi_1)/(1 + s^2) <= 0.483 for 1 <= |s| <= lambda; <= -u^2/4 for |u| >= 2 pi",
      dmax <= 0.483 and dfar, f"max {dmax:.4f}")
# the numbers in the proof of (b) and (d)
check("P187 proof constants: Cl2(0.15) < V/2; (3/8)(pi/3 + 0.15)^2 > 0.537; discriminant < 0; the three bounds of (d)",
      float(Cl2(0.15)) < Vf / 2 and (3 / 8) * (math.pi / 3 + 0.15)**2 > 0.537
      and Vf**2 / 4 - (Vf / 2) * (Vf / 8 + 0.537) < 0
      and math.pi**2 / 12 / 2 + math.pi / 6 * 0.5 * math.exp(-math.pi / 2) < 0.4820
      and 0.41124 + 0.26180 * 0.27010 < 0.4820)

# ---------------------------------------------------------------- E
print("Part E. Lemma P189, Corollary 49")
mp.mp.dps = 25
def g_fast(c, tau, tol=None):
    # the terms reach about e^{pi^2/(12 t)} (Re Li2 <= pi^2/6), the sum is of the size 1 or e^{V/(8t)}: work with
    # enough digits for the cancellation
    dps = 30 + int(mp.pi**2 / 12 / mp.re(tau) / 2.3)
    with mp.workdps(dps):
        return +_g(c, mp.mpc(tau), mp.mpf(10)**-(dps - 5))
def _g(c, tau, tol):
    c = mp.mpc(c)                                 # c**n with a Python complex c is rounded to 16 digits
    q = mp.exp(-tau); Q = q * q; s = 0; den = mp.mpf(1); n = 0; e = mp.mpf(1)
    while True:
        term = c**n * mp.exp(-tau * n * (n + 1) / 2) / den
        s += term
        if n > 5 and abs(term) < tol * abs(s): return s
        n += 1; den *= (1 - Q**n)
ci = mp.sqrt(2 / mp.sqrt(3)); c1 = mp.sqrt(2 / mp.sqrt(5))
ra = []
for sig in (0, 0.5, 1, 2, float(LAM)):
    vals = []
    for t in (mp.mpf('0.02'), mp.mpf('0.01'), mp.mpf('0.005')):
        tau = t * (1 + 1j * sig)
        eps = g_fast(1j, tau) * mp.exp(-1j * V / (2 * tau)) - ci
        vals.append(abs(eps) / t)
    ra.append(vals)
    print(f"      sigma = {sig}: |eps|/t at t = 0.02, 0.01, 0.005: " + ", ".join(mp.nstr(x, 4) for x in vals))
check("P189 (a): g_i e^{-iV/(2 tau)} = sqrt(2/sqrt3) + eps with |eps|/t bounded, 0 <= sigma <= lambda",
      max(max(v) for v in ra) < 2 and all(abs(v[2] - v[1]) < 0.1 * v[1] + 0.02 for v in ra))
eps0 = (g_fast(1j, mp.mpf('0.002')) * mp.exp(-1j * V / mp.mpf('0.004')) / ci - 1) / mp.mpf('0.002')
check("P189 (a) at sigma = 0: the first correction is -(17 sqrt3/216) i tau (v45)", abs(eps0 + 17 * mp.sqrt(3) / 216 * 1j) < 0.01,
      f"(g/c - 1)/tau = {mp.nstr(eps0, 5)}")
bb = []
for sig in (-0.3, -1, -2, -float(LAM)):
    for t in (mp.mpf('0.02'), mp.mpf('0.005')):
        tau = t * (1 + 1j * sig)
        bb.append(float(t * mp.log(abs(g_fast(1j, tau)))))
check("P189 (b): t log|g_i| <= V/8 (+ log terms) for -lambda <= sigma <= 0", max(bb) < Vf / 8 + 0.02, f"max {max(bb):.4f}, V/8 = {Vf/8:.4f}")
rc = []
for sig in (0, 0.5, 1, -1):
    for t in (mp.mpf('0.02'), mp.mpf('0.005')):
        tau = t * (1 + 1j * sig)
        rc.append(abs(g_fast(1, tau) * mp.exp(-mp.pi**2 / (20 * tau)) - c1) / t)
check("P189 (c): g_1 e^{-pi^2/(20 tau)} = sqrt(2/sqrt5) + O(t), |sigma| <= 1", max(rc) < 1, f"max |eps|/t = {mp.nstr(max(rc), 3)}")
dd = []
for sig in (1, 1.5, 2.5, float(LAM), -1.5, -float(LAM)):
    for t in (mp.mpf('0.02'), mp.mpf('0.005')):
        tau = t * (1 + 1j * sig)
        dd.append(float(t * mp.log(abs(g_fast(1, tau)))))
check("P189 (d): t log|g_1| <= 0.483 (+ log terms) for 1 <= |sigma| <= lambda", max(dd) < 0.483 + 0.03, f"max {max(dd):.4f}")
# Corollary 49: from the integers OE(n), n <= 6000, at t = 0.04, 0.03 (the tail is below e^{-60}), and from the series
# g_i at t = 0.02, 0.01, 0.005 (through the splitting checked in part B)
co = []
with mp.workdps(60):
    for t in (mp.mpf('0.04'), mp.mpf('0.03')):
        s_ = mp.fsum((-1)**n * OE[n] * mp.exp(-n * t) for n in range(len(OE)))
        co.append((float(t), s_ - 2 * mp.mpf(3)**-0.25 * mp.cos(V / (2 * t) + mp.pi / 4)))
    for t in (mp.mpf('0.02'), mp.mpf('0.01'), mp.mpf('0.005')):
        s_ = mp.re((1 + 1j) * g_fast(1j, t))
        co.append((float(t), s_ - 2 * mp.mpf(3)**-0.25 * mp.cos(V / (2 * t) + mp.pi / 4)))
print("      sum (-1)^n OE(n) e^{-nt} - 2 3^{-1/4} cos(V/(2t) + pi/4): " + ", ".join(f"t = {t}: {mp.nstr(d, 4)}" for t, d in co))
check("Corollary 49: the difference is O(t) (integers at t = 0.04, 0.03; the series at t = 0.02, 0.01, 0.005)", all(abs(d) < 0.3 * t for t, d in co))
s = mp.fsum(OE[n] * mp.exp(-n * mp.mpf('0.04')) for n in range(len(OE)))
check("Corollary 49: sum OE(n) e^{-nt} = sqrt(2/sqrt5) e^{pi^2/(20t)} (1 + O(t)) at t = 0.04",
      abs(s / (c1 * mp.exp(mp.pi**2 / (20 * mp.mpf('0.04')))) - 1) < 0.1 * 0.04 * 3)

# ---------------------------------------------------------------- F
print("Part F. the constants of the proofs")
sv = math.sqrt(Vf)
check("rest of the circle: (1/2 + pi^2/(24V)) sqrt V = 0.91192; the arc sigma <= 0: 0.75 sqrt V",
      abs((0.5 + math.pi**2 / (24 * Vf)) * sv - 0.91192) < 5e-6)
check("C0 = sqrt(2/sqrt3) (V/2)^{1/4} (2 pi)^{-1/2} = (V/(6 pi^2))^{1/4} = 0.3618241205",
      abs(ci * (V / 2)**0.25 / mp.sqrt(2 * mp.pi) - C0) < 1e-20 and abs(C0 - mp.mpf('0.3618241205')) < 1e-10)
h = lambda s: 1 + 1j * s + 2 / (s - 1j)
check("h(1) = 2 + 2i, h'(1) = 0, h''(1) = -1 + i, Re h = 2 - (1 - s)^2/(1 + s^2); (1+i)(1-i)^{-1/2} = 2^{1/4} e^{3 i pi/8}",
      abs(h(1) - (2 + 2j)) < 1e-15 and abs(mp.diff(h, 1)) < 1e-12 and abs(mp.diff(h, 1, 2) - (-1 + 1j)) < 1e-10
      and abs((1 + 1j) * mp.power(1 - 1j, -0.5) - mp.mpf(2)**0.25 * mp.exp(3j * mp.pi / 8)) < 1e-20)
nt1 = math.pi / math.sqrt(20); p48 = math.pi**2 / 48 * math.sqrt(20) / math.pi
check("Theorem 196: n t1 = 0.7025 sqrt n, pi^2/(48 t1) = 0.2927 sqrt n, n t1 + 0.483/t1 = 1.3900 sqrt n (text: 1.3901) < pi/sqrt5 = 1.4050 sqrt n, t1 > t_n",
      abs(nt1 - 0.7025) < 5e-5 and abs(p48 - 0.2927) < 5e-5 and abs(nt1 + 0.483 * math.sqrt(20) / math.pi - 1.3901) < 1e-4
      and nt1 + p48 < 1 and math.pi / math.sqrt(5) > 1.3901 and math.pi / math.sqrt(20) > sv / 2)
check("1/(2 sqrt5) from the Laplace constant: sqrt(2/sqrt5)/(2 * 20^{1/4})", abs(c1 / (2 * mp.mpf(20)**0.25) - 1 / (2 * mp.sqrt(5))) < 1e-25)

# ---------------------------------------------------------------- G
if 'G' not in PARTS:
    print(f"part G skipped; checks so far passed: {all(results)}  ({len(results)} checks, {time.time()-T0:.0f} s)"); sys.exit()
print("Part G. Theorems 195, 196 against exact OE(n)")
mp.mp.dps = 50
def arc(n, centre, lam, npan=80, deg=32):
    """(1/2pi) int_{|theta'| <= lam t_n} O(e^{-t+i(centre+theta')}) e^{n(t - i(centre+theta'))} dtheta'  (centre 0 or pi), Gauss-Legendre."""
    t = mp.sqrt(V / (4 * n)); a = lam * t
    xs, ws = np.polynomial.legendre.leggauss(deg)
    tot = mp.mpc(0)
    for p in range(npan):
        lo = -a + 2 * a * p / npan; hi = lo + 2 * a / npan
        for x, w in zip(xs, ws):
            th = (lo + hi) / 2 + (hi - lo) / 2 * mp.mpf(x)
            q = mp.exp(-t + 1j * (centre + th))
            tot += mp.mpf(w) * (hi - lo) / 2 * O_val(q, mp.mpf(10)**-45) * mp.exp(n * (t - 1j * th))
    return tot / (2 * mp.pi)
print("      n, OE(n), M*(n), W*(n), OE - M* - (-1)^n W*, e^{0.912 sqrt n}, [W*/amp - cos(.)] sqrt n, [M* 2 sqrt5 n^{3/4} e^{-pi sqrt(n/5)} - 1] sqrt n")
ok_rest = ok_W = ok_M = ok_imag = True; rests = {}
for n in (100, 101, 400, 401, 900, 901, 1600, 1601, 2500, 2501):
    M = arc(n, 0, LAM); W = arc(n, mp.pi, LAM)
    ok_imag &= abs(M.imag) < 1e-20 * abs(M) and abs(W.imag) < 1e-15 * abs(W) + 1e-20
    M = M.real; Wn = W.real                     # arc(n, pi) omits e^{-i n pi}, so it is W*(n) itself
    rest = OE[n] - M - (-1)**n * Wn
    amp = C0 * mp.mpf(n)**-0.75 * mp.exp(mp.sqrt(V * n))
    rW = (Wn / amp - mp.cos(mp.sqrt(V * n) + 3 * mp.pi / 8)) * mp.sqrt(n)
    rM = (M * 2 * mp.sqrt(5) * mp.mpf(n)**0.75 * mp.exp(-mp.pi * mp.sqrt(mp.mpf(n) / 5)) - 1) * mp.sqrt(n)
    bound = mp.exp(0.912 * mp.sqrt(n))
    ok_rest &= abs(rest) < bound
    rests[n] = rest
    ok_W &= abs(rW) < 1; ok_M &= abs(rM) < 1
    print(f"      {n:5d}  {OE[n]:.12e}  {mp.nstr(M, 13)}  {mp.nstr(Wn, 10)}  {mp.nstr(rest, 4)}  {mp.nstr(bound, 3)}  {mp.nstr(rW, 4)}  {mp.nstr(rM, 5)}   [{time.time()-T0:.0f} s]")
check("the arc integrals are real (to rounding)", ok_imag)
check("Theorem 195: |OE(n) - M*(n) - (-1)^n W*(n)| < e^{0.912 sqrt n}, n = 100 ... 2501", ok_rest)
check("Theorem 195: W*(n) = C0 n^{-3/4} e^{sqrt(Vn)} [cos(sqrt(Vn) + 3pi/8) + r], |r| sqrt n < 1", ok_W)
check("Theorem 196: M*(n) = e^{pi sqrt(n/5)}/(2 sqrt5 n^{3/4}) (1 + r), |r| sqrt n < 1", ok_M)
# the quadrature: 80 panels of 32 points against 120 panels of 40 points at n = 1600 and 2500 (40 panels of 24 points
# were not enough at n = 1600: M* moved by 7e6, which is 1 per cent of the remainder there)
for n, frac in ((1600, 1e-3), (2500, 0.05)):
    a1, a2 = arc(n, 0, LAM).real, arc(n, 0, LAM, 120, 40).real
    check(f"quadrature: M*({n}) with 80 x 32 and 120 x 40 points agree to {frac:g} of the remainder OE - M* - (-1)^n W*",
          abs(a1 - a2) < frac * abs(rests[n]), f"difference {mp.nstr(abs(a1 - a2), 3)}, remainder {mp.nstr(rests[n], 4)}")
# Remark 1: another lambda' changes M* by O(e^{0.912 sqrt n})
n = 900
d = arc(n, 0, mp.mpf(5)).real - arc(n, 0, LAM).real
check("Remark 1: M*(900) with lambda' = 5 differs from lambda = sqrt15 by less than e^{0.912 sqrt n}", abs(d) < mp.exp(0.912 * 30),
      f"difference {mp.nstr(d, 4)}")

print(f"all checks passed: {all(results)}  ({len(results)} checks, {time.time()-T0:.0f} s)")
