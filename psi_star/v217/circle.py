#!/usr/bin/env python3
"""
Addendum v217: the odd-even partitions on the whole circle |q| = e^(-t).
Part A  Lemma P265: the majorant S(t, beta) = sum_m e^(-mt/2)/(m |1 - e^(-2mt + i m beta)|) against pi^2/(6 k^2 |2t - i beta_0|) for every admissible h/k
Part B  Lemma P266: Re Phi_i(u) - s Im Phi_i(u) <= 0.035 (1 + s^2) for all s >= 0 (grid), and the three inequalities of its proof
Part C  Lemma P267 (c): Re Phi_1(u) - s Im Phi_1(u) <= pi^2/12 + (pi/6) |s| e^(-pi/(2|s|)) (grid)
Part D  Lemma P267 in the wide sectors: g_i against its expansion for sigma up to 14; the sizes of g_i for sigma < 0 and of g_1 for |sigma| >= 1
Part E  Theorem 230: t log|O(e^(-t + i theta))| on the circle at t = 0.01, outside the sectors
Usage: python3 circle.py        (about 1 minute; mpmath, numpy)
"""
import sys, time
from fractions import Fraction
import numpy as np
from mpmath import mp, mpf, mpc, pi, sqrt, exp, log, polylog, clsin, nstr
T0 = time.time(); ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name + (("   " + extra) if extra else "")); sys.stdout.flush()
V = float(clsin(2, pi/3)); LAM = 224**0.5; lam = 15**0.5

print("A. Lemma P265")
def S(t, beta):
    m = np.arange(1, int(80/t) + 1, dtype=float)
    return float(np.sum(np.exp(-m*t/2)/(m*np.abs(1 - np.exp(-2*m*t + 1j*m*beta)))))
worst = -1e9; cnt = 0
rng = np.random.default_rng(7)
for t in (0.01, 0.0025, 0.0009):
    N = int(t**-0.5)
    betas = list(rng.uniform(0, 2*np.pi, 150)) + [2*np.pi*h/k + d*t for k in (1, 2, 3, 4, 5) for h in range(k) for d in (0.0, 0.7, 3.0, 9.0, 25.0, -4.0)]
    for beta in betas:
        s = S(t, beta); al = beta/(2*np.pi)
        for k in range(1, N + 1):
            h = round(al*k)
            if np.gcd(h, k) != 1 and not (k == 1): continue
            if abs(al - h/k) > 1/(k*N): continue
            b0 = beta - 2*np.pi*h/k
            excess = (s - np.pi**2/(6*k*k*abs(2*t - 1j*b0)))/(t**-0.5*np.log(1/t))
            worst = max(worst, excess); cnt += 1
report("S(t, beta) <= pi^2/(6 k^2 |2t - i beta_0|) + C t^(-1/2) log(1/t) for %d admissible triples (t, beta, h/k), t = 0.01, 0.0025, 0.0009" % cnt, worst < 3, "largest (S - main term)/(t^(-1/2) log(1/t)) = %.3f" % worst)

print("B. Lemma P266")
def Cl2(x):                       # Clausen function, vectorised, by the series with an Euler-Maclaurin tail (accuracy 1e-10)
    x = np.mod(x + np.pi, 2*np.pi) - np.pi; ax = np.abs(x); out = np.zeros_like(ax)
    small = ax < 1e-12
    a = np.where(small, 1.0, ax)
    # Cl2(x) = x - x log|x| + sum_{n>=1} |B_2n| x^(2n+1)/(2n (2n+1)!)  for |x| < 2 pi; use it for |x| <= pi
    Bn = [1/6, 1/30, 1/42, 1/30, 5/66, 691/2730, 7/6, 3617/510, 43867/798, 174611/330, 854513/138, 236364091/2730]
    val = a - a*np.log(a)
    from math import factorial
    for n, B in enumerate(Bn, 1): val = val + B*a**(2*n + 1)/(2*n*factorial(2*n + 1))
    return np.where(small, 0.0, np.sign(x)*val)
mp.dps = 20
chk = max(abs(float(clsin(2, mpf(x))) - float(Cl2(np.array([x]))[0])) for x in (0.3, 1.0, 2.0, 3.1, -2.5, 4.0, 7.0))
def RePhii(u):
    x = np.mod(u + np.pi/2, 2*np.pi)
    return -u*u/2 + (np.pi**2/6 - x*(2*np.pi - x)/4)/2
u = np.linspace(-14, 14, 56001); ss = np.linspace(0, 60, 1201)
re_i = RePhii(u); im_i = Cl2(u + np.pi/2)/2
mx = max(float(np.max(re_i - s*im_i))/(1 + s*s) for s in ss)
report("the Clausen function of the script (7 points, %.1e) and max over the grid of (Re Phi_i - s Im Phi_i)/(1 + s^2), 0 <= s <= 60" % chk, chk < 1e-9 and mx <= 0.035, "largest value %.5f (bound 0.035)" % mx)
s = np.linspace(0.01, 200, 400001)
i1 = np.max((np.pi/6*s*np.exp(-3*np.pi/(2*s)) - np.pi**2/24)/(1 + s*s))
i2 = np.max(np.minimum(np.where(0.5*np.log(2)*s > np.pi/2, (0.5*np.log(2)*s - np.pi/2)**2/1.5, 0) - np.pi**2/6, s*V/2 - np.pi**2/6)/(1 + s*s))
i3 = np.max((s*V/2 - 3/8*(7*np.pi/3)**2)/(1 + s*s))
report("the three bounds of the proof, divided by 1 + s^2, on 0 < s <= 200", max(i1, i2, i3) <= 0.035, "largest values %.5f, %.5f, %.5f" % (i1, i2, i3))

print("C. Lemma P267 (c)")
def RePhi1(u):
    x = np.mod(u, 2*np.pi)
    return -u*u/2 + (np.pi**2/6 - x*(2*np.pi - x)/4)/2
re_1 = RePhi1(u); im_1 = Cl2(u)/2
okC = True; mxc = -1
for s in np.linspace(-60, 60, 2401):
    if abs(s) < 1e-9: continue
    lhs = float(np.max(re_1 - s*im_1)); rhs = np.pi**2/12 + np.pi/6*abs(s)*np.exp(-np.pi/(2*abs(s)))
    okC &= lhs <= rhs + 1e-9; mxc = max(mxc, lhs/rhs)
report("Re Phi_1 - s Im Phi_1 <= pi^2/12 + (pi/6)|s| e^(-pi/(2|s|)) on the grid, |s| <= 60", okC, "largest quotient %.4f" % mxc)

print("D. the wide sectors")
I = mpc(0, 1)
def G(c, xi, tau):
    Q = exp(-2*tau); tot = mpc(0); poch = mpc(1); m = 0; tol = mpf(10)**(-mp.dps + 8)
    while True:
        term = c**m*exp(-tau*m*(m + 1)/2)/poch; tot += term
        if m > 10 and abs(term) < tol*max(abs(tot), 1): break
        m += 1; poch *= 1 - (xi*Q)**m
    return tot
mp.dps = 130
Vm = clsin(2, pi/3); b1 = -17*sqrt(3)*I/216
rows = []; okD = True
for sg in (6, 10, 14):
    for t in (mpf('0.004'), mpf('0.002')):
        tau = t*(1 + I*sg); val = G(I, 1, tau)*exp(-I*Vm/(2*tau))/sqrt(2/sqrt(3))
        r0 = abs(val - 1)/abs(tau); r1 = abs(val - 1 - b1*tau)/abs(tau)**2
        rows.append("sigma = %d, t = %s: |g/lead - 1|/|tau| = %s, |g/lead - 1 - beta_1 tau|/|tau|^2 = %s" % (sg, t, nstr(r0, 3), nstr(r1, 3)))
        okD &= r0 < 0.3 and r1 < 0.6
report("g_i(tau) e^(-iV/(2 tau)) (2/sqrt3)^(-1/2) = 1 + beta_1 tau + O(tau^2) at sigma = 6, 10, 14", okD, "; ".join(rows[1::2]) + "   [%.0f s]" % (time.time() - T0))
mx = mpf(-100); rows = []
for sg in (-0.5, -2, -5, -8, -11, -14):
    v = max(log(abs(G(I, 1, t*(1 + I*sg))))*t for t in (mpf('0.004'), mpf('0.002'))); mx = max(mx, v); rows.append("%s: %s" % (sg, nstr(v, 3)))
report("t log|g_i(tau)| for sigma < 0 (bound 0.035 + lower order)", mx < 0.035 + 0.02, ", ".join(rows))
okb = True; rows = []
for sg in (1, 2, 4, 8, 12, 15):
    v = max(log(abs(G(1, 1, t*(1 + I*sg))))*t for t in (mpf('0.004'), mpf('0.002')))
    bs = (float(pi)**2/12 + float(pi)/6*sg*np.exp(-np.pi/(2*sg)))/(1 + sg*sg); tr = float(pi)**2/20/(1 + sg*sg)
    okb &= v < bs + 0.02; rows.append("%d: %s (b = %.4f, pi^2/(20(1+sigma^2)) = %.4f)" % (sg, nstr(v, 3), bs, tr))
report("t log|g_1(tau)| for sigma >= 1 against b(sigma)", okb, ", ".join(rows))
mx4 = max(log(abs(G(exp(I*pi/4), -1, t*(1 + I*sg))))*t for sg in (-1, -3) for t in (mpf('0.004'), mpf('0.002')))
report("order 4: t log|G_z(tau)| for sigma = -1, -3 (bound 0.035/4 = 0.00875 + lower order)", mx4 < 0.00875 + 0.02, "largest %s   [%.0f s]" % (nstr(mx4, 3), time.time() - T0))

print("E. Theorem 230 on the circle, t = 0.01")
mp.dps = 60
def O(q):
    tot = mpc(0); poch = mpc(1); m = 0
    while True:
        term = q**(m*(m + 1)//2)/poch; tot += term
        if m > 10 and abs(term) < mpf(10)**(-45)*max(abs(tot), 1): break
        m += 1; poch *= 1 - q**(2*m)
    return tot
t = mpf('0.01'); tf = 0.01
best = (-1, None); prof = {}
for n in range(0, 786):
    th = 0.004*n
    if th < LAM*tf or th > np.pi - LAM*tf or abs(th - np.pi/2) < lam*tf: continue
    v = float(log(abs(O(exp(-t + I*th))))*t)
    if v > best[0]: best = (v, th)
    for name, th0 in (("2 pi/3", 2*np.pi/3), ("pi/3", np.pi/3), ("pi/4", np.pi/4), ("2 pi/5", 2*np.pi/5)):
        if abs(th - th0) < 0.0021: prof[name] = v
report("outside the sectors (theta >= 0.15 from 0 and pi, >= 0.039 from pi/2): largest t log|O| on 4 mrad steps", best[0] < np.pi**2/180 + 0.03, "%.4f at theta = %.3f (2 pi/3 = %.3f); pi^2/180 = %.4f; near 2pi/3, pi/3, pi/4, 2pi/5: %s   [%.0f s]" % (best[0], best[1], 2*np.pi/3, np.pi**2/180, ", ".join("%.4f" % prof[k] for k in ("2 pi/3", "pi/3", "pi/4", "2 pi/5")), time.time() - T0))
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", all(ALL))
