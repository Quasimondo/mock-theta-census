#!/usr/bin/env python3
"""
Addendum v220: the series P and v_1 on the circle by their partial products (Lemmas P274 to P276), and
-2 p(n) = C_J(n) + O(e^{0.4999 sqrt n}) (Theorem 233).

  P(q) = sum_{m>=1} (-1)^{m-1} q^{2m^2}/(-q; q^2)_{2m},   v_1(q) = sum_{m>=0} q^{m(m+1)/2}/(-q^2; q^2)_m,
  E^+(Y; sigma) = -Y^2/8 - (1/2) Re[(Li_2(-e^{-Y tau_1}) + pi^2/12)/tau_1],
  E^-(Y; sigma) = -Y^2/8 + (1/2) Re[(pi^2/6 - Li_2(e^{-Y tau_1}))/tau_1],     tau_1 = 1 + i sigma.

Part A (numerical): Lemma P274, the partial products against the dilogarithm formula
Part B (certified: python-flint balls on a grid, with the Lipschitz bounds of the addendum): Lemma P275 (a), (b)
Part C (numerical): t log|P| and t log|v_1| near roots of unity and on the circle
Part D: the thresholds of Lemma P276 and the exponents of Theorem 233 (arithmetic)
Usage: python3 pbound.py      (about 2 minutes; python-flint, numpy, mpmath)
"""
import sys, math, time
import numpy as np
from flint import acb, arb, ctx
from mpmath import mp, mpf, mpc, polylog, pi, exp, log, nstr

T0 = time.time(); ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name + (("   " + extra) if extra else "")); sys.stdout.flush()

# ------------------------------------------------------------------ Part A
print("A. Lemma P274 (numerical)")
mp.dps = 30
def order2(h, k): return k                               # zeta = e^{i pi h/k}, (h, k) = 1: zeta^2 has the order k
rows = []; okA = True; worst = 0
for (h, k) in ((0, 1), (1, 1), (1, 2), (1, 3), (2, 3), (1, 4), (1, 5), (2, 5)):
    zeta = exp(mpc(0, 1)*pi*h/k); nu = k; eps = (-1)**nu*int(round(float((zeta**nu).real)))
    for t in (mpf('0.004'), mpf('0.001')):
        for s in (0, 3, -12, 30):
            tau = t*(1 + mpc(0, 1)*s); q = zeta*exp(-tau); acc = mpf(0); k2 = 0
            for M in (int(0.05/t), int(0.3/t), int(1/t), int(3/t)):
                while k2 < M: acc -= log(abs(1 + q**(2*k2 + 1))); k2 += 1
                form = ((polylog(2, eps) - polylog(2, eps*exp(-2*nu*M*tau)))/(2*nu*nu*tau)).real
                d = abs(acc - form)/log(2/t); worst = max(worst, d)
    rows.append("zeta = e^{%d pi i/%d} (nu = %d, eps = %+d)" % (h, k, nu, eps))
okA = worst < 3
report("(a): |-sum_{k<M} log|1 + q^(2k+1)| - Re[(Li_2(eps) - Li_2(eps e^{-2 nu M tau}))/(2 nu^2 tau)]| / log(2/t), largest value %s over %s; t = 0.004, 0.001; sigma = 0, 3, -12, 30; M t = 0.05, 0.3, 1, 3"
       % (nstr(worst, 3), "; ".join(rows)), okA, "[%.0f s]" % (time.time() - T0))
worst = 0
for t in (mpf('0.004'), mpf('0.001')):
    for s in (0, 3, -12, 30):
        tau = t*(1 + mpc(0, 1)*s); q = exp(-tau); acc = mpf(0); k2 = 0
        for M in (int(0.05/t), int(0.3/t), int(1/t), int(3/t)):
            while k2 < M: k2 += 1; acc -= log(abs(1 + q**(2*k2)))
            form = ((-pi*pi/12 - polylog(2, -exp(-2*M*tau)))/(2*tau)).real
            worst = max(worst, abs(acc - form)/log(2/t))
report("(b): the same for -sum_{k<=M} log|1 + q^(2k)|, q = e^{-tau}: largest value %s" % nstr(worst, 3), worst < 3)

# ------------------------------------------------------------------ Part B
print("B. Lemma P275 (certified)")
ctx.prec = 64
PI2 = arb.pi()**2
def Eplus(Y, s):
    t1 = acb(1, s); return -Y*Y/8 - (((-(-t1*Y).exp()).polylog(2) + PI2/12)/t1).real/2
def Eminus(Y, s):
    t1 = acb(1, s); return -Y*Y/8 + ((PI2/6 - ((-t1*Y).exp()).polylog(2))/t1).real/2
RAT = 1.015; Ys = [0.01]
while Ys[-1] < 2.6: Ys.append(Ys[-1]*RAT)
HS = 0.02; NS = 1500
def slackY(k):                                           # sup |dE/dY| on the cell, times its length
    a, b = Ys[k], Ys[k + 1]
    return (b/4 + 0.5*max(math.log(2), -math.log(1 - math.exp(-a))))*(b - a)
mxp, mxm = -1e9, -1e9; argp = argm = None
for j in range(NS):
    s = j*HS; sa = arb(j)/50
    for k in range(len(Ys) - 1):
        Ya = arb(Ys[k]); sl = slackY(k) + Ys[k + 1]/2*HS
        v = float(Eplus(Ya, sa).upper()) + sl
        if v > mxp: mxp, argp = v, (s, Ys[k], v - sl)
        if s >= 10 - 1e-9:
            v = float(Eminus(Ya, sa).upper()) + sl
            if v > mxm: mxm, argm = v, (s, Ys[k], v - sl)
small = 0.5*0.01*(1 + math.log(100) + 0.01)             # Y <= 0.01: E <= (1/2) int_0^Y -log(1 - e^{-x}) dx
top = -Ys[-1]**2/8 + math.pi**2/12
report("E^+ <= 0.03 for 0 <= sigma <= 30 and E^- <= 0.058 for 10 <= sigma <= 30: %d x %d cells (sigma step 0.02, Y from 0.01 to %.3f in steps of 1.5 per cent); largest cell bound for E^+: %.5f "
       "(cell at sigma = %.2f, Y = %.4f, value %.5f); for E^-: %.5f (sigma = %.2f, Y = %.4f, value %.5f); for Y <= 0.01 both are at most %.4f; for Y >= %.3f at most %.3f"
       % (NS, len(Ys) - 1, Ys[-1], mxp, argp[0], argp[1], argp[2], mxm, argm[0], argm[1], argm[2], small, Ys[-1], top),
       mxp <= 0.03 and mxm <= 0.058 and small <= 0.03 and top < 0, "[%.0f s]" % (time.time() - T0))
phi = (1 + 5**0.5)/2; Ystar = 2*math.log(phi)
mp.dps = 30
e0 = -mpf(Ystar)**2/8 + (pi*pi/6 - polylog(2, exp(-mpf(Ystar))))/2
report("(c): the maximum of E^-(Y; 0) is at Y = 2 log(golden ratio) = %.6f, with the value %s = pi^2/20 = %s" % (Ystar, nstr(e0, 15), nstr(pi*pi/20, 15)), abs(e0 - pi*pi/20) < mpf(10)**(-12))

# ------------------------------------------------------------------ Part C
print("C. the sizes (numerical)")
def logP(q, mmax):
    k = np.arange(0, 2*mmax); cs = np.cumsum(np.log(1 + q**(2*k + 1)))
    m = np.arange(1, mmax + 1); lt = 2*m*m*np.log(q) - cs[2*m - 1]
    mx = lt.real.max(); return mx + np.log(abs(np.sum((-1.0)**(m - 1)*np.exp(lt - mx))))
def logv1(q, mmax):
    k = np.arange(1, mmax + 1); cs = np.concatenate([[0], np.cumsum(np.log(1 + q**(2*k)))])
    m = np.arange(0, mmax + 1); lt = m*(m + 1)/2*np.log(q) - cs
    mx = lt.real.max(); return mx + np.log(abs(np.sum(np.exp(lt - mx))))
V = 1.0149416064096536; X0 = 4*V/65
t = 0.002; mm = int(6/t); rows = []; okC = True
for name, zeta, sigs, bound in (("-1", -1, (10, 12, 15, 20, 30), 0.058), ("1", 1, (0, 10, 30), 0.03), ("i", 1j, (0, 3, 8), 0.0075), ("e^{pi i/3}", np.exp(1j*np.pi/3), (0, 1, 3.5), 0.0549),
                                ("e^{2 pi i/3}", np.exp(2j*np.pi/3), (0, 1), 0.0034), ("e^{pi i/4}", np.exp(1j*np.pi/4), (0, 2), 0.0019), ("e^{pi i/5}", np.exp(1j*np.pi/5), (0, 1), 0.0198)):
    out = []
    for s in sigs:
        v = t*logP(zeta*np.exp(-t*(1 + 1j*s)), mm); out.append("%g: %.4f" % (s, v)); okC &= v < bound + 0.012
    rows.append("near %s (bound %.4f): %s" % (name, bound, ", ".join(out)))
out = []
for s in (0, 5, 10, 30):
    v = t*logv1(np.exp(-t*(1 + 1j*s)), mm); out.append("%g: %.4f" % (s, v)); okC &= v < 0.03
report("t log|P(zeta e^{-tau})| at t = 0.002 for some sigma", okC, "; ".join(rows) + "; t log|v_1(e^{-tau})|: " + ", ".join(out))
t = 0.004; mm = int(6/t); th = np.arange(0, np.pi - 10*t, 0.0005)
vals = np.array([t*logP(np.exp(-t + 1j*x), mm) for x in th]); kk = int(vals.argmax())
report("scan at t = 0.004, 0 <= theta <= pi - 10t in steps of 0.0005: largest t log|P| = %.4f at theta = pi - %.2f t (needed: below 4V/65 = %.5f)" % (vals[kk], (np.pi - th[kk])/t, X0), vals[kk] < X0,
       "[%.0f s]" % (time.time() - T0))

# ------------------------------------------------------------------ Part D
print("D. thresholds and exponents")
cr = lambda k, s: math.pi**2/(6*k*k*math.sqrt(1 + s*s))
xs = V/16 + 4*V/65
vals_ = {"crude, k = 1, sigma = 30": cr(1, 30), "crude, k >= 6": cr(6, 0), "crude, k = 2, sigma = 30": cr(2, 30), "sharp, k = 1 at q = 1 and k even": 0.03, "sharp, q = -1, 10 <= sigma <= 30": 0.058,
         "sharp, k = 3 or 5 (pi^2/180)": math.pi**2/180}
mxv = max(vals_.values())
report("the bounds for P outside the sector of the width 10 at q = -1 (exponents in units 1/t): " + "; ".join("%s: %.4f" % kv for kv in vals_.items()) +
       "; largest %.4f < 4V/65 = %.5f; exponents of Theorem 233: V/16 + 0.058 = %.5f, V/16 + 0.03 = %.5f, x* = V/16 + 4V/65 = %.6f, V/8 = %.5f" % (mxv, X0, V/16 + 0.058, V/16 + 0.03, xs, V/8),
       mxv <= 0.058 + 1e-12 and V/16 + 0.058 < xs)
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", all(ALL))
