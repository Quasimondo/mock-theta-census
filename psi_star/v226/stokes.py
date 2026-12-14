#!/usr/bin/env python3
"""
Addendum v226: the dual factor at q = -1, for the two functions G(i; q) and G(-i; q) separately (numerical).

  G(s; q) = sum_m s^m q^{m(m+1)/2}/(q^2; q^2)_m,  q = e^{-tau},  p = e^{-pi^2/tau},  O(-q) = ((1+i) G(i; q) + (1-i) G(-i; q))/2
  S_+(tau) = (2/sqrt 3)^{1/2} e^{iV/(2 tau)} sum_{j < J*} beta_j tau^j   (cut at the smallest term), V = Cl_2(pi/3)
  e_1(p), o_1(p): the parts with even and odd n of G(i; p) = sum_n i^n p^{n(n+1)/2}/(p^2; p^2)_n   (e_1 + i o_1 = O(-p))

On rays arg tau = theta close to pi/2 (|p| from 1e-4 to 4e-2, |tau| = 1/40, 1/50, 1/60) the script computes
  F_i = G(i; q)/S_+,   F_-i = G(-i; q)/S_+
and compares them with e_1(p) and -o_1(p).  The relative error of S_+ is about e^{-V/|tau|} (1.5e-19, 5e-24, 2e-28), which is
also the relative size of the other exponential.
Usage: python3 stokes.py      (about 3 minutes; python-flint, numpy; the engine of psi_star/v214 for the beta_j)
"""
import sys, os, time, math
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "v214")); sys.path.insert(0, os.path.join(HERE, "..", "v45"))
from flint import acb, arb, ctx
from large_orders import engine
T0 = time.time(); ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name + (("   " + extra) if extra else "")); sys.stdout.flush()

NB = 72
co = engine(-1, NB)
print("beta_j, j <= %d (exact)   [%.0f s]" % (NB, time.time() - T0)); sys.stdout.flush()

def Gsum(s, tau, nmax):
    Q = (-2*tau).exp(); tot = acb(0); poch = acb(1); Qm = acb(1); sm = acb(1)
    for m in range(nmax):
        tot += sm*(-tau*(m*(m + 1)//2)).exp()/poch
        Qm *= Q; poch *= 1 - Qm; sm *= s
    return tot
def parts(p, I, N=60):
    """e_1(p), o_1(p): sum over even / odd n of i^n p^{n(n+1)/2}/(p^2; p^2)_n"""
    e1 = acb(0); o1 = acb(0); poch = acb(1); n = 0
    while n*(n + 1)//2 <= N:
        term = I**n*p**(n*(n + 1)//2)/poch
        if n % 2 == 0: e1 += term
        else: o1 += term
        n += 1; poch *= 1 - p**(2*n)
    return e1, o1
cf = lambda z: complex(float(z.real.mid()), float(z.imag.mid()))

rows = []; okA = True
print("   1/|tau|  theta     |p|       J*  rel. size of the last term   |F_i - e_1(p)|   |F_-i + o_1(p)|   |F_i - 1|   |F_-i|")
for inv in (40, 50, 60):
    for lp in (-9.2, -8.1, -6.9, -5.8, -4.6, -3.9, -3.2):
        at = 1.0/inv; cth = -lp*at/math.pi**2; th = math.acos(cth); t = at*cth
        ctx.prec = int((math.pi**2/(12*t)/math.log(10) + 90)*3.33) + 64
        PI = arb.pi(); I = acb(0, 1); V = (I*PI/3).exp().polylog(2).imag
        y0 = acb(arb(-1)/2, -arb(3).sqrt()/2)
        tau = acb(arb(at))*(I*arb(th)).exp()
        nmax = int(math.sqrt(2*(2*math.pi**2/(12*t) + 250)/t)) + 50
        gi = Gsum(I, tau, nmax); gmi = Gsum(-I, tau, nmax)
        part = acb(0); last = None; tw = acb(1); J = 0
        for j, (u, v) in enumerate(co):
            term = (acb(arb(u.numerator)/u.denominator) + acb(arb(v.numerator)/v.denominator)*y0)*(acb(2)**j)*tw
            if last is not None and j > 5 and float(abs(term).mid()) > float(abs(last).mid()): break
            part += term; last = term; tw *= tau; J = j + 1
        Sp = (2/arb(3).sqrt()).sqrt()*(I*V/(2*tau)).exp()*part
        p = (-PI*PI/tau).exp(); e1, o1 = parts(p, I)
        Fi = gi/Sp; Fm = gmi/Sp
        trunc = float(abs(last).mid())/float(abs(part).mid())
        r1 = float(abs(Fi - e1).upper()); r2 = float(abs(Fm + o1).upper())
        rows.append((cf(p), cf(Fi), cf(Fm), trunc, r1, r2))
        okA &= J < NB and r1 < 100*trunc and r2 < 100*trunc and float(abs(Fi).rad()) < 1e-40
        print("   %4d   %.5f  %.2e  %3d   %.1e                    %.1e          %.1e           %.1e     %.1e"
              % (inv, th, abs(cf(p)), J, trunc, r1, r2, abs(cf(Fi) - 1), abs(cf(Fm)))); sys.stdout.flush()
report("A: at 21 points: |F_i - e_1(p)| and |F_-i + o_1(p)| are below 100 times the relative size of the last term of the series (largest ratios %.1f and %.1f)"
       % (max(r[4]/r[3] for r in rows), max(r[5]/r[3] for r in rows)), okA, "[%.0f s]" % (time.time() - T0))

# B: a fit of the coefficients, without the candidates
P = np.array([r[0] for r in rows]); K = 7
A = np.array([[z**k/abs(z) for k in range(1, K + 1)] for z in P])
d1 = np.linalg.lstsq(A, (np.array([r[1] for r in rows]) - 1)/abs(P), rcond=None)[0]
d2 = np.linalg.lstsq(A, np.array([r[2] for r in rows])/abs(P), rcond=None)[0]
t1 = [0, 0, -1, 0, -1, 0, -2]; t2 = [-1j, 0, -1j, 0, -1j, 1j, -1j]
fm = lambda d: ", ".join("%.4f%+.4fi" % (z.real, z.imag) for z in d)
report("B: least-squares fit of the coefficients of p^1..p^7 (double precision): F_i - 1: %s (e_1 - 1: 0, 0, -1, 0, -1, 0, -2); F_-i: %s (-o_1: -i, 0, -i, 0, -i, i, -i)" % (fm(d1), fm(d2)),
       max(abs(d1[k] - t1[k]) for k in range(6)) < 2e-3 and max(abs(d2[k] - t2[k]) for k in range(6)) < 2e-3 and abs(d1[6] - t1[6]) < 0.05 and abs(d2[6] - t2[6]) < 0.05)

# C: the other candidates do not fit: the full O(-p) on G(i; q), and the parts of G(ip; p)
ctx.prec = 200
I = acb(0, 1)
def cand(pz):
    p = acb(pz.real, pz.imag); e1, o1 = parts(p, I)
    e2 = acb(0); o2 = acb(0); poch = acb(1); n = 0
    while n*(n + 3)//2 <= 60:
        term = I**n*p**(n*(n + 3)//2)/poch
        if n % 2 == 0: e2 += term
        else: o2 += term
        n += 1; poch *= 1 - p**(2*n)
    return cf(e1 + I*o1), cf(e2), cf(o2)
big = [r for r in rows if abs(r[0]) > 0.03]
dev = [(abs(r[1] - cand(r[0])[0]), abs(r[1] - cand(r[0])[1]), abs(r[2] + cand(r[0])[2])) for r in big]
report("C: at the three points with |p| = 0.04: |F_i - O(-p)| >= %.1e, |F_i - e_2(p)| >= %.1e, |F_-i + o_2(p)| >= %.1e (the three other candidates are excluded)"
       % (min(d[0] for d in dev), min(d[1] for d in dev), min(d[2] for d in dev)), min(min(d) for d in dev) > 1e-5)
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", all(ALL))
