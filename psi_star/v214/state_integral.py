#!/usr/bin/env python3
"""
Addendum v214, section 5: a test of what the theorem of Fantini and Wheeler (arXiv:2410.20973) would say for the series at q = 1.

J_k(w) = e^(pi i u_k^2/2) I(u_k)/c, u_k = b/2 + k/(2b), b^2 = x = i w/pi, the state integrals of Proposition J of v43 (q = e^(-w)),
    I(u) = int_L e^(-pi i y^2 + 2 pi u y)/Phi_b(y) dy,   Phi_b Faddeev's function.
They are analytic for x outside the negative real axis, that is for -3 pi/2 < arg w < pi/2.  Here they are computed by the trapezoidal
rule on lines y0 + e^(-i delta) R in double precision, with the product formula for Phi_b on either side of Im x = 0, and compared with
    T_0(w) = c0 e^(pi^2/(20 w)) sum_{j<J} alpha_j w^j,      T_2(w) = c0 e^(-pi^2/(20 w)) sum_{j<J} alpha_j (-w)^j,
cut at the smallest term.  A value is accepted if at least three lines pass the tests (ends negligible, no cancellation beyond 10^4)
and agree to 10^-9 or better; the number of lines and their spread are printed.
Part A  J_0 against T_0 and J_2 against T_2 on |w| = 0.2 for arg w from 0.5 to -4.3 (through Re w < 0 and the negative real axis).
Part B  beyond arg w = -pi: (J_0 - T_0)/(c0 e^((pi^2/20 + 2 pi^2/5)/w) sum alpha_j (-w)^j): the term switched on at the Stokes ray.
        For arg w > 0: (J_2 - T_2)/(c0 e^((-pi^2/20 - 2 pi^2/5)/w) sum alpha_j w^j).
Usage: python3 state_integral.py        (about 1 minute; numpy, python-flint, mpmath; imports large_orders.py)
"""
import sys, os, time
import numpy as np
from mpmath import mp, mpf, sqrt as msqrt
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import large_orders
T0 = time.time(); ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name + (("   " + extra) if extra else "")); sys.stdout.flush()

NO = 26
mp.dps = 30
co = large_orders.engine(1, NO)
y = (msqrt(5) - 1)/2
al = np.array([float((mpf(u.numerator)/u.denominator + (mpf(v.numerator)/v.denominator)*y)*mpf(2)**j) for j, (u, v) in enumerate(co)])
c0 = (2/5**0.5)**0.5; A0 = np.pi**2/20; S = 2*np.pi**2/5

def logpoch(a0, q, X):
    n = int(np.ceil(-42/np.log(abs(q)))) + 5
    tot = np.zeros_like(X); f = a0*X
    for k in range(n):
        tot += np.log1p(-f); f = f*q
    return tot
def logPhi(yv, x):
    b = np.sqrt(x)
    if x.imag > 0:
        return logpoch(-np.exp(1j*np.pi*x), np.exp(2j*np.pi*x), np.exp(2*np.pi*b*yv)) - logpoch(-np.exp(-1j*np.pi/x), np.exp(-2j*np.pi/x), np.exp(2*np.pi*yv/b))
    return logpoch(-np.exp(1j*np.pi/x), np.exp(2j*np.pi/x), np.exp(2*np.pi*yv/b)) - logpoch(-np.exp(-1j*np.pi*x), np.exp(-2j*np.pi*x), np.exp(2*np.pi*b*yv))
def Jline(k, w, delta, y0, L=14.0, h=0.004):
    x = 1j*w/np.pi; b = np.sqrt(x); u = b/2 + k/(2*b)
    s = np.arange(-L, L + h/2, h); e = np.exp(-1j*delta); yv = y0 + s*e
    with np.errstate(all='ignore'):
        val = np.exp(-1j*np.pi*yv*yv + 2*np.pi*u*yv - logPhi(yv, x))
    if not np.all(np.isfinite(val)): return None
    integral = val.sum()*h*e
    if abs(integral) == 0: return None
    edge = (abs(val[:50]).max() + abs(val[-50:]).max())/abs(val).max()
    canc = abs(val).sum()*h/abs(integral)
    if edge > 1e-14 or canc > 1e4: return None
    c = np.exp(-1j*np.pi/4)/2**0.5*np.exp(2j*np.pi*x*(-1/24))*np.exp(-1j*np.pi/x/12)
    return np.exp(1j*np.pi*u*u/2)*integral/c
LINES = [(d, y0) for d in (0.15, 0.25, 0.4, 0.6, 0.8) for y0 in (0, 0.4, -0.4, 0.4j, -0.4j, 1.0, -1.0, 2.0, -2.0, 1 + 1j, -1 - 1j, 3.0, -3.0)]
def J(k, w):
    beta = np.angle(np.sqrt(1j*w/np.pi))
    vals = []
    for d, y0 in LINES:
        if abs(beta) >= np.pi/2 - d - 0.03: continue
        v = Jline(k, w, d, y0)
        if v is not None: vals.append(v)
    if len(vals) < 3: return None, 0, len(vals)
    vals = np.array(vals); med = np.median(vals.real) + 1j*np.median(vals.imag)
    for tol in (1e-11, 1e-10, 1e-9):                 # the tightest cluster around the median with at least three lines
        good = vals[abs(vals - med) < tol*abs(med)]
        if len(good) >= 3: return good.mean(), abs(good - good.mean()).max()/abs(good.mean()), len(good)
    return None, 0, len(vals)
def trunc(w, sign=1):
    terms = al*(sign*w)**np.arange(len(al))
    jm = 3 + int(np.argmin(abs(terms[3:])))
    return terms[:jm].sum(), abs(terms[jm]), jm

r = 0.2
print("A. the state integrals against the series on |w| = %.1f" % r)
print("   arg w | smallest term | lines, spread | |J_0/T_0 - 1| | 2 e^(S cos(arg w)/|w|) | lines, spread | |J_2/T_2 - 1| | 2 e^(-S cos(arg w)/|w|)        (S = 2 pi^2/5)")
thetas = [1.0, 0.8, 0.5, 0.25, -0.25, -0.5, -1.0, -1.3, -1.9, -2.3, -2.7, -3.0, -np.pi, -3.3, -3.6, -3.9, -4.1, -4.3]
res = {}
for th in thetas:
    w = r*np.exp(1j*th)
    s0, e0, j0 = trunc(w); s2, e2, j2 = trunc(w, -1)
    v0, sp0, n0 = J(0, w); v2, sp2, n2 = J(2, w)
    d0 = None if v0 is None else v0/(c0*np.exp(A0/w)) - s0
    d2 = None if v2 is None else v2/(c0*np.exp(-A0/w)) - s2
    res[th] = (w, d0, d2, e0, s0, s2)
    f = lambda v: "   n/a   " if v is None else "%9.2e" % abs(v)
    print("   %6.3f |   %.1e   | %2d, %.0e | %s | %.1e | %2d, %.0e | %s | %.1e   [%.0f s]" % (th, e0, n0, sp0, f(None if d0 is None else d0/s0), 2*np.exp(S*np.cos(th)/r),
          n2, sp2, f(None if d2 is None else d2/s2), 2*np.exp(-S*np.cos(th)/r), time.time() - T0), flush=True)
ok1 = all(res[th][1] is not None and abs(res[th][1]) < 3*res[th][3] for th in thetas if th >= -2.3)
report("J_0 = T_0 up to 3 times the smallest term for 1.0 >= arg w >= -2.3 (into Re w < 0)", ok1)
ok1b = all(res[th][1] is not None and abs(res[th][1]) < 3*res[th][3] + 2.2*np.exp(S*np.cos(th)/r) for th in thetas)
report("J_0 = T_0 up to that and 2.2 e^(S cos(arg w)/|w|) for all 18 directions, down to arg w = -4.3", ok1b)
ok2 = all(res[th][2] is not None and abs(res[th][2]) < 3*res[th][3] for th in thetas if th <= -0.25 and res[th][2] is not None) and sum(res[th][2] is not None for th in thetas if th <= -0.25) >= 8
report("J_2 = T_2 up to 3 times the smallest term for -0.25 >= arg w >= -4.3 where it could be computed", ok2)

print("B. the terms beyond the Stokes rays")
okB = True
for th in (-np.pi, -3.3, -3.6, -3.9, -4.1, -4.3):
    w, d0 = res[th][0], res[th][1]
    if d0 is None: continue
    ratio = d0/(np.exp(S/w)*res[th][5])
    print("   arg w = %6.3f: (J_0 - T_0)/(partner term) = %+.5f %+.5f i     (accuracy about %.0e)" % (th, ratio.real, ratio.imag, res[th][3]/abs(np.exp(S/w)*res[th][5])))
    if th < -3.8: okB &= abs(ratio - 2j) < 0.005
for th in (1.0, 0.8, 0.5, 0.25):
    w, d2 = res[th][0], res[th][2]
    if d2 is None: continue
    if th > 0.7: okB &= abs(d2/(np.exp(-S/w)*res[th][4]) + 2j) < 0.005
    ratio = d2/(np.exp(-S/w)*res[th][4])
    print("   arg w = %6.3f: (J_2 - T_2)/(partner term) = %+.5f %+.5f i     (accuracy about %.0e)" % (th, ratio.real, ratio.imag, res[th][3]/abs(np.exp(-S/w)*res[th][4])))
report("J_0 - T_0 = 2i times the partner term for arg w <= -3.9, and J_2 - T_2 = -2i times its partner term for arg w >= 0.8 (to 0.005)", okB)
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", all(ALL))
