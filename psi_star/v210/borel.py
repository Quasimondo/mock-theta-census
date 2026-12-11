#!/usr/bin/env python3
"""
Addendum v210: the arc integral M*(n) of the odd-even partitions replaced by the Bessel series (Lemmas P238 to P243, Theorem 221).

  O(q) = sum q^{m(m+1)/2}/(q^2;q^2)_m,  g_1(tau) = O(e^{-tau}),  Q = e^{-2 tau},  tau = t(1 + i sigma),
  Phi(u) = -u^2/2 + Li_2(e^{iu})/2,  u_0 = i log phi,  Phi(u_0) = A0 = pi^2/20,  f(u) = A0 - Phi(u),  V = Cl_2(pi/3).

Part A  Lemma P238: log 1/(z;Q)_inf = Li_2(z)/(2 tau) - log(1-z)/2 + int_0^inf e^{-s/tau} rho(z,s) ds        (mpmath)
Part B  Lemma P242: g_1 sqrt(2 pi tau) e^{-tau/8} e^{-A0/tau} against the integrals over the piece of the thimble
        (r <= sigma_1, r + s <= sigma_1), at six tau; the difference is below e^{-sigma_1 Re(1/tau)}              (numpy, mpmath)
Part C  the certified inequalities of Lemmas P240 and P241 (ball arithmetic of python-flint at grid points,
        and Lipschitz constants that are proved in the addendum):
        C1  |f| > 0.27 on the boundary of G = [-0.8, 0.8] x [0.005, 1.3] and the winding number of f is 2
        C2  |f(u)| + pi |u| > 0.26 on the box [-0.085, 0.085] x [0.005, 0.085]
        C3  the point u_1 with f(u_1) = sigma_1 = 1/4 lies in a square of side 4e-6; on the horizontal line from u_1
            to Re u = 3.5:  (|Phi| + Re Phi)/2 <= 0.2445
Part D  the exponents of Theorem 221 (arithmetic)
Usage: python3 borel.py          (about 1 minute; numpy, mpmath, python-flint)
"""
import math, cmath, sys, time
from fractions import Fraction as Fr
import numpy as np
from mpmath import mp, mpf, mpc, polylog, qp, quad
from flint import acb, arb, ctx

T0 = time.time(); ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name + (("   " + extra) if extra else "")); sys.stdout.flush()

phi = (1 + math.sqrt(5))/2; A0 = math.pi**2/20; V = 1.0149416064096536250
SIG1 = 0.25; RHO_D = 0.26; RHO_G = 0.27

# ------------------------------------------------------------------ A
print("A. Lemma P238")
mp.dps = 20
def rhohat_mp(z, s, N=400):
    tot = mpc(0)
    for n in range(1, N + 1):
        e = mp.exp(1j*s/(mp.pi*n))
        tot += (z*e/(1 - z*e) + z/e/(1 - z/e))/(2*mp.pi**2*n*n)
    return tot + (z/(1 - z))*(mp.zeta(2) - sum(mpf(1)/n**2 for n in range(1, N + 1)))/mp.pi**2
worst = 0
for z, tau in ((mpc(0.5, 0.2), mpc(0.3, 0.1)), (mpc(-0.3, 0.6), mpc(0.2, -0.15)), (mpc(0.6, 0.0), mpc(0.25, 0.3))):
    Q = mp.exp(-2*tau)
    lhs = -mp.log(qp(z, Q)) - polylog(2, z)/(2*tau) + mp.log(1 - z)/2
    rhs = quad(lambda s: mp.exp(-s/tau)*rhohat_mp(z, s), [0, 2, 6, 14, 30])
    worst = max(worst, abs(lhs - rhs))
report("three pairs (z, tau): the two sides differ by at most %.1e (the sum over n cut at 400 with its tail at s = 0)" % worst, worst < 1e-8)

# ------------------------------------------------------------------ B
print("B. Lemma P242: the piece of the thimble")
mp.dps = 30
def li2(z): return complex(polylog(2, mpc(z)))
def Phi(u): return -u*u/2 + li2(cmath.exp(1j*u))/2
def dPhi(u): return -u - 0.5j*cmath.log(1 - cmath.exp(1j*u))
u0 = 1j*math.log(phi); P2 = -1 - phi/2
def inv(r, u):
    for _ in range(60):
        st = (Phi(u) - (A0 - r))/dPhi(u); u -= st
        if abs(st) < 1e-15: break
    return u
s1 = math.sqrt(2*SIG1); NS = 120
xg, wg = np.polynomial.legendre.leggauss(NS)
sn = s1*xg; ws = s1*wg; us = np.zeros(NS, complex)
for sign in (1, -1):
    idx = sorted([i for i in range(NS) if sn[i]*sign > 0], key=lambda i: abs(sn[i])); u = None
    for i in idx:
        if u is None: u = u0 + sn[i]/math.sqrt(-P2)
        u = inv(sn[i]**2/2, u); us[i] = u
a = np.exp(1j*us/2)*(1 - np.exp(1j*us))**(-0.5)*(-sn/np.array([dPhi(u) for u in us]))
z = np.exp(1j*us)
K = 500; h = SIG1/K; sg = h*np.arange(K + 1); N = 3000; nn = np.arange(1, N + 1)
tailc = (math.pi**2/6 - np.sum(1.0/nn**2))/math.pi**2
rho = np.zeros((NS, K + 1), complex)
e = np.exp(1j*np.outer(sg, 1/(math.pi*nn)))
for i in range(NS):
    w1 = z[i]*e; w2 = z[i]/e
    rho[i] = ((w1/(1 - w1) + w2/(1 - w2))/(2*math.pi**2*nn*nn)).sum(axis=1) + z[i]/(1 - z[i])*tailc
def conv(f, g):
    out = np.zeros_like(f)
    for k in range(1, K + 1):
        v = f[:, :k + 1]*g[:, k::-1]; out[:, k] = h*(v.sum(axis=1) - 0.5*(v[:, 0] + v[:, -1]))
    return out
E = rho.copy(); P = rho.copy(); fact = 1.0
for k in range(2, 9):
    P = conv(P, rho); fact *= k; E += P/fact
def g1(tau):
    tau = mpc(tau); Q = mp.exp(-2*tau); tot = mpc(0); m = 0; prod = mpc(1)
    while True:
        term = mp.exp(-tau*m*(m + 1)/2)/prod; tot += term
        if abs(term) < mpf(10)**(-28) and m > 10: return tot
        m += 1; prod *= (1 - Q**m)
b0 = math.sqrt(2)*math.sqrt(phi)/math.sqrt(1 + phi/2)
report("b(0) Gamma(1/2)/sqrt(2 pi) = sqrt(2/sqrt 5): %.12f, %.12f;  on the piece: Im u between %.4f and %.4f, max |rho| = %.3f, max |E| = %.3f"
       % (b0*math.sqrt(math.pi)/math.sqrt(2*math.pi), math.sqrt(2/math.sqrt(5)), us.imag.min(), us.imag.max(), np.abs(rho).max(), np.abs(E).max()),
       abs(b0*math.sqrt(math.pi)/math.sqrt(2*math.pi) - math.sqrt(2/math.sqrt(5))) < 1e-12)
okB = True
for tau in (0.03, 0.02, complex(0.02, 0.01), complex(0.02, -0.02), complex(0.015, 0.03), complex(0.01, 0.03)):
    tau = complex(tau); c = (1/tau).real
    lhs = complex(g1(tau)*mp.sqrt(2*mp.pi*mpc(tau))*mp.exp(-mpc(tau)/8)*mp.exp(-mpf(A0)/mpc(tau)))
    I1 = np.sum(ws*a*np.exp(-sn**2/(2*tau))); I2 = 0
    for i in range(NS):
        r = sn[i]**2/2; kmax = int(round((SIG1 - r)/h))
        if kmax < 1: continue
        f = np.exp(-sg[:kmax + 1]/tau)*E[i, :kmax + 1]
        I2 += ws[i]*a[i]*np.exp(-r/tau)*h*(f.sum() - 0.5*(f[0] + f[-1]))
    d = abs(lhs - I1 - I2); okB &= d < math.exp(-SIG1*c)
    print("     tau = %-14s sigma = %5.2f  Re(1/tau) = %5.1f  left side %.8f%+.8fi  |difference| = %.2e  e^(-sigma_1 Re(1/tau)) = %.2e  (without the part with E: %.2e)"
          % (("%g%+gi" % (tau.real, tau.imag)), tau.imag/tau.real, c, lhs.real, lhs.imag, d, math.exp(-SIG1*c), abs(lhs - I1)))
report("at the six tau the difference is below e^(-sigma_1 Re(1/tau))", okB)

# ------------------------------------------------------------------ C
print("C. certified inequalities (python-flint, %d bits)   [%.0f s]" % (100, time.time() - T0))
ctx.prec = 100
PI = arb.pi(); A0b = PI*PI/20
def pt(x, y): return acb(arb(x.numerator)/x.denominator, arb(y.numerator)/y.denominator)
def fb(u): return A0b + u*u/2 - (acb(0, 1)*u).exp().polylog(2)/2
def Phib(u): return -u*u/2 + (acb(0, 1)*u).exp().polylog(2)/2
LIP = 6
# C1
X, Y0, Y1 = Fr(8, 10), Fr(5, 1000), Fr(13, 10); d = Fr(2, 10000)
def frange(a, b, st):
    out = []; x = a
    while x < b: out.append(x); x += st
    return out
bd = [(x, Y0) for x in frange(-X, X, d)] + [(X, y) for y in frange(Y0, Y1, d)] + [(-x, Y1) for x in frange(-X, X, d)] + [(-X, Y1 + Y0 - y) for y in frange(Y0, Y1, d)]
vals = [fb(pt(x, y)) for x, y in bd]
mn = min(float(abs(v).lower()) for v in vals)
wind = arb(0)
for k in range(len(vals)): wind += (vals[(k + 1) % len(vals)]/vals[k]).arg()
wind = wind/(2*PI)
okC1 = mn - LIP*float(d)/2 > RHO_G and mn > LIP*float(d) and wind.contains(2) and float(wind.rad()) < 1e-6
report("C1: %d points on the boundary of G, spacing 2e-4: min |f| = %.4f (needed: above %.2f + %.0e); winding number %s" % (len(bd), mn, RHO_G, LIP*float(d)/2, wind.str(8)), okC1)
print("     [%.0f s]" % (time.time() - T0)); sys.stdout.flush()
# C2
d2 = Fr(5, 10000); XB = Fr(85, 1000); mnN = 9.0; where = None
x = -XB
while x <= XB:
    y = Y0
    while y <= XB:
        u = pt(x, y); Nv = float((abs(fb(u)) + PI*abs(u)).lower())
        if Nv < mnN: mnN, where = Nv, (float(x), float(y))
        y += d2
    x += d2
errN = 7.5*float(d2)/math.sqrt(2)
report("C2: grid of spacing 5e-4 on the box: min (|f| + pi |u|) = %.4f at %s (needed: above %.2f + %.1e)" % (mnN, where, RHO_D, errN), mnN - errN > RHO_D)
print("     [%.0f s]" % (time.time() - T0)); sys.stdout.flush()
# C3
u1 = inv(SIG1, complex(0.54, 0.432))
cx, cy = Fr(round(u1.real*10**7), 10**7), Fr(round(u1.imag*10**7), 10**7); hw = Fr(2, 10**6); d3 = Fr(2, 10**8)
sq = [(cx - hw + t, cy - hw) for t in frange(Fr(0), 2*hw, d3)] + [(cx + hw, cy - hw + t) for t in frange(Fr(0), 2*hw, d3)] \
   + [(cx + hw - t, cy + hw) for t in frange(Fr(0), 2*hw, d3)] + [(cx - hw, cy + hw - t) for t in frange(Fr(0), 2*hw, d3)]
v3 = [fb(pt(x, y)) - arb(1)/4 for x, y in sq]
mn3 = min(float(abs(v).lower()) for v in v3); w3 = arb(0)
for k in range(len(v3)): w3 += (v3[(k + 1) % len(v3)]/v3[k]).arg()
w3 = w3/(2*PI)
okJ = mn3 > LIP*float(d3) and w3.contains(1) and float(w3.rad()) < 1e-6
dt = Fr(2, 10000); mxH = -9.0; xH = None; xk = Fr(0)
while cx + xk <= Fr(35, 10) + dt:
    w = Phib(pt(cx + xk, cy)); Hv = float(((abs(w) + w.real)/2).upper())
    if Hv > mxH: mxH, xH = Hv, float(xk)
    xk += dt
errH = LIP*(float(dt)/2 + 2*math.sqrt(2)*float(hw))
y1 = float(cy + hw); cL = float(polylog(2, math.exp(-float(cy - hw))))/2
far = 0.5*(3.5*y1 + cL)**2/(3.5**2 - y1**2 - 2*cL)
report("C3: u_1 in the square with centre (%s, %s) and half side 2e-6 (min |f - 1/4| on its boundary %.2e, winding number %s); "
       "max (|Phi| + Re Phi)/2 on the line up to Re u = 3.5: %.5f at x = %.4f (+ %.1e), A0 - 1/4 = %.5f; beyond Re u = 3.5 at most %.4f"
       % (float(cx), float(cy), mn3, w3.str(6), mxH, xH, errH, A0 - 0.25, far), okJ and mxH + errH <= 0.2445 and far <= 0.2445)

# ------------------------------------------------------------------ D
print("D. the exponents")
ex_tail = 0.2445; ex_piece = A0 - SIG1
Einner = lambda s: A0/(1 + s*s) - RHO_D*(1 - math.log(1 + s*s))
Eouter = lambda s: A0/(1 + s*s) + RHO_D*max(0.0, 0.5*math.log(1 + s*s) - 1)
ex_inner = max(Einner(x) for x in np.linspace(0, 1, 1001)); ex_outer = max(Eouter(x) for x in np.linspace(1, math.sqrt(15), 2001))
ex_close = A0/16 + RHO_D*(math.log(4) - 1)
mx = max(ex_tail, ex_piece, ex_inner, ex_outer, ex_close, math.pi**2/48)
c = math.sqrt(V)/2*(1 + 4*mx/V)
report("tails %.4f, end of the piece A0 - sigma_1 = %.4f, remainder for |sigma| <= 1: %.4f (at sigma = 0: A0 - rho = %.4f), outer part 1 <= |sigma| <= sqrt 15: %.4f = A0/2, closing arc %.4f, minor arcs pi^2/48 = %.4f; "
       "all below V/4 = %.4f; the largest gives c = sqrt(V)/2 + A0/sqrt(V) = %.4f < sqrt(V) = %.4f; J(1600) = %d"
       % (ex_tail, ex_piece, ex_inner, Einner(0), ex_outer, ex_close, math.pi**2/48, V/4, c, math.sqrt(V), int(RHO_D*math.sqrt(4*1600/V))),
       mx < V/4 and abs(mx - A0/2) < 1e-12 and abs(c - (math.sqrt(V)/2 + A0/math.sqrt(V))) < 1e-12 and int(RHO_D*math.sqrt(4*1600/V)) == 20)
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", all(ALL))
