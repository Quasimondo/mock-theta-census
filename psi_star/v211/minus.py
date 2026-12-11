#!/usr/bin/env python3
"""
Addendum v211: the parity term of the odd-even partitions with an exponentially small error (Lemmas P244 to P247, Theorems 222, 223).

  g_i(tau) = sum_n i^n e^{-tau n(n+1)/2}/(Q;Q)_n,  Q = e^{-2 tau},  tau = t(1 + i sigma),
  Phi_i(u) = -u^2/2 + Li_2(i e^{iu})/2,  saddle x_0 = -pi/6,  Phi_i(x_0) = A_1 = iV/2,  V = Cl_2(pi/3).

The proofs of v211 are qualitative (no certified computation). This script illustrates them:
Part A  the geometry of Lemma P245 for sigma_1 = 0.2, 0.05, 0.01: the points x^-, x^+ of the real axis with |A_1 - Phi_i| = sigma_1,
        the angles 2 alpha^+-, the number delta; and the value b_i(0) Gamma(1/2)/sqrt(2 pi) = sqrt(2/sqrt 3)
Part B  Lemma P246 with sigma_1 = 0.2: g_i sqrt(2 pi tau) e^{-tau/8} e^{-A_1/tau} against the integrals over the piece of the
        thimble (single integral, and double integral over r + s <= sigma_1), at seven tau with 0 <= sigma <= 3
Usage: python3 minus.py          (a few seconds; numpy, mpmath)
"""
import math, cmath, sys, time
import numpy as np
from mpmath import mp, mpf, mpc, polylog

T0 = time.time(); ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name + (("   " + extra) if extra else "")); sys.stdout.flush()
mp.dps = 45
V = 1.0149416064096536250; A1 = 0.5j*V; x0 = -math.pi/6
def li2(z): return complex(polylog(2, mpc(z)))
def Phi(u): return -u*u/2 + li2(1j*cmath.exp(1j*u))/2
def dPhi(u): return -u - 0.5j*cmath.log(1 - 1j*cmath.exp(1j*u))
P2 = -(math.sqrt(3)/2)*cmath.exp(1j*math.pi/6)

print("A. Lemma P245")
ok = abs(Phi(x0) - A1) < 1e-14 and abs(dPhi(x0)) < 1e-14
for x in np.linspace(-1.5, 3.0, 46):
    f = A1 - Phi(x); ok &= abs(f.real - 0.375*(x - x0)**2) < 1e-12 and f.imag > -1e-13
report("Phi_i(x_0) = iV/2, Phi_i'(x_0) = 0; on the real axis A_1 - Phi_i(x) = (3/8)(x - x_0)^2 + i (non-negative) at 46 points", ok)
rows = []; ok = True
for s1 in (0.2, 0.05, 0.01):
    N = lambda x: abs(A1 - Phi(x)) - s1
    def bis(lo, hi):
        for _ in range(60):
            mid = (lo + hi)/2
            if N(mid) > 0: hi = mid
            else: lo = mid
        return (lo + hi)/2
    xp = bis(x0, x0 + 2.0)
    N0 = N; N = lambda y: N0(x0 - y)
    xm = x0 - bis(0.0, 1.04)
    ap = cmath.phase(A1 - Phi(xp)); am = cmath.phase(A1 - Phi(xm)); de = min(xp - x0, x0 - xm)
    ok &= 0 < ap < math.pi/2 and 0 < am < math.pi/2
    rows.append("sigma_1 = %.2f: x^- = %.4f, x^+ = %.4f, 2 alpha^- = %.4f, 2 alpha^+ = %.4f (pi/6 = %.4f, pi/5 = %.4f), delta = %.4f, (3/8) delta^2 = %.5f"
                % (s1, xm, xp, am, ap, math.pi/6, math.pi/5, de, 0.375*de*de))
for r in rows: print("     " + r)
b0 = math.sqrt(2)*cmath.exp(1j*x0/2)*(1 - 1j*cmath.exp(1j*x0))**(-0.5)/cmath.sqrt(-P2)
report("the angles 2 alpha lie in (0, pi/2) and tend to pi/6;  b_i(0) Gamma(1/2)/sqrt(2 pi) = %.12f%+.1ei, sqrt(2/sqrt 3) = %.12f"
       % ((b0*math.sqrt(math.pi)/math.sqrt(2*math.pi)).real, (b0*math.sqrt(math.pi)/math.sqrt(2*math.pi)).imag, math.sqrt(2/math.sqrt(3))),
       ok and abs(b0*math.sqrt(math.pi)/math.sqrt(2*math.pi) - math.sqrt(2/math.sqrt(3))) < 1e-12)

print("B. Lemma P246 with sigma_1 = 0.2")
SIG1 = 0.2
def inv(r, u):
    for _ in range(60):
        st = (Phi(u) - (A1 - r))/dPhi(u); u -= st
        if abs(st) < 1e-15: break
    return u
s1 = math.sqrt(2*SIG1); NS = 100
xg, wg = np.polynomial.legendre.leggauss(NS)
sn = s1*xg; ws = s1*wg; us = np.zeros(NS, complex)
for sign in (1, -1):
    idx = sorted([i for i in range(NS) if sn[i]*sign > 0], key=lambda i: abs(sn[i])); u = None
    for i in idx:
        if u is None: u = x0 + sn[i]/cmath.sqrt(-P2)
        u = inv(sn[i]**2/2, u); us[i] = u
a = np.exp(1j*us/2)*(1 - 1j*np.exp(1j*us))**(-0.5)*(-sn/np.array([dPhi(u) for u in us]))
z = 1j*np.exp(1j*us)
K = 400; h = SIG1/K; sg = h*np.arange(K + 1); NN = 3000; nn = np.arange(1, NN + 1)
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
def gi(tau):
    tau = mpc(tau); Q = mp.exp(-2*tau); tot = mpc(0); m = 0; prod = mpc(1)
    while True:
        term = (mpc(0, 1)**m)*mp.exp(-tau*m*(m + 1)/2)/prod; tot += term
        if abs(term) < mpf(10)**(-40) and m > 10: return tot
        m += 1; prod *= (1 - Q**m)
print("     the piece: from u = %.4f%+.4fi through x_0 to %.4f%+.4fi; max |rho| = %.3f, max |E| = %.3f" % (us[0].real, us[0].imag, us[-1].real, us[-1].imag, np.abs(rho).max(), np.abs(E).max()))
okB = True
for tau in (complex(0.03, 0.03), complex(0.02, 0.02), complex(0.012, 0.012), complex(0.02, 0.0), complex(0.02, 0.01), complex(0.02, 0.04), complex(0.01, 0.03)):
    c = (1/tau).real
    lhs = complex(gi(tau)*mp.sqrt(2*mp.pi*mpc(tau))*mp.exp(-mpc(tau)/8)*mp.exp(-mpc(A1)/mpc(tau)))
    I1 = np.sum(ws*a*np.exp(-sn**2/(2*tau))); I2 = 0
    for i in range(NS):
        r = sn[i]**2/2; kmax = int(round((SIG1 - r)/h))
        if kmax < 1: continue
        f = np.exp(-sg[:kmax + 1]/tau)*E[i, :kmax + 1]
        I2 += ws[i]*a[i]*np.exp(-r/tau)*h*(f.sum() - 0.5*(f[0] + f[-1]))
    d = abs(lhs - I1 - I2); okB &= d < math.exp(-0.8*SIG1*c)
    print("     tau = %-14s sigma = %4.1f  Re(1/tau) = %5.1f  left side %.7f%+.7fi  |difference| = %.2e  e^(-0.8 sigma_1 Re(1/tau)) = %.2e  (without the part with E: %.2e)"
          % (("%g%+gi" % (tau.real, tau.imag)), tau.imag/tau.real, c, lhs.real, lhs.imag, d, math.exp(-0.8*SIG1*c), abs(lhs - I1)))
report("at the seven tau the difference is below e^(-0.8 sigma_1 Re(1/tau))", okB)
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", all(ALL))
