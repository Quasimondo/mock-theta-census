#!/usr/bin/env python3
"""
Addendum v221: the terms of the sixth roots of unity in p(n) (P = sum_{m>=1} (-1)^(m-1) q^(2m^2)/(-q; q^2)_(2m) = sum p(n) q^n),
on the circle of the radius e^(-t), t = sqrt(V)/(6 sqrt n), V = Cl_2(pi/3); x = sqrt(V n)/3 = 2nt.

  E^+(Y; s) = -Y^2/8 - (1/2) Re[(Li_2(-e^(-Y tau_1)) + pi^2/12)/tau_1],   E^-(Y; s) = -Y^2/8 + (1/2) Re[(pi^2/6 - Li_2(e^(-Y tau_1)))/tau_1],   tau_1 = 1 + i s
  S_6(n) = 3^(-7/12) n^(-1/2) e^x cos(x + pi n/3 + pi/4)
  C6_J(n) = 2 sqrt(pi/3) Re{-i zeta^(-n) sum_(j<J) [d-_j B_j(-iV/18, n) + d+_j B_j(iV/18, n)]},  zeta = e^(i pi/3),  B_j(A, n) = (A/n)^((2j+1)/4) I_(-j-1/2)(2 sqrt(A n))

Part A (numerical): Lemma P277 (the partial products of v_1 at every root of unity) and Lemma P274 (a) of v220 at roots with k = 6, ..., 9, |sigma| <= 70
Part B (certified, ball arithmetic): Lemma P278: E^+ <= 0.02 (|s| <= 70), E^- <= 0.0275 (20 <= |s| <= 70), E^- <= 0.135 (sqrt 15 <= |s| <= 70)
Part C: the coefficients d+-_j of the sixth roots (the recipe of v216), S_6 and C6_J against the exact p(n)
Part D (numerical, double precision): the integral of -2P over the circle outside the sector |theta - pi| <= Sigma t, against C6_J(n); sizes of P and v_1
Part E: the thresholds (arithmetic)
Part F (numerical, not certified): what the cut at q = -1 would need at this radius; the boundary of enlarged rectangles
Usage: python3 sixth.py      (about 2 minutes; python-flint, mpmath, numpy)
"""
import sys, os, time, math, cmath
from math import factorial, comb
import numpy as np
from flint import acb, arb, ctx
from mpmath import mp, mpf, mpc, polylog, pi, exp, log, sqrt, clsin, nstr, bernoulli, besseli, re, cos, floor

T0 = time.time(); ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name + (("   " + extra) if extra else "")); sys.stdout.flush()
Im = mpc(0, 1)

# ------------------------------------------------------------------ Part A
print("A. Lemma P277 and Lemma P274 (a) of v220 (numerical)")
mp.dps = 30
worst = 0; rows = []
for (h, k) in ((0, 1), (1, 1), (1, 2), (1, 3), (2, 3), (1, 4), (2, 5), (1, 6)):
    zeta = exp(Im*pi*h/k); nu = k; eps = (-1)**nu
    for t in (mpf('0.004'), mpf('0.001')):
        for s in (0, 3, -12, 70):
            tau = t*(1 + Im*s); q = zeta*exp(-tau); acc = mpf(0); k2 = 0
            for M in (int(0.05/t), int(0.3/t), int(1/t), int(3/t)):
                while k2 < M: k2 += 1; acc -= log(abs(1 + q**(2*k2)))
                form = ((polylog(2, eps) - polylog(2, eps*exp(-2*nu*M*tau)))/(2*nu*nu*tau)).real
                worst = max(worst, abs(acc - form)/log(2/t))
    rows.append("e^{%d pi i/%d} (nu = %d, eps' = %+d)" % (h, k, nu, eps))
report("Lemma P277: |-sum_{k<=M} log|1 + q^(2k)| - Re[(Li_2(eps') - Li_2(eps' e^{-2 nu M tau}))/(2 nu^2 tau)]| / log(2/t), largest value %s over zeta = %s; t = 0.004, 0.001; sigma = 0, 3, -12, 70; M t = 0.05, 0.3, 1, 3"
       % (nstr(worst, 3), "; ".join(rows)), worst < 3, "[%.0f s]" % (time.time() - T0))
worst = 0
for (h, k) in ((1, 6), (1, 7), (2, 7), (1, 8), (1, 9), (1, 1), (1, 3)):
    zeta = exp(Im*pi*h/k); nu = k; eps = (-1)**(h + k)
    for t in (mpf('0.004'), mpf('0.001')):
        for s in (0, 5, -40, 70):
            tau = t*(1 + Im*s); q = zeta*exp(-tau); acc = mpf(0); k2 = 0
            for M in (int(0.05/t), int(0.3/t), int(1/t), int(3/t)):
                while k2 < M: acc -= log(abs(1 + q**(2*k2 + 1))); k2 += 1
                form = ((polylog(2, eps) - polylog(2, eps*exp(-2*nu*M*tau)))/(2*nu*nu*tau)).real
                worst = max(worst, abs(acc - form)/log(2/t))
report("Lemma P274 (a) of v220 at zeta = e^{i pi h/k}, h/k = 1/6, 1/7, 2/7, 1/8, 1/9, 1/1, 1/3, sigma = 0, 5, -40, 70: largest deviation / log(2/t) = %s" % nstr(worst, 3), worst < 3, "[%.0f s]" % (time.time() - T0))

# ------------------------------------------------------------------ Part B
print("B. Lemma P278 (certified)")
ctx.prec = 64
PI2 = arb.pi()**2
def Eplus(Y, s):
    t1 = acb(1, s); return -Y*Y/8 - (((-(-t1*Y).exp()).polylog(2) + PI2/12)/t1).real/2
def Eminus(Y, s):
    t1 = acb(1, s); return -Y*Y/8 + ((PI2/6 - ((-t1*Y).exp()).polylog(2))/t1).real/2
RAT = 1.015; Y0 = 0.003; Ys = [Y0]
while Ys[-1] < 2.6: Ys.append(Ys[-1]*RAT)
HS = 0.02; NS = 3500; S15 = 3.86; S20 = 20.0
Ya = [arb(y) for y in Ys]
slY = [(Ys[k + 1]/4 + 0.5*max(math.log(2), -math.log(1 - math.exp(-Ys[k]))))*(Ys[k + 1] - Ys[k]) for k in range(len(Ys) - 1)]   # sup |dE/dY| on the cell, times its length
mxp = mx15 = mx20 = -1e9; argp = arg15 = arg20 = None
for j in range(NS):
    s = j*HS; sa = arb(j)/50
    for k in range(len(Ys) - 1):
        sl = slY[k] + Ys[k + 1]/2*HS
        v = float(Eplus(Ya[k], sa).upper()) + sl
        if v > mxp: mxp, argp = v, (s, Ys[k], v - sl)
        if s >= S15 - 1e-9:
            v = float(Eminus(Ya[k], sa).upper()) + sl
            if v > mx15: mx15, arg15 = v, (s, Ys[k], v - sl)
            if s >= S20 - 1e-9 and v > mx20: mx20, arg20 = v, (s, Ys[k], v - sl)
small = 0.5*Y0*(1 + math.log(1/Y0) + Y0)                # Y <= Y0: E <= (1/2) int_0^Y -log(1 - e^{-x}) dx
top = -Ys[-1]**2/8 + math.pi**2/12
report("%d x %d cells (sigma step 0.02 up to 70, Y from %.3f to %.3f in steps of 1.5 per cent); largest cell bounds: E^+ (0 <= sigma <= 70): %.5f (cell at sigma = %.2f, Y = %.4f, value %.5f); "
       "E^- (20 <= sigma <= 70): %.5f (sigma = %.2f, Y = %.4f, value %.5f); E^- (3.86 <= sigma <= 70): %.5f (sigma = %.2f, Y = %.4f, value %.5f); for Y <= %.3f both are at most %.4f; for Y >= %.3f at most %.3f"
       % (NS, len(Ys) - 1, Y0, Ys[-1], mxp, argp[0], argp[1], argp[2], mx20, arg20[0], arg20[1], arg20[2], mx15, arg15[0], arg15[1], arg15[2], Y0, small, Ys[-1], top),
       mxp <= 0.02 and mx20 <= 0.0275 and mx15 <= 0.135 and small <= 0.02 and top < 0, "[%.0f s]" % (time.time() - T0))

# ------------------------------------------------------------------ Part C
print("C. the series of the sixth roots against p(n)")
mp.dps = 50
om = exp(2*pi*Im/3); z6 = exp(Im*pi/3)
def Lineg(n, w):
    y = w/(1 - w); p = [mpf(0), mpf(1)]
    for _ in range(n):
        dp = [k*p[k] for k in range(1, len(p))]; out = [mpf(0)]*(len(dp) + 2)
        for k, cf in enumerate(dp): out[k + 1] += cf; out[k + 2] += cf
        p = out
    return sum(cf*y**k for k, cf in enumerate(p))
def Li(n, w): return polylog(n, w) if n >= 1 else Lineg(-n, w)
def padd(a, b):
    n = max(len(a), len(b)); return [(a[k] if k < len(a) else 0) + (b[k] if k < len(b) else 0) for k in range(n)]
def pmul(a, b):
    out = [mpc(0)]*(len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0: continue
        for j, y in enumerate(b): out[i + j] += x*y
    return out
def recipe(Np, xi, w0, u0, NJ):
    """the recipe (R_N) of v216: the saddle value, the constant, [b_0 = 1, ..., b_NJ], the residual of the saddle equation"""
    M = 2*NJ; T = {}
    def add(a, b, v):
        if a + 2*b <= M: T[(a, b)] = T.get((a, b), mpc(0)) + v
    add(0, 1, mpf(1)/8); add(0, 0, Im*u0/2); add(1, 0, mpf(1)/2)
    add(0, -1, -u0*u0/2); add(1, -1, Im*u0); add(2, -1, mpf(1)/2)
    for r in range(Np):
        wr = w0*xi**r
        src = [(-1, 2, mpf(1)/(2*Np)), (0, 1, mpf(1)/2)]
        k = 1
        while 2*(2*k - 1) <= M:
            src.append((2*k - 1, 2 - 2*k, bernoulli(2*k)*(2*Np)**(2*k - 1)/factorial(2*k))); k += 1
        for p, n, cf in src:
            m = 0
            while True:
                if m + 2*p > M and 2*(p + m) > M: break
                lv = None
                for j in range(m + 1):
                    a, b = m - j, p + j
                    if a + 2*b > M: continue
                    if lv is None: lv = Li(n - m, wr)
                    add(a, b, cf*lv*comb(m, j)*(-2*r)**j/factorial(m))
                m += 1
    E = T.pop((0, -1)); const = T.pop((0, 0)); lin = T.pop((1, -1)); P2 = -2*T.pop((2, -1))
    P = [[mpc(0)] for _ in range(M + 1)]
    for (a, b), v in T.items():
        n = a + 2*b
        assert 1 <= n <= M
        P[n] = padd(P[n], [mpc(0)]*a + [v])
    Es = [[mpc(1)]]
    for n in range(1, M + 1):
        acc = [mpc(0)]
        for k in range(1, n + 1): acc = padd(acc, [k*x for x in pmul(P[k], Es[n - k])])
        Es.append([x/n for x in acc])
    out = []
    for j in range(NJ + 1):
        e = Es[2*j]; tot = mpc(0); df = 1
        for m in range(0, (len(e) - 1)//2 + 1):
            if m > 0: df *= 2*m - 1
            tot += e[2*m]*df/P2**m
        out.append(tot)
    return E, exp(const)/sqrt(-P2), out, abs(lin)
NJ = 10; Vm = clsin(2, pi/3)
rec6 = {}
for e in (1, 2):
    for k in range(3):
        c = -Im*om**k; u0 = -pi/18; rec6[(e, k)] = recipe(3, om**e, c*exp(Im*u0), u0, NJ)
ap6 = [(2 + om**2)/3, (1 + 2*om)/3, (2 + om**2)/3]
dp6 = [sum((1 - Im)/2*ap6[k]*rec6[(1, k)][1]*rec6[(1, k)][2][j] for k in range(3)) for j in range(NJ + 1)]
dm6 = [sum((1 + Im)/2*ap6[k]*(rec6[(2, (-k) % 3)][1]*rec6[(2, (-k) % 3)][2][j]).conjugate() for k in range(3)) for j in range(NJ + 1)]
okc = all(abs(v[0] - Im*Vm/18) < mpf(10)**(-40) and v[3] < mpf(10)**(-40) for v in rec6.values())
okc &= abs(dp6[0]) < mpf(10)**(-40) and abs(dp6[1] - exp(Im*pi/4)*3**(mpf(1)/12)) < mpf(10)**(-40) and abs(dm6[0] - exp(Im*pi/4)*3**(-mpf(1)/12)) < mpf(10)**(-40)
okc &= all(abs((dp6[j]*exp(-Im*pi/4)*Im**(j - 1)).imag) < mpf(10)**(-30)*abs(dp6[j]) and abs((dm6[j]*exp(-Im*pi/4)*Im**j).imag) < mpf(10)**(-30)*abs(dm6[j]) for j in range(1, NJ + 1))
report("the coefficients of Theorem 229 of v216 to j = 10: saddle values iV/18; d+_0 = 0, d+_1 = e^{i pi/4} 3^{1/12}, d-_0 = e^{i pi/4} 3^{-1/12}; d+_j = e^{i pi/4} (-i)^(j-1) r+_j and d-_j = e^{i pi/4} (-i)^j r-_j with real r+-_j", okc,
       "r-_1, r-_2, r-_3 = %s; r+_2, r+_3 = %s; |d-_j/d-_{j-1}|/j at j = 4, 6, 8, 10: %s; the same for d+: %s; 9/V = %s   [%.0f s]"
       % (", ".join(nstr((dm6[j]*exp(-Im*pi/4)*Im**j).real, 12) for j in (1, 2, 3)), ", ".join(nstr((dp6[j]*exp(-Im*pi/4)*Im**(j - 1)).real, 12) for j in (2, 3)),
          ", ".join(nstr(abs(dm6[j]/dm6[j - 1])/j, 4) for j in (4, 6, 8, 10)), ", ".join(nstr(abs(dp6[j]/dp6[j - 1])/j, 4) for j in (4, 6, 8, 10)), nstr(9/Vm, 5), time.time() - T0))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v214"))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v45"))
from large_orders import engine
co = engine(-1, 42)
mp.dps = 70
Vm = clsin(2, pi/3); A1 = mpc(0, Vm/2); y0 = mpc(-0.5, -sqrt(3)/2); z6 = exp(Im*pi/3)
beta = [(mpf(u.numerator)/u.denominator + (mpf(v.numerator)/v.denominator)*y0)*mpf(2)**j for j, (u, v) in enumerate(co)]
NMAX = 6500
def Pser(N):                                              # P(q) = sum_{m>=1} (-1)^{m-1} q^{2m^2}/(-q; q^2)_{2m}
    tot = [0]*(N + 1); P = [0]*(N + 1); P[0] = 1; m = 1; k = 0
    while 2*m*m <= N:
        while k < 2*m:
            k += 1; st = 2*k - 1
            for i in range(st, N + 1): P[i] -= P[i - st]
        for i in range(0, N + 1 - 2*m*m): tot[i + 2*m*m] += (-1)**(m - 1)*P[i]
        m += 1
    return tot
PP = Pser(NMAX)
c3 = sqrt(2/sqrt(3)); B6 = -Im*Vm/18
def Bh(j, A, n): return (A/n)**(mpf(2*j + 1)/4)*besseli(-j - mpf(1)/2, 2*sqrt(A*n))
def CJ(J, n): return (-1)**n*sqrt(pi)*re((1 + Im)*c3*sum(beta[j]*Bh(j, A1, n) for j in range(J)))
def C6(J6, n): return 2*sqrt(pi/3)*re(-Im*z6**(-n)*sum(dm6[j]*Bh(j, B6, n) + dp6[j]*Bh(j, -B6, n) for j in range(J6)))
def S6(n):
    x = sqrt(Vm*n)/3; return mpf(3)**(-mpf(7)/12)/sqrt(mpf(n))*exp(x)*cos(x + pi*n/3 + pi/4)
d1 = max(abs(C6(1, n) - S6(n))/exp(-sqrt(Vm*n)/3)*sqrt(mpf(n)) for n in range(1, 400))
report("C6_1(n) = S_6(n) + O(n^{-1/2} e^{-x}) for n < 400 (largest |C6_1 - S_6| sqrt(n) e^{x}: %s)" % nstr(d1, 4), d1 < 1)
rows = []; okC = True; RP = {}
for n in (400, 401, 900, 1600, 1601, 1602, 1603, 1604, 1605, 3600, 3601, 6400, 6401, 6402):
    J = int(floor(sqrt(n)/2)); x = sqrt(Vm*n)/3; rp = -2*PP[n] - CJ(J, n); RP[n] = rp
    a = rp*sqrt(n)/exp(x); b = S6(n)*sqrt(n)/exp(x); c = (rp - S6(n))*n/exp(x)
    r10 = [(rp - C6(j6, n))/exp(3*x/5) for j6 in (1, 2, 3, 4, 6, 8, 10)]
    rows.append("n = %d: %s | %s | %s | %s" % (n, nstr(a, 6), nstr(b, 6), nstr(c, 3), " ".join(nstr(v, 3) for v in r10)))
    okC &= abs(c) < 1 and abs(r10[-1]) < 0.05 and abs(r10[-1] - r10[-2]) < mpf(10)**(-4)
report("columns: (-2p - C_J) sqrt(n) e^{-x} | S_6 sqrt(n) e^{-x} | (-2p - C_J - S_6) n e^{-x} | (-2p - C_J - C6_{J6}) e^{-3x/5} for J6 = 1, 2, 3, 4, 6, 8, 10   (J = floor(sqrt n/2), x = sqrt(Vn)/3, e^{3x/5} = e^{sqrt(Vn)/5})",
       okC, "; ".join(rows) + "   [%.0f s]" % (time.time() - T0))

# ------------------------------------------------------------------ Part D
print("D. the circle outside the sector at q = -1 (numerical, double precision)")
V = float(Vm)
def Pvals(th, t, mmax):
    lq = -t + 1j*th; k = np.arange(2*mmax)
    D = np.cumprod(1 + np.exp(np.outer(lq, 2*k + 1)), axis=1); m = np.arange(1, mmax + 1)
    return np.sum((-1.0)**(m - 1)*np.exp(np.outer(lq, 2*m*m))/D[:, 2*m - 1], axis=1)
xg, wg = np.polynomial.legendre.leggauss(16)
def Rint(n, Sig):
    """(1/2 pi) int over |theta - pi| >= Sig t of (-2P)(e^{-t + i theta}) e^{nt - i n theta} d theta,  t = sqrt(V)/(6 sqrt n)"""
    t = math.sqrt(V)/(6*math.sqrt(n)); mmax = int(math.sqrt(45/t)); a, b = 0.0, math.pi - Sig*t
    npan = int((b - a)*n/math.pi*1.2) + 4; ed = np.linspace(a, b, npan + 1); tot = 0.0
    for s in range(0, npan, 500):
        e0 = ed[s:min(s + 500, npan)]; e1 = ed[s + 1:min(s + 500, npan) + 1]
        th = (((e0 + e1)/2)[:, None] + ((e1 - e0)/2)[:, None]*xg[None, :]).ravel(); w = (((e1 - e0)/2)[:, None]*wg[None, :]).ravel()
        tot += np.sum(w*(-2*Pvals(th, t, mmax)*np.exp(-1j*n*th)).real)
    return tot/math.pi*math.exp(n*t)
rows = []; okD = True
for n in (1600, 6400, 6401):
    x = math.sqrt(V*n)/3; sc = math.sqrt(n)/math.exp(x); t = math.sqrt(V)/(6*math.sqrt(n)); out = []
    for Sig in (20, 40, 60):
        R = Rint(n, Sig); df = [(R - float(C6(J, n)))*sc for J in (1, 2, 3, 6)]
        out.append("Sigma = %d: %.6f, %s" % (Sig, R*sc, " ".join("%.1e" % v for v in df)))
        if Sig == 60: okD &= abs(R*sc - float(RP[n])*sc) < (2e-3 if n < 6000 else 2e-5) and abs(df[1]) < abs(df[0]) and (n < 6000 or abs(df[2]) < 2e-5)
    rows.append("n = %d (t = %.5f; (-2p - C_J) sqrt(n) e^{-x} = %.6f): %s" % (n, t, float(RP[n])*sc, "; ".join(out)))
report("R_Sigma(n) sqrt(n) e^{-x}, and (R_Sigma(n) - C6_J(n)) sqrt(n) e^{-x} for J = 1, 2, 3, 6", okD, " | ".join(rows) + "   [%.0f s]" % (time.time() - T0))
def logP(q, mmax):
    k = np.arange(0, 2*mmax); cs = np.cumsum(np.log(1 + q**(2*k + 1)))
    m = np.arange(1, mmax + 1); lt = 2*m*m*np.log(q) - cs[2*m - 1]
    mx = lt.real.max(); return mx + np.log(abs(np.sum((-1.0)**(m - 1)*np.exp(lt - mx))))
def logv1(q, mmax):
    k = np.arange(1, mmax + 1); cs = np.concatenate([[0], np.cumsum(np.log(1 + q**(2*k)))])
    m = np.arange(0, mmax + 1); lt = m*(m + 1)/2*np.log(q) - cs
    mx = lt.real.max(); return mx + np.log(abs(np.sum(np.exp(lt - mx))))
t = 0.002; mm = int(6/t); rows = []; okS = True
for name, zeta, sigs, bound in (("-1", -1, (20, 30, 50, 70), 0.0275), ("1", 1, (0, 16, 70), 0.02), ("e^{pi i/3}", np.exp(1j*np.pi/3), (-1, 1, 3.873, 8, 20), None), ("e^{pi i/5}", np.exp(1j*np.pi/5), (0, 1, 3), 0.01975),
                                ("e^{pi i/7}", np.exp(1j*np.pi/7), (0, 1), 0.0101)):
    out = []
    for s in sigs:
        v = t*logP(zeta*np.exp(-t*(1 + 1j*s)), mm); out.append("%g: %.4f" % (s, v))
        b = bound if bound is not None else (0.015 if abs(s) >= 3.87 else V/36); okS &= v < b + 0.006
    rows.append("near %s: %s" % (name, ", ".join(out)))
out = []
for name, zeta in (("1", 1), ("e^{4 pi i/3}", np.exp(4j*np.pi/3))):
    for s in (0, 1, 3.873, 20, 70):
        v = t*logv1(zeta*np.exp(-t*(1 + 1j*s)), mm); out.append("%s, %g: %.4f" % (name, s, v)); okS &= v < (0.02 if name == "1" else 0.02/9) + 0.004
report("t log|P(zeta e^{-tau})| at t = 0.002 (sigma: value)", okS, "; ".join(rows) + "; t log|v_1(zeta e^{-tau})|: " + "; ".join(out))
t = 0.004; mm = int(6/t); th = np.arange(0, np.pi - 20*t, 0.0005); lam = math.sqrt(15)
vals = np.array([t*logP(np.exp(-t + 1j*xx), mm) if abs(xx - np.pi/3) >= lam*t else -1.0 for xx in th]); kk = int(vals.argmax())
report("scan at t = 0.004 over 0 <= theta <= pi - 20t outside |theta - pi/3| < sqrt(15) t, steps of 0.0005: largest t log|P| = %.4f at theta = pi - %.2f t (V/36 = %.5f)" % (vals[kk], (np.pi - th[kk])/t, V/36), vals[kk] < V/36 + 0.004,
       "[%.0f s]" % (time.time() - T0))

# ------------------------------------------------------------------ Part E
print("E. thresholds and exponents (units 1/t, t = sqrt(V)/(6 sqrt n): n t = V/(36 t), e^x = e^{V/(18 t)})")
cr = lambda k, s: math.pi**2/(6*k*k*math.sqrt(1 + s*s))
vals_ = {"crude, k = 1, sigma = 70": cr(1, 70), "crude, k >= 10": cr(10, 0), "sharp, eps = -1 (zeta = 1 and the like)": 0.02, "sharp, zeta = -1, 20 <= sigma <= 70": 0.0275,
         "sharp, k = 3, sigma >= sqrt 15 (0.135/9)": 0.135/9, "sharp, k = 5, 7, 9 (pi^2/500)": math.pi**2/500}
mxv = max(vals_.values())
ends = V/(18*math.sqrt(15))
report("the bounds for P outside the three sectors: " + "; ".join("%s: %.5f" % kv for kv in vals_.items()) + "; largest %.5f < V/36 = %.6f; so the exponent V/36 + %.4f = %.6f < V/18 = %.6f; "
       "v_1 on the arc at -1: V/36 + 0.02 = %.5f; v_1 at the sixth roots: V/36 + 0.02/9 = %.5f; the rays of the path H at the sixth roots: V/36 + V/(18 sqrt 15) = %.5f; the error of Theorem 229: V/36 + V/72 = %.5f; "
       "theta_4: V/18 - pi^2/144 = %.5f" % (mxv, V/36, mxv, V/36 + mxv, V/18, V/36 + 0.02, V/36 + 0.02/9, V/36 + ends, V/36 + V/72, V/18 - math.pi**2/144),
       mxv <= 0.0275 + 1e-12 and V/36 + mxv < V/18 and V/36 + 0.02 < V/18 and V/36 + ends < V/18)

# ------------------------------------------------------------------ Part F
print("F. the cut at q = -1 at this radius (numerical, not certified)")
sg = np.arange(0.05, 40, 1e-4); m_ = np.sqrt(1 + sg*sg); need = V*(sg/(2*m_) - m_/36); kk = int(need.argmax())
cross = sg[np.nonzero(need > 0)[0][-1]]
low = sg[np.nonzero(V*sg/2 - V*m_*m_/36 > 0.157)[0][0]]
ctx.prec = 64
A1b = acb(0, arb(str(Vm/2))); PIb = arb.pi(); Ib = acb(0, 1)
def fval(z):
    u = acb(z.real, z.imag); w = A1b + u*u/2 - (Ib*(u + PIb/2)).exp().polylog(2)/2
    return complex(float(w.real.mid()), float(w.imag.mid()))
def rect(XL, XR, YB, YT, n=1500):
    E = [[complex(XL, YT + (YB - YT)*k/n) for k in range(n + 1)], [complex(XL + (XR - XL)*k/n, YB) for k in range(n + 1)],
         [complex(XR, YB + (YT - YB)*k/n) for k in range(n + 1)], [complex(XR + (XL - XR)*k/n, YT) for k in range(n + 1)]]
    mins = []; allv = []
    for e in E:
        v = [fval(z) for z in e]; allv += v; mins.append(min(abs(z) for z in v))
    w = sum(cmath.phase(b/a) for a, b in zip(allv, allv[1:] + allv[:1]))/(2*math.pi)
    return mins, w
rows = []; okF = True; first = None
for (XL, YB) in ((-1.42, -1.1), (-1.43, -1.1), (-1.44, -1.1), (-1.45, -1.1), (-1.48, -1.1), (-1.48, -1.2), (-1.52, -1.4)):
    mins, w = rect(XL, 0.55, YB, 1.0); cap = math.pi*(math.pi/2 + XL)
    if first is None: first = mins[0]
    rows.append("[%.2f, 0.55] x [%.1f, 1.0]: left %.4f, bottom %.4f, right %.4f, top %.4f, winding %.3f, pi x distance to the branch point %.4f" % (XL, YB, mins[0], mins[1], mins[2], mins[3], w, cap))
    okF &= abs(w - 2) < 1e-6
prox = []
for (XL, YB, R) in ((-1.44, -1.1, 0.40), (-1.48, -1.2, 0.43), (-1.52, -1.4, 0.46)):
    best = (9.0, None); N = 200
    for i in range(N + 1):
        xx = XL + (0.55 - XL)*i/N
        for j in range(N + 1):
            yy = YB + (1.0 - YB)*j/N; a = abs(fval(complex(xx, yy)))
            if a <= R:
                uh = abs(complex(xx + math.pi/2, yy)); v = math.pi*uh - (R - a)
                if v < best[0]: best = (v, (xx, yy, a))
    prox.append("R = %.2f in [%.2f, 0.55] x [%.1f, 1.0]: %.3f (at u = %.3f%+.3fi, |f| = %.3f)" % (R, XL, YB, best[0], best[1][0], best[1][1], best[1][2])); okF &= best[0] > 0.3
report("the gain that the cut needs: gamma > V (sigma/(2m) - m/36), largest %.4f at sigma = %.3f, positive up to sigma = %.2f; the form of v212 (gain 0.157 in varkappa) suffices up to sigma = %.3f; "
       "smallest |f| on the four sides of rectangles (1500 points a side): %s; the smallest value of pi |uhat| - (R - |f(u)|) over the grid points with |f(u)| <= R: %s" % (need[kk], sg[kk], cross, low, " | ".join(rows), "; ".join(prox)), okF and abs(first - 0.38663) < 1e-4 and 0.395 < need[kk] < 0.396,
       "[%.0f s]" % (time.time() - T0))
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", all(ALL))
