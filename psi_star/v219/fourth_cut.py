#!/usr/bin/env python3
"""
Addendum v219: the series of the fourth roots of unity, cut at sqrt(n)/8 terms (Lemmas P272, P273, Theorem 232), and the
comparison of F_4 with the main term of Folsom, Males, Rolen and Storzer for V_1(n) (Corollary 83).

  G_c(tau) = sum_m c^m e^{-tau m(m+1)/2}/(-Q; -Q)_m,  Q = e^{-2 tau},  z = e^{i pi/4},  c = +-z,
  Phi4(u) = Phi_i(2u)/4,  saddle -pi/12, value iV/8,  V = Cl_2(pi/3).

Part A (numerical): Lemma P272, the Laplace form of 1/(w; -Q)_inf
Part B: the recipe (R_4) of v215 to the order 12: b_j^+-, d_j^+-; the constants of v215; the growth of d_j^+-
Part C (numerical): G_c against its expansion in four directions
Part D: c(n) against the two cut series; V_1(n) and the formula of FMRS; p(n)
Part E: the exponents of Theorem 232 (arithmetic)
Usage: python3 fourth_cut.py     (about 1 minute; mpmath, python-flint for the engine of v214)
"""
import sys, os, time, math
from mpmath import mp, mpf, mpc, quad, polylog, exp, log, sqrt, pi, clsin, besseli, nstr, re, im, bernoulli, factorial, gamma as mpgamma, conj, cos, sin, floor

T0 = time.time(); ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name + (("   " + extra) if extra else "")); sys.stdout.flush()
Im = mpc(0, 1)

# ------------------------------------------------------------------ Part A
print("A. Lemma P272 (numerical)")
mp.dps = 18
def y(w): return w/(1 - w)
def rho_int(zz, tau, N=160):
    """int_0^inf e^{-s/tau} rhohat(z, s) ds from the definition of rhohat (v210), real ray, |z| < 1"""
    tot = mpc(0)
    for n in range(1, N + 1):
        tot += quad(lambda s: exp(-s/tau)*(y(zz*exp(Im*s/(pi*n))) + y(zz*exp(-Im*s/(pi*n))))/2, [0, 1, 3, 8, 20, 60])/(pi*pi*n*n)
    tail = (mp.zeta(2) - sum(mpf(1)/(k*k) for k in range(1, N + 1)))/(pi*pi)
    return tot + tau*y(zz)*tail
rows = []; okA = True
for w, tau in ((mpf('0.8')*exp(Im*mpf('0.7')), mpf('0.3')*exp(Im*mpf('0.5'))), (mpf('0.7')*exp(Im*mpf('2.6')), mpf('0.4')*exp(-Im*mpf('0.3')))):
    Q = exp(-2*tau); prod = mpc(1); j = 0
    while abs(Q)**j > mpf(10)**(-25): prod *= 1 - w*(-Q)**j; j += 1
    lhs = 1/prod
    # rhohat4(w, s) = 2 rhohat(w, 2s) + rhohat(-w, s) - 2 rhohat(-w, 2s); int e^{-s/tau} 2 rhohat(w, 2s) ds = int e^{-s/(2 tau)} rhohat(w, s) ds
    I4 = rho_int(w, 2*tau) + rho_int(-w, tau) - rho_int(-w, 2*tau)
    rhs = exp(polylog(2, w*w)/(8*tau) - log(1 - w)/2 + I4)
    okA &= abs(lhs/rhs - 1) < 1e-7
    rows.append("w = %s, tau = %s: quotient - 1 = %s" % (nstr(w, 4), nstr(tau, 4), nstr(abs(lhs/rhs - 1), 2)))
report("1/(w; -Q)_inf against (1 - w)^(-1/2) e^{Li_2(w^2)/(8 tau)} exp(int e^{-s/tau} rhohat4 ds)", okA, "; ".join(rows) + "   [%.0f s]" % (time.time() - T0))

# ------------------------------------------------------------------ Part B
print("B. the recipe (R_4)")
mp.dps = 80
NJ = 12
def padd(a, b):
    n = max(len(a), len(b)); return [(a[k] if k < len(a) else 0) + (b[k] if k < len(b) else 0) for k in range(n)]
def pmul(a, b, dmax=None):
    out = [mpc(0)]*(len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0: continue
        for j, bj in enumerate(b): out[i + j] += ai*bj
    return out
def recipe4(w0, NJ):
    """c_j(w0), j <= NJ: tau = eps^2, X = eps x; S_4 = sum_p eps^p s_p(x); c_j = <E_{2j}>, <x^{2m}> = (2m-1)!!/Phi''^m"""
    P = 2*NJ
    s = [[mpc(0)] for _ in range(P + 1)]
    def add(p, deg, coef):
        if p > P: return
        while len(s[p]) <= deg: s[p].append(mpc(0))
        s[p][deg] += coef
    w2 = w0*w0
    for m in range(3, P + 3): add(m - 2, m, mpf(2)**(m - 3)*polylog(2 - m, w2)/factorial(m))
    add(1, 1, mpf(1)/2)
    for m in range(1, P + 1): add(m, m, polylog(1 - m, w0)/(2*factorial(m)))
    add(2, 0, mpf(1)/8)
    k = 1
    while 4*k - 2 <= P:
        bk = bernoulli(2*k)/factorial(2*k)
        for m in range(0, P - (4*k - 2) + 1):
            add(4*k - 2 + m, m, bk*(mpf(4)**(2*k - 1)*polylog(2 - 2*k - m, w0) - (mpf(4)**(2*k - 1) - mpf(2)**(2*k - 1))*polylog(2 - 2*k - m, -w0))/factorial(m))
        k += 1
    E = [[mpc(1)]]
    for p in range(1, P + 1):
        acc = [mpc(0)]
        for kk in range(1, p + 1): acc = padd(acc, [kk*c for c in pmul(s[kk], E[p - kk])])
        E.append([c/p for c in acc])
    Phi2 = -1 - w2/(2*(1 - w2))
    out = []
    for j in range(NJ + 1):
        tot = mpc(0); df = mpf(1)
        for mm in range(0, (len(E[2*j]) + 1)//2):
            if mm > 0: df *= (2*mm - 1)
            if 2*mm < len(E[2*j]): tot += E[2*j][2*mm]*df/Phi2**mm
        out.append(tot)
    return out
zz = exp(Im*pi/4); wp = exp(Im*pi/6); wm = -wp
bp = recipe4(wp, NJ); bm = recipe4(wm, NJ)
cp = sqrt(2/sqrt(3))*exp(-Im*pi/8)/sqrt(1 - wp); cm = sqrt(2/sqrt(3))*exp(-Im*pi/8)/sqrt(1 - wm)
dpl = [zz/2*(cp*bp[j] - cm*bm[j]) for j in range(NJ + 1)]
dmi = [conj(cp*bp[j] + cm*bm[j])/2 for j in range(NJ + 1)]
ap = (3*(2 + sqrt(3)))**(-mpf(1)/4); am = (3*(2 - sqrt(3)))**(-mpf(1)/4)
e1 = abs(bp[1] - mpc('0.122008467928146', '-0.495435569955204')) + abs(bm[1] - mpc('-0.45534180126148', '-0.16210223662187'))
e0 = abs(dpl[0] - Im*ap) + abs(dmi[0] - am) + abs(bp[0] - 1)
report("the coefficients to the order %d: b_1^+- as in v215 (difference %s), d_0^+ = i a_+, d_0^- = a_- (difference %s)" % (NJ, nstr(e1, 2), nstr(e0, 2)), e1 < 1e-13 and e0 < mpf(10)**(-60),
       "d_1^+ = %s, d_1^- = %s   [%.0f s]" % (nstr(dpl[1], 15), nstr(dmi[1], 15), time.time() - T0))
Vm = clsin(2, pi/3)
rows = []
for j in (4, 6, 8, 10, 12):
    rows.append("j = %d: %s, %s" % (j, nstr(abs(dpl[j]/dpl[j - 1])/j, 5), nstr(abs(dmi[j]/dmi[j - 1])/j, 5)))
report("the quotients |d_j/d_{j-1}|/j for d^+ and d^- (4/V = %s; the proved bound is K j! 0.096^-j, 1/0.096 = 10.4)" % nstr(4/Vm, 5), all(abs(dpl[j]) < factorial(j)*mpf('0.096')**(-j) for j in range(NJ + 1)), "; ".join(rows))

# ------------------------------------------------------------------ Part C
print("C. G_c against its expansion")
def G(c, tau):
    Qm = -exp(-2*tau); tot = mpc(0); poch = mpc(1); m = 0; tol = mpf(10)**(-mp.dps + 8)
    while True:
        term = c**m*exp(-tau*m*(m + 1)/2)/poch; tot += term
        if m > 10 and abs(term) < tol*max(abs(tot), 1): break
        m += 1; poch *= 1 - Qm**m
    return tot
mp.dps = 110
rows = []; okC = True; A4 = Im*Vm/8
for s in (0, 1, 2, mpf('3.8')):
    tau = mpf('0.03')*exp(Im*mp.atan(s)); out = []
    for c, bb, cc_ in ((zz, bp, cp), (-zz, bm, cm)):
        val = G(c, tau)*exp(-A4/tau)/cc_; part = mpc(0)
        for J in range(0, 9):
            if J in (4, 8):
                rem = abs(val - part); okC &= 0.3 < rem/abs(bb[J]*tau**J) < 3
                out.append("%s" % nstr(rem/abs(bb[J]*tau**J), 4))
            part += bb[J]*tau**J
    rows.append("sigma = %s: %s" % (nstr(s, 2), ", ".join(out)))
report("|G_c e^{-iV/(8 tau)}/c_+- - sum_{j<J} b_j tau^j| divided by the next term, |tau| = 0.03, c = z (J = 4, 8) and c = -z (J = 4, 8)", okC, "; ".join(rows) + "   [%.0f s]" % (time.time() - T0))

# ------------------------------------------------------------------ Part D
print("D. the coefficients")
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v214"))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v45"))
from large_orders import engine
co = engine(-1, 60)
mp.dps = 70
Vm = clsin(2, pi/3); A1 = mpc(0, Vm/2); y0 = mpc(-0.5, -sqrt(3)/2)
beta = [(mpf(u.numerator)/u.denominator + (mpf(v.numerator)/v.denominator)*y0)*mpf(2)**j for j, (u, v) in enumerate(co)]
NMAX = 6500
def series(N, sign):
    """sum_m q^{m(m+1)/2}/(sign q^2; q^2)_m: sign = +1 gives O (denominators 1 - q^{2k}), sign = -1 gives v_1 (denominators 1 + q^{2k})"""
    tot = [0]*(N + 1); P = [0]*(N + 1); P[0] = 1; m = 0
    while m*(m + 1)//2 <= N:
        if m > 0:
            for i in range(2*m, N + 1): P[i] += sign*P[i - 2*m]
        T = m*(m + 1)//2
        for i in range(0, N + 1 - T): tot[i + T] += P[i]
        m += 1
    return tot
OE = series(NMAX, 1); V1 = series(NMAX, -1)
def cc(n):
    s = OE[n]; j = 1
    while j*j <= n: s += 2*(-1)**j*OE[n - j*j]; j += 1
    return s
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
okL1 = all(cc(n) == (-1)**n*V1[n] - 2*PP[n] for n in range(0, NMAX + 1))
report("Ramanujan's identity c(n) = (-1)^n V_1(n) - 2 p(n) for n <= %d (V_1(0..7) = %s)" % (NMAX, str(V1[:8])), okL1)
c3 = sqrt(2/sqrt(3))
def Bh(j, A, n): return (A/n)**(mpf(2*j + 1)/4)*besseli(-j - mpf(1)/2, 2*sqrt(A*n))
def CJ(J, n): return (-1)**n*sqrt(pi)*re((1 + Im)*c3*sum(beta[j]*Bh(j, A1, n) for j in range(J)))
def C4(J4, n): return sqrt(pi)*re(Im**(-n)*(1 - Im)*sum(dpl[j]*Bh(j, Im*Vm/8, n) + dmi[j]*Bh(j, -Im*Vm/8, n) for j in range(J4)))
def F4(n):
    w = sqrt(Vm*n)/2
    return exp(w)/sqrt(mpf(2*n))*(ap*cos(w + pi/4 - pi*n/2) + am*cos(w + pi/4 + pi*n/2))
def FMRS(n):                                              # the main term of Theorem 1.3 of FMRS as recorded in v47: |V| = Cl_2/8, gamma^+ = a_-/2, gamma^- = a_+/2
    w = sqrt(Vm*n)/2; gp = am/2; gm = ap/2
    return (-1)**(n//2)/sqrt(mpf(n))*exp(w)*(gp + (-1)**n*gm)*(cos(w) - (-1)**n*sin(w))
mxid = max(abs((-1)**n*FMRS(n) - F4(n))/exp(sqrt(Vm*n)/2) for n in range(1, 200))
report("(-1)^n times the main term of Theorem 1.3 of FMRS equals F_4(n) (n < 200; largest difference / e^{w}: %s)" % nstr(mxid, 2), mxid < mpf(10)**(-60))
rows = []; okD = True
for n in (400, 401, 1600, 1601, 1602, 1603, 3600, 3601, 6400, 6401, 6402, 6403):
    J = int(floor(sqrt(n)/2)); J4 = int(floor(sqrt(n)/8)); w = sqrt(Vm*n)/2
    r1 = cc(n) - CJ(J, n) - F4(n); r4 = cc(n) - CJ(J, n) - C4(J4, n); rv = (-1)**n*V1[n] - C4(J4, n); rp = -2*PP[n] - CJ(J, n)
    v1 = ((-1)**n*V1[n] - F4(n))*n/exp(w)
    rows.append("n = %d (J = %d, J_4 = %d): %s | %s | %s | %s | %s" % (n, J, J4, nstr(r1*n/exp(w), 4), nstr(v1, 4), nstr(r4/exp(2*w/3), 3), nstr(rv/exp(2*w/3), 3), nstr(rp/exp(2*w/3), 3)))
    if n >= 1600: okD &= abs(r4) < exp(mpf('0.4')*sqrt(n)) and abs(r1*n/exp(w)) < 1
report("columns: (c - C_J - F_4) n e^{-w} | ((-1)^n V_1 - F_4) n e^{-w} | (c - C_J - C4_{J_4}) e^{-2w/3} | ((-1)^n V_1 - C4_{J_4}) e^{-2w/3} | (-2p - C_J) e^{-2w/3}   (w = sqrt(Vn)/2; e^{2w/3} = e^{sqrt(Vn)/3})", okD,
       "; ".join(rows) + "   [%.0f s]" % (time.time() - T0))
n = 6400; w = sqrt(Vm*n)/2; J = 40
rows = ["J_4 = %d: %s" % (J4, nstr(abs(cc(n) - CJ(J, n) - C4(J4, n))/exp(w), 3)) for J4 in (1, 2, 4, 6, 8, 10, 12)]
report("n = 6400: |c - C_40 - C4_{J_4}| e^{-w} for other cuts", True, ", ".join(rows) + "; e^{2w/3 - w} = %s" % nstr(exp(-w/3), 3))

# ------------------------------------------------------------------ Part E
print("E. the exponents of Theorem 232 (units 1/t, t = sqrt(V)/(4 sqrt n); the bound of the theorem is x* = V/16 + 4V/65)")
import numpy as np
V = float(Vm); XS = V/16 + 4*V/65
K4 = math.sqrt(V)/32; R4 = 0.096; S14 = 0.05; K04 = 0.0392
sg = np.arange(0, math.sqrt(15) + 5e-5, 1e-4); m2 = 1 + sg*sg; a4 = sg*V/(8*m2)
x_k0 = (V/16 + a4 - K04/m2).max()
x_J = (V/16 + a4 + K4*(np.log(K4*m2/R4) - 1)).max()
x_low = (V/16 + a4 - 0.9*S14*(1 + math.log(R4/(0.9*S14)))/m2).max()
x_end = V/16 + math.sqrt(15)*V/128; x_ray = V/32; x_wrong = V/16 + 0.035/4
x_231 = V/16 + 8*V/130
report("kappa_4 = sqrt(V)/32 = %.5f (J_4 = floor(sqrt n/8)); 4 kappa_4/(e 0.096) = %.4f < 1; exponents at +-i: e^{-kappa_0 varkappa}: %.5f; the cut at j = J_4: %.5f; at j = 0.9 sigma_1 varkappa: %.5f; "
       "ends of the sector %.5f; upper ray %.5f; other side %.5f; the largest exponent of Theorem 231 away from +-i: %.6f; x* = %.6f; 4 x*/sqrt(V) = %.6f; V/8 = %.5f"
       % (K4, 4*K4/(math.e*R4), x_k0, x_J, x_low, x_end, x_ray, x_wrong, x_231, XS, 4*XS/math.sqrt(V), V/8),
       4*K4/(math.e*R4) < 1 and max(x_k0, x_J, x_low, x_end, x_ray, x_wrong) < 0.116 and abs(x_231 - XS) < 1e-12 and 4*XS/math.sqrt(V) < 0.49985)
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", all(ALL))
