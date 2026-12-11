#!/usr/bin/env python3
"""
Addendum v218: the series at q = -1 of the odd-even partitions, cut at sqrt(n)/2 terms, in every direction of a wide sector
(Lemmas P268 to P271), and the coefficients c(n) of theta_4 * O down to the terms of the fourth roots of unity (Theorem 231).

  Phi_i(u) = -u^2/2 + Li_2(i e^{iu})/2,  uhat = u + pi/2,  f = A_1 - Phi_i,  A_1 = iV/2,  V = Cl_2(pi/3),  x_0 = -pi/6,
  G_i = [-1.42, 0.55] x [-1.1, 1.0] (v212),  tau = t(1 + i sigma) = |tau| e^{i phi},
  gamma(sigma) = max(0, V sigma/(2m) - V m/16) + 0.02,  m = sqrt(1 + sigma^2),  0.4 <= sigma <= 8.

Part A (numerical, mpmath): Lemma P268, the rotated Laplace integral and the dual factor
Part B (certified: python-flint balls at grid points, with the Lipschitz constants proved in the addendum)
  B1  |f| >= 0.3855 on the boundary of G_i, winding number 2                      (Lemma P269 (a); the computation C1 of v212)
  B2  the point x_b (uhat = 0.19), the point p and Xi* = f(p)                     (Lemma P269 (b))
  B3  the ray Gamma_R from p in the direction e^{i pi/6}                          (Lemma P269 (c))
  B4  K: on Z = {uhat in G_i: Im uhat >= tan(20 deg) Re uhat}, f is outside the sets Y_phi, 0.4 <= sigma <= 8   (Lemma P269 (d))
  B5  the inequalities in sigma of Lemma P269 (e)
Part C (numerical): the expansion of g_i in complex directions; c(n) against the cut series and the term of the fourth roots
Part D: the exponents in the proof of Theorem 231 (arithmetic)
Usage: python3 cut.py        (about 2 minutes; python-flint, numpy, mpmath)
"""
import math, sys, os, time
from fractions import Fraction as Fr
import numpy as np
from flint import acb, arb, ctx
from mpmath import mp, mpf, mpc, quad, polylog, exp, log, sqrt, pi, clsin, besseli, nstr, re, gamma as mpgamma, inf

T0 = time.time(); ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name + (("   " + extra) if extra else "")); sys.stdout.flush()
DEG = math.pi/180

# ------------------------------------------------------------------ Part A
print("A. Lemma P268 (numerical)")
mp.dps = 25
Im = mpc(0, 1)
def y(w): return w/(1 - w)
def Fn(n, uh, s): return (y(exp(Im*(uh + s/(pi*n)))) + y(exp(Im*(uh - s/(pi*n)))))/2
tau = mpf('0.5')*exp(Im*pi/4); uh = mpc('1.0', '0.3'); e = exp(Im*pi/4)
rows = []; okA = True
for n in (1, 2):
    I_real = quad(lambda r: exp(-r/tau)*Fn(n, uh, r), [0, 2, 6, 12, 30, 80])
    I_ray = quad(lambda r: exp(-r*e/tau)*Fn(n, uh, r*e)*e, [0, 2, 6, 12, 30, 80])
    res = pi*pi*n*sum(exp(-pi*n*(uh - 2*pi*k)/tau) for k in range(0, -4, -1))
    d = abs(I_real - I_ray - res); okA &= d < mpf(10)**(-12)*max(1, abs(res)) + mpf(10)**(-14)
    rows.append("n = %d: real ray - rotated ray = %s, pi^2 n sum_k ztilde_k^n = %s (difference %s)" % (n, nstr(I_real - I_ray, 8), nstr(res, 8), nstr(d, 2)))
report("the rotation for one n (tau = 0.5 e^{i pi/4}, uhat = 1 + 0.3i)", okA, "; ".join(rows))

def lhs(uh, tau, kmax=3):
    Q = exp(-2*tau); z = exp(Im*uh); prod = mpc(1); j = 0
    while True:
        fac = 1 - z*Q**j; prod *= fac; j += 1
        if abs(z*Q**j) < mpf(10)**(-30): break
    d = mpc(1)
    for k in range(0, -kmax, -1): d *= 1 - exp(-pi*(uh - 2*pi*k)/tau)
    return d/prod
def rhs(uh, tau, N=160):
    ph = mp.arg(tau); e = exp(Im*ph); z = exp(Im*uh); tot = mpc(0)
    for n in range(1, N + 1):
        tot += quad(lambda r: exp(-r*e/tau)*Fn(n, uh, r*e)*e, [0, 1, 3, 8, 20, 60])/(pi*pi*n*n)
    tail = (mp.zeta(2) - sum(mpf(1)/(k*k) for k in range(1, N + 1)))/(pi*pi)
    tot += tau*y(z)*tail                                    # F_n -> y(z) for large n
    return exp(polylog(2, z)/(2*tau) - log(1 - z)/2 + tot)
mp.dps = 18
rows = []; okA2 = True
for uh, tau in ((mpc('0.747', '-0.2'), mpf('0.25')*exp(Im*pi/3)), (mpc('1.3', '-0.15'), mpf('0.3')*exp(Im*pi*2/5)), (mpc('1.0', '0.3'), mpf('0.5')*exp(Im*pi/4))):
    a = lhs(uh, tau); b = rhs(uh, tau); zt = abs(exp(-pi*uh/tau)); okA2 &= abs(a/b - 1) < 2e-6
    rows.append("uhat = %s, tau = %s e^{%s i}: quotient - 1 = %s (|ztilde_0| = %s)" % (nstr(uh, 4), nstr(abs(tau), 3), nstr(mp.arg(tau), 4), nstr(abs(a/b - 1), 2), nstr(zt, 3)))
report("1/(z;Q)_inf * prod_k (1 - ztilde_k) against (1-z)^(-1/2) e^{Li_2(z)/(2 tau)} exp(int over the rotated ray), two points below the real axis and one above", okA2,
       "; ".join(rows) + "   [%.0f s]" % (time.time() - T0))

# ------------------------------------------------------------------ Part B
print("B. certified inequalities (Lemma P269)")
ctx.prec = 100
PI = arb.pi(); I = acb(0, 1)
Vb = (I*PI/3).exp().polylog(2).imag
A1b = I*Vb/2
V = float(Vb.mid())
def q2a(x): return arb(x.numerator)/x.denominator
def fhat(uh):                                              # f as a function of uhat = u + pi/2
    u = uh - PI/2
    return A1b + u*u/2 - (I*uh).exp().polylog(2)/2
LIP = 6                                                    # |f'| <= 6 on G_i (Lemma P248 (a) of v212)
# B1: the boundary of G_i = [-1.42, 0.55] x [-1.1, 1.0] (in u)
XL, XR, YB, YT = Fr(-142, 100), Fr(55, 100), Fr(-11, 10), Fr(1); d = Fr(2, 10000)
def frange(a, b, st):
    out = []; x = a
    while x < b: out.append(x); x += st
    return out
bd = [(x, YB) for x in frange(XL, XR, d)] + [(XR, yy) for yy in frange(YB, YT, d)] + [(XL + XR - x, YT) for x in frange(XL, XR, d)] + [(XL, YB + YT - yy) for yy in frange(YB, YT, d)]
vals = [fhat(acb(q2a(x), q2a(yy)) + PI/2) for x, yy in bd]
mn = min(float(abs(v).lower()) for v in vals)
wind = arb(0)
for k in range(len(vals)): wind += (vals[(k + 1) % len(vals)]/vals[k]).arg()
wind = wind/(2*PI)
RHO_G = 0.3855
report("B1: %d points on the boundary of G_i, spacing 2e-4: min |f| = %.4f, so |f| >= %.4f there (needed: %.4f); winding number %s"
       % (len(bd), mn, mn - LIP*float(d)/2, RHO_G, wind.str(8)), mn - LIP*float(d)/2 > RHO_G and wind.contains(2) and float(wind.rad()) < 1e-6, "[%.0f s]" % (time.time() - T0))

# B2: the points
XB = Fr(19, 100)                                           # uhat of x_b
Xb = fhat(acb(q2a(XB)))
xb_abs = float(abs(Xb).upper()); xb_re, xb_im = float(Xb.real.mid()), float(Xb.imag.mid())
mp.dps = 40
def f_mp(u): return mpc(0, clsin(2, pi/3)/2) + u*u/2 - polylog(2, mpc(0, 1)*exp(mpc(0, 1)*u))/2
def fp_mp(u): return u + mpc(0, 0.5)*log(1 - mpc(0, 1)*exp(mpc(0, 1)*u))
pm = -pi/6 + mpf('0.9')*exp(mpc(0, 1)*pi/12); tgt = mpf('0.375')*exp(mpc(0, 1)*pi/3)
for _ in range(80): pm = pm - (f_mp(pm) - tgt)/fp_mp(pm)
PRE, PIM = Fr(int(mp.nint(pm.real*10**12)), 10**12), Fr(int(mp.nint(pm.imag*10**12)), 10**12)   # p, a rational point (in u)
pb = acb(q2a(PRE), q2a(PIM)); Xs = fhat(pb + PI/2)
rho_s_lo, rho_s_hi = float(abs(Xs).lower()), float(abs(Xs).upper()); th_s = Xs.arg(); th_lo, th_hi = float(th_s.lower()), float(th_s.upper())
phat_re = float(PRE) + math.pi/2; phat_im = float(PIM)
report("B2: x_b (uhat = 0.19): |f(x_b)| <= %.5f < 0.385, f(x_b) = %.6f + %.6f i (argument %.3f deg); p = %s + %s i (uhat = %.6f + %.6f i, inside G_i, argument of uhat %.2f deg), "
       "Xi* = f(p): |Xi*| in [%.9f, %.9f], arg Xi* in [%.9f, %.9f] deg"
       % (xb_abs, xb_re, xb_im, math.degrees(math.atan2(xb_im, xb_re)), str(float(PRE)), str(float(PIM)), phat_re, phat_im, math.degrees(math.atan2(phat_im, phat_re)), rho_s_lo, rho_s_hi, th_lo/DEG, th_hi/DEG),
       xb_abs < 0.385 and 0.3749 < rho_s_lo and rho_s_hi < 0.3751 and 59.999*DEG < th_lo and th_hi < 60.001*DEG and float(XL) < float(PRE) < float(XR) and 0.3 < float(PIM) < 1
       and math.atan2(phat_im, phat_re) < 20*DEG and phat_re > math.pi/3)

# B3: the ray Gamma_R: u = p + r e^{i pi/6}
hR = Fr(1, 1000); RMAX = 14
e6 = acb(arb(3).sqrt()/2, arb(1)/2)
pabs = math.hypot(float(PRE), float(PIM))
okR = True; amin, amax, fmin = 1e9, -1e9, 1e9
for k in range(RMAX*1000 + 1):
    r = q2a(k*hR); v = fhat(pb + e6*r + PI/2); av = float(abs(v).lower())
    L = pabs + float(k*hR) + float(hR) + 0.676              # |f'| <= |u| + |log(1 - w)|/2, |w| <= e^{-0.3}
    sl = L*float(hR)
    a_lo = float(v.arg().lower()) - (math.pi/2)*sl/av; a_hi = float(v.arg().upper()) + (math.pi/2)*sl/av
    amin = min(amin, a_lo); amax = max(amax, a_hi); fmin = min(fmin, av - sl)
okR = fmin >= 0.37 and amin >= 55*DEG and amax <= 68*DEG
dl = 2*pabs/RMAX + (pabs**2 + V + 2*1.1*math.exp(-0.3 - RMAX/2))/RMAX**2      # f = (r^2/2) e^{i pi/3} (1 + delta), |delta| <= dl, for r >= RMAX
report("B3: on Gamma_R, 0 <= r <= %d (step 1e-3, with the Lipschitz bound): |f| >= %.4f, arg f in [%.2f, %.2f] deg (needed: 0.37, [55, 68]); for r >= %d: f = (r^2/2) e^{i pi/3} (1 + delta), |delta| <= %.4f, "
       "so |f| >= %.1f and |arg f - 60 deg| <= %.2f deg" % (RMAX, fmin, amin/DEG, amax/DEG, RMAX, dl, RMAX**2/2*(1 - dl), math.degrees(math.asin(dl))),
       okR and dl < 0.08 and RMAX**2/2*(1 - dl) > 80, "[%.0f s]" % (time.time() - T0))

# gamma and the grids in sigma
SA, SB = 0.4, 8.0
def gam_s(s): m = np.sqrt(1 + s*s); return np.maximum(0.0, V*s/(2*m) - V*m/16) + 0.02
def gam_p(ph): return np.maximum(0.0, (V/2)*np.sin(ph) - (V/16)/np.cos(ph)) + 0.02
PA, PB = math.atan(SA), math.atan(SB)

# B4: K. Y_phi^(1) = {phi <= arg <= 90 deg, Re(e^{-i phi} Xi) <= gamma}, Y_phi^(2) = {theta* <= arg <= phi, the same}; the distance of Xi from Y is at least
#     max(Re(e^{-i phi} Xi) - gamma, distance from the sector)
hK = Fr(1, 250); T20 = math.tan(20*DEG)
xs = [Fr(1508, 10000) + k*hK for k in range(0, 493)] + [Fr(21208, 10000)]
ys = [k*hK for k in range(0, 251)]
pts = [(x, yy) for x in xs for yy in ys if float(yy) >= T20*float(x) - float(hK)]
Fv = np.array([complex(float(v.real.mid()), float(v.imag.mid())) for v in (fhat(acb(q2a(x), q2a(yy))) for x, yy in pts)])
rho = np.abs(Fv); th = np.angle(Fv)
def sectdist(rho, th, a, b):
    gap = np.where(th < a, a - th, np.where(th > b, th - b, 0.0))
    return np.where(gap < np.pi/2, rho*np.sin(gap), rho)
dph = 0.001; PH = np.arange(PA, PB + dph, dph); best = np.full(len(Fv), np.inf); THS = th_lo
for ph in PH:
    val = rho*np.cos(th - ph) - gam_p(ph)
    mm = np.maximum(val, sectdist(rho, th, ph, 90*DEG))
    if ph > THS: mm = np.minimum(mm, np.maximum(val, sectdist(rho, th, THS - 1e-9, ph)))
    best = np.minimum(best, mm)
slack_u = LIP*float(hK)/math.sqrt(2); need = slack_u + (rho + slack_u + 4.3)*dph/2      # D is 1-Lipschitz in Xi, and (|Xi| + |gamma'|)-Lipschitz in phi, |gamma'| <= 4.3
kmin = int(np.argmin(best - need))
report("B4: %d points of Z (spacing 0.004): the smallest lower bound for the distance of f from the sets Y_phi is %.4f (at uhat = %.3f + %.3f i, f = %.3f e^{%.1f deg i}); "
       "needed there: above %.4f (the Lipschitz bounds in u and in phi); largest |f| on the grid %.2f" % (len(pts), best[kmin], float(pts[kmin][0]), float(pts[kmin][1]), rho[kmin], th[kmin]/DEG, need[kmin], rho.max()),
       bool(np.all(best > need + 0.01)), "[%.0f s]" % (time.time() - T0))

# B5: inequalities in sigma (grid 1e-4; all functions have derivatives below 1 in sigma)
sg = np.arange(SA, SB + 5e-5, 1e-4); ph = np.arctan(sg); g = gam_s(sg)
m1 = (xb_re*np.cos(ph) + xb_im*np.sin(ph) - g).min()
m2 = (rho_s_lo*np.cos(np.maximum(abs(th_lo - ph), abs(th_hi - ph))) - g).min()
m3 = (0.37*np.minimum(np.cos(55*DEG - ph), np.cos(68*DEG - ph)) - g).min()
m4 = ((math.pi**2/3)*np.cos(ph) - g).min()
xh = [Fr(19, 100) + k*Fr(1, 400) for k in range(0, int((math.pi/3 - 0.19)*400) + 2)]
fx = np.array([complex(float(v.real.mid()), float(v.imag.mid())) for v in (fhat(acb(q2a(x))) for x in xh)]); xhf = np.array([float(x) for x in xh])
G5 = (fx.real[None, :]*np.cos(ph)[:, None] + fx.imag[None, :]*np.sin(ph)[:, None] + math.pi*xhf[None, :]*np.cos(ph)[:, None] - g[:, None])
m5 = G5.min()
mg = (g/np.cos(th_hi - ph)).max()
report("B5: for 0.4 <= sigma <= 8 (grid 1e-4): Re(e^{-i phi} f(x_b)) - gamma >= %.4f; |Xi*| cos(theta* - phi) - gamma >= %.4f; 0.37 min(cos(55 deg - phi), cos(68 deg - phi)) - gamma >= %.4f; "
       "(pi^2/3) cos phi - gamma >= %.4f; Re(e^{-i phi} f(x)) + pi xhat cos phi - gamma >= %.4f for 0.19 <= xhat <= pi/3 (step 0.0025); largest gamma: %.4f at sigma = %.3f; largest |Xi^+| = gamma/cos(theta* - phi): %.4f"
       % (m1, m2, m3, m4, m5, g.max(), sg[g.argmax()], mg), m1 > 0.01 and m2 > 0.03 and m3 > 0.02 and m4 > 0.3 and m5 > 0.1 + 9.2*0.00125 and g.max() < 0.334 and mg < 0.3749)

# ------------------------------------------------------------------ Part C
print("C. numerics")
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v214"))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v45"))
from large_orders import engine
NB = 60
co = engine(-1, NB)
mp.dps = 60
Vm = clsin(2, pi/3); A1 = mpc(0, Vm/2); yy0 = mpc(-0.5, -sqrt(3)/2)
beta = [(mpf(u.numerator)/u.denominator + (mpf(v.numerator)/v.denominator)*yy0)*mpf(2)**j for j, (u, v) in enumerate(co)]
def gi(tau):
    Q = exp(-2*tau); tot = mpc(0); poch = mpc(1); m = 0; tol = mpf(10)**(-mp.dps + 8)
    while True:
        term = mpc(0, 1)**m*exp(-tau*m*(m + 1)/2)/poch; tot += term
        if m > 10 and abs(term) < tol*max(abs(tot), 1): break
        m += 1; poch *= 1 - Q**m
    return tot
mp.dps = 110
rows = []; okC = True; RD = mpf('0.385')
for s in (0.5, 1, 2, 4, 8):
    tau = mpf('0.07')*exp(mpc(0, 1)*mp.atan(s)); val = gi(tau)*exp(-A1/tau)/sqrt(2/sqrt(3))
    part = mpc(0); out = []
    for J in range(0, 13):
        if J in (4, 8, 12):
            rem = abs(val - part); bound = mpgamma(J + mpf(1)/2)*(abs(tau)/RD)**J; okC &= rem < bound
            out.append("J = %d: %s (%s of the next term; Gamma(J+1/2)(|tau|/0.385)^J = %s)" % (J, nstr(rem, 3), nstr(rem/abs(beta[J]*tau**J), 3), nstr(bound, 3)))
        part += beta[J]*tau**J
    rows.append("sigma = %s: " % s + ", ".join(out))
report("|g_i e^{-A_1/tau} (2/sqrt 3)^{-1/2} - sum_{j<J} beta_j tau^j| at |tau| = 0.07 in five directions", okC, "; ".join(rows) + "   [%.0f s]" % (time.time() - T0))

NMAX = 6500
def series_O(N):
    tot = [0]*(N + 1); P = [0]*(N + 1); P[0] = 1; m = 0
    while m*(m + 1)//2 <= N:
        if m > 0:
            for i in range(2*m, N + 1): P[i] += P[i - 2*m]
        T = m*(m + 1)//2
        for i in range(0, N + 1 - T): tot[i + T] += P[i]
        m += 1
    return tot
OE = series_O(NMAX)
def cc(n):
    s = OE[n]; j = 1
    while j*j <= n: s += 2*(-1)**j*OE[n - j*j]; j += 1
    return s
mp.dps = 60
c3 = sqrt(2/sqrt(3))
def Bh(j, A, n): return (A/n)**(mpf(2*j + 1)/4)*besseli(-j - mpf(1)/2, 2*sqrt(A*n))
def CJ(J, n): return (-1)**n*sqrt(pi)*re((1 + mpc(0, 1))*c3*sum(beta[j]*Bh(j, A1, n) for j in range(J)))
dplus = mpc(0, 1)*(3*(2 + sqrt(3)))**(-mpf(1)/4); dminus = (3*(2 - sqrt(3)))**(-mpf(1)/4)
def F4(n):
    w = sqrt(Vm*n)/2
    return exp(w)/(2*sqrt(mpf(n)))*re(mpc(0, 1)**(-n)*(1 - mpc(0, 1))*(dplus*exp(mpc(0, 1)*w) + dminus*exp(-mpc(0, 1)*w)))
rows = []; okT = True; mxr = mpf(0)
for n in (400, 401, 402, 403, 1600, 1601, 1602, 1603, 3600, 3601, 6400, 6401, 6402, 6403):
    J = int(mp.floor(sqrt(n)/2)); dd = cc(n) - CJ(J, n); sc = exp(sqrt(Vm*n)/2)/sqrt(mpf(n)); r3 = (dd - F4(n))/sc*sqrt(mpf(n)); mxr = max(mxr, abs(r3))
    rows.append("n = %d (J = %d): %s, %s, %s" % (n, J, nstr(dd/sc, 6), nstr(F4(n)/sc, 6), nstr(r3, 3)))
    okT &= abs(r3) < 1
report("c(n) - C_J(n) and F_4(n), both divided by e^{sqrt(Vn)/2}/sqrt n, and their difference times sqrt n (J = floor(sqrt n / 2); c(0..9) = %s)" % str([cc(k) for k in range(10)]),
       okT and [cc(k) for k in range(10)] == [1, -1, -2, 2, -2, 4, -3, 5, -5, 3], "; ".join(rows) + "; largest |difference| sqrt n: %s   [%.0f s]" % (nstr(mxr, 3), time.time() - T0))
n = 6400; J = 40
rows = []
for JJ in (20, 30, 40, 50, 60):
    rows.append("J = %d: %s" % (JJ, nstr((cc(n) - CJ(JJ, n) - F4(n))/(exp(sqrt(Vm*n)/2)/mpf(n)), 4)))
report("n = 6400: (c(n) - C_J(n) - F_4(n)) n e^{-sqrt(Vn)/2} for other cuts J", True, ", ".join(rows))

# ------------------------------------------------------------------ Part D
print("D. the exponents of Theorem 231 (in units of 1/t, t = sqrt(V)/(4 sqrt n); e^{nt} = e^{V/(16t)} included; the limit is V/8)")
R = 0.385; KJ = math.sqrt(V)/8; LIM = V/8
a = lambda s: s*V/(2*(1 + s*s)); mm_ = lambda s: np.sqrt(1 + s*s)
s1 = np.arange(SA, SB + 5e-5, 1e-4)
x_cut = (V/16 + a(s1) + KJ*(np.log(KJ*mm_(s1)/R) - 1)).max() + 1e-4
x_gam = (V/16 + a(s1) - gam_s(s1)/mm_(s1)).max() + 1e-4
low = 0.9*(1 + math.log(R/(0.9*0.334)))
s0 = np.arange(0, SA + 5e-5, 1e-4)
x_p250 = (V/16 + a(s0) - 0.157/(1 + s0*s0)).max() + 1e-4
x_p250J = (V/16 + a(s0) + KJ*(np.log(KJ*(1 + s0*s0)/0.28) - 1)).max() + 1e-4
x_far = V/16 + a(8.0); x_wrong = V/16 + 0.035; x_rest = V/16 + math.pi**2/180; x_iend = V/16 + math.sqrt(15)*V/128; x_ierr = V/16 + 0.035/4; x_up = V/16 + V/(8*math.sqrt(15))
x_th = (V/16 + a(s1) - math.pi**2/(1 + s1*s1)).max()
mx = max(x_cut, x_gam, x_p250, x_p250J, x_far, x_wrong, x_rest, x_iend, x_ierr, x_up, x_th)
report("kappa_J = sqrt(V)/8 = %.5f (J = floor(sqrt n/2)); kappa_J m(8)/(e R) = %.4f < 1; 0.9 (1 + ln(R/(0.9 gamma_max))) = %.3f >= 1; exponents: cut on [0.4, 8]: %.5f; e^{-gamma/|tau|} on [0.4, 8]: %.5f; "
       "[0, 0.4] (Lemma P250 of v212): %.5f and %.5f; [8, 15]: %.5f; wrong side: %.5f; theta_3 correction: %.5f; rest of the circle: %.5f; at +-i: ends %.5f, upper ray %.5f, error term %.5f; "
       "largest: %.5f; V/8 = %.5f; margin %.5f" % (KJ, KJ*math.sqrt(65)/(math.e*R), low, x_cut, x_gam, x_p250, x_p250J, x_far, x_wrong, x_th, x_rest, x_iend, x_up, x_ierr, mx, LIM, LIM - mx),
       KJ*math.sqrt(65)/(math.e*R) < 1 and low >= 1 and mx < LIM - 5e-4)
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", all(ALL))
