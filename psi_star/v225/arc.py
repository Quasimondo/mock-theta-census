#!/usr/bin/env python3
"""
Addendum v225: the arc at q = -1 at the level of the sixth roots of unity (statement (ii) of Corollary 88 of v221).
Circle |q| = e^(-t), t = sqrt(V)/(6 sqrt n), V = Cl_2(pi/3); e^(nt) = e^(V/(36t)); the level is e^(sqrt(Vn)/3) = e^(V/(18t)).

  f(u) = A_1 - Phi_i(u) = iV/2 + u^2/2 - Li_2(e^(i uhat))/2,  uhat = u + pi/2;   G'' = [-1.54, 0.75] x [-1.2, 1.2] (in u)
  tau = t(1 + i sigma) = |tau| e^(i phi),  m = sqrt(1 + sigma^2),  need(sigma) = V sigma/(2 m^2) - V/36
  gamma(sigma) = m (max(0, need(sigma)) + 0.0007)        (the gain of the Laplace form; 0.35 <= sigma <= 20)
  Y1_phi = {phi <= arg Xi <= 90 deg, Re(e^(-i phi) Xi) <= gamma},  Y2_phi = {60 deg <= arg Xi <= phi, Re(e^(-i phi) Xi) <= gamma}
  ell_phi(u) = Re(uhat) sin(phi) - Im(uhat) cos(phi)

Part A (certified: ball arithmetic at grid points, with the Lipschitz constants proved in the addendum): Lemma P285
  A1 the boundary of G'' and the winding number;  A2 the point x_flat = -1.47;  A3 the point p with f(p) = 0.47 e^(i pi/3);
  A4 the ray from p;  A5 the statement (K);  A6 the inequalities (e1) to (e7)
Part B (arithmetic, grids with derivative bounds): the exponents of Theorem 236
Part C (numerical): the remainder of the series at single points; the coefficients p(n) against C_J(n) + S_6(n); the polygon of Lemma P286 by continuation
Usage: python3 arc.py      (about 45 seconds; python-flint, numpy, mpmath)
"""
import sys, os, time, math
import numpy as np
from flint import acb, arb, ctx
from mpmath import mp, mpf, mpc, polylog, pi, exp, log, sqrt, clsin, nstr, besseli, re, cos, floor, gamma as mpgamma

T0 = time.time(); ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name + (("   " + extra) if extra else "")); sys.stdout.flush()

ctx.prec = 80
PI = arb.pi(); I = acb(0, 1)
Vb = (I*PI/3).exp().polylog(2).imag; A1b = I*Vb/2
V = float(Vb.mid())
def fu(u):                      # f at the point u (acb)
    return A1b + u*u/2 - (I*(u + PI/2)).exp().polylog(2)/2
def lo(x): return float(x.lower())
def hi(x): return float(x.upper())
def q(a, b=1): return arb(a)/b

LIP = 4.66                      # |f'| <= 4.66 on G' = [-1.54, 0.75] x [-1.4, 1.2] (Lemma P281 of v222)
R = 0.48                        # the radius of Theorem 235 of v222
RHO = 0.482                     # |f| >= 0.482 on the boundary
SA, S1 = 0.35, 20.0             # the range of sigma
DELTA0 = 0.0007
ELL0 = 0.004
def need_np(s): return V*s/(2*(1 + s*s)) - V/36
def gam_np(s): return np.sqrt(1 + s*s)*(np.maximum(0.0, need_np(s)) + DELTA0)

# ------------------------------------------------------------------ Part A
print("A. Lemma P285 (certified)")
# A1: the boundary of G''
XL, XR, YB, YT = q(-154, 100), q(75, 100), q(-12, 10), q(12, 10)
hb = q(1, 5000)
nx, ny = 11450, 12000
sides = [("bottom", [acb(XL + hb*k, YB) for k in range(nx)]), ("right", [acb(XR, YB + hb*k) for k in range(ny)]),
         ("top", [acb(XR - hb*k, YT) for k in range(nx)]), ("left", [acb(XL, YT - hb*k) for k in range(ny)])]
vals = []; mins = {}
for name, pts in sides:
    vv = [fu(u) for u in pts]; mins[name] = min(lo(abs(v)) for v in vv); vals += vv
wind = arb(0); maxstep = 0.0
for k in range(len(vals)):
    a, b = vals[k], vals[(k + 1) % len(vals)]
    wind += (b/a).arg(); maxstep = max(maxstep, hi(abs(b - a)))
wind /= 2*PI
bmin = min(mins.values()) - 6*0.0001
report("A1: boundary of G'' = [-1.54, 0.75] x [-1.2, 1.2]: %d points of spacing 2e-4; smallest |f| on the bottom, right, top, left side: %.4f, %.4f, %.4f, %.4f; so |f| >= %.4f on the boundary; "
       "largest step %.5f; winding number %s" % (len(vals), mins["bottom"], mins["right"], mins["top"], mins["left"], bmin, maxstep, wind.str(8)),
       bmin > RHO and wind.contains(2) and hi(wind.rad()) < 1e-6 and maxstep < 0.01, "[%.0f s]" % (time.time() - T0))

# A2: x_flat
XF = q(-147, 100)
wf = fu(acb(XF)); XFH = math.pi/2 - 1.47
report("A2: x_flat = -1.47 (xhat = %.4f): f = %.6f + %.6f i, |f| <= %.6f, argument %.3f deg" % (XFH, float(wf.real.mid()), float(wf.imag.mid()), hi(abs(wf)), math.degrees(float(wf.arg().mid()))),
       hi(abs(wf)) < 0.48 and lo(wf.real) > 0 and lo(wf.imag) > 0)

# A3: the point p
mp.dps = 40
Vm = clsin(2, pi/3); Im_ = mpc(0, 1)
f_mp = lambda u: Im_*Vm/2 + u*u/2 - polylog(2, Im_*exp(Im_*u))/2
fp_mp = lambda u: u + Im_*log(1 - Im_*exp(Im_*u))/2
pm = mpc('0.4754', '0.3471'); tgt = mpf('0.47')*exp(Im_*pi/3)
for _ in range(60): pm -= (f_mp(pm) - tgt)/fp_mp(pm)
PRE = int(mp.nint(pm.real*10**12)); PIM = int(mp.nint(pm.imag*10**12))
pb = acb(q(PRE, 10**12), q(PIM, 10**12)); Xs = fu(pb)
rho_lo, rho_hi = lo(abs(Xs)), hi(abs(Xs)); th_lo, th_hi = lo(Xs.arg()), hi(Xs.arg())
pre, pim = PRE/1e12, PIM/1e12; pabs = math.hypot(pre, pim)
report("A3: p = %.12f + %.12f i: f(p) = rho* e^{i theta*} with |rho* - 0.47| < 1e-9, |theta* - pi/3| < 1e-9; Im p >= 0.3, Re phat = %.4f > pi/3, arg phat = %.2f deg"
       % (pre, pim, pre + math.pi/2, math.degrees(math.atan2(pim, pre + math.pi/2))),
       abs(rho_lo - 0.47) < 1e-9 and abs(rho_hi - 0.47) < 1e-9 and abs(th_lo - math.pi/3) < 1e-9 and abs(th_hi - math.pi/3) < 1e-9
       and -1.54 < pre < 0.75 and 0.3 < pim < 1.2 and pre + math.pi/2 > math.pi/3)

# A4: the ray p + r e^{i pi/6}, 0 <= r <= 16; on it Im uhat >= Im p >= 0.3, so |f'| <= |u| + 0.676
hR = 0.001; RMAX = 16
e6 = acb(arb(3).sqrt()/2, arb(1)/2)
fmin_ray = 9.0; amin, amax = 9.0, -9.0
for k in range(RMAX*1000 + 1):
    v = fu(pb + e6*q(k, 1000)); av = lo(abs(v))
    sl = (pabs + k*hR + hR + 0.676)*hR
    fmin_ray = min(fmin_ray, av - sl)
    amin = min(amin, lo(v.arg()) - (math.pi/2)*sl/av); amax = max(amax, hi(v.arg()) + (math.pi/2)*sl/av)
dl = 2*pabs/RMAX + (pabs*pabs + V + 1.1*math.exp(-8))/RMAX**2
RAY_RHO, RAY_A1, RAY_A2 = 0.468, math.radians(59.7), math.radians(66.0)
report("A4: the ray from p, 16001 points r = k/1000 <= 16: |f| >= %.5f, %.3f deg <= arg f <= %.3f deg; for r >= 16: f = (r^2/2) e^{i pi/3} (1 + delta), |delta| <= %.4f"
       % (fmin_ray, math.degrees(amin), math.degrees(amax), dl), fmin_ray > RAY_RHO and amin > RAY_A1 and amax < RAY_A2 and dl < 0.08, "[%.0f s]" % (time.time() - T0))

# A5: (K).  Nodes uhat = (pi/2 - 1.54 + a h) + i b h, 0 <= a <= 1145, 0 <= b <= 600, h = 0.002: they cover the part Im uhat >= 0 of the closed G''.
h = 0.002; NA, NB_ = 1145, 600
XLh = PI/2 - q(154, 100)
slack_u = LIP*h/math.sqrt(2)
BY = 0.46                       # Y1 and Y2 lie in |Xi| <= 0.46 (addendum)
cx = []; cy = []; cf = []; nfar = 0; kerr = 0.0
for a in range(NA + 1):
    xa = XLh + q(a, 500)
    for b in range(NB_ + 1):
        v = fu(acb(xa, q(b, 500)) - PI/2)
        if lo(abs(v)) > BY + slack_u + 1e-9: nfar += 1; continue
        kerr = max(kerr, hi(v.real.rad()) + hi(v.imag.rad()))
        cx.append(float(xa.mid())); cy.append(b*h); cf.append(complex(float(v.real.mid()), float(v.imag.mid())))
cx = np.array(cx); cy = np.array(cy); cf = np.array(cf); crho = np.abs(cf); cth = np.angle(cf)
print("     (K): %d nodes, %d of them with |f| > 0.46 + %.4f, %d candidates   [%.0f s]" % ((NA + 1)*(NB_ + 1), nfar, slack_u, len(cf), time.time() - T0)); sys.stdout.flush()
def sectdist(rho, th, a, b):
    gap = np.where(th < a, a - th, np.where(th > b, th - b, 0.0))
    return np.where(gap < math.pi/2, rho*np.sin(gap), rho)
dsK = 0.002
SK = np.arange(SA, S1 + dsK/2, dsK); SK[-1] = S1
UMAX = math.hypot(math.pi/2 + 0.75, 1.2)       # |uhat| <= 2.62 on G''
GS = 0.51                                       # |d gamma/d sigma| <= 0.51
THS = th_lo - 1e-9
worst = (9.0, 0, 0, 0); used = 0; Dmin = 9.0; Dat = {}; slast = 0.0
for s in SK:
    ph = math.atan(s); g = float(gam_np(s))
    msk = cx*math.sin(ph) - cy*math.cos(ph) <= ELL0 + h/math.sqrt(2) + UMAX*dsK/2 + 1e-12
    if not msk.any(): continue
    r = crho[msk]; t_ = cth[msk]; used += int(msk.sum()); slast = max(slast, float(s))
    val = r*np.cos(t_ - ph) - g
    D = np.minimum(np.maximum(val, sectdist(r, t_, ph, math.pi/2)), np.maximum(val, sectdist(r, t_, min(THS, ph), ph)))
    mar = D - slack_u - (r + slack_u + GS)*dsK/2 - kerr - 1e-9
    k = int(mar.argmin()); Dmin = min(Dmin, float(D.min()))
    for s0 in (0.35, 0.5, 1.0, 2.5, 5.5, 20.0):
        if abs(s - s0) < 1e-9: Dat[s0] = float(D.min())
    if mar[k] < worst[0]: worst = (float(mar[k]), s, float(cx[msk][k]), float(cy[msk][k]))
report("A5: (K) for %d values sigma = 0.35 + 0.002 k <= 20 and the candidates with ell_phi <= ell_0 + allowance (%d pairs): smallest D = %.4f; smallest value of D minus the allowances "
       "(4.66 h/sqrt 2 = %.4f in u, (|f| + %.4f + 0.51) 0.001 in sigma): %.4f, at sigma = %.3f, uhat = %.3f + %.3f i; smallest D at sigma = %s: %s; for sigma > %.3f no candidate has ell_phi <= ell_0 + allowance" % (len(SK), used, Dmin, slack_u, slack_u, worst[0], worst[1], worst[2], worst[3],
          ", ".join("%g" % s0 for s0 in sorted(Dat)), ", ".join("%.4f" % Dat[s0] for s0 in sorted(Dat)), slast),
       worst[0] > 0.01 and kerr < 1e-15, "[%.0f s]" % (time.time() - T0))

# A6: the inequalities, sigma = 0.35 + k/1000
ds = 0.001
SG = np.arange(SA, S1 + ds/2, ds); SG[-1] = S1
PH = np.arctan(SG); GAM = gam_np(SG); CO, SI = np.cos(PH), np.sin(PH)
gmax = float(GAM.max()); sgmax = float(SG[GAM.argmax()])
e1 = lo(wf.real)*CO + lo(wf.imag)*SI - GAM - 1.0*ds/2
e2 = rho_lo*np.cos(np.abs(PH - math.pi/3) + 1e-8) - GAM - 1.0*ds/2
e3 = RAY_RHO*np.minimum(np.cos(RAY_A1 - PH), np.cos(RAY_A2 - PH)) - GAM - 1.0*ds/2
e4 = (math.pi**2/3)*CO - GAM - 2.0*ds/2
dx = 0.0002
NXH = int(math.floor((math.pi/3 - XFH)/dx))
xh_b = [PI/2 - q(147, 100) + q(k, 5000) for k in range(NXH + 1)] + [PI/3]
fr = [fu(acb(x) - PI/2) for x in xh_b]
fre = np.array([lo(v.real) for v in fr]); fim = np.array([lo(v.imag) for v in fr]); xhf = np.array([lo(x) for x in xh_b])
okpos = bool((fre > -1e-20).all() and (fim > -1e-20).all())
e5 = 9.0; e5at = (0, 0)
for j in range(len(SG)):
    vv = fre*CO[j] + fim*SI[j] + math.pi*xhf*CO[j] - GAM[j]
    k = int(vv.argmin())
    if vv[k] < e5: e5 = float(vv[k]); e5at = (float(SG[j]), float(xhf[k]))
e5 -= 2.3*ds/2 + (LIP + math.pi)*dx/2
e6_ = 0.411*CO + (V/2 - 1e-12)*SI - GAM - 1.2*ds/2
e7 = 6.5*CO - GAM - 3.1*ds/2
mar = [float(e1.min()), float(e2.min()), float(e3.min()), float(e4.min()), e5, float(e6_.min()), float(e7.min())]
at = [float(SG[e1.argmin()]), float(SG[e2.argmin()]), float(SG[e3.argmin()]), float(SG[e4.argmin()]), e5at[0], float(SG[e6_.argmin()]), float(SG[e7.argmin()])]
EMAR = [0.03, 0.06, 0.05, 0.09, 0.007, 0.2, 0.2]
report("A6: lower bounds of (e1) to (e7) minus gamma on 0.35 <= sigma <= 20 (grids of the step 0.001 in sigma and 0.0002 in xhat, allowances subtracted): %s (smallest at sigma = %s; (e5) at xhat = %.3f); "
       "largest gamma = %.6f at sigma = %.3f" % (", ".join("%.4f" % z for z in mar), ", ".join("%.2f" % z for z in at), e5at[1], gmax, sgmax),
       all(mar[i] > EMAR[i] for i in range(7)) and okpos and gmax < 0.3975, "[%.0f s]" % (time.time() - T0))

# the lines: distance of G'' from the line 2 pi + e^{i phi} R; real points and ell_0
phia = math.atan(SA)
line2 = -1.2*math.cos(phia) + (2*math.pi - (math.pi/2 + 0.75))*math.sin(phia)
ellreal = (math.pi/2 - 1.54)*math.sin(phia)
mp.dps = 30
sstar = mp.findroot(lambda s: s*(1 + s*s) - 18, mpf('2.5')); gneed = Vm*(sstar/(2*sqrt(1 + sstar**2)) - sqrt(1 + sstar**2)/36)
by1 = V/2 - 2*(V/36 - DELTA0); by2 = 0.3975/math.cos(math.pi/6 + 1e-8)
report("A7: Im((uhat - 2 pi) e^{-i phi}) >= %.4f on G'' for sigma >= 0.35; ell_phi >= %.4f > ell_0 = 0.004 on the part Im uhat <= 0 of G''; the largest value of m need(sigma) is %s (at sigma = %s); "
       "the sets Y lie in |Xi| <= max(%.4f, %.4f) < 0.46; 0.9 (1 + log(R/(0.9 gamma))) >= %.4f"
       % (line2, ellreal, nstr(gneed, 9), nstr(sstar, 6), by1, by2, 0.9*(1 + math.log(R/(0.9*0.3975)))),
       line2 > 0.1 and ellreal > 0.01 and by1 < BY and by2 < BY and 0.9*(1 + math.log(R/(0.9*0.3975))) > 1.1 and abs(float(gneed) - 0.395263888) < 1e-8)

# ------------------------------------------------------------------ Part B
print("B. the exponents of Theorem 236 (units 1/t; e^{nt} is V/36 = %.6f, the level is V/18 = %.6f)" % (V/36, V/18))
K0, SIG1 = 0.15709, 0.2                        # Lemma P250 of v212
K2, K1, SC = 0.13, 0.05, 5.5
KJ = math.sqrt(V)/12
a_ = lambda s: V*s/(2*(1 + s*s))
Gk = lambda k, s: k*(1 - np.log(k*np.sqrt(1 + s*s)/R))
LEVEL = V/18
ex = {}
ex["sigma <= 0 (Corollary 89 of v223)"] = V/36 + 0.0265
ex["20 <= sigma <= 70, size of the exponential"] = V/36 + a_(S1)
sA = np.arange(0, SA + 5e-5, 1e-4)
ex["0 <= sigma <= 0.35, the term e^{-kappa_0 Re(1/tau)}"] = float((V/36 + a_(sA) - K0/(1 + sA*sA)).max()) + 1e-4
ex["0 <= sigma <= 0.35, the term of the cut (j = J_2)"] = float((V/36 + a_(sA) - K2*(1 - np.log(K2*(1 + sA*sA)/R))).max()) + 1e-4
okB = 0.9*SIG1/(1 + SA*SA) >= K2
sB = np.arange(SA, SC + 5e-5, 1e-4); sC = np.arange(SC, S1 + 5e-5, 1e-4)
ex["0.35 <= sigma <= 20, the term e^{-gamma/|tau|}"] = LEVEL - DELTA0
ex["0.35 <= sigma <= 5.5, the term of the cut (j = J_2)"] = float((V/36 + a_(sB) - Gk(K2, sB)).max()) + 1e-4
ex["5.5 <= sigma <= 20, the term of the cut (j = J_1)"] = float((V/36 + a_(sC) - Gk(K1, sC)).max()) + 1e-4
ex["the terms J_1 <= j < J_2 where their path turns (sigma = 5.5)"] = float(V/36 + a_(SC) - min(Gk(K1, SC), Gk(K2, SC)))
sT = np.arange(0, 70.0005, 0.001)
ex["the factor of theta_3, 0 <= sigma <= 70"] = V/36 + max(0.0, float(((V*sT/2 - math.pi**2)/(1 + sT*sT)).max())) + 1e-4
ex["the lower ray and the small arc"] = V/36
ex["the upper arcs (their first points)"] = max(V/36 + a_(S1), ex["the terms J_1 <= j < J_2 where their path turns (sigma = 5.5)"])
m1, mc = math.hypot(1, S1), math.hypot(1, SC)
ex["the upper rays"] = max(V/(2*m1), V/(2*mc) + max(K1*(math.log(K1*mc/R) - 1), K2*(math.log(K2*mc/R) - 1)))
CC = 3.3
Tc = lambda k: k*(math.log(k*CC/R) - 1) + math.hypot(V/(2*CC), V*CC/36)
ex["the terms beta_j B_j(A_1, n), kappa_J <= jt <= kappa_2"] = max(Tc(KJ - 1e-4), Tc(K2))
rat = {"kappa_1 m(20)/(eR)": K1*m1/(math.e*R), "kappa_2 m(5.5)/(eR)": K2*mc/(math.e*R), "kappa_2^2 36/(V e^2 R)": K2*K2*36/(V*math.e**2*R)}
pos = {"V/36 - kappa_1/m(20)": V/36 - K1/m1, "V/36 - kappa_2/(2 m(5.5))": V/36 - K2/(2*mc),
       "V sigma/36 - V/(2 m^2) at sigma = 5.5": V*SC/36 - V/(2*mc*mc)}
big = max(ex.values())
report("B: exponents: " + "; ".join("%s: %.5f" % (k, v) for k, v in ex.items()) + "; the largest is %.5f = V/18 - %.5f. Ratios below 1: " % (big, LEVEL - big)
       + "; ".join("%s = %.4f" % (k, v) for k, v in rat.items()) + ". Positive: " + "; ".join("%s = %.4f" % (k, v) for k, v in pos.items())
       + "; kappa_J = sqrt(V)/12 = %.5f; 0.18/m^2 >= kappa_2 for sigma <= 0.35: %s" % (KJ, okB),
       big < LEVEL - 0.0006 and all(v < 1 for v in rat.values()) and all(v > 0 for v in pos.values()) and okB and K1 < KJ < K2)
print("     margins of the cut: min (G_k2 - need) on [0.35, 5.5] = %.4f; min (G_k1 - need) on [5.5, 20] = %.4f; at sigma = 5.5 for k1 <= k <= k2: %.4f"
      % (float((Gk(K2, sB) - need_np(sB)).min()), float((Gk(K1, sC) - need_np(sC)).min()), float(min(Gk(K1, SC), Gk(K2, SC)) - need_np(SC))))

# ------------------------------------------------------------------ Part C
print("C. numerics")
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v214"))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v45"))
from large_orders import engine
NBET = 64
co = engine(-1, NBET)
mp.dps = 80
Vm = clsin(2, pi/3); A1 = mpc(0, Vm/2); yy0 = mpc(-0.5, -sqrt(3)/2); Im_ = mpc(0, 1)
beta = [(mpf(u.numerator)/u.denominator + (mpf(v.numerator)/v.denominator)*yy0)*mpf(2)**j for j, (u, v) in enumerate(co)]
def gi(tau):
    Q = exp(-2*tau); tot = mpc(0); poch = mpc(1); m = 0; tol = mpf(10)**(-mp.dps + 8)
    while True:
        term = Im_**m*exp(-tau*m*(m + 1)/2)/poch; tot += term
        if m > 10 and abs(term) < tol*max(abs(tot), 1): break
        m += 1; poch *= 1 - Q**m
    return tot
c3 = sqrt(2/sqrt(3))
rows = []; okC = True
for s in (0.35, 1, 2.5, 5.5, 10, 20):
    mp.dps = 80 if s <= 5.5 else (140 if s <= 10 else 260)
    m_ = math.hypot(1, s); tau = mpf('0.05')*exp(Im_*mp.atan(s)); val = gi(tau)*exp(-A1/tau)/c3
    g = float(gam_np(s)); part = mpc(0); best = (mpf(10), 0); out = []
    for J in range(0, 61):
        rem = abs(val - part)
        if rem < best[0]: best = (rem, J)
        if J in (4, 8):
            bd = mpgamma(J + mpf(1)/2)*(abs(tau)/mpf('0.48'))**J; okC &= rem < bd
            out.append("J = %d: %s (bound %s)" % (J, nstr(rem, 3), nstr(bd, 3)))
        part += beta[J]*tau**J
    okC &= best[0] < exp(-g/abs(tau))
    rows.append("sigma = %s: %s; smallest remainder %s at J = %d; e^{-gamma/|tau|} = %s" % (s, ", ".join(out), nstr(best[0], 3), best[1], nstr(exp(-g/abs(tau)), 3)))
mp.dps = 30
report("C1: |g_i(tau) e^{-A_1/tau} (2/sqrt 3)^{-1/2} - sum_{j<J} beta_j tau^j| at |tau| = 0.05 (bound: Gamma(J + 1/2)(|tau|/0.48)^J)", okC, "; ".join(rows) + "   [%.0f s]" % (time.time() - T0))

mp.dps = 70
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
def Bh(j, A, n): return (A/n)**(mpf(2*j + 1)/4)*besseli(-j - mpf(1)/2, 2*sqrt(A*n))
def S6(n):
    x = sqrt(Vm*n)/3; return mpf(3)**(-mpf(7)/12)/sqrt(mpf(n))*exp(x)*cos(x + pi*n/3 + pi/4)
rows = []; okC = True
for n in (400, 401, 1600, 1601, 1602, 3600, 3601, 6400, 6401, 6402):
    x = sqrt(Vm*n)/3; Jlo = int(floor(sqrt(n)/2)); Jhi = int(floor(0.77*sqrt(n)))
    terms = [(-1)**n*sqrt(pi)*re((1 + Im_)*c3*beta[j]*Bh(j, A1, n)) for j in range(Jhi)]
    Clo = sum(terms[:Jlo]); Chi = sum(terms)
    r1 = (-2*PP[n] - Clo - S6(n))*n/exp(x); r2 = (Chi - Clo)/exp(x)
    tmax = max(abs(tt) for tt in terms[Jlo:])/exp(x)
    rows.append("n = %d (J = %d, %d): %s | %s | %s" % (n, Jlo, Jhi, nstr(r1, 3), nstr(r2, 3), nstr(tmax, 3)))
    okC &= abs(r1) < 1 and abs(r2) < mpf(10)**(-6)
report("C2: columns: (-2p(n) - C_J(n) - S_6(n)) n e^{-x} with J = floor(sqrt(n)/2) | (C_J' - C_J) e^{-x} with J' = floor(0.77 sqrt n) | the largest term between, times e^{-x}   (x = sqrt(Vn)/3)",
       okC, "; ".join(rows) + "   [%.0f s]" % (time.time() - T0))

# C3: the polygon of the proof of Lemma P286, computed by continuation of the inverse (numerical; midpoints of balls)
ctx.prec = 100
def mid(z): return acb(z.real.mid(), z.imag.mid())
def fpu(u): return u + I*(1 - (I*(u + PI/2)).exp()).log()/2
def lift(Xa, Xb, u, N=240):
    out = [u]
    for k in range(1, N + 1):
        X = Xa + (Xb - Xa)*k/N
        for _ in range(6): u = mid(u - (fu(u) - X)/fpu(u))
        out.append(u)
    return out
def cpx(z): return complex(float(z.real.mid()), float(z.imag.mid()))
x0b = -PI/6; sp0 = (arb(3).sqrt()/2).sqrt()*(I*PI/12).exp(); XsT = acb(q(47, 100))*(I*PI/3).exp()
rows = []; okP = True
for s in (0.35, 0.5, 1, 1.5, 2.5, 4, 5.5, 8, 12, 20):
    ph = math.atan(s); g = float(gam_np(s)); rot = (-I*arb(ph)).exp()
    lo_, hi_ = -1.47, -math.pi/6
    for _ in range(60):
        md = (lo_ + hi_)/2
        if float((rot*fu(acb(md))).real.mid()) > g: lo_ = md
        else: hi_ = md
    xm = (lo_ + hi_)/2; w = mid(fu(acb(xm))); v = mid(acb(g)*(I*arb(ph)).exp()); Xp = mid(acb(g/math.cos(math.pi/3 - ph))*(I*PI/3).exp()); eps = mid(acb(1e-4)*(I*arb(ph)).exp())
    P1 = lift(w, v, acb(xm)); P2 = lift(v, eps, P1[-1])
    u3 = mid(x0b + (2*eps).sqrt()/sp0)
    for _ in range(20): u3 = mid(u3 - (fu(u3) - eps)/fpu(u3))
    P3 = lift(eps, v, u3); P4 = lift(v, Xp, P3[-1]); P5 = lift(Xp, XsT, P4[-1])
    pts = [cpx(u) for u in P1 + P2 + P3 + P4]; p5 = [cpx(u) for u in P5]
    ell = min((u.real + math.pi/2)*math.sin(ph) - u.imag*math.cos(ph) for u in pts)
    l2 = min(u.imag*math.cos(ph) + (2*math.pi - (u.real + math.pi/2))*math.sin(ph) for u in pts)
    ing = all(-1.54 < u.real < 0.75 and -1.2 < u.imag < 1.2 for u in pts + p5)
    wc = cpx(w); argw = math.atan2(wc.imag, wc.real)
    low = max(cpx(u).imag for u in P1) if argw < ph else None
    ok = ell > ELL0 and l2 > 0.17 and ing and abs(cpx(P2[-1]) + math.pi/6) < 0.05 and abs(p5[-1] - complex(pre, pim)) < 1e-9 and (low is None or low < 1e-15) and min(u.imag for u in p5) > 0
    okP &= bool(ok)
    rows.append("sigma = %s: x^- = %.5f (xhat %.4f), arg w = %.2f deg, phi = %.2f deg; smallest ell_phi on the lifts %.4f; distance from the line through 2 pi %.3f; %s"
                % (s, xm, xm + math.pi/2, math.degrees(argw), math.degrees(ph), ell, l2, ("largest Im u on u_-([w, v]): %.1e" % low) if low is not None else "arg w >= phi"))
report("C3: the polygon of Lemma P286 by continuation of the inverse (240 steps a segment): all points in G'', ell_phi > ell_0, the chord ends at p and lies above the real axis, u_-([v, 0]) ends at the saddle, u_-([w, v]) in Im u <= 0 when arg w < phi", okP, "; ".join(rows) + "   [%.0f s]" % (time.time() - T0))

print("time %.0f s" % (time.time() - T0))
print("all checks passed:", all(ALL))
