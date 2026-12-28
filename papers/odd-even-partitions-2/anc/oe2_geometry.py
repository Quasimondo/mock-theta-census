# The number of odd-even partitions, II -- program for the computer-assisted lemmas at q = -1:
#   Lemma 11.1 (a)   (part B1: the boundary of G_i),
#   Lemma 11.2 (b)   (part C2: the two real points x^-, x^+),
#   Lemma 13.1 (a)-(d) (parts B2 to B5: the points x_b and p, the ray Gamma_R, the set Z, the inequalities in sigma).
#
# Needs python-flint, numpy and mpmath. No arguments. A few minutes.
#
# f = A_1 - Phi_i, A_1 = i V/2, V = Cl_2(pi/3); u-hat = u + pi/2; G_i = [-1.42, 0.55] x [-1.1, 1.0] (in u).
# What is rigorous: the values of f are computed in ball arithmetic (python-flint); B1, C2, B2 and B3 compare enclosures,
# B3 with the Lipschitz bound of the proof. In B4 and B5 the values of f come from ball arithmetic (midpoints), and the
# comparisons over the grids are made in floating point (numpy), with the Lipschitz allowances of the proof; the margins
# (0.01 and more) are far above the rounding. mpmath is used only to find the point p by Newton's method; p is then
# rounded to 12 digits and everything about it is certified at the rounded point.
# The code is that of psi_star/v218/cut.py (part B) and psi_star/v212/explicit.py (part C2) of the repository, unchanged
# except for the names of the statements; C2 is written with the function of part B.
import math, sys, time
from fractions import Fraction as Fr
import numpy as np
from flint import acb, arb, ctx
from mpmath import mp, mpf, mpc, polylog, exp, log, pi, clsin

T0 = time.time(); ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name + (("   " + extra) if extra else "")); sys.stdout.flush()
DEG = math.pi/180
print("Lemmas 11.1 (a), 11.2 (b), 13.1: the geometry at q = -1 (python-flint, 100 bits)")

ctx.prec = 100
PI = arb.pi(); I = acb(0, 1)
Vb = (I*PI/3).exp().polylog(2).imag
A1b = I*Vb/2
V = float(Vb.mid())
def q2a(x): return arb(x.numerator)/x.denominator
def fhat(uh):                                              # f as a function of uhat = u + pi/2
    u = uh - PI/2
    return A1b + u*u/2 - (I*uh).exp().polylog(2)/2
LIP = 6                                                    # |f'| <= 6 on G_i (Lemma 11.1 (a))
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

# C2: the real axis (Lemma 11.2 (b)): the two real points with |f| = gamma_1 = 0.2
SIG1 = Fr(2, 10); SIG1b = arb(SIG1.numerator)/SIG1.denominator
def freal(x): return fhat(acb(q2a(x)) + PI/2)
def absf(x): return abs(freal(x))
def root(lo, hi, increasing):
    # |f| is monotone on [lo, hi] (Lemma 11.2 (a)); bisection with certified comparisons
    for _ in range(40):
        mid = (lo + hi)/2; v = absf(mid) - SIG1b
        if v > 0: big = True
        elif v < 0: big = False
        else: break
        if big == increasing: hi = mid
        else: lo = mid
    return lo, hi
x0r = Fr(-5235987756, 10**10); x0b = -PI/6
xp_lo, xp_hi = root(x0r, Fr(1), True)
xm_lo, xm_hi = root(Fr(-15, 10), x0r, False)
okb = (absf(xp_lo) < SIG1b) and (absf(xp_hi) > SIG1b) and (absf(xm_hi) < SIG1b) and (absf(xm_lo) > SIG1b)
def ang(lo, hi):
    a = freal(lo).arg(); b = freal(hi).arg()
    return max(float(a.upper()), float(b.upper())), min(float(a.lower()), float(b.lower()))
ap_hi, ap_lo = ang(xp_lo, xp_hi); am_hi, am_lo = ang(xm_lo, xm_hi)
delta = float((x0b - q2a(xm_hi)).lower()); delta_p = float((q2a(xp_lo) - x0b).lower())
k0 = 0.375*delta*delta
ref = freal(xm_hi).real
report("C2: x^- in [%.9f, %.9f], x^+ in [%.9f, %.9f] (width %.0e); 2 alpha^- = %.5f, 2 alpha^+ = %.5f; delta = x_0 - x^- >= %.5f (x^+ - x_0 >= %.5f); kappa_0 = (3/8) delta^2 >= %.5f; Re f(x^-) = %s; gamma_1 cos(2 alpha^-) = %.5f; x^- > -1.42 and x^+ < 0.55 (inside G_i)"
       % (float(xm_lo), float(xm_hi), float(xp_lo), float(xp_hi), float(xp_hi - xp_lo), am_hi, ap_hi, delta, delta_p, k0, ref.str(8), 0.2*math.cos(am_hi)),
       okb and 0 < ap_lo and ap_hi < am_hi < 0.668 and delta > 0.6471 and delta_p > delta and k0 > 0.157 and float(xp_hi - xp_lo) < 1e-9 and float(xm_hi - xm_lo) < 1e-9 and float(xm_lo) > -1.42 and float(xp_hi) < 0.55)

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

print("%d checks, %s; %.0f seconds" % (len(ALL), "all passed" if all(ALL) else "FAILURES", time.time() - T0))
sys.exit(0 if all(ALL) else 1)
