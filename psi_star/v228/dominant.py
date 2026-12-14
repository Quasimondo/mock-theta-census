#!/usr/bin/env python3
"""
Addendum v228: the dominant combination at q = -1 (Lemmas P292 to P295, Theorem 238, Corollary 93).

  q = e^{-tau}, tau = |tau| e^{i phi}, p = e^{-pi^2/tau}, Q = e^{-2 tau}, V = Cl_2(pi/3);  uh = u + pi/2, z = e^{i uh}, zt = e^{-pi uh/tau}
  M(u) = e^{-u^2/(2 tau)} e^{iu/2} (zt; p^2)_inf / (z; Q)_inf;      K_+ + i K_- = (2 pi tau)^{-1/2} e^{tau/8} * integral of M over a line
  the fixed line L: uh = pi/3 + lam e^{i theta}, theta = pi/12;  Phi(u) = -u^2/2 + Li_2(e^{i uh})/2 (continued), Phi(-pi/6) = iV/2
  f(lam) = Phi(-pi/6) - Phi(u(lam)),  h_phi(lam) = Re[e^{-i phi} f(lam)] = cos(phi) Re f + sin(phi) Im f
  h'' = (3/4) cos al + [cos al sinh Y - sin al sin X]/(4 (cosh Y - cos X)),  al = 2 theta - phi, Y = lam sin theta, X = pi/3 + lam cos theta

Part A (the proof of Lemma P293; ball arithmetic, python-flint), for phi = pi/12 and phi = pi/2:
   A1  h'' >= 0.1 on |lam| <= 0.5;   A2  h >= 0.05 min(lam^2, |lam|) on 0.5 <= |lam| <= 13 (h evaluated in balls with the dilogarithm);
   A3  h'(13) >= 0.05 and -h'(-13) >= 0.05;   A4  the constants of the tail (h'' >= 0 for |lam| >= 12).
Part B (numerical): the saddle; h on a grid for 9 directions; the integral of M over L against K_+ + i K_- from the series, and the factor
   B_theta along L; K_+ against (2/sqrt 3)^{1/2} e^{iV/(2 tau)} sum_{j<J} beta_j tau^j for J = 1..4 on horocycles; the dual factor law for O(-q).
Usage: python3 dominant.py      (about 25 seconds; python-flint, numpy, scipy; the engine of psi_star/v214 for the beta_j)
"""
import sys, os, time, math
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "v214")); sys.path.insert(0, os.path.join(HERE, "..", "v45"))
import numpy as np
from scipy.special import spence
from flint import acb, arb, ctx
from large_orders import engine
T0 = time.time(); ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name + (("   " + extra) if extra else "")); sys.stdout.flush()

# ------------------------------------------------------------------ Part A
print("A. Lemma P293: the line uh = pi/3 + lam e^{i pi/12} is a line of descent for phi = pi/12 and phi = pi/2")
ctx.prec = 128
UNIT = arb(0, 1); II = acb(0, 1); PI = arb.pi(); TH = PI/12; ETH = (II*TH).exp()
Vb = (II*PI/3).exp().polylog(2).imag
def lo(x): return x.mid() - x.rad()
def ball(a, b):
    a = arb(a); b = arb(b); return (a + b)/2 + (b - a)/2*UNIT
def h2_ball(phi, lam):
    al = 2*TH - phi; Y = lam*TH.sin(); X = PI/3 + lam*TH.cos()
    return 3*al.cos()/4 + (al.cos()*Y.sinh() - al.sin()*X.sin())/(4*(Y.cosh() - X.cos()))
def cont(uh, below):
    """the continued Li_2(e^{i uh}) and log(1 - e^{i uh}); below: Im uh < 0 on the box"""
    if not below:
        z = (II*uh).exp(); return z.polylog(2), (1 - z).log()
    zi = (-II*uh).exp(); return -zi.polylog(2) - PI*PI/6 + (uh - PI)**2/2, II*(uh - PI) + (1 - zi).log()
def h_ball(phi, lam, below):
    uh = PI/3 + acb(lam)*ETH; u = uh - PI/2; L, lg = cont(uh, below)
    f = II*Vb/2 - (-u*u/2 + L/2)
    return ((-II*phi).exp()*f).real
def h1_ball(phi, lam, below):
    uh = PI/3 + acb(lam)*ETH; u = uh - PI/2; L, lg = cont(uh, below)
    dPhi = -u - II*lg/2
    return ((II*(TH - phi)).exp()*(-dPhi)).real
def certify(fun, a, b, n0):
    """fun(la, lb) -> a lower bound (arb) that has to be > 0 on [la, lb]; adaptive bisection; returns (ok, number of intervals, smallest width, smallest bound)"""
    stack = [(a + (b - a)*i/n0, a + (b - a)*(i + 1)/n0) for i in range(n0)]
    n = 0; sm = b - a; worst = None
    while stack:
        la, lb = stack.pop(); n += 1
        v = fun(la, lb)
        if v > 0:
            sm = min(sm, lb - la); f = float(v); worst = f if worst is None else min(worst, f); continue
        if lb - la < 1e-7 or n > 400000: return False, n, lb - la, None
        m = (la + lb)/2; stack.append((la, m)); stack.append((m, lb))
    return True, n, sm, worst
LAM0, LAM1 = 0.5, 13.0
for name, phi in (("pi/12", PI/12), ("pi/2", PI/2)):
    ok, n, sm, w = certify(lambda la, lb: lo(h2_ball(phi, ball(la, lb)) - arb(1)/10), -LAM0, LAM0, 20)
    report("A1 phi = %s: h'' >= 0.1 on |lam| <= 0.5" % name, ok, "%d intervals, smallest %.3g, smallest certified h'' - 0.1 = %.3f" % (n, sm, w))
    def g(la, lb, sgn):
        lam = ball(la, lb); m = min(abs(la), abs(lb)); M = max(abs(la), abs(lb))
        tgt = arb(M)*arb(M) if M <= 1 else arb(M)            # min(lam^2, |lam|) <= tgt on the interval
        return lo(h_ball(phi, lam, sgn < 0) - tgt/20)
    okp, n1, s1, w1 = certify(lambda la, lb: g(la, lb, 1), LAM0, LAM1, 50)
    okm, n2, s2, w2 = certify(lambda la, lb: g(la, lb, -1), -LAM1, -LAM0, 50)
    report("A2 phi = %s: h >= 0.05 min(lam^2, |lam|) on 0.5 <= |lam| <= 13" % name, okp and okm, "%d + %d intervals, smallest %.3g, smallest certified difference %.4f" % (n1, n2, min(s1, s2), min(w1, w2)))
    dp = h1_ball(phi, arb(LAM1), False); dm = -h1_ball(phi, arb(-LAM1), True)
    hp = h_ball(phi, arb(LAM1), False); hm = h_ball(phi, arb(-LAM1), True)
    report("A3 phi = %s: h'(13) >= 0.05, -h'(-13) >= 0.05, h(13), h(-13) >= 0.65" % name, lo(dp) > 0.05 and lo(dm) > 0.05 and lo(hp) > 0.65 and lo(hm) > 0.65,
           "h'(13) = %.3f, -h'(-13) = %.3f, h(13) = %.2f, h(-13) = %.2f" % (float(dp.mid()), float(dm.mid()), float(hp.mid()), float(hm.mid())))
th = math.pi/12; Y0 = 12*math.sin(th); vals = []
for phi in (math.pi/12, math.pi/2):
    al = 2*th - phi
    vals.append(math.cos(al)*(0.75 - 0.25/math.tanh(Y0/2)) - abs(math.sin(al))/(4*(math.cosh(Y0) - 1)))
report("A4 the tail: for |Y| >= 12 sin(pi/12): h'' >= cos(al)(3/4 - coth(|Y|/2)/4) - |sin al|/(4(cosh Y - 1)) > 0, al = pi/12 and -pi/3", min(vals) > 0.2 and Y0 > 3.1,
       "Y = %.4f, the bounds %.4f, %.4f" % (Y0, vals[0], vals[1]))

# ------------------------------------------------------------------ Part B
print("B. numerical checks")
Vf = float(Vb.mid())
def Li2(z): return spence(1 - z)
def branch(uh):
    above = uh.imag >= 0
    z = np.exp(1j*np.where(above, uh, 0)); zi = np.exp(-1j*np.where(above, 0, uh))
    L = np.where(above, Li2(z), -Li2(zi) - math.pi**2/6 + (uh - math.pi)**2/2)
    with np.errstate(divide="ignore"):
        lg = np.where(above, np.log(1 - z), 1j*(uh - math.pi) + np.log(1 - zi))
    return L, lg
def Phi(uh):
    u = uh - math.pi/2; L, lg = branch(uh); return -u*u/2 + L/2, lg
us = np.array([math.pi/3 + 0j]); Ps, lgs = Phi(us)
As = np.exp(1j*(us - math.pi/2)/2 - lgs/2)[0]; F2 = 0.75 + 1j*math.sqrt(3)/4
report("B1 the saddle: Phi(-pi/6) = iV/2, -Phi'' = (sqrt(3)/2) e^{i pi/6}, A F_2^{-1/2} = (2/sqrt 3)^{1/2}",
       abs(Ps[0] - 0.5j*Vf) < 1e-13 and abs(As/np.sqrt(F2) - math.sqrt(2/math.sqrt(3))) < 1e-13 and abs(0.5 + 0.5/(1 - np.exp(1j*math.pi/3)) - F2) < 1e-14,
       "%.1e, %.1e" % (abs(Ps[0] - 0.5j*Vf), abs(As/np.sqrt(F2) - math.sqrt(2/math.sqrt(3)))))
wh = 9.0; wq = 0.0; rowsh = []
lam = np.linspace(-40, 40, 160001); i0 = len(lam)//2; dl = lam[1] - lam[0]
uhl = math.pi/3 + lam*np.exp(1j*th); P, _ = Phi(uhl); f = Ps[0] - P
m = np.minimum(lam*lam, np.abs(lam)); m[i0] = 1.0
for deg in (15, 20, 30, 45, 60, 75, 85, 89, 90):
    ph = math.radians(deg); h = (np.exp(-1j*ph)*f).real
    al = 2*th - ph; Y = lam*math.sin(th); X = math.pi/3 + lam*math.cos(th)
    h2 = 0.75*math.cos(al) + (math.cos(al)*np.sinh(Y) - math.sin(al)*np.sin(X))/(4*(np.cosh(Y) - np.cos(X)))
    h1 = np.concatenate([[0], np.cumsum((h2[1:] + h2[:-1])/2)*dl]); h1 -= h1[i0]
    hh = np.concatenate([[0], np.cumsum((h1[1:] + h1[:-1])/2)*dl]); hh -= hh[i0]
    wq = max(wq, float(np.max(np.abs(hh - h)/(1 + np.abs(h)))))
    q = h/m; q[i0] = 9.0; k = int(q.argmin()); wh = min(wh, float(q[k])); rowsh.append("%d: %.3f (lam = %.2f), min h'' = %.2f" % (deg, q[k], lam[k], h2.min()))
print("   smallest h/min(lam^2, |lam|) on |lam| <= 40, by direction (degrees): " + "; ".join(rowsh))
report("B2 h from the continued Phi against h'' integrated twice; h >= 0.05 min(lam^2, |lam|) on the grid (9 directions)", wq < 1e-6 and wh >= 0.05, "largest relative difference %.1e; smallest quotient %.4f" % (wq, wh))

def series(at, thh, extra=0):
    """K_+, K_-, G(i; q), G(-i; q), the series in p, tau (balls); everything times nothing"""
    t = at*math.cos(thh)
    ctx.prec = int((math.pi**2/(12*t) + Vf/at)/math.log(2)) + 400 + extra
    PIb = arb.pi(); I = acb(0, 1)
    tau = acb(arb(at))*(I*arb(thh)).exp(); p = (-PIb*PIb/tau).exp()
    lp = -math.pi**2*math.cos(thh)/at
    def parts(shift):
        e = acb(0); o = acb(0); poch = acb(1); n = 0
        while (n*(n + 1)/2 + shift*n)*lp > -(ctx.prec + 40)*math.log(2):
            term = I**n*p**(n*(n + 1)//2 + shift*n)/poch
            if n % 2 == 0: e += term
            else: o += term
            n += 1; poch *= 1 - p**(2*n)
        return e, o
    e1, o1 = parts(0); e2, o2 = parts(1)
    nmax = int(math.sqrt(2*(2*math.pi**2/(12*t) + ctx.prec*0.7 + 50)/t)) + 50
    gi = acb(0); gm = acb(0); poch = acb(1)
    for mm in range(nmax):
        term = (-tau*(mm*(mm + 1)//2)).exp()/poch
        gi += I**mm*term; gm += (-I)**mm*term
        poch *= 1 - (-2*tau*(mm + 1)).exp()
    V = (I*PIb/3).exp().polylog(2).imag
    Ep = (I*V/(2*tau)).exp()*(arb(2)/arb(3).sqrt()).sqrt()          # (2/sqrt 3)^{1/2} e^{iV/(2 tau)}
    return dict(Kp=e2*gi + o2*gm, Km=o1*gi + e1*gm, gi=gi, gm=gm, e1=e1, o1=o1, e2=e2, o2=o2, Ep=Ep, tau=tau)
cf = lambda x: complex(float(x.real.mid()), float(x.imag.mid()))
ca = lambda x: float(abs(x).mid())
def line_integral(at, thh, L=30.0):
    """(2 pi tau)^{-1/2} e^{tau/8} e^{-iV/(2 tau)} * integral of M over L (trapezoid, double precision, logarithms); max |B_theta - 1| on L"""
    tau = at*np.exp(1j*thh); hstep = at/24
    lam = np.arange(-int(L/hstep), int(L/hstep) + 1)*hstep; e = np.exp(1j*th)
    uh = math.pi/3 + lam*e; u = uh - math.pi/2
    def logprod(x0, dq):
        S = np.zeros_like(uh); j = 0
        while True:
            x = x0 + j*dq
            if x.real.max() < -40: break
            with np.errstate(over="ignore"):
                big = x.real > 600
                S += np.where(big, x + 1j*math.pi, np.log(1 - np.exp(np.where(big, 0, x)))); j += 1
        return S, j
    S1, nj = logprod(1j*uh, -2*tau); S2, nk = logprod(-math.pi*uh/tau, -2*math.pi**2/tau)
    logM = -u*u/(2*tau) + 1j*u/2 + S2 - S1
    w = np.exp(logM - 0.5j*Vf/tau)
    val = (2*math.pi*tau)**-0.5*np.exp(tau/8)*e*hstep*np.sum(w)
    P, lg = Phi(uh)
    logB = logM - (1j*u/2 - lg/2) - P/tau
    B = np.exp(logB - 2j*math.pi*np.round(logB.imag/(2*math.pi)))
    return val, float(np.max(np.abs(B - 1))), nj
print("   the integral over L against the series, both times e^{-iV/(2 tau)}; the factor B_theta on L")
print("   |tau|   phi       |p|        (K_+ + i K_-) e^{-iV/(2 tau)} (series)   integral/(K_+ + i K_-) - 1   integral/K_+ - 1   max|B - 1|/|tau|   factors of (z; Q)")
okB3 = True; wI = 0.0; wB = 0.0
for at, deg in ((0.25, 15.0), (0.15, 30.0), (0.2, 60.0), (0.35, 70.0), (0.1, 85.0), (0.2, 87.3256), (0.3, 89.0), (0.5, 89.0)):
    thh = math.radians(deg); s = series(at, thh)
    E = s["Ep"]*(arb(3).sqrt()/2).sqrt()                           # e^{iV/(2 tau)}
    s1 = cf((s["Kp"] + acb(0, 1)*s["Km"])/E); s0 = cf(s["Kp"]/E)
    val, mb, nj = line_integral(at, thh)
    d = abs(val/s1 - 1); wI = max(wI, d); wB = max(wB, mb/at); okB3 &= d < 1e-9 and mb/at < 1.0
    print("   %.2f   %7.4f   %.2e   %+.10f %+.10fi            %.1e                      %.1e            %.3f              %d" % (at, deg, math.exp(-math.pi**2*math.cos(thh)/at), s1.real, s1.imag, d, abs(val/s0 - 1), mb/at, nj))
report("B3 the integral of M over L equals K_+ + i K_- (8 points, |p| up to 0.71); B_theta - 1 = O(|tau|) on L", okB3, "largest difference %.1e, largest |B - 1|/|tau| = %.3f   [%.0f s]" % (wI, wB, time.time() - T0))

NB = 6
co = engine(-1, NB); y0 = complex(-0.5, -math.sqrt(3)/2)
beta = [(float(a) + float(b)*y0)*2**j for j, (a, b) in enumerate(co)]
print("   beta_j: " + ", ".join("%+.5f%+.5fi" % (b.real, b.imag) for b in beta[:5]))
print("   Theorem 238 (c): r_+ = K_+ / ((2/sqrt 3)^{1/2} e^{iV/(2 tau)});  d_J = |r_+ - sum_{j<J} beta_j tau^j| / |tau|^J")
print("   |tau|    phi (deg)   |p|        d_1      d_2      d_3      d_4      |beta_1| .. |beta_4| = %.3f %.3f %.3f %.3f" % tuple(abs(b) for b in beta[1:5]))
okB4 = True
pts = [(0.2, 60.0), (0.1, 60.0), (0.05, 60.0)]
for pabs in (0.1, 0.5):
    kap = -math.log(pabs)/math.pi**2
    pts += [(a, math.degrees(math.acos(kap*a))) for a in (0.2, 0.1, 0.05)]
pts += [(0.2, 89.5), (0.1, 89.8)]
store = {}
for at, deg in pts:
    thh = math.radians(deg); s = series(at, thh); store[(at, deg)] = s
    r = cf(s["Kp"]/s["Ep"]); tc = at*np.exp(1j*thh)
    d = [abs(r - sum(beta[j]*tc**j for j in range(J)))/at**J for J in (1, 2, 3, 4)]
    okB4 &= all(d[J - 1] < 3*abs(beta[J]) for J in (1, 2, 3, 4))            # d_J -> |beta_J| as tau -> 0
    print("   %.3f   %8.4f    %.2e   %.4f   %.4f   %.4f   %.4f" % (at, deg, math.exp(-math.pi**2*math.cos(thh)/at), d[0], d[1], d[2], d[3]))
report("B4 K_+ = (2/sqrt 3)^{1/2} e^{iV/(2 tau)} (sum_{j<J} beta_j tau^j + O(|tau|^J)), J = 1..4, at 11 points (a fixed direction, horocycles |p| = 0.1 and 0.5, near the axis)", okB4, "[%.0f s]" % (time.time() - T0))

print("   Corollary 93: the dual factor.  F = O(-q) / ((1+i)/2 (2/sqrt 3)^{1/2} e^{iV/(2 tau)} sum_{j<5} beta_j tau^j)  against  O(-p) = e_1 + i o_1")
print("   |tau|    phi (deg)   |p|        |O(-p) - 1|   |F - O(-p)|   |F - 1|      |G(i; q)/(...) - e_1(p)|   |G(-i; q)/(...) + o_1(p)|")
okB5 = True
for at, deg in pts[3:]:
    s = store[(at, deg)]; I = acb(0, 1); thh = math.radians(deg); tc = at*np.exp(1j*thh)
    ser = sum(beta[j]*tc**j for j in range(5)); serb = acb(ser.real, ser.imag)
    O = (1 + I)/2*s["gi"] + (1 - I)/2*s["gm"]
    F = O/((1 + I)/2*s["Ep"]*serb); Op = s["e1"] + I*s["o1"]
    a = ca(F - Op); b = ca(F - 1); c1 = ca(s["gi"]/(s["Ep"]*serb) - s["e1"]); c2 = ca(s["gm"]/(s["Ep"]*serb) + s["o1"])
    tol = 3*abs(beta[5])*at**5*3 + 3*math.exp(-Vf*math.sin(thh)/at)*3
    okB5 &= a < tol and c1 < tol and c2 < tol
    print("   %.3f   %8.4f    %.2e   %.3e     %.2e      %.2e     %.2e                   %.2e" % (at, deg, math.exp(-math.pi**2*math.cos(thh)/at), ca(Op - 1), a, b, c1, c2))
report("B5 O(-q), G(i; q), G(-i; q) carry O(-p), e_1(p), -o_1(p) on the leading exponential (8 points; tolerance 9 |beta_5| |tau|^5 + 9 e^{-V sin(phi)/|tau|})", okB5, "[%.0f s]" % (time.time() - T0))
print("all checks passed:", all(ALL))
