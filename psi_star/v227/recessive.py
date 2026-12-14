#!/usr/bin/env python3
"""
Addendum v227: the recessive combination K_- = o_1(p) G(i; q) + e_1(p) G(-i; q) at q = -1 (Lemmas P288 to P291, Theorem 237, Corollary 92).

  q = e^{-tau}, tau = |tau| e^{i phi}, p = e^{-pi^2/tau}, Q = e^{-2 tau}, V = Cl_2(pi/3);  uh = u + pi/2, z = e^{i uh}, zt = e^{-pi uh/tau}
  N(u) = e^{-u^2/(2 tau)} e^{iu/2} (zt; p^2)_inf / (zt (z; Q)_inf);     K_- = -i p (2 pi tau)^{-1/2} e^{tau/8} * integral of N over a line
  the line L': uh = 5 pi/3 + lam e^{i phi};  Psi(u) = -u^2/2 + Li_2(e^{i uh})/2 + pi uh (continued),  Psi(7 pi/6) - pi^2 = -iV/2
  h(lam) = Re[e^{-i phi}(Psi(7 pi/6) - Psi(u(lam)))],   h'' = (1/2) cos phi + (1/2) Re[e^{i phi}/(1 - z)]
         = (3/4) cos phi + [cos phi sinh Y - sin phi sin X]/(4 (cosh Y - cos X)),   Y = lam sin phi,  X = 5 pi/3 + lam cos phi

Part A (the proof of Lemma P290 (b); ball arithmetic, python-flint): for pi/12 <= phi <= pi/2 and |lam| <= 20
        F = cos phi (2 e^Y + e^{-Y}) - 3 cos phi cos X - sin phi sin X - 1.2 e^{-|lam|} (cosh Y - cos X) > 0,   that is  h'' >= 0.3 e^{-|lam|}
        (adaptive subdivision into boxes), and the constants of the tail.
Part B (numerical): the saddle, the two forms of h'', h >= 0.1 min(lam^2, |lam|) on a grid; the integral over L' against K_- from the series;
        the factor B_phi = N/(amplitude e^{Psi/tau}) along L' (also below the real axis and to the left of Re uh = 0);
        Theorem 237 (c): K_- against its leading term, in a fixed direction, on a horocycle (|p| = 0.1) and near the imaginary axis;
        a determinant identity with G(iq; q), G(-iq; q).
Usage: python3 recessive.py      (about 10 seconds; python-flint, numpy, scipy; the engine of psi_star/v214 for beta_1)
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
print("A. Lemma P290 (b): h'' >= 0.3 e^{-|lam|} for pi/12 <= phi <= pi/2, |lam| <= 20")
ctx.prec = 128
PHI0 = math.pi/12*(1 - 1e-15); PHI1 = math.pi/2*(1 + 1e-15); LAM = 20.0; C1 = arb(3)/10
UNIT = arb(0, 1)                                   # the ball [-1, 1]
def ball(a, b):
    a = arb(a); b = arb(b); return (a + b)/2 + (b - a)/2*UNIT
def lo(x): return x.mid() - x.rad()
def up(x): return x.mid() + x.rad()
def Flow(pa, pb, la, lb):
    """a lower bound of F on the box [pa, pb] x [la, lb], phi <= pi/2 (an arb).  cos and sin of phi are enclosed by their values at the
    ends of the box (cos decreases and sin increases on [0, pi/2]; cos >= 0, sin <= 1 there); the rest is one evaluation in balls."""
    clo = lo(arb(pb).cos()); clo = clo if clo > 0 else arb(0)
    c = ball(clo, up(arb(pa).cos())); shi = up(arb(pb).sin()); shi = shi if shi < 1 else arb(1); s = ball(lo(arb(pa).sin()), shi)
    lam = ball(la, lb); Y = lam*s; X = 5*arb.pi()/3 + lam*c
    eY = Y.exp(); eYi = (-Y).exp(); E = 2*eY + eYi
    rest = -3*c*X.cos() - s*X.sin()
    Nlow = clo*lo(E) + lo(rest)                    # c E >= clo * (lower bound of E), both factors are >= 0
    D = (eY + eYi)/2 - X.cos()
    minabs = 0.0 if la <= 0.0 <= lb else min(abs(la), abs(lb))
    ub = (-arb(minabs)).exp()                      # e^{-|lam|} <= ub on the box
    Fl = Nlow - 4*C1*ub*up(D)
    return lo(Fl)
NP, NL = 16, 160
stack = [(PHI0 + (PHI1 - PHI0)*i/NP, PHI0 + (PHI1 - PHI0)*(i + 1)/NP, -LAM + 2*LAM*j/NL, -LAM + 2*LAM*(j + 1)/NL) for i in range(NP) for j in range(NL)]
nbox = 0; ndone = 0; worst = None; smallest = 1.0; okA = True
while stack:
    pa, pb, la, lb = stack.pop(); nbox += 1
    fl = Flow(pa, pb, la, lb)
    if fl > 0:
        ndone += 1; f = float(fl)
        if worst is None or f < worst: worst = f
        smallest = min(smallest, pb - pa, lb - la)
        continue
    if pb - pa < 1e-9 or nbox > 3000000: okA = False; print("   not certified at", pa, pb, la, lb); break
    if (pb - pa)*20 >= (lb - la):
        pm = (pa + pb)/2; stack.append((pa, pm, la, lb)); stack.append((pm, pb, la, lb))
    else:
        lm = (la + lb)/2; stack.append((pa, pb, la, lm)); stack.append((pa, pb, lm, lb))
report("A1 F > 0 on [pi/12, pi/2] x [-20, 20]", okA and not stack, "boxes evaluated %d, certified %d, smallest side %.2e, smallest certified lower bound of F %.4f   [%.0f s]" % (nbox, ndone, smallest, worst, time.time() - T0))
# float picture of the same (not part of the proof)
best = (9.0, 0, 0)
for deg in list(np.arange(15, 89.01, 0.25)) + [89.5, 89.9, 90.0]:
    ph = math.radians(deg); lam = np.linspace(-20, 20, 80001)
    Y = lam*math.sin(ph); X = 5*math.pi/3 + lam*math.cos(ph)
    h2 = 0.75*math.cos(ph) + (math.cos(ph)*np.sinh(Y) - math.sin(ph)*np.sin(X))/(4*(np.cosh(Y) - np.cos(X)))
    r = h2*np.exp(np.abs(lam)); k = int(r.argmin())
    if r[k] < best[0]: best = (r[k], deg, lam[k])
print("   (float) the smallest value of h'' e^{|lam|} on the grid: %.4f at phi = %g deg, lam = %g   (sqrt(3)/4 = %.4f)" % (best[0], best[1], best[2], math.sqrt(3)/4))
s0 = math.sin(math.pi/12); YL = LAM*s0; eta = math.exp(-YL)/(2*s0*(1 - math.exp(-YL))**2)
c2 = 0.3*(1 - math.exp(-LAM)) - eta
report("A2 the tail: 20 sin(pi/12) >= 0.7, eta = e^{-Y}/(2 sin(pi/12)(1 - e^{-Y})^2) at Y = 20 sin(pi/12), 0.3(1 - e^{-20}) - eta >= 0.288",
       YL >= 0.7 and c2 >= 0.288 and 0.3*19 + 0.288*0 >= 0.1*20 and 0.288 >= 0.1,
       "Y = %.4f, eta = %.5f, 0.3(1 - e^{-20}) - eta = %.5f" % (YL, eta, c2))
xs = np.linspace(0, 1, 100001)[1:]; xl = np.linspace(1, 60, 600001)
report("A3 x - 1 + e^{-x} >= x^2/3 on (0, 1] and >= x/3 on [1, 60] (grid; the proof is in the text)",
       np.all(xs - 1 + np.exp(-xs) >= xs*xs/3) and np.all(xl - 1 + np.exp(-xl) >= xl/3),
       "smallest quotients %.4f, %.4f" % (np.min((xs - 1 + np.exp(-xs))/(xs*xs/3)), np.min((xl - 1 + np.exp(-xl))/(xl/3))))

# ------------------------------------------------------------------ Part B
print("B. numerical checks")
Vf = float((acb(0, 1)*arb.pi()/3).exp().polylog(2).imag.mid())
def Li2(z): return spence(1 - z)
def branch(uh):
    """the continued Li_2(e^{i uh}) and log(1 - e^{i uh}) on the strip (uh an array)"""
    z = np.exp(1j*np.where(uh.imag >= 0, uh, 0)); zi = np.exp(-1j*np.where(uh.imag < 0, uh, 0))
    above = uh.imag >= 0
    L = np.where(above, Li2(z), -Li2(zi) - math.pi**2/6 + (uh - math.pi)**2/2)
    with np.errstate(divide="ignore"):
        lg = np.where(above, np.log(1 - z), 1j*(uh - math.pi) + np.log(1 - zi))
    return L, lg
def Psi(uh):
    u = uh - math.pi/2; L, lg = branch(uh); return -u*u/2 + L/2 + math.pi*uh, lg
us = np.array([5*math.pi/3 + 0j]); Ps, lgs = Psi(us)
As = np.exp(1j*(us - math.pi/2)/2 - lgs/2)[0]; F2 = 0.75 - 1j*math.sqrt(3)/4
report("B1 the saddle: Psi(7 pi/6) - pi^2 = -iV/2, Psi'' = -(sqrt(3)/2) e^{-i pi/6}, -i A F_2^{-1/2} = (2/sqrt 3)^{1/2}",
       abs(Ps[0] - math.pi**2 + 0.5j*Vf) < 1e-13 and abs(-1j*As/np.sqrt(F2) - math.sqrt(2/math.sqrt(3))) < 1e-13 and abs(-0.5 - 0.5/(1 - np.exp(5j*math.pi/3)) + F2) < 1e-14,
       "%.1e, %.1e" % (abs(Ps[0] - math.pi**2 + 0.5j*Vf), abs(-1j*As/np.sqrt(F2) - math.sqrt(2/math.sqrt(3)))))
okB2 = True; wq = 0.0; wh = 9.0; wd = 0.0
for deg in (15, 20, 30, 45, 60, 75, 85, 89, 90):
    ph = math.radians(deg); e = np.exp(1j*ph); lam = np.linspace(-40, 40, 160001)
    uh = 5*math.pi/3 + lam*e; P, _ = Psi(uh)
    h = (np.exp(-1j*ph)*(Ps[0] - P)).real
    Y = lam*math.sin(ph); X = 5*math.pi/3 + lam*math.cos(ph)
    h2r = 0.75*math.cos(ph) + (math.cos(ph)*np.sinh(Y) - math.sin(ph)*np.sin(X))/(4*(np.cosh(Y) - np.cos(X)))
    with np.errstate(over="ignore", invalid="ignore"):
        zz = np.exp(1j*uh); zi = np.exp(-1j*uh)
        w = np.where(lam >= 0, 1/(1 - zz), -zi/(1 - zi))
    h2c = 0.5*math.cos(ph) + 0.5*(e*w).real
    wd = max(wd, float(np.max(np.abs(h2r - h2c))))
    # h by integrating h'' twice (trapezoid) against h from Psi
    dl = lam[1] - lam[0]; i0 = len(lam)//2
    h1 = np.concatenate([[0], np.cumsum((h2r[1:] + h2r[:-1])/2)*dl]); h1 -= h1[i0]
    hh = np.concatenate([[0], np.cumsum((h1[1:] + h1[:-1])/2)*dl]); hh -= hh[i0]
    wq = max(wq, float(np.max(np.abs(hh - h)/(1 + np.abs(h)))))
    m = np.minimum(lam*lam, np.abs(lam)); m[i0] = 1.0; q = h/m; q[i0] = 9.0
    wh = min(wh, float(q.min()))
report("B2 h from the continued Psi against h'' integrated twice; the two forms of h''; h >= 0.1 min(lam^2, |lam|) for |lam| <= 40 (9 directions)",
       wq < 1e-6 and wd < 1e-9 and wh >= 0.1, "largest relative difference %.1e; forms of h'' differ by %.1e; smallest h/min(lam^2, |lam|) = %.4f" % (wq, wd, wh))

def Kminus(at, th):
    """K_-, K_+, G(i; q), e_1(p), o_1(p), p from the series, in balls"""
    t = at*math.cos(th)
    ctx.prec = int((math.pi**2/(12*t) + Vf/at)/math.log(2)) + 400
    PI = arb.pi(); I = acb(0, 1)
    tau = acb(arb(at))*(I*arb(th)).exp(); p = (-PI*PI/tau).exp()
    lp = -math.pi**2*math.cos(th)/at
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
    gi = acb(0); gm = acb(0); poch = acb(1); sg = 1
    for m in range(nmax):
        term = (-tau*(m*(m + 1)//2)).exp()/poch
        gi += I**m*term; gm += (-I)**m*term
        poch *= 1 - (-2*tau*(m + 1)).exp()
    V = (I*PI/3).exp().polylog(2).imag
    lead = (arb(2)/arb(3).sqrt()).sqrt()*(-I*V/(2*tau)).exp()
    return o1*gi + e1*gm, e2*gi + o2*gm, gi, gm, e1, o1, e2, o2, lead, tau
cf = lambda x: complex(float(x.real.mid()), float(x.imag.mid()))
ca = lambda x: float(abs(x).mid())
def line_integral(at, th, L=14.0):
    """-i p c_0 e^{iV/(2 tau)} * integral of N over L' (trapezoid, double precision, logarithms), and max |B_phi - 1| on the line"""
    tau = at*np.exp(1j*th); t = tau.real; h = at/16
    lam = np.arange(-int(L/h), int(L/h) + 1)*h; e = np.exp(1j*th)
    uh = 5*math.pi/3 + lam*e; u = uh - math.pi/2
    lz = 1j*uh; lzt = -math.pi*uh/tau; lQ = -2*tau; lp2 = -2*math.pi**2/tau
    S1 = np.zeros_like(uh)
    j = 0
    while True:
        x = lz + j*lQ
        if x.real.max() < -40: break
        S1 += np.log(1 - np.exp(x)); j += 1
    S2 = np.zeros_like(uh); k = 0
    while True:
        x = lzt + k*lp2
        if x.real.max() < -40: break
        with np.errstate(over="ignore"):
            big = x.real > 600
            S2 += np.where(big, x + 1j*math.pi, np.log(1 - np.exp(np.where(big, 0, x)))); k += 1
    logN = -u*u/(2*tau) + 1j*u/2 + S2 - lzt - S1
    ref = -math.pi**2/tau + 0.5j*Vf/tau                      # log p + iV/(2 tau)
    val = -1j*(2*math.pi*tau)**-0.5*np.exp(tau/8)*e*h*np.sum(np.exp(logN + ref))
    P, lg = Psi(uh)
    logB = logN - (1j*u/2 - lg/2) - P/tau
    B = np.exp(logB - 2j*math.pi*np.round(logB.imag/(2*math.pi)))
    dec = np.abs(np.exp(logN + ref))
    return val, float(np.max(np.abs(B - 1))), float(max(dec[0], dec[-1])/dec.max()), j
print("   the integral over L' against the series (K_- e^{iV/(2 tau)}), and the factor B_phi on the line")
print("   |tau|   phi     |p|        K_- e^{iV/(2 tau)} (series)        integral/series - 1    max|B - 1|/|tau|   ends/max   factors of (z; Q)")
okB3 = True; worstI = 0.0; worstB = 0.0
for at, deg in ((0.25, 15), (0.15, 30), (0.2, 60), (0.35, 70), (0.1, 85), (0.2, 87.3)):
    th = math.radians(deg)
    Km, Kp, gi, gm, e1, o1, e2, o2, lead, tau = Kminus(at, th)
    ser = cf(Km*(lead**-1))*math.sqrt(2/math.sqrt(3))
    val, mb, ends, nf = line_integral(at, th)
    d = abs(val/ser - 1); worstI = max(worstI, d); worstB = max(worstB, mb/at)
    okB3 &= d < 1e-9 and mb/at < 0.6
    print("   %.2f   %5.1f   %.2e   %+.10f %+.10fi   %.1e                %.3f              %.0e     %d" % (at, deg, math.exp(-math.pi**2*math.cos(th)/at), ser.real, ser.imag, d, mb/at, ends, nf))
report("B3 the integral over L' equals K_- (6 points); B_phi - 1 = O(|tau|) on the line", okB3, "largest difference %.1e, largest |B - 1|/|tau| = %.3f   [%.0f s]" % (worstI, worstB, time.time() - T0))

co = engine(-1, 3); y0 = complex(-0.5, -math.sqrt(3)/2)
beta = [(float(u) + float(v)*y0)*2**j for j, (u, v) in enumerate(co)]
print("   beta_1 = %+.6f %+.6fi   (conj beta_1 is the next coefficient of S_-)" % (beta[1].real, beta[1].imag))
print("   Theorem 237 (c): r = K_- / ((2/sqrt 3)^{1/2} e^{-iV/(2 tau)})")
print("   |tau|    phi (deg)   |p|        |K_-/K_+|   |r - 1|/|tau|   |r - 1 - conj(beta_1) tau|/|tau|^2   |G(-i; q) + (o_1/e_1) G(i; q)| e^{V sin phi/(2|tau|)} |e_1|")
okB4 = True; rows = []
pts = [(0.4, 60.0), (0.2, 60.0), (0.1, 60.0), (0.05, 60.0)]
kap = -math.log(0.1)/math.pi**2
pts += [(a, math.degrees(math.acos(kap*a))) for a in (0.3, 0.2, 0.1, 0.05)]
pts += [(0.3, 89.0), (0.3, 89.5), (0.5, 15.0), (0.5, 89.0)]
for at, deg in pts:
    th = math.radians(deg)
    Km, Kp, gi, gm, e1, o1, e2, o2, lead, tau = Kminus(at, th)
    r = cf(Km/lead); tc = at*np.exp(1j*th)
    a1 = abs(r - 1)/at; a2 = abs(r - 1 - np.conj(beta[1])*tc)/at**2
    a3 = ca((gm + o1*gi/e1)*e1)*math.exp(Vf*math.sin(th)/(2*at))
    det = ca(e1*e2 - o1*o2 - 1)
    okB4 &= a1 < 0.2 and a2 < 0.2 and det < 1e-30 and abs(a3 - abs(r)*math.sqrt(2/math.sqrt(3))) < 1e-9
    print("   %.3f   %8.4f    %.2e   %.2e    %.4f          %.4f                               %.6f" % (at, deg, math.exp(-math.pi**2*math.cos(th)/at), ca(Km/Kp), a1, a2, a3))
report("B4 K_- = (2/sqrt 3)^{1/2} e^{-iV/(2 tau)} (1 + conj(beta_1) tau + O(|tau|^2)) at 12 points (fixed direction, horocycle |p| = 0.1, near the axis)", okB4, "[%.0f s]" % (time.time() - T0))
# B5: the determinant identity with the pair G(iq; q), G(-iq; q) (remark 3 of section 7; it does not give K_+)
okB5 = True; rows = []
for at, deg in ((0.2, 60.0), (0.2, 87.3256)):
    th = math.radians(deg)
    Km, Kp, gi, gm, e1, o1, e2, o2, lead, tau = Kminus(at, th)
    I = acb(0, 1); t = at*math.cos(th)
    nmax = int(math.sqrt(2*(2*math.pi**2/(12*t) + ctx.prec*0.7 + 50)/t)) + 50
    c = acb(0); d = acb(0); poch = acb(1)
    for m in range(nmax):
        term = (-tau*(m*(m + 3)//2)).exp()/poch
        c += I**m*term; d += (-I)**m*term
        poch *= 1 - (-2*tau*(m + 1)).exp()
    K2p = e2*c - o2*d; K2m = o1*c - e1*d
    dev = ca(Kp*K2m - Km*K2p + 2); th31 = ca(gi*d + gm*c - 2)
    okB5 &= dev < 1e-25 and th31 < 1e-25
    rows.append("tau = %.1f e^{%.1f deg i}: |G(i)G(-iq) + G(-i)G(iq) - 2| = %.0e, |K_+ K''_- - K_- K''_+ + 2| = %.0e, K_+ K''_- = %+.4f%+.4fi, K_- K''_+ = %+.4f%+.4fi" % (at, deg, th31, dev, cf(Kp*K2m).real, cf(Kp*K2m).imag, cf(Km*K2p).real, cf(Km*K2p).imag))
for r in rows: print("   " + r)
report("B5 K_+ K''_- - K_- K''_+ = -2 with K''_+ = e_2 G(iq; q) - o_2 G(-iq; q), K''_- = o_1 G(iq; q) - e_1 G(-iq; q); both products are of the order 1", okB5, "[%.0f s]" % (time.time() - T0))
print("all checks passed:", all(ALL))
