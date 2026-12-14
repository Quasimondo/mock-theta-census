#!/usr/bin/env python3
"""
Addendum v229: the Laplace form of K_+ + i K_- at q = -1 along a fixed ray, and remainders with factorials, uniformly up to the
imaginary axis (Lemmas P296, P297, Theorem 239, Corollary 94).

  uh = u + pi/2, z = e^{i uh};  Phi(u) = -u^2/2 + Li_2(z)/2 (continued), f = iV/2 - Phi (f = s^2/2 near the saddle uh = pi/3)
  psi_0 = arctan(5/2), gamma_0 = 0.39, v_0 = gamma_0 e^{i psi_0};  P_+, P_-: the two solutions of f(u) = v_0 in the rectangle G'' of v225
  (the ends of the two lifts of the segment [0, v_0]);  the rays  Gamma_+ : P_+ + r e^{i psi_0},  Gamma_- : P_- - r e^{i psi_0}, r >= 0
  g_phi(r) = Re[e^{-i phi}(f(u(r)) - v_0)] on a ray;  Lemma P296 (c): g_phi(r) >= 0.01 r for psi_0 <= phi <= pi/2

Part A (the proof of Lemma P296 (b), (c); ball arithmetic, python-flint):
   A1  enclosures of P_+, P_- (interval Newton), their position;
   A2  for phi = psi_0 and phi = pi/2, on both rays: g' >= 0.05 on [0, 0.15];  g - 0.01 r > 0 on [0.15, 6];  g'(6) >= 0.01;
   A3  the constants: gamma_0 <= gamma(2.5) of v225, psi_0 > 51 degrees, g'' >= 0 for r >= 6.
Part B (numerical): the integral of M over the contour (Gamma_-, the two lifts, Gamma_+) against K_+ + i K_- from the series;
   the Laplace form: eps = (K_+ + i K_-)/(c_0 e^{iV/(2 tau)}) - int_0^{v_0} e^{-xi/tau} xi^{-1/2} b_i(xi) dxi, times e^{gamma_0 k}, k = cos(phi - psi_0)/|tau|;
   the remainders |K_+/lead - sum_{j<J} beta_j tau^j| against e^{-gamma_0 k} + J M_J for all J <= 60.
Usage: python3 factorial.py      (about 2 minutes; python-flint, numpy, scipy, mpmath; the engine of psi_star/v214 for the beta_j)
"""
import sys, os, time, math
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "v214")); sys.path.insert(0, os.path.join(HERE, "..", "v45"))
import numpy as np
from scipy.special import spence
from flint import acb, arb, ctx
from large_orders import engine
import mpmath
T0 = time.time(); ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name + (("   " + extra) if extra else "")); sys.stdout.flush()
SIG0 = 2.5; GAM0 = 0.39; RR = 0.48

# ------------------------------------------------------------------ Part A
print("A. Lemma P296: the ends of the lifts and the two rays, psi_0 = arctan(5/2), gamma_0 = 0.39")
ctx.prec = 200
UNIT = arb(0, 1); II = acb(0, 1); PI = arb.pi()
PSI = (arb(5)/2).atan(); EPS = (II*PSI).exp(); Vb = (II*PI/3).exp().polylog(2).imag
V0 = (arb(39)/100)*EPS
def lo(x): return x.mid() - x.rad()
def ball(a, b):
    a = arb(a); b = arb(b); return (a + b)/2 + (b - a)/2*UNIT
def cont(uh, below):
    if not below:
        z = (II*uh).exp(); return z.polylog(2), (1 - z).log()
    zi = (-II*uh).exp(); return -zi.polylog(2) - PI*PI/6 + (uh - PI)**2/2, II*(uh - PI) + (1 - zi).log()
def fb(uh, below):
    u = uh - PI/2; L, lg = cont(uh, below); return II*Vb/2 - (-u*u/2 + L/2)
def fpb(uh, below):
    u = uh - PI/2; L, lg = cont(uh, below); return u + II*lg/2
def newton(start, below):
    """a ball that contains exactly one solution of f = v_0 (interval Newton: N(B) = m - (f(m) - v_0)/f'(B) inside B)"""
    m = acb(start.real, start.imag)
    for it in range(60):
        m = m - (fb(m, below) - V0)/fpb(m, below); m = acb(m.real.mid(), m.imag.mid())
    rad = arb(10)**(-40)
    B = m + acb(rad*UNIT, rad*UNIT)
    N = m - (fb(m, below) - V0)/fpb(B, below)
    return N, B.contains(N)
PP, okp = newton(complex(1.93, 0.375), False); PM, okm = newton(complex(0.151, -0.168), True)
up = PP - PI/2; um = PM - PI/2
inG = lambda u: (u.real > -1.54) and (u.real < 0.75) and (abs(u.imag) < arb(12)/10)
ell = lambda P: P.real*PSI.sin() - P.imag*PSI.cos()
report("A1 P_+ and P_-: unique solutions of f = v_0 in balls of the radius 1e-40, inside G'', Im P_+ > 0 > Im P_-", okp and okm and inG(up) and inG(um) and PP.imag > 0 and PM.imag < 0,
       "P_+ (uh) = %.12f %+.12fi, P_- (uh) = %.12f %+.12fi; distances from the line e^{i psi_0} R: %.4f, %.4f; from 2 pi + e^{i psi_0} R: %.4f, %.4f"
       % (float(PP.real.mid()), float(PP.imag.mid()), float(PM.real.mid()), float(PM.imag.mid()), float(ell(PP).mid()), float(ell(PM).mid()),
          float((2*PI*PSI.sin() - ell(PP)).mid()), float((2*PI*PSI.sin() - ell(PM)).mid())))
def certify(fun, a, b, n0):
    stack = [(a + (b - a)*i/n0, a + (b - a)*(i + 1)/n0) for i in range(n0)]
    n = 0; sm = b - a; worst = None
    while stack:
        la, lb = stack.pop(); n += 1
        v = fun(la, lb)
        if v > 0:
            sm = min(sm, lb - la); x = float(v); worst = x if worst is None else min(worst, x); continue
        if lb - la < 1e-7 or n > 400000: return False, n, lb - la, None
        mid = (la + lb)/2; stack.append((la, mid)); stack.append((mid, lb))
    return True, n, sm, worst
R1, R2 = 0.15, 6.0
for rname, P, sgn, below in (("Gamma_+", PP, 1, False), ("Gamma_-", PM, -1, True)):
    for pname, phi in (("psi_0", PSI), ("pi/2", PI/2)):
        rot = (-II*phi).exp()
        def g(r): return (rot*(fb(P + sgn*acb(r)*EPS, below) - V0)).real
        def g1(r): return (rot*fpb(P + sgn*acb(r)*EPS, below)*sgn*EPS).real
        ok1, n1, s1, w1 = certify(lambda a, b: lo(g1(ball(a, b)) - arb(5)/100), 0.0, R1, 6)
        ok2, n2, s2, w2 = certify(lambda a, b: lo(g(ball(a, b)) - arb(b)/100), R1, R2, 60)
        d6 = g1(arb(R2)); g6 = g(arb(R2))
        report("A2 %s, phi = %s: g' >= 0.05 on [0, 0.15]; g >= 0.01 r on [0.15, 6]; g'(6) >= 0.01" % (rname, pname), ok1 and ok2 and lo(d6) > 0.01,
               "%d + %d intervals, smallest %.3g; smallest certified g' - 0.05 = %.3f, g - 0.01 r = %.4f; g'(6) = %.3f, g(6) = %.3f" % (n1, n2, min(s1, s2), w1, w2, float(d6.mid()), float(g6.mid())))
psi = math.atan(SIG0); V = float(Vb.mid())
m0 = math.sqrt(1 + SIG0**2); gam25 = m0*(V*SIG0/(2*m0*m0) - V/36 + 0.0007)
Ymin = min(float(PP.imag.mid()) + R2*math.sin(psi), -(float(PM.imag.mid()) - R2*math.sin(psi)))
al0, al1 = 2*psi - math.pi/2, psi
tail = math.cos(al1)*(0.75 - 0.25/math.tanh(2.0)) - 1.0/(4*(math.cosh(4.0) - 1))
report("A3 gamma_0 <= gamma(2.5) of v225; psi_0 > 51 degrees; |Im uh| >= 4 on the rays for r >= 6; there g'' >= cos(psi_0)(3/4 - coth(2)/4) - 1/(4(cosh 4 - 1)) > 0",
       GAM0 <= gam25 and math.degrees(psi) > 51 and Ymin >= 4 and tail > 0.15 and math.cos(al0) >= math.cos(al1) > 0,
       "gamma(2.5) = %.6f, psi_0 = %.4f deg, sin(psi_0) = %.4f, smallest |Im uh| at r = 6: %.2f, the bound %.4f" % (gam25, math.degrees(psi), math.sin(psi), Ymin, tail))

# ------------------------------------------------------------------ Part B
print("B. numerical checks")
def Li2(z): return spence(1 - z)
def branch(uh):
    above = uh.imag >= 0
    z = np.exp(1j*np.where(above, uh, 0)); zi = np.exp(-1j*np.where(above, 0, uh))
    L = np.where(above, Li2(z), -Li2(zi) - math.pi**2/6 + (uh - math.pi)**2/2)
    with np.errstate(divide="ignore"):
        lg = np.where(above, np.log(1 - z), 1j*(uh - math.pi) + np.log(1 - zi))
    return L, lg
def fN(uh):
    uh = np.atleast_1d(np.asarray(uh, dtype=complex)); u = uh - math.pi/2; L, lg = branch(uh); return 0.5j*V + u*u/2 - L/2
def fpN(uh):
    uh = np.atleast_1d(np.asarray(uh, dtype=complex)); u = uh - math.pi/2; L, lg = branch(uh); return u + 0.5j*lg
SP0 = math.sqrt(math.sqrt(3)/2)*np.exp(1j*math.pi/12); v0 = GAM0*np.exp(1j*psi)
def u_of_s(sv):
    """uh(s) with f = s^2/2, for s = lam e^{i psi_0/2}, by continuation from s = 0 (Newton)"""
    out = np.empty(len(sv), dtype=complex)
    order = np.argsort(np.abs(sv))
    for sign in (1, -1):
        uh = math.pi/3 + 0j
        for k in order:
            s = sv[k]
            if (s*np.exp(-0.5j*psi)).real*sign < 0: continue
            uh = uh + (s - np.sqrt(2*fN(uh)[0])*np.sign((np.sqrt(2*fN(uh)[0])*np.conj(s)).real + 1e-300))/SP0 if abs(uh - math.pi/3) > 0 else math.pi/3 + s/SP0
            for it in range(50):
                d = (fN(uh)[0] - s*s/2)/fpN(uh)[0]; uh = uh - d
                if abs(d) < 1e-15: break
            out[k] = uh
    return out
def logM(uh, tau):
    u = uh - math.pi/2
    def logprod(x0, dq):
        S = np.zeros_like(uh); j = 0
        while True:
            x = x0 + j*dq
            if x.real.max() < -40: break
            with np.errstate(over="ignore", divide="ignore"):
                big = x.real > 600
                S += np.where(big, x + 1j*math.pi, np.log(1 - np.exp(np.where(big, 0, x)))); j += 1
        return S
    return -u*u/(2*tau) + 1j*u/2 + logprod(-math.pi*uh/tau, -2*math.pi**2/tau) - logprod(1j*uh, -2*tau)
gx, gw = np.polynomial.legendre.leggauss(60)
def panels(a, b, n):
    xs = []; ws = []
    for i in range(n):
        lo_, hi = a + (b - a)*i/n, a + (b - a)*(i + 1)/n
        xs.append((hi + lo_)/2 + (hi - lo_)/2*gx); ws.append((hi - lo_)/2*gw)
    return np.concatenate(xs), np.concatenate(ws)
Sm = math.sqrt(2*GAM0)
lam, wl = panels(-Sm, Sm, 24); sv = lam*np.exp(0.5j*psi); UL = u_of_s(sv)
Pp_num = complex(float(PP.real.mid()), float(PP.imag.mid())); Pm_num = complex(float(PM.real.mid()), float(PM.imag.mid()))
endm = u_of_s(np.array([-Sm*np.exp(0.5j*psi), Sm*np.exp(0.5j*psi)]))
report("B1 the ends of the lifts followed from the saddle are P_- and P_+", abs(endm[0] - Pm_num) < 1e-10 and abs(endm[1] - Pp_num) < 1e-10 and abs(fN(UL) - sv*sv/2).max() < 1e-12,
       "differences %.1e, %.1e; smallest distance of the lifts from the line e^{i psi_0} R: %.4f" % (abs(endm[0] - Pm_num), abs(endm[1] - Pp_num), float(np.min(UL.real*math.sin(psi) - UL.imag*math.cos(psi)))))
def contour_integral(at, thh):
    tau = at*np.exp(1j*thh); ref = -0.5j*V/tau; e = np.exp(1j*psi)
    # lifts: du = ds / s'(u), s'(u) = f'(u)/s
    with np.errstate(invalid="ignore", divide="ignore"):
        dus = np.where(np.abs(sv) > 1e-12, sv/fpN(UL), 1/SP0)
    I0 = np.sum(wl*np.exp(logM(UL, tau) + ref)*dus)*np.exp(0.5j*psi)
    # the rays are cut where the integrand is below e^{-38} of its value at the start (g_phi from the phase alone)
    rr = np.linspace(0, 14, 1401)
    gmin = np.minimum((np.exp(-1j*thh)*(fN(Pp_num + rr*e) - v0)).real, (np.exp(-1j*thh)*(fN(Pm_num - rr*e) - v0)).real)
    bad = np.nonzero(gmin < 38*at)[0]; rmax = min(14.0, float(rr[min(bad[-1] + 1, len(rr) - 1)]))
    r, wr = panels(0.0, rmax, max(8, int(rmax/(2.5*at))))
    Ip = np.sum(wr*np.exp(logM(Pp_num + r*e, tau) + ref))*e
    Im = np.sum(wr*np.exp(logM(Pm_num - r*e, tau) + ref))*e          # Gamma_- runs towards P_-: the integral from infinity to P_- is + e * (integral in r)
    c0 = (2*math.pi*tau)**-0.5*np.exp(tau/8)
    return c0*(I0 + Ip + Im), c0*I0, c0*(Ip + Im)
def series(at, thh):
    t = at*math.cos(thh)
    ctx.prec = int((math.pi**2/(12*t) + V/at)/math.log(2)) + 400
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
    Vv = (I*PIb/3).exp().polylog(2).imag; E = (-I*Vv/(2*tau)).exp()
    Kp = (e2*gi + o2*gm)*E; Km = (o1*gi + e1*gm)*E
    cf = lambda x: complex(float(x.real.mid()), float(x.imag.mid()))
    return cf(Kp), cf(Km)                                            # both times e^{-iV/(2 tau)}
PTS = [(0.3, 70.0), (0.2, 80.0), (0.2, 87.3256), (0.1, 88.6632), (0.05, 89.3316), (0.3, 89.0), (0.1, 89.5976), (0.05, 89.7988)]
SER = {}
print("   the contour of Lemma P297 against the series, both times e^{-iV/(2 tau)}")
print("   |tau|   phi       |p|        integral/(K_+ + i K_-) - 1   |rays|/|lifts|   e^{-gamma_0 k}")
okB2 = True; wI = 0.0
for at, deg in PTS:
    thh = math.radians(deg); Kp, Km = series(at, thh); SER[(at, deg)] = (Kp, Km)
    tot, lifts, rays = contour_integral(at, thh)
    d = abs(tot/(Kp + 1j*Km) - 1); wI = max(wI, d); kk = math.cos(thh - psi)/at
    okB2 &= d < 1e-9 and abs(rays)/abs(lifts) < 5*math.exp(-GAM0*kk)
    print("   %.2f   %7.4f   %.2e   %.1e                      %.2e         %.2e" % (at, deg, math.exp(-math.pi**2*math.cos(thh)/at), d, abs(rays)/abs(lifts), math.exp(-GAM0*kk)))
report("B2 c_0 * (integral of M over Gamma_-, the lifts, Gamma_+) = K_+ + i K_- at 8 points; the rays contribute less than 5 e^{-gamma_0 k} times the lifts", okB2, "largest difference %.1e   [%.0f s]" % (wI, time.time() - T0))

NB = 80
co = engine(-1, NB)
mpmath.mp.dps = 50
y0 = mpmath.mpc(-0.5, -mpmath.sqrt(3)/2)
beta = [(mpmath.mpf(a.numerator)/a.denominator + (mpmath.mpf(b.numerator)/b.denominator)*y0)*mpmath.mpf(2)**j for j, (a, b) in enumerate(co)]
c3 = mpmath.sqrt(2/mpmath.sqrt(3))
# (2/sqrt 3)^{1/2} sum beta_j tau^j = (2 pi)^{-1/2} e^{tau/8} sum b_j Gamma(j + 1/2) tau^j
cj = [c3*sum(beta[j - m]*mpmath.mpf(-1)**m/(mpmath.mpf(8)**m*mpmath.factorial(m)) for m in range(j + 1)) for j in range(NB + 1)]
bj = [cj[j]*mpmath.sqrt(2*mpmath.pi)/mpmath.gamma(j + mpmath.mpf(1)/2) for j in range(NB + 1)]
growth = [float(abs(bj[j])*mpmath.mpf(RR)**j) for j in range(NB + 1)]
print("   beta_j, j <= %d; b_{i,j} from them; max_j |b_{i,j}| 0.48^j = %.3f (j = %d), at j = 80: %.2e   [%.0f s]" % (NB, max(growth), growth.index(max(growth)), growth[-1], time.time() - T0))
print("   the Laplace form: eps = (K_+ + i K_-)/(c_0 e^{iV/(2 tau)}) - int_0^{v_0} e^{-xi/tau} xi^{-1/2} b_i(xi) d xi   (b_i by its series to xi^80)")
print("   |tau|   phi       k = cos(phi - psi_0)/|tau|   |main|      |eps|       |eps| e^{gamma_0 k}   |K_-/(c_0 ...)| e^{gamma_0 k}")
okB3 = True; rows = []
v0m = mpmath.mpf(GAM0)*mpmath.exp(1j*mpmath.atan(mpmath.mpf(5)/2))
for at, deg in PTS:
    thh = math.radians(deg); tau = mpmath.mpf(at)*mpmath.exp(1j*mpmath.radians(deg)); Kp, Km = SER[(at, deg)]
    Lf = sum(bj[j]*tau**(j + mpmath.mpf(1)/2)*mpmath.gammainc(j + mpmath.mpf(1)/2, 0, v0m/tau) for j in range(NB + 1))
    c0 = (2*mpmath.pi*tau)**(-mpmath.mpf(1)/2)*mpmath.exp(tau/8)
    eps = mpmath.mpc(Kp + 1j*Km)/c0 - Lf; kk = math.cos(thh - psi)/at
    sc = float(abs(eps))*math.exp(GAM0*kk); okB3 &= sc < 3.0
    print("   %.2f   %7.4f   %6.2f                       %.4f      %.2e    %.3f                 %.2e" % (at, deg, kk, float(abs(Lf)), float(abs(eps)), sc, abs(Km)/float(abs(c0))*math.exp(GAM0*kk)))
report("B3 the Laplace form: |eps| e^{gamma_0 k} is bounded (8 points)", okB3, "[%.0f s]" % (time.time() - T0))

print("   Theorem 239: rem_J = |K_+/((2/sqrt 3)^{1/2} e^{iV/(2 tau)}) - sum_{j<J} beta_j tau^j| against bound_J = e^{-gamma_0 k} + J M_J,")
print("                M_J = max{Gamma(j + 1/2) (0.48 k)^{-j}: min(J, 0.9 gamma_0 k) <= j <= J};  the largest quotient over 1 <= J <= 60")
print("   |tau|   phi       |p|        max_J rem_J/bound_J (at J)   J_0 = floor(0.9 gamma_0 k)   rem at J_0    e^{-gamma_0 k}   smallest rem_J (at J)")
okB4 = True
def MJ(J, kk):
    a = min(J, 0.9*GAM0*kk); js = np.linspace(a, J, 400)
    return float(np.max(np.exp([math.lgamma(j + 0.5) - j*math.log(RR*kk) for j in js])))
for at, deg in PTS:
    thh = math.radians(deg); tau = mpmath.mpf(at)*mpmath.exp(1j*mpmath.radians(deg)); Kp, Km = SER[(at, deg)]
    r = mpmath.mpc(Kp)/c3; kk = math.cos(thh - psi)/at
    part = mpmath.mpc(0); rems = []
    for J in range(1, 61):
        part += beta[J - 1]*tau**(J - 1); rems.append(float(abs(r - part)))
    q = [rems[J - 1]/(math.exp(-GAM0*kk) + J*MJ(J, kk)) for J in range(1, 61)]
    J0 = max(1, int(0.9*GAM0*kk)); jm = int(np.argmin(rems)) + 1; jq = int(np.argmax(q)) + 1
    okB4 &= max(q) < 3.0
    print("   %.2f   %7.4f   %.2e   %.3f (%d)                    %d                            %.2e      %.2e         %.1e (%d)" % (at, deg, math.exp(-math.pi**2*math.cos(thh)/at), max(q), jq, J0, rems[J0 - 1], math.exp(-GAM0*kk), rems[jm - 1], jm))
report("B4 the remainders of K_+ are below 3 (e^{-gamma_0 k} + J M_J) for all J <= 60 at the 8 points", okB4, "[%.0f s]" % (time.time() - T0))
print("all checks passed:", all(ALL))
