#!/usr/bin/env python3
"""
Addendum v226, Observation M94: the two Borel sums at q = -1 are two combinations of G(i; q), G(-i; q) with series in the dual nome.

  G(s; q) = sum_m s^m q^{m(m+1)/2}/(q^2; q^2)_m,  q = e^{-tau},  p = e^{-pi^2/tau},  V = Cl_2(pi/3)
  e_1, o_1: the parts with even / odd n of G(i; p)  = sum i^n p^{n(n+1)/2}/(p^2; p^2)_n
  e_2, o_2: the parts with even / odd n of G(ip; p) = sum i^n p^{n(n+3)/2}/(p^2; p^2)_n
  K_+ = e_2(p) G(i; q) + o_2(p) G(-i; q),      K_- = o_1(p) G(i; q) + e_1(p) G(-i; q)
  S_+ = (2/sqrt 3)^{1/2} e^{iV/(2 tau)} sum beta_j tau^j,   S_- = (2/sqrt 3)^{1/2} e^{-iV/(2 tau)} sum conj(beta_j) tau^j   (formal series)

Part A (ball arithmetic): K_- against S_- cut at its smallest term, at 12 points near the positive imaginary axis (|p| up to 0.08).
        K_- is smaller than its two terms by the factor e^{-V/|tau|}.
Part B (mpmath): the Borel sums of S_+ and S_- (Pade approximants of the Borel transforms from 81, 101, 111 coefficients, Laplace integrals along
        the rays of the arguments 35, 45, 55 degrees) against K_+ and K_-, at 9 points with |tau| = 0.1 to 0.3, arg tau = 60 to 87 degrees.
Part C: the term of the order p^0 at arg tau = 30, 45 degrees with the cut series; the determinant e_1 e_2 - o_1 o_2 = 1.
Usage: python3 borel.py      (about 5 minutes; python-flint, mpmath; the engine of psi_star/v214 for the beta_j)
"""
import sys, os, time, math
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "v214")); sys.path.insert(0, os.path.join(HERE, "..", "v45"))
from flint import acb, arb, ctx
from large_orders import engine
from mpmath import mp, mpf, mpc, pi, exp, sqrt, clsin, polyval, quad, nstr, pade, factorial
T0 = time.time(); ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name + (("   " + extra) if extra else "")); sys.stdout.flush()
NB = 110
co = engine(-1, NB)
print("beta_j, j <= %d (exact)   [%.0f s]" % (NB, time.time() - T0)); sys.stdout.flush()

# ------------------------------------------------------------------ Part A
def Gsum(s, tau, nmax):
    Q = (-2*tau).exp(); tot = acb(0); poch = acb(1); Qm = acb(1); sm = acb(1)
    for m in range(nmax):
        tot += sm*(-tau*(m*(m + 1)//2)).exp()/poch
        Qm *= Q; poch *= 1 - Qm; sm *= s
    return tot
def parts_b(p, I, shift, N=80):
    e = acb(0); o = acb(0); poch = acb(1); n = 0
    while n*(n + 1)//2 + shift*n <= N:
        term = I**n*p**(n*(n + 1)//2 + shift*n)/poch
        if n % 2 == 0: e += term
        else: o += term
        n += 1; poch *= 1 - p**(2*n)
    return e, o
cf = lambda z: complex(float(z.real.mid()), float(z.imag.mid()))
print("A. K_- against the cut series S_-")
print("   1/|tau|   |p|       last term (rel.)   |K_-/S_- - 1|   |K_-/S_- - A_1(p) O(-p)|   |K_+/S_+ - 1|   |K_-/G(i; q)|")
okA = True; worst = 0.0
for inv in (40, 50):
    for lp in (-9.2, -6.9, -4.6, -3.9, -3.2, -2.5):
        at = 1.0/inv; cth = -lp*at/math.pi**2; th = math.acos(cth); t = at*cth
        ctx.prec = int((math.pi**2/(12*t)/math.log(10) + 120)*3.33) + 64
        PI = arb.pi(); I = acb(0, 1); V = (I*PI/3).exp().polylog(2).imag; y0 = acb(arb(-1)/2, -arb(3).sqrt()/2)
        tau = acb(arb(at))*(I*arb(th)).exp()
        nmax = int(math.sqrt(2*(2*math.pi**2/(12*t) + 300)/t)) + 50
        gi = Gsum(I, tau, nmax); gm = Gsum(-I, tau, nmax)
        beta = [(acb(arb(u.numerator)/u.denominator) + acb(arb(v.numerator)/v.denominator)*y0)*(acb(2)**j) for j, (u, v) in enumerate(co)]
        def opt(coefs):
            part = acb(0); last = None; tw = acb(1)
            for j in range(len(coefs)):
                term = coefs[j]*tw
                if last is not None and j > 5 and float(abs(term).mid()) > float(abs(last).mid()): break
                part += term; last = term; tw *= tau
            return part, float(abs(last).mid())/float(abs(part).mid())
        c3 = (2/arb(3).sqrt()).sqrt()
        sp, tr = opt(beta); sm_, _ = opt([b.conjugate() for b in beta])
        Sp = c3*(I*V/(2*tau)).exp()*sp; Sm = c3*(-I*V/(2*tau)).exp()*sm_
        p = (-PI*PI/tau).exp(); e1, o1 = parts_b(p, I, 0); e2, o2 = parts_b(p, I, 1)
        Km = o1*gi + e1*gm; Kp = e2*gi + o2*gm
        r = abs(cf(Km/Sm - 1)); ralt = abs(cf(Km/Sm - (e1*e1 + o1*o1))); rp = abs(cf(Kp/Sp - 1)); canc = abs(cf(Km/gi))
        okA &= r < 3*tr and rp < 30*tr and float(abs(Km/Sm).rad()) < 1e-30 and ralt > 0.5*abs(cf(p))**2
        worst = max(worst, r/tr)
        print("   %4d    %.2e   %.1e            %.1e         %.1e                    %.1e         %.1e" % (inv, abs(cf(p)), tr, r, ralt, rp, canc)); sys.stdout.flush()
report("A: at 12 points K_-/S_- = 1 up to at most %.2f times the last term of the series, for |p| from 1e-4 to 0.082; the alternative A_1(p) O(-p) is off by about |p|^2; K_+/S_+ = 1 up to the last term"
       % worst, okA, "[%.0f s]" % (time.time() - T0))

# ------------------------------------------------------------------ Part B
print("B. the Borel sums (Pade-Borel) against K_+ and K_-")
mp.dps = 260
Vm = clsin(2, pi/3); Im = mpc(0, 1); y0m = mpc(-0.5, -sqrt(3)/2); c3m = sqrt(2/sqrt(3))
betam = [(mpf(u.numerator)/u.denominator + (mpf(v.numerator)/v.denominator)*y0m)*mpf(2)**j for j, (u, v) in enumerate(co)]
Bp = [betam[j]/factorial(j) for j in range(len(betam))]; Bm = [b.conjugate() for b in Bp]
def mkpade(B, N):
    L = N//2; pn, qn = pade(B[:2*L + 1], L, L); return pn[::-1], qn[::-1]
PDp = {N: mkpade(Bp, N) for N in (80, 100, 110)}; PDm = {N: mkpade(Bm, N) for N in (80, 100, 110)}
def borel(PD, tau, psi, N):
    pn, qn = PD[N]; d = exp(Im*psi); a = abs(tau)
    f = lambda r: exp(-r*d/tau)*polyval(pn, r*d)/polyval(qn, r*d)
    return d/tau*quad(f, [0, a, 3*a, 6*a, 10*a, 16*a, 24*a, 36*a, 60*a, 100*a, 160*a])
def Gm(s, tau):
    Q = exp(-2*tau); tot = mpc(0); poch = mpc(1); m = 0
    while True:
        term = s**m*exp(-tau*m*(m + 1)/2)/poch; tot += term
        if m > 20 and abs(term) < mpf(10)**(-150)*abs(tot): break
        m += 1; poch *= 1 - Q**m
    return tot
def parts_m(p, shift, N=400):
    e = mpc(0); o = mpc(0); poch = mpc(1); n = 0
    while n*(n + 1)//2 + shift*n <= N:
        term = Im**n*p**(n*(n + 1)//2 + shift*n)/poch
        if n % 2 == 0: e += term
        else: o += term
        n += 1; poch *= 1 - p**(2*n)
    return e, o
mp.dps = 60
okB = True; detmax = mpf(0)
print("   |tau|  arg   |p|        |S_-/S_+|   spread of the sums (rel.): S_+, S_-    |K_+/S_+^B - 1|   |(K_+ - S_+^B)/K_-|   |K_-/S_-^B - 1|")
for at, deg in ((0.1, 60), (0.1, 80), (0.15, 80), (0.15, 85), (0.2, 80), (0.2, 85), (0.2, 87), (0.3, 85), (0.3, 87)):
    tau = at*exp(Im*mp.radians(deg)); p = exp(-pi**2/tau)
    gi = Gm(Im, tau); gm = Gm(-Im, tau); e1, o1 = parts_m(p, 0); e2, o2 = parts_m(p, 1)
    detmax = max(detmax, abs(e1*e2 - o1*o2 - 1))
    Km = o1*gi + e1*gm; Kp = e2*gi + o2*gm
    Ep = c3m*exp(Im*Vm/(2*tau)); Em = c3m*exp(-Im*Vm/(2*tau))
    vp = {(N, s): Ep*borel(PDp, tau, mp.radians(s), N) for N, s in ((110, 45), (100, 45), (80, 45), (110, 35), (110, 55))}
    vm = {(N, s): Em*borel(PDm, tau, mp.radians(s), N) for N, s in ((110, 45), (100, 45), (110, 55))}
    Sp = vp[(110, 45)]; Sm = vm[(110, 45)]
    spp = max(abs(v - Sp) for v in vp.values())/abs(Sp); spm = max(abs(v - Sm) for v in vm.values())/abs(Sm)
    r1 = abs(Kp/Sp - 1); mu = abs((Kp - Sp)/Km); r2 = abs(Km/Sm - 1)
    okB &= r1 < 10*spp + mpf(10)**(-30) and r2 < 10*spm + mpf(10)**(-30) and mu < mpf(10)**(-11)
    print("   %.2f   %d   %s   %s    %s, %s                  %s          %s             %s"
          % (at, deg, nstr(abs(p), 3), nstr(abs(Sm/Sp), 3), nstr(spp, 2), nstr(spm, 2), nstr(r1, 2), nstr(mu, 2), nstr(r2, 2))); sys.stdout.flush()
report("B: at 9 points K_+ = S_+^B and K_- = S_-^B within the spread of the Pade-Borel sums; the coefficient of S_- in K_+ - S_+^B is below 1e-11 (|p| up to 0.18, |S_-/S_+| up to 0.03)",
       okB, "[%.0f s]" % (time.time() - T0))

# ------------------------------------------------------------------ Part C
print("C. the order p^0 at moderate directions; the determinant")
rows = []; okC = True
for inv, deg in ((30, 30), (30, 45), (40, 45)):
    mp.dps = 120
    tau = (mpf(1)/inv)*exp(Im*mp.radians(deg)); gi = Gm(Im, tau); gm = Gm(-Im, tau)
    def optm(coefs):
        part = mpc(0); last = None
        for j in range(len(coefs)):
            term = coefs[j]*tau**j
            if last is not None and j > 5 and abs(term) > abs(last): break
            part += term; last = term
        return part, abs(last)/abs(part)
    sp, tr = optm(betam); sm_, _ = optm([b.conjugate() for b in betam])
    Sp = c3m*exp(Im*Vm/(2*tau))*sp; Sm = c3m*exp(-Im*Vm/(2*tau))*sm_
    x = (gi - Sp)/Sm; y = gm/Sm
    rows.append("1/|tau| = %d, arg %d: |S_-/S_+| = %s, last term %s: (G(i; q) - S_+)/S_- = %s, G(-i; q)/S_- - 1 = %s" % (inv, deg, nstr(abs(Sm/Sp), 2), nstr(tr, 2), nstr(x, 2), nstr(y - 1, 2)))
    okC &= abs(x) < 1e-3 and abs(y - 1) < 1e-10
report("C: the coefficient of S_- in G(i; q) has no term of the order p^0, and G(-i; q) = S_- there; e_1 e_2 - o_1 o_2 = 1 at the 9 points of part B to %s" % nstr(detmax, 2),
       okC and detmax < mpf(10)**(-50), "; ".join(rows))
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", all(ALL))
