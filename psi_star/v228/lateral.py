#!/usr/bin/env python3
"""
Addendum v228, Observation M95 (numerical): the two lateral Borel sums of the series S_+ at q = -1.

  S_+ = (2/sqrt 3)^{1/2} e^{iV/(2 tau)} sum beta_j tau^j;  its Borel transform sum beta_j xi^j/j! has its nearest singularity at xi = iV.
  v226 (borel.py): the sum along rays below the imaginary axis (35, 45, 55 degrees) is K_+ = e_2(p) G(i; q) + o_2(p) G(-i; q).
  Here: the sum along rays above it (125, 135, 145 degrees) against K_+ + i K_-, K_- = o_1(p) G(i; q) + e_1(p) G(-i; q),
  which is the integral over the line of Theorem 238.   Pade approximants [40/40], [50/50], [55/55] of the Borel transform, as in v226.
Usage: python3 lateral.py      (about 3 minutes; mpmath; the engine of psi_star/v214 for the beta_j)
"""
import sys, os, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "v214")); sys.path.insert(0, os.path.join(HERE, "..", "v45"))
from large_orders import engine
from mpmath import mp, mpf, mpc, pi, exp, sqrt, clsin, polyval, quad, nstr, pade, factorial
T0 = time.time(); ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name + (("   " + extra) if extra else "")); sys.stdout.flush()
NB = 110
co = engine(-1, NB)
print("beta_j, j <= %d (exact)   [%.0f s]" % (NB, time.time() - T0)); sys.stdout.flush()
mp.dps = 260
Vm = clsin(2, pi/3); Im = mpc(0, 1); y0m = mpc(-0.5, -sqrt(3)/2); c3m = sqrt(2/sqrt(3))
betam = [(mpf(u.numerator)/u.denominator + (mpf(v.numerator)/v.denominator)*y0m)*mpf(2)**j for j, (u, v) in enumerate(co)]
Bp = [betam[j]/factorial(j) for j in range(len(betam))]
def mkpade(B, N):
    L = N//2; pn, qn = pade(B[:2*L + 1], L, L); return pn[::-1], qn[::-1]
PDp = {N: mkpade(Bp, N) for N in (80, 100, 110)}
def borel(PD, tau, psi, N):
    pn, qn = PD[N]; d = exp(Im*psi); a = abs(tau)
    f = lambda r: exp(-r*d/tau)*polyval(pn, r*d)/polyval(qn, r*d)
    return d/tau*quad(f, [0, a, 3*a, 6*a, 10*a, 16*a, 24*a, 36*a, 60*a, 100*a, 160*a, 260*a, 400*a])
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
ok = True
print("   |tau|  arg   |p|       |K_-/K_+|   spread of the upper sums   |S^up/(K_+ + i K_-) - 1|   (S^up - K_+)/K_-  (expected: i)        (S^low - K_+)/K_-")
for at, deg in ((0.15, 80), (0.2, 80), (0.2, 85), (0.2, 87), (0.3, 85), (0.3, 87)):
    tau = at*exp(Im*mp.radians(deg)); p = exp(-pi**2/tau)
    gi = Gm(Im, tau); gm = Gm(-Im, tau); e1, o1 = parts_m(p, 0); e2, o2 = parts_m(p, 1)
    Km = o1*gi + e1*gm; Kp = e2*gi + o2*gm
    Ep = c3m*exp(Im*Vm/(2*tau))
    up = {(N, s): Ep*borel(PDp, tau, mp.radians(s), N) for N, s in ((110, 135), (100, 135), (80, 135), (110, 125), (110, 145))}
    low = Ep*borel(PDp, tau, mp.radians(45), 110)
    Su = up[(110, 135)]; sp = max(abs(v - Su) for v in up.values())/abs(Su)
    r = abs(Su/(Kp + Im*Km) - 1); mu = (Su - Kp)/Km; ml = (low - Kp)/Km
    ok &= r < 10*sp + mpf(10)**(-30) and abs(mu - Im) < mpf(10)**(-8) and abs(ml) < mpf(10)**(-8)
    print("   %.2f   %d   %s   %s     %s                    %s                    %s        %s" % (at, deg, nstr(abs(p), 3), nstr(abs(Km/Kp), 3), nstr(sp, 2), nstr(r, 2), nstr(mu, 12), nstr(abs(ml), 2))); sys.stdout.flush()
report("the sum of S_+ along rays above the imaginary axis is K_+ + i K_- (6 points); the two lateral sums differ by i K_-", ok, "[%.0f s]" % (time.time() - T0))
print("all checks passed:", all(ALL))
