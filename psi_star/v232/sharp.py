"""Addendum v232: the odd-even partitions, Conjecture 1 with the sharp exponent (Claude Fable 5.2, 16 Dec 2026).
Numerical companion of Lemmas P303, P304, P305 and Theorem 243.  Run: python3 sharp.py > run_log.txt
Parts: A the curve of steepest descent as a graph (Lemma P303); B the cut series at q = 1 against g_1 (Lemma P305);
C the theorem against the exact OE(n); D the exponents of the proof.
The exact coefficients alpha_j, beta_j come from psi_star/v214/large_orders.py (engine)."""
import sys, os, math, time
import mpmath as mp
from mpmath import mpf, mpc, pi, sqrt, exp, log, polylog, besseli, nstr, re, im
T0 = time.time()
ok_all = True
def check(name, cond):
    global ok_all
    ok_all = ok_all and bool(cond)
    print("   [%s] %s" % ("ok" if cond else "FAILED", name))
I = mpc(0, 1)
mp.mp.dps = 30
A0 = pi**2/20; V = mp.clsin(2, pi/3); phi = (1 + sqrt(5))/2
def Phi(u): return -u*u/2 + polylog(2, exp(I*u))/2
def Fy(y, x): return y*x - im(polylog(2, exp(-y + I*x)))/2
def ycurve(x): return mp.findroot(lambda y: Fy(y, x), (mpf('1e-9'), mpf(3)), solver='bisect', tol=mpf(10)**(-25))

print("A. The curve of steepest descent through u_0 = i log phi is the graph y(x), |x| < pi (Lemma P303)")
mp.mp.dps = 15
mn = 10
for i in range(1, 100):
    x = pi*i/100
    for j in range(0, 61):
        y = mpf(j)/20
        mn = min(mn, x - mp.arg(1 - exp(-y + I*x))/2 - x)          # -arg(1 - z)/2 >= 0, so dF/dy >= x
check("A1 -arg(1 - e^(-y+ix))/2 >= 0 on a grid of 0 < x < pi, 0 <= y <= 3 (smallest %s); hence dF/dy >= x > 0" % nstr(mn, 3), mn >= 0)
mp.mp.dps = 30
prev = None; okdec = True; mxim = 0; rows = []
for i in range(1, 200):
    x = pi*i/200; y = ycurve(x); P = Phi(x + I*y)
    mxim = max(mxim, abs(im(P))); okdec = okdec and (prev is None or re(P) < prev) and Fy(mpf('1e-9'), x) < 0
    prev = re(P)
    if i in (1, 20, 50, 100, 150, 199): rows.append("x = %s: y = %s, Phi = %s" % (nstr(x, 5), nstr(y, 8), nstr(re(P), 8)))
print("      " + "; ".join(rows))
check("A2 at x = k pi/200, k = 1..199: one zero y(x) of Im Phi, F(0+) < 0, Phi real there (|Im Phi| <= %s) and decreasing in x" % nstr(mxim, 2), okdec and mxim < mpf(10)**(-20))
y0 = ycurve(mpf('1e-6')); Pend = re(Phi(pi - mpf('1e-6') + I*ycurve(pi - mpf('1e-6'))))
check("A3 the ends: y(0+) = %s (log phi = %s), Phi(u_0) = A_0; Phi at x -> pi: %s (-13 pi^2/24 = %s), so A_0 - Phi -> 71 pi^2/120 = %s" % (nstr(y0, 10), nstr(log(phi), 10), nstr(Pend, 8), nstr(-13*pi**2/24, 8), nstr(71*pi**2/120, 8)),
      abs(y0 - log(phi)) < mpf(10)**(-6) and abs(Pend + 13*pi**2/24) < mpf(10)**(-4))
u1 = mpf('0.53996') + I*mpf('0.43208')
check("A4 the end point u_1 of the piece of v210 lies on the curve: y(0.53996) = %s, A_0 - Phi = %s (1/4)" % (nstr(ycurve(mpf('0.53996')), 6), nstr(A0 - re(Phi(mpf('0.53996') + I*ycurve(mpf('0.53996')))), 6)),
      abs(ycurve(mpf('0.53996')) - mpf('0.43208')) < mpf(10)**(-5))
xg = mp.findroot(lambda x: re(Phi(x + I*ycurve(x))), mpf('0.775'))
print("      Phi = 0 on the curve at x = %s, y = %s (the end of the Laplace piece, gamma_0 = A_0)" % (nstr(xg, 8), nstr(ycurve(xg), 8)))
x3 = mpf('2.8'); y3 = ycurve(x3); cl = mp.clsin(2, x3)
yb = (pi - x3)*log(2)/(2*x3)
check("A5 the exit point x_3 = 2.8: y(2.8) = %s <= Cl_2(2.8)/5.6 = %s <= (pi - 2.8) log 2/5.6 = %s < 0.0424; Phi there: %s" % (nstr(y3, 6), nstr(cl/(2*x3), 6), nstr(yb, 6), nstr(re(Phi(x3 + I*y3)), 6)),
      y3 <= cl/(2*x3) <= yb < mpf('0.0424'))
mxb = max(ycurve(pi*k/100) - mp.clsin(2, pi*k/100)/(2*pi*k/100) for k in range(1, 100))
check("A5' y(x) <= Cl_2(x)/(2x) at x = k pi/100 (largest difference %s)" % nstr(mxb, 3), mxb <= 0)
def H(u): P = Phi(u); return (abs(P) + re(P))/2
mp.mp.dps = 15
mxH = max(H(x3 + mpf(k)/100 + I*y3) for k in range(0, 4000))
yB = mpf('0.0424')
hb = lambda x: (yB*x + V/2)**2/(4*(x*x/2 - yB**2/2 - pi**2/12))
okh = all(H(x3 + mpf(k)/100 + I*y3) <= hb(x3 + mpf(k)/100) for k in range(0, 4000, 7)) and all(hb(x3 + mpf(k)/10) > hb(x3 + mpf(k + 1)/10) for k in range(0, 400))
check("A6 the tail u = x + i y_3, x >= 2.8: largest H on 2.8 <= x <= 42.8: %s; the bound h(x) of the text is above H, decreasing, h(2.8) = %s < 0.032" % (nstr(mxH, 4), nstr(hb(x3), 5)), okh and mxH < hb(x3) < mpf('0.032'))
mp.mp.dps = 30

print("B. The cut series at q = 1 (Lemma P305): |g_1(tau) - S_J(tau)| against 1, for |sigma| <= 3")
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v214"))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v45"))
from large_orders import engine
NB = 62
mp.mp.dps = 90
A0 = pi**2/20; V = mp.clsin(2, pi/3)           # again, with 90 digits (part C subtracts numbers of the size 10^49)
yy = (sqrt(5) - 1)/2; yy0 = mpc(-0.5, -sqrt(3)/2)
alpha = [(mpf(u.numerator)/u.denominator + (mpf(v.numerator)/v.denominator)*yy)*mpf(2)**j for j, (u, v) in enumerate(engine(1, NB))]
beta = [(mpf(u.numerator)/u.denominator + (mpf(v.numerator)/v.denominator)*yy0)*mpf(2)**j for j, (u, v) in enumerate(engine(-1, NB))]
check("B0 alpha_1 = -sqrt(5)/40, alpha_2 = 69/3200, beta_1 = -(17 sqrt 3/216) i", abs(alpha[1] + sqrt(5)/40) < mpf(10)**(-60) and abs(alpha[2] - mpf(69)/3200) < mpf(10)**(-60) and abs(beta[1] + 17*sqrt(3)/216*I) < mpf(10)**(-60))
def g1(tau):
    Q = exp(-2*tau); tot = mpc(0); poch = mpc(1); m = 0; tol = mpf(10)**(-mp.mp.dps + 8)
    while True:
        term = exp(-tau*m*(m + 1)/2)/poch; tot += term
        if m > 10 and abs(term) < tol*max(abs(tot), 1): break
        m += 1; poch *= 1 - Q**m
    return tot
c5 = sqrt(2/sqrt(5)); kJ = sqrt(V)/8
rows = []; okB = True
for t in (mpf('0.02'), mpf('0.01')):
    for s in (0, 1, 2, 3):
        tau = t*(1 + I*s); J = int(mp.floor(kJ/t)); kap = 1/(t*(1 + s*s))
        rem = abs(g1(tau) - c5*exp(A0/tau)*sum(alpha[j]*tau**j for j in range(J)))
        okB = okB and rem < 5*t**(-0.5)*exp(mpf('0.032')/t)
        rows.append("t = %s, sigma = %d, J = %d: %s (|e^(A_0/tau)| = %s)" % (nstr(t, 2), s, J, nstr(rem, 3), nstr(exp(A0*kap), 3)))
print("      " + "; ".join(rows))
check("B1 the remainder after J = floor(sqrt(V)/(8t)) terms is below 5 t^(-1/2) e^(0.032/t) at these 8 points", okB)
rows = []; okB2 = True
for t in ('0.01', '0.005'):
    mp.mp.dps = 60 + int(0.83/float(t)/2.3)                 # the terms of the series reach e^(pi^2/(12 t))
    tt = mpf(t)
    for sg in (3, 4, 6, 8, 11, mpf('14.9')):
        tau = tt*(1 + I*sg); kap = 1/(tt*(1 + sg*sg)); v = abs(g1(tau)); ea = exp(pi**2/20*kap)
        okB2 = okB2 and v < ea and v < tt**(-0.5)*(ea + exp(mpf('0.032')/tt))
        rows.append("t = %s, sigma = %s: %s (%s)" % (t, nstr(sg, 3), nstr(v, 5), nstr(ea, 5)))
mp.mp.dps = 90
print("      |g_1(tau)| (and e^(A_0 kappa)): " + "; ".join(rows))
check("B2 Lemma P305 (b) beyond sigma = 3: |g_1(tau)| <= e^(A_0 kappa) at these 12 points, up to sigma = 14.9", okB2)

print("C. Theorem 243 against the exact OE(n)")
NMAX = 6500
def series_O(N):
    tot = [0]*(N + 1); P = [0]*(N + 1); P[0] = 1; m = 0
    while m*(m + 1)//2 <= N:
        if m > 0:
            for i in range(2*m, N + 1): P[i] += P[i - 2*m]
        Tm = m*(m + 1)//2
        for i in range(0, N + 1 - Tm): tot[i + Tm] += P[i]
        m += 1
    return tot
OE = series_O(NMAX)
def cc(n):
    sm = OE[n]; j = 1
    while j*j <= n: sm += 2*(-1)**j*OE[n - j*j]; j += 1
    return sm
check("C0 OE(0..12) = %s; the coefficients c(0..9) of theta_4 O are 1, -1, -2, 2, -2, 4, -3, 5, -5, 3 as in v218" % str(OE[:13]), [cc(k) for k in range(10)] == [1, -1, -2, 2, -2, 4, -3, 5, -5, 3])
A1 = mpc(0, V/2); c3 = sqrt(2/sqrt(3))
def B(j, A, n): return (A/n)**(mpf(j + 1)/2)*besseli(j + 1, 2*sqrt(A*n))
def MJ(J, n): return c5*sum(alpha[j]*B(j, A0, n) for j in range(J))
def WJ(J, n): return re((1 + I)*c3*sum(beta[j]*B(j, A1, n) for j in range(J)))
ap = (3*(2 + sqrt(3)))**(-mpf(1)/4); am = (3*(2 - sqrt(3)))**(-mpf(1)/4)
def F4(n): return 2*re(I**(-n)*(I*ap*B(0, I*V/8, n) + am*B(0, -I*V/8, n)))
def F4lead(n):
    w = sqrt(V*n)/2
    return (2*V)**(mpf(1)/4)/(2*sqrt(pi))*mpf(n)**(-mpf(3)/4)*exp(w)*(ap*mp.cos(w + 5*pi/8 - pi*n/2) + am*mp.cos(w + pi/8 + pi*n/2))
rows = []; okT = True; mxr = mpf(0); okL = True
for n in (400, 401, 402, 403, 1600, 1601, 1602, 1603, 3600, 3601, 6400, 6401, 6402, 6403):
    J = int(mp.floor(sqrt(n)/2)); w = sqrt(V*n)/2
    dd = OE[n] - MJ(J, n) - (-1)**n*WJ(J, n); sc = exp(w)*mpf(n)**(-mpf(3)/4)
    r5 = (dd - F4(n))/sc*sqrt(mpf(n)); mxr = max(mxr, abs(r5)); okL = okL and abs(F4(n) - F4lead(n))/sc*sqrt(mpf(n)) < 1
    rows.append("n = %d (J = %d): %s, %s, %s" % (n, J, nstr(dd/sc, 6), nstr(F4(n)/sc, 6), nstr(r5, 3)))
print("      (OE - M_J - (-1)^n W_J) and F_4^OE, both divided by n^(-3/4) e^(sqrt(Vn)/2), and their difference times sqrt n:")
for r in rows: print("      " + r)
check("C1 |OE(n) - M_J(n) - (-1)^n W_J(n) - F_4^OE(n)| n^(5/4) e^(-sqrt(Vn)/2) <= 4 at these 14 values of n (largest %s)" % nstr(mxr, 3), mxr < 4)
check("C2 F_4^OE against its leading form: difference times n^(5/4) e^(-sqrt(Vn)/2) below 1", okL)
n = 6400; rows = []
for JJ in (20, 30, 40, 50, 60):
    rows.append("J = %d: %s" % (JJ, nstr((OE[n] - MJ(JJ, n) - (-1)**n*WJ(JJ, n) - F4(n))/(exp(sqrt(V*n)/2)*mpf(n)**(-mpf(5)/4)), 4)))
print("      n = 6400, other cuts: " + ", ".join(rows))
tail = abs(c5*sum(alpha[j]*B(j, A0, 6400) for j in range(40, NB)))
print("      n = 6400: |sum_{40 <= j < %d} of the terms of M| = %s (e^(0.3 sqrt n) = %s, e^(sqrt(Vn)/2) = %s)" % (NB, nstr(tail, 3), nstr(exp(mpf('0.3')*80), 3), nstr(exp(sqrt(V*6400)/2), 3)))

print("D. The exponents of the proof of Theorem 243 (units of 1/t, t = sqrt(V)/(4 sqrt n); e^(nt) = e^(V/(16t)) included; the limit is V/8)")
Vf = float(V); A0f = float(A0); KJ = math.sqrt(Vf)/8; LIM = Vf/8; rho1 = 1.95; R = 0.385
import numpy as np
s = np.arange(0, 3 + 5e-5, 1e-4); m2 = 1 + s*s
x1_cut = (Vf/16 + A0f/m2 + KJ*(np.log(KJ*m2/rho1) - 1)).max()
x1_gain = Vf/16                                             # e^{A_0 kappa} e^{-gamma_0 kappa} = 1
x1_tail = Vf/16 + 0.032
x1_far = Vf/16 + A0f/10
x1_low = 0.9*(1 + math.log(rho1/(0.9*A0f)))
x1_arc = Vf/16 + A0f/10
x1_ray = KJ/math.sqrt(10)                                   # must be below V/16
a = lambda s: s*Vf/(2*(1 + s*s))
gam = lambda s: np.maximum(0.0, Vf*s/(2*np.sqrt(1 + s*s)) - Vf*np.sqrt(1 + s*s)/16) + 0.02
s1 = np.arange(0.4, 8 + 5e-5, 1e-4); s0 = np.arange(0, 0.4 + 5e-5, 1e-4)
xm_cut = (Vf/16 + a(s1) + KJ*(np.log(KJ*np.sqrt(1 + s1*s1)/R) - 1)).max()
xm_gam = (Vf/16 + a(s1) - gam(s1)/np.sqrt(1 + s1*s1)).max()
xm_p250 = (Vf/16 + a(s0) - 0.157/(1 + s0*s0)).max(); xm_p250J = (Vf/16 + a(s0) + KJ*(np.log(KJ*(1 + s0*s0)/0.28) - 1)).max()
xm_far = Vf/16 + a(8.0); xm_wrong = Vf/16 + 0.035
x_rest = Vf/16 + math.pi**2/180; xi_up = Vf/16 + Vf/(8*math.sqrt(15)); xi_err = Vf/16 + 0.035/4
mx = max(x1_cut, x1_gain, x1_tail, x1_far, x1_arc, xm_cut, xm_gam, xm_p250, xm_p250J, xm_far, xm_wrong, x_rest, xi_up, xi_err)
print("      q = 1: cut on |sigma| <= 3: %.5f; gain: %.5f; tails: %.5f; 3 <= |sigma| <= Lambda and the arcs |tau| = sqrt(10) t: %.5f; 0.9(1 + ln(rho/(0.9 gamma_0))) = %.3f; kappa_J sqrt(10)/(e rho) = %.4f; kappa_J/sqrt(10) = %.5f < V/16 = %.5f"
      % (x1_cut, x1_gain, x1_tail, x1_far, x1_low, KJ*math.sqrt(10)/(math.e*rho1), x1_ray, Vf/16))
print("      q = -1: cut on [0.4, 8]: %.5f; gain on [0.4, 8]: %.5f; [0, 0.4]: %.5f and %.5f; [8, Lambda]: %.5f; sigma <= 0: %.5f" % (xm_cut, xm_gam, xm_p250, xm_p250J, xm_far, xm_wrong))
print("      rest of the circle: %.5f; q = +-i: upper ray %.5f, error term %.5f" % (x_rest, xi_up, xi_err))
check("D1 all exponents below V/8 = %.5f: largest %.5f (margin %.5f); the auxiliary inequalities hold" % (LIM, mx, LIM - mx),
      mx < LIM - 5e-4 and x1_low >= 1 and KJ*math.sqrt(10)/(math.e*rho1) < 1 and x1_ray < Vf/16 and KJ*math.sqrt(65)/(math.e*R) < 1)
ex = 2*A0f - 0.5*math.log(rho1/A0f)
check("D2 the tail of M beyond J = sqrt(n)/2: exponent 2 A_0 - (1/2) ln(rho/A_0) = %.5f < sqrt(V)/2 = %.5f" % (ex, math.sqrt(Vf)/2), ex < math.sqrt(Vf)/2)
print("all checks passed: %s   [%.0f s]" % (ok_all, time.time() - T0))
