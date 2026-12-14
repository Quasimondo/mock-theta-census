#!/usr/bin/env python3
"""
Addendum v223: the side where the exponential of g_i is small, with the constant 0.0265 (Lemma P283), and the arithmetic of the cut at q = -1
on the circle of the radius sqrt(V)/(6 sqrt n) (Observation M89).

  Phi_i(u) = -u^2/2 + Li_2(i e^{iu})/2,  x' = u + pi/2.  For x' = -y (0 < y < pi):       Re Phi_i - s Im Phi_i = N_0(y, s) = -pi^2/24 - (3/8) y^2 - (3 pi/4) y + (s/2) Cl_2(y)
                                         for x' = 2 pi - y (0 < y < pi):   Re Phi_i - s Im Phi_i = N_1(y, s) = -(3/8)(5 pi/3 - y)^2 + (s/2) Cl_2(y)

Part A (certified): N_0, N_1 <= 0.0265 (1 + s^2) for 3 <= s <= 20, 0.005 <= y <= pi: cells of the sides 0.002; N is concave in y and increasing in s,
        so on a cell N/(1 + s^2) <= max(0, N(y_k, s_{j+1}) + max(0, dN/dy(y_k, s_{j+1})) 0.002)/(1 + s_j^2); the y-dependent quantities in ball arithmetic
Part B: the pieces of the proof outside the grid (arithmetic) and the largest value (numerical)
Part C: Observation M89: the cut at q = -1 at the radius sqrt(V)/(6 sqrt n) with R = 0.48 (arithmetic)
Usage: python3 side.py      (about 15 seconds; python-flint, numpy, mpmath)
"""
import sys, time, math
from fractions import Fraction as Fr
import numpy as np
from flint import acb, arb, ctx

T0 = time.time(); ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name + (("   " + extra) if extra else "")); sys.stdout.flush()
ctx.prec = 80
PI = arb.pi(); Ib = acb(0, 1); C0 = 0.0265
def up(x): return float(x.upper())

# ------------------------------------------------------------------ Part A
print("A. Lemma P283 (certified)")
DY = Fr(2, 1000); Y0 = Fr(5, 1000); ys = []
y = Y0
while y < Fr(31416, 10000): ys.append(y); y += DY       # the last cell [y_K, y_K + 0.002] contains pi
assert float(ys[-1]) < math.pi <= float(ys[-1] + DY)
A0 = []; A1 = []; CL = []; D0 = []; D1 = []; NL = []
for yq in ys:
    ya = arb(yq.numerator)/yq.denominator
    cl = (Ib*ya).exp().polylog(2).imag                   # Cl_2(y)
    nl = -(2*(ya/2).sin()).log()                         # -log(2 sin(y/2)) = Cl_2'(y)
    A0.append(up(-PI*PI/24 - ya*ya*3/8 - PI*ya*3/4)); A1.append(up(-(PI*5/3 - ya)**2*3/8)); CL.append(up(cl)); NL.append(up(nl))
    D0.append(up(-ya*3/4 - PI*3/4)); D1.append(up((PI*5/3 - ya)*3/4))
    assert float(cl.lower()) > 0
A0, A1, CL, D0, D1, NL = map(np.array, (A0, A1, CL, D0, D1, NL)); dy = float(DY)
DS = 0.002; S_LO, S_HI = 3.0, 20.0; ns = int(round((S_HI - S_LO)/DS)); EPS = 1e-9
mx0 = mx1 = -1.0; arg0 = arg1 = None
for j in range(ns):
    s_lo = S_LO + j*DS; s_hi = (S_LO + (j + 1)*DS)*(1 + 1e-12); den = 1 + (s_lo*(1 - 1e-12))**2
    der_extra = np.where(NL >= 0, s_hi/2*NL, s_lo/2*NL)  # an upper bound of (s/2) Cl_2'(y_k) at s = s_{j+1} (NL is an upper bound of Cl_2'(y_k), of either sign)
    for (A, D, tag) in ((A0, D0, 0), (A1, D1, 1)):
        U = A + s_hi/2*CL + np.maximum(0.0, D + der_extra)*dy
        b = np.maximum(0.0, U)/den + EPS; k = int(b.argmax())
        if tag == 0 and b[k] > mx0: mx0, arg0 = b[k], (s_lo, float(ys[k]))
        if tag == 1 and b[k] > mx1: mx1, arg1 = b[k], (s_lo, float(ys[k]))
report("%d x %d cells (3 <= s <= 20, 0.005 <= y <= pi, sides 0.002): largest cell bound of N_0/(1 + s^2): %.6f (cell at s = %.3f, y = %.3f); of N_1/(1 + s^2): %.6f (cell at s = %.3f, y = %.3f); needed: at most %.4f"
       % (ns, len(ys), mx0, arg0[0], arg0[1], mx1, arg1[0], arg1[1], C0), mx0 <= C0 and mx1 <= C0, "[%.0f s]" % (time.time() - T0))

# ------------------------------------------------------------------ Part B
print("B. the pieces outside the grid, and the largest value")
V = float((Ib*PI/3).exp().polylog(2).imag.upper()); cl005 = CL[0]
p1 = -math.pi**2/24 + (math.pi/6)*3*math.exp(-math.pi/2)             # N_0 <= -pi^2/24 + (pi/6) s e^{-3 pi/(2s)}, increasing in s: s <= 3
p2 = (math.pi/6)/20                                                   # s >= 20: N_0/(1 + s^2) <= (pi/6)/s
p3 = 3*V/2 - math.pi**2/6                                             # N_1 <= s V/2 - pi^2/6: s <= 3
p4 = V/(2*20)                                                         # s >= 20: N_1/(1 + s^2) <= V/(2s)
p5 = -math.pi**2/24 + 10*cl005                                        # y <= 0.005, s <= 20: N_0 <= -pi^2/24 + (s/2) Cl_2(0.005)
p6 = -0.375*(5*math.pi/3 - 0.005)**2 + 10*cl005                       # the same for N_1
disc = (V/2)**2 - 4*C0*(20.1 + C0)                                    # j not 0, 1: s V/2 - 20.1 <= C0 (1 + s^2) for all s
report("s <= 3: N_0 <= %.4f < 0 and N_1 <= %.4f < 0; s >= 20: N_0/(1 + s^2) <= %.5f and N_1/(1 + s^2) <= %.5f (needed: at most %.4f); y <= 0.005 and s <= 20: N_0 <= %.4f, N_1 <= %.3f; "
       "the other periods: the discriminant of %.4f s^2 - (V/2) s + 20.1 + %.4f is %.3f < 0" % (p1, p3, p2, p4, C0, p5, p6, C0, C0, disc),
       p1 < 0 and p3 < 0 and p2 <= C0 and p4 <= C0 and p5 < 0 and p6 < 0 and disc < 0)
import mpmath as mp
yy = np.arange(0.005, np.pi, 0.0005); Cl = np.array([float(mp.clsin(2, t)) for t in yy])
a0 = -np.pi**2/24 - 0.375*yy*yy - 0.75*np.pi*yy; a1 = -0.375*(5*np.pi/3 - yy)**2; b0 = b1 = (-1, None)
for s in np.arange(0.5, 60, 0.005):
    f0 = (a0 + s/2*Cl)/(1 + s*s); f1 = (a1 + s/2*Cl)/(1 + s*s); i = int(f0.argmax()); k = int(f1.argmax())
    if f0[i] > b0[0]: b0 = (f0[i], s, yy[i])
    if f1[k] > b1[0]: b1 = (f1[k], s, yy[k])
report("the largest values (numerical, s to 60): N_0/(1 + s^2) = %.6f at s = %.3f, y = %.4f; N_1/(1 + s^2) = %.6f at s = %.2f, y = %.3f; V/36 = %.6f" % (b0[0], b0[1], b0[2], b1[0], b1[1], b1[2], V/36),
       abs(b0[0] - 0.026324) < 2e-6 and b0[0] < mx0 and b1[0] < 0.011)

# ------------------------------------------------------------------ Part C
print("C. Observation M89: the cut at q = -1 on the circle t = sqrt(V)/(6 sqrt n) (arithmetic; units 1/t)")
R = 0.48
sg = np.arange(0.2, 18.5, 1e-3); m = np.sqrt(1 + sg*sg); need = V*sg/(2*m*m) - V/36          # what the remainder must gain against |e^{A_1/tau}| e^{nt}: more than need(sigma)
fk = lambda k, mm, Rr=R: k*(1 - np.log(k*mm/Rr))                                               # the gain of the term j = J = k/t: Gamma(J + 1/2) (|tau|/R)^J = exp(-fk/t), up to powers of t
s18 = sg[np.nonzero(need > 0)[0][-1]]
# one J for the whole arc: at the end sigma = 17.94 the gain must be >= 0, at sigma = 1 it must exceed V/4 - V/36
def one_J_margin(Rr):
    k = math.e*Rr/math.sqrt(1 + 17.94**2); return float(fk(k, math.sqrt(2), Rr) - (V/4 - V/36)), k
Rs = np.arange(0.3, 1.2, 1e-4); okR = [r for r in Rs if one_J_margin(r)[0] > 0]; Rmin = okR[0]
m1, k1 = one_J_margin(R)
# two cuts: kappa_2 = 0.15 for sigma <= 5, kappa_1 = 0.07 for 5 <= sigma <= 17.94
K1, K2, SB = 0.07, 0.15, 5.0
lowr = (sg >= 0.37) & (sg <= SB); hir = (sg >= SB)
mar2 = float((fk(K2, m[lowr]) - need[lowr]).min()); mar1 = float((fk(K1, m[hir]) - need[hir]).min())
mb = math.sqrt(1 + SB*SB); needb = V*SB/(2*mb*mb) - V/36
kk = np.linspace(K1, K2, 400); marb = float((fk(kk, mb) - needb).min())                          # the terms J_1 <= j < J_2 at the point where their contour turns (sigma = 5)
gam = V*(sg/(2*m) - m/36); gmax = float(gam.max())
low9 = 0.9*(1 + math.log(R/(0.9*(gmax + 0.005))))
# the Bessel terms: |beta_j B_j(A_1, n)| <= K j! R^(-j) r^(j+1/2) exp(sqrt((V/(2r))^2 + (nr)^2)) + (a bounded term) for every r > 0 (Lemma P287 (c) of v225); with j = k/t, r = c t, n = V/(36 t^2)
# the exponent is k (log(k c/R) - 1) + sqrt((V/(2c))^2 + (V c/36)^2); the leading exponential is e^{sqrt(Vn)} = e^{V/(6t)}
cs = np.arange(1.0, 8.0, 1e-3); bes = lambda k: float((k*(np.log(k*cs/R) - 1) + np.hypot(V/(2*cs), V*cs/36)).min())
report("need(sigma) = V sigma/(2 m^2) - V/36 is positive up to sigma = %.2f, largest %.4f at sigma = 1; with one J: kappa <= e R/m(17.94) = %.4f, and then the gain at sigma = 1 is %.4f below the need (R = 0.48); one J would do from R = %.3f on; "
       "two cuts, kappa_2 = %.2f for 0.37 <= sigma <= %.0f and kappa_1 = %.2f for %.0f <= sigma <= 17.94: smallest gain minus need %.4f and %.4f; the terms between the two cuts at sigma = %.0f: %.4f; "
       "the gain gamma of the Laplace form: at most %.4f, and 0.9 (1 + log(R/(0.9 gamma))) = %.3f > 1 at gamma = %.3f; the Bessel terms at j = kappa/t: best exponent of the bound of Lemma P287 (c) of v225: %.4f (kappa = 0.07), %.4f (0.084), %.4f (0.15) against V/18 = %.4f"
       % (s18, float(need.max()), k1, -m1, Rmin, K2, SB, K1, SB, mar2, mar1, SB, marb, gmax, low9, gmax + 0.005, bes(0.07), bes(math.sqrt(V)/12), bes(0.15), V/18),
       m1 < 0 and 0.58 < Rmin < 0.6 and mar2 > 0 and mar1 > 0 and marb > 0 and low9 > 1 and bes(0.07) > V/18 and max(bes(math.sqrt(V)/12), bes(0.15)) < V/18 and abs(gmax - 0.3953) < 1e-3)
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", all(ALL))
