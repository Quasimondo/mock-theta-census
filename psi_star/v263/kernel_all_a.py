"""Checks for docs/addendum-v263.md (Claude Fable 5.2, 22 Dec 2026): the kernel term i P e^{-pi i a} J(a/b) is
1/(1 - 2z) + O(1/X) for every a in (0, 1], and the three-term formula on the side a -> 1 of z = 1.
The proofs do not use this script.

  1. Lemma P357 on the lines l_theta = e^{-i theta} R, theta = 10, 20, 30, 45 degrees, on a grid |w| <= 30:
     psi_0(w) = -Im G_0(w)/(2 pi) <= -gamma sin(theta) |w| on the right half; a Re w + psi_0(w) <=
     -(a cos(theta) - gamma sin(theta)) |w| on the left half (a = 0.05 ... 1); |1/(1 + e^s)| <= 1.075 e^{-max(Re s, 0)}.
  2. J(a/b) computed on l_20 and on l_35 (and on the real line where that converges well) agree.
  3. Theorem 296: X |i P e^{-pi i a} J(a/b) - 1/(1 - 2z)| for a = 0.06, 0.12, 0.3, 0.6, 0.9, 0.99, 1 - 3/X, 1 - 1/X, 1
     and X = 100, 200, 400, 800 (J on l_20), against 2 pi |c_1| = 6 pi/|1 - 2z|^3.
  4. Theorem 297, even X: R = F - Pi - E_dec - 1/(1 - 2z), E_dec = i P e^{-pi i a} z^X I(a/b): X |R/Pi| bounded, for
     a = 1 - c/X (c = 0.5, 1, 3), 0.9, 0.5, 0.2 and X = 200, 400, 800.  5. The same at odd X with S_X and
     (1 - 2z^X)/(1 - 2z).
  6. The layer a = 1 - c/X (Corollary 131): |E/Pi| = phi^{-1-2c}(1 + O(1/X)), | |Y/Pi - 1| - phi^{-1-2c} | <= |trivial/Pi|
     + O(1/X), and |trivial/Pi| = kappa_e phi^{-c} X^{-1/2} at even X.
Run: python3 kernel_all_a.py   (about 2.5 minutes)
"""
import sys, os, time, math, cmath, warnings
import numpy as np
warnings.filterwarnings("ignore")
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'v254'))
from faddeev import P_of, logI, logJ, Wof, logPi_of, Vol, saddles, logint_I, Li2
from flint import acb, arb, ctx
T0 = time.time(); N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
PI = math.pi; PHI = (1 + 5**0.5)/2; GAMMA = math.log(2)/(2*PI)

# ---------------------------------------------------------------- 1. Lemma P357
def G0(w):
    w = np.asarray(w, dtype=complex)
    return np.where(w.real <= 0, -w*w/2 + Li2(-np.exp(np.where(w.real <= 0, w, 0))), -w*w - PI**2/6 - Li2(-np.exp(-np.where(w.real > 0, w, 0))))
worst_r = worst_l = worst_k = -9.0
for deg in (10, 20, 30, 45):
    th = math.radians(deg); d = cmath.exp(-1j*th); r = np.linspace(1e-4, 30, 6000)
    psi = -G0(r*d).imag/(2*PI); worst_r = max(worst_r, np.max(psi/(GAMMA*math.sin(th)*r)))
    psiL = -G0(-r*d).imag/(2*PI)
    for a in (0.05, 0.1, 0.3, 0.6, 1.0):
        eta = a*math.cos(th) - GAMMA*math.sin(th)
        if eta <= 0: continue
        worst_l = max(worst_l, np.max((a*(-r*math.cos(th)) + psiL)/(eta*r)))
    s = np.concatenate([r*d, -r*d])*3
    worst_k = max(worst_k, np.max(np.abs(1/(1 + np.exp(s)))*np.exp(np.maximum(s.real, 0))))
ok(worst_r <= -1 + 1e-3 and worst_l <= -1 + 1e-3 and worst_k <= 1.075, "1. Lemma P357: right psi_0/(gamma sin(theta)|w|) <= %.4f, left rate/(eta|w|) <= %.4f, kernel constant %.4f <= 1.075" % (worst_r, worst_l, worst_k))

# ---------------------------------------------------------------- J on a line through 0
def J_line(a, X, deg):
    b = X**-0.5; d = cmath.exp(-1j*math.radians(deg)); th = math.radians(deg)
    etaL = max(a*math.cos(th) - GAMMA*math.sin(th), 0.02); etaR = (1 - a)*math.cos(th) + GAMMA*math.sin(th)
    Rl = min(8.0, 40.0/(X*etaL) + 0.3); Rr = min(8.0, 40.0/(X*etaR) + 0.3)
    h = 0.03/(X*(1 + max(Rl, Rr)/(2*PI)))
    r = np.arange(-Rl, Rr + h/2, h); w = r*d; s = X*w
    lker = np.where(s.real > 0, -s - np.log1p(np.exp(-s)), -np.log1p(np.exp(np.minimum(s.real, 0) + 1j*s.imag)))
    lf = logint_I(w, a, X) + lker; m = lf.real.max()
    return np.exp(m)*np.sum(np.exp(lf - m))*h*d/(2*PI*b)
def kern(a, X, deg=20):
    return 1j*P_of(X)*cmath.exp(-1j*PI*a)*J_line(a, X, deg)

# ---------------------------------------------------------------- 2
e2 = 0
for a, X in ((0.12, 100), (0.3, 200), (0.6, 100), (0.9, 200), (1.0, 100)):
    j20 = J_line(a, X, 20); j35 = J_line(a, X, 35); e = abs(j35/j20 - 1)
    if 0.25 <= a <= 0.75: e = max(e, abs(cmath.exp(logJ(a, X))/j20 - 1))
    e2 = max(e2, e)
ok(e2 < 2e-5, "2. J on l_20, on l_35 and (a = 0.3, 0.6) on the real line agree: max relative difference %.1e" % e2)

# ---------------------------------------------------------------- 3
print("   X |i P e^{-pi i a} J - 1/(1 - 2z)| for X = 100, 200, 400, 800, and 2 pi |c_1|:")
worst = 0; lastdev = 0
for lab, af in (("0.06", lambda X: 0.06), ("0.12", lambda X: 0.12), ("0.3", lambda X: 0.3), ("0.6", lambda X: 0.6), ("0.9", lambda X: 0.9),
                ("0.99", lambda X: 0.99), ("1-3/X", lambda X: 1 - 3.0/X), ("1-1/X", lambda X: 1 - 1.0/X), ("1", lambda X: 1.0)):
    row = []
    for X in (100, 200, 400, 800):
        a = af(X); z = cmath.exp(2j*PI*a); row.append(X*abs(kern(a, X) - 1/(1 - 2*z))); lim = 6*PI/abs(1 - 2*z)**3
    worst = max(worst, max(row)); lastdev = max(lastdev, abs(row[-1]/lim - 1))
    print("     a = %-6s %s   %.3f" % (lab, "  ".join("%7.3f" % v for v in row), lim), flush=True)
ok(worst < 50 and lastdev < 0.12, "3. Theorem 296: X|i P e^{-pi i a} J - 1/(1 - 2z)| <= %.1f on the grid (largest at a = 0.06, X = 100, near the threshold gamma tan(20 deg) = 0.040 of the line used); at X = 800 within %.0f%% of 2 pi |c_1|" % (worst, 100*lastdev))

# ---------------------------------------------------------------- 4, 5, 6
def Ssum(a, X, nmax):
    ctx.prec = int(0.6*X) + 300
    I = acb(0, 1); q = (2*arb.pi()*I/X).exp(); z = (2*arb.pi()*I*arb(a)).exp()
    s = acb(0); p = acb(1); zn = acb(1); qt = acb(1); qn = acb(1)
    for n in range(nmax):
        s += zn*qt*p; qn *= q; p *= 1 + qn; zn *= z; qt *= qn
    assert float(s.rad()) < 1e-12*float(abs(s).mid())
    return complex(s)
layer = []
for par, name, num in ((0, "even X: F", 4), (1, "odd X: S_X", 5)):
    print("   %s;  a | X | X |R/Pi| | |Y/Pi - 1| | |E/Pi| | |trivial/Pi|" % name)
    hi = 0
    for lab, af in (("c=0.5", lambda X: 1 - 0.5/X), ("c=1", lambda X: 1 - 1.0/X), ("c=3", lambda X: 1 - 3.0/X), ("0.9", lambda X: 0.9), ("0.5", lambda X: 0.5), ("0.2", lambda X: 0.2)):
        for X0 in (200, 400, 800):
            X = X0 + par; a = af(X); z = cmath.exp(2j*PI*a); pre = 1j*P_of(X)*cmath.exp(-1j*PI*a)
            Pi = cmath.exp(logPi_of(a, X)); E = pre*z**X*cmath.exp(logI(a, X, wstar=saddles(a)[1]))
            if par == 0: Y = Ssum(a, X, X//2); triv = 1/(1 - 2*z)
            else: Y = Ssum(a, X, X); triv = (1 - 2*z**X)/(1 - 2*z)
            R = Y - Pi - E - triv; m = 1.0 if par == 0 else abs(1 - 2*z**X)
            tol = 1.8 + 22*m/abs(Pi)                      # rho_1 (v252, v255: X|rho_1| <= 1.63) plus the proved O(1/X)
            hi = max(hi, X*abs(R/Pi)/tol)
            if lab.startswith("c="): layer.append((float(lab[2:]), X, abs(Y/Pi - 1), abs(E/Pi), abs(triv/Pi)))
            print("     %-6s %4d  %7.3f  %.3e  %.3e  %.3e" % (lab, X, X*abs(R/Pi), abs(Y/Pi - 1), abs(E/Pi), abs(triv/Pi)), flush=True)
    ok(hi < 1, "%d. Theorem 297, %s: X|R/Pi| is at most %.2f of the tolerance 1.8 + 22 m/|Pi| on the 18 points" % (num, name, hi))
devE = max(abs(e/PHI**(-1 - 2*c) - 1)*X for c, X, v, e, tr in layer)
devY = max((abs(v - PHI**(-1 - 2*c)) - tr)*X for c, X, v, e, tr in layer)
devT = max(abs(tr*X**0.5/((2*5**0.5/PHI)**0.5*PHI**(-c)) /(1.0 if X % 2 == 0 else 1.0) - 1) for c, X, v, e, tr in layer if X % 2 == 0)
ok(devE < 1 and devY < 4 and devT < 0.05, "6. the layer a = 1 - c/X: |E/Pi| = phi^{-1-2c}(1 + e), X|e| <= %.2f; | |Y/Pi - 1| - phi^{-1-2c} | <= |trivial/Pi| + %.2f/X; even X: |trivial/Pi| = kappa_e phi^{-c} X^{-1/2} within %.1f%%" % (devE, max(devY, 0), 100*devT))
print("%d of %d checks passed in %.0f s" % (N_OK, N_ALL, time.time() - T0))
