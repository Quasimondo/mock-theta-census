"""Independent check of docs/addendum-v263.md (Claude Opus 5.5, 22 Dec 2026). Own code; nothing from kernel_all_a.py or
psi_star/v254/faddeev.py. Faddeev's function is my psi_star/v258/phib_indep.py; Pi, K(a), the exact sums are those of my
check_v260.py / check_v262.py, and the line integrals are generalised here to lines l_theta = e^{-i theta} R.
  1. Lemma P357 (1), (2) on angles not used in v263 (5, 15, 40 degrees), the strip and outside it (inversion form of G_0),
     and (3) the kernel constant; then the rates on the ACTUAL integrand f/(1 + e^{Xw}) (my Phi_b) on l_10 and l_30 for
     a = a_1 ... 1: left rate eta_L, right rate gamma sin(theta).
  2. J(a/b) is the same on l_5, l_20, l_45 and, for a < 1, the real line (a = 0.3, 0.8, 1).
  3. Theorem 296 with the complex first correction: X (i P e^{-pi i a} J - 1/(1 - 2z)) -> -2 pi i c_1 for a = 0.2, 0.5, 0.9,
     1 - 2/X, 1, X = 200, 400, 800 (v263 compares moduli).
  4. Theorem 297 / Corollary 130 from the exact sums, both parities, X = 300, 301, 600, 601, 1200, 1201, at a = 0.12 (the
     piece [0.1, 0.15] of Corollary 130), 0.2, 0.5, 0.9: X R/Pi -> K(a) as a complex number, and the bound of Corollary 130.
  5. Corollary 131: W(1 - a') = -1 - conj W(a'), Vol symmetric (own Bloch-Wigner D), and |Y/Pi - 1|, |E/Pi| against
     phi^{-1-2c} at a = 1 - c/X, c = 0.7, 2, X = 200, 201, 400, 401, 800, 801 (my I(a/b) is unstable near a = 1 at X = 1600).
"""
import sys, os, time, math, cmath, warnings
warnings.filterwarnings("ignore")
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'v258'))
import numpy as np, mpmath as mp
from phib_indep import PhibFast
from flint import acb, arb, ctx
from scipy.special import spence
T0 = time.time(); N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
PI = math.pi; PHI = (1 + 5**0.5)/2; G = math.log(2)/(2*PI); D = cmath.exp(-1j*PI/4)


# ---------------------------------------------------------------- 1
mp.mp.dps = 20
def G0(v):
    v = mp.mpc(v)
    if v.real <= 0: return -v*v/2 + mp.polylog(2, -mp.exp(v))
    return -v*v - mp.pi**2/6 - mp.polylog(2, -mp.exp(-v))
w1r = -1e9; w1l = -1e9; kc = 0
for th in (5, 15, 40):
    th_ = math.radians(th); e = cmath.exp(-1j*th_)
    for r in np.logspace(-4, math.log10(60), 1500):
        w = r*e; psi = -float(mp.im(G0(w)))/(2*PI)
        w1r = max(w1r, psi/(G*math.sin(th_)*r))
        wl = -r*e; psil = -float(mp.im(G0(wl)))/(2*PI)
        for a in np.linspace(0.02, 1, 50):
            eta = a*math.cos(th_) - G*math.sin(th_)
            if eta > 0: w1l = max(w1l, (a*wl.real + psil)/(eta*r))
        s = r*e; kc = max(kc, abs(1/(1 + cmath.exp(s)))*math.exp(s.real) if s.real < 700 else 0, abs(1/(1 + cmath.exp(-s))))
ok(w1r <= -0.9999 and w1l <= -0.9999 and kc <= 1.075,
   "1a. Lemma P357 at 5, 15, 40 degrees, |w| <= 60 (strip and beyond): right psi_0/(gamma sin(theta)|w|) <= %.4f, left rate/(eta|w|) <= %.4f, kernel constant %.4f" % (w1r, w1l, kc))

# ---------------------------------------------------------------- line integrals on l_theta (my code, generalised)
_FC = {}
def Fb(X):
    if X not in _FC: _FC[X] = PhibFast(X**-0.5)
    return _FC[X]
def line(alpha, X, c, kernel=False, h=None, sig=False):
    b = X**-0.5; T = 12*math.sqrt(4*PI/X) + 6
    h = h or min(0.01, 0.2/math.sqrt(X), 0.25/X)/2   # the kernel varies on the scale 1/X
    tt = np.arange(-T, T + h/2, h); w = c + D*tt
    lg = (-w*w/2 - 2j*PI*alpha*w)*(1j*X/(2*PI)) - Fb(X).log(w/(2*PI*b))
    s = X*w
    if kernel: lg = lg - np.where(s.real > 0, s + np.log1p(np.exp(-s)), np.log1p(np.exp(s)))
    if sig:    lg = lg + np.where(s.real > 0, -np.log1p(np.exp(-s)), s - np.log1p(np.exp(s)))   # sigma(Xw)
    m = lg.real.max(); val = np.exp(m)*np.sum(np.exp(lg - m))*h*D/(2*PI*b)
    return val, m - math.log(abs(val))
def I(alpha, X):
    # I(a/b) on -45 degree lines c + D t. Near a = 1 some lines give garbage (values growing like e^{X c}, not a pole);
    # accept only lines whose neighbour gives the same value, and among those the one with least cancellation.
    cs = np.linspace(-2.9, 4.6, 39); res = []
    for c in cs:
        v, l = line(alpha, X, c, h=min(0.02, 0.4/math.sqrt(X)))
        res.append((v, l if (np.isfinite(l) and cmath.isfinite(v) and v != 0) else np.inf))
    best = None
    for k in range(len(cs) - 1):
        (v1, l1), (v2, l2) = res[k], res[k + 1]
        if np.isfinite(l1) and np.isfinite(l2) and abs(v1 - v2) <= 1e-5*abs(v1):
            if best is None or l1 < best[1]: best = (c := cs[k], l1)
    assert best is not None, "no two neighbouring lines agree"
    return line(alpha, X, best[0])
def Psum(a, X, n):
    ctx.prec = int(0.6*X) + 300
    Ii = acb(0, 1); q = (2*arb.pi()*Ii/X).exp(); z = (2*arb.pi()*Ii*arb(a)).exp()
    tot = acb(0); p = acb(1); zn = acb(1); qt = acb(1); qn = acb(1)
    for k in range(n):
        tot += zn*qt*p; qn *= q; p *= 1 + qn; zn *= z; qt *= qn
    assert float(tot.rad()) < 1e-12*float(abs(tot).mid())
    return complex(tot)
def Wof(a):
    s = cmath.sqrt(1 + 4*cmath.exp(-2j*PI*a)); W1 = (-1 + s)/2; W2 = (-1 - s)/2
    return W1 if W1.imag > 0 else W2
def logPi(a, x):
    W = Wof(a); w0 = cmath.log(W); t = -2j*PI*x
    V = -w0*w0/2 - 2j*PI*(a - 1)*w0 + complex(spence(1 + cmath.exp(w0)))
    return cmath.log(1 + W) + 0.5*cmath.log(W) + 0.5*cmath.log(PI/(t*(1 + 2*W))) + (V + PI**2/12)/t
def Kc(a):
    W = Wof(a); return -PI*1j*(W + 1)*(20*W*W + 9*W + 2)/(6*(2*W + 1)**3)
def Pf(X):
    t = -2j*PI/X; return 2**-0.5*X**0.5*cmath.exp(PI**2/(12*t) + t/6)


def lineth(alpha, X, theta, kernel=True, h=None, T=None):
    b = X**-0.5; e = cmath.exp(-1j*math.radians(theta))
    T = T or (12*math.sqrt(4*PI/X) + 6)
    h = h or min(0.01, 0.2/math.sqrt(X), 0.25/X)/2
    tt = np.arange(-T, T + h/2, h); w = e*tt
    lg = (-w*w/2 - 2j*PI*alpha*w)*(1j*X/(2*PI)) - Fb(X).log(w/(2*PI*b))
    s = X*w
    if kernel: lg = lg - np.where(s.real > 0, s + np.log1p(np.exp(-s)), np.log1p(np.exp(s)))
    m = lg.real.max(); return np.exp(m)*np.sum(np.exp(lg - m))*h*e/(2*PI*b), lg, tt

worst = -1e9
for X in (500, 2000):
    for th in (10, 30):
        th_ = math.radians(th)
        a1 = 2*G*math.tan(th_)
        for a in (a1, 0.5, 1.0):
            _, lg, tt = lineth(a, X, th, T=12, h=0.002)
            l0 = lg[np.argmin(np.abs(tt))].real
            ex = (lg.real - l0)/X; ab = np.abs(tt); m = ab > 0.02
            etaL = a*math.cos(th_) - G*math.sin(th_); etaR = G*math.sin(th_)
            rate = np.where(tt < 0, etaL, etaR)
            worst = max(worst, float(np.max(ex[m] + rate[m]*ab[m] - math.log(4)/X)))
ok(worst <= 0, "1b. on l_10, l_30, X = 500, 2000, a = 2 gamma tan(theta), 0.5, 1: log|f/(1 + e^{Xw})| drops by >= X eta_L |w| (left), X gamma sin(theta)|w| (right), minus log 4 (actual Phi_b) [max excess %.2e]" % worst)

# ---------------------------------------------------------------- 2
e2 = 0
for a in (0.3, 0.8, 1.0):
    X = 300
    v = [lineth(a, X, th)[0] for th in (5, 20, 45)]
    # the real line: J(a/b) by its definition on R (kernel 1/(1 + e^{2 pi y/b}) <-> 1/(1 + e^{Xw})); only for a < 1: at a = 1
    # the integrand does not decay to the right on R (J(1/b) is defined by continuity, v24), so truncation fails there
    if a < 1: v.append(lineth(a, X, 0.0)[0])
    e2 = max(e2, max(abs(x - v[0]) for x in v)/abs(v[0]))
ok(e2 < 1e-8, "2. J(a/b) on l_5, l_20, l_45 (and the real line for a < 1) agree, a = 0.3, 0.8, 1, X = 300 (rel. %.1e)" % e2)

# ---------------------------------------------------------------- 3
print("   a        X: |X (i P e^{-pi i a} J - 1/(1 - 2z)) - (-2 pi i c_1)|      (|2 pi c_1|)")
d3 = {}
for lab in ("0.2", "0.5", "0.9", "1-2/X", "1"):
    row = []
    for X in (200, 400, 800):
        a = 1 - 2.0/X if lab == "1-2/X" else float(lab); z = cmath.exp(2j*PI*a)
        J = lineth(a, X, 30 if a > 0.1 else 10)[0]
        v = X*(1j*Pf(X)*cmath.exp(-1j*PI*a)*J - 1/(1 - 2*z))
        row.append(abs(v - (-2j*PI*(-3*z/(1 - 2*z)**3))))
    d3[lab] = row; zz = cmath.exp(2j*PI*(1 - 2.0/800 if lab == "1-2/X" else float(lab)))
    print("   %-6s %s   (%.2f)" % (lab, " ".join("%.4f" % x for x in row), abs(2*PI*3*zz/(1 - 2*zz)**3)), flush=True)
ok(all(r[2] < 0.6*r[1] < 0.36*r[0] for r in d3.values()) and max(d3[k][2]/abs(2*PI*3*cmath.exp(2j*PI*(1 - 2.0/800 if k == '1-2/X' else float(k)))/(1 - 2*cmath.exp(2j*PI*(1 - 2.0/800 if k == '1-2/X' else float(k))))**3) for k in d3) < 0.1,
   "3. Theorem 296: X times the error tends to -2 pi i c_1 as a complex number, distance falling like 1/X and below 10% of |2 pi c_1| at X = 800, up to and including a = 1")

# ---------------------------------------------------------------- 4
print("   a       X   |X R/Pi - K(a)|   ratio to the bound of Corollary 130")
rat = 0; last = []
for lab in ("0.12", "0.2", "0.5", "0.9"):
    for X in (300, 301, 600, 601, 1200, 1201):
        a = float(lab); z = cmath.exp(2j*PI*a); lP = logPi(a, 1.0/X); Pi = cmath.exp(lP); W = Wof(a)
        kap = lP.real - math.log(abs(1 + W)*abs(W)**0.5*(X/(2*abs(1 + 2*W)))**0.5)
        pre = 1j*Pf(X)*cmath.exp(-1j*PI*a)
        E = 0 if abs(Pi)*abs(W)*math.exp(-2*kap) < 1e-9/X else pre*z**X*I(a, X)[0]
        if a < 0.15 and E != 0: E = pre*I(a, X)[0]*(2 if X % 2 else 1)   # [0.1, 0.15]: the decomposition of v252/v255 there
        if X % 2 == 0: Y = Psum(a, X, X//2); tau = 1/(1 - 2*z)
        else: Y = Psum(a, X, X); tau = (1 - 2*z**X)/(1 - 2*z)
        R = Y - Pi - E - tau; dv = abs(X*R/Pi - Kc(a))
        rat = max(rat, abs(Y/Pi - 1)/(1.0/X + abs(W)*math.exp(-2*kap) + math.exp(-kap)/X**0.5))
        if X >= 1200: last.append(dv)
        print("   %-5s %5d   %.4f   %.2f" % (lab, X, dv, abs(Y/Pi - 1)/(1.0/X + abs(W)*math.exp(-2*kap) + math.exp(-kap)/X**0.5)), flush=True)
ok(max(last) < 0.05 and rat < 3, "4. Theorem 297 / Corollary 130, both parities: |X R/Pi - K(a)| <= %.4f at X = 1200, 1201 (complex), ratio to the bound <= %.2f" % (max(last), rat))

# ---------------------------------------------------------------- 5
def BW(u):     # Bloch-Wigner D(u) = Im Li_2(u) + arg(1 - u) log|u|
    return float(mp.im(mp.polylog(2, u)) + mp.arg(1 - u)*mp.log(abs(u)))
sym = 0
for ap in (0.003, 0.02, 0.1, 0.3):
    W1 = Wof(ap); W2 = Wof(1 - ap)
    sym = max(sym, abs(W2 - (-1 - W1.conjugate())), abs(abs(BW(mp.mpc(-W1))) - abs(BW(mp.mpc(-W2)))))
print("   W(1 - a') = -1 - conj W(a') and Vol(1 - a') = Vol(a'): max error %.1e" % sym)
print("   c     X    |E/Pi|/phi^{-1-2c} - 1    |Y/Pi - 1| - phi^{-1-2c}    X^{1/2} * that    X |Y/Pi - 1 - E/Pi - tau/Pi|")
# X <= 801: at X = 1600 my line integrals for I(a/b) near a = 1 are no longer stable (step dependence; no two
# neighbouring lines agree), so larger X are not used.
d5 = []
for c in (0.7, 2.0):
    for X in (200, 201, 400, 401, 800, 801):
        a = 1 - c/X; z = cmath.exp(2j*PI*a); Pi = cmath.exp(logPi(a, 1.0/X))
        E = 1j*Pf(X)*cmath.exp(-1j*PI*a)*z**X*I(a, X)[0]
        if X % 2 == 0: Y = Psum(a, X, X//2); tau = 1/(1 - 2*z)
        else: Y = Psum(a, X, X); tau = (1 - 2*z**X)/(1 - 2*z)
        tgt = PHI**(-1 - 2*c); e1 = abs(E/Pi)/tgt - 1; e2_ = abs(Y/Pi - 1) - tgt; rr = X*abs(Y/Pi - 1 - E/Pi - tau/Pi)
        d5.append((X, abs(e1), abs(e2_)*X**0.5, rr))
        print("   %.1f %5d   %+.6f   %+.5f   %+.3f   %.3f" % (c, X, e1, e2_, e2_*X**0.5, rr), flush=True)
ok(sym < 1e-12 and max(d[1] for d in d5) < 1e-3 and max(d[2] for d in d5) < 4.0 and max(d[3] for d in d5) < 6 and max(d[3] for d in d5 if d[0] >= 800) < 2,
   "5. Corollary 131: W(1 - a') = -1 - conj W(a'), Vol symmetric; |E/Pi| = phi^{-1-2c}(1 + O(1/X)); |Y/Pi - 1| - phi^{-1-2c} = O(X^{-1/2}); X |Y/Pi - 1 - E/Pi - tau/Pi| bounded (= X |rho_1| + O(X^{-1/2}))")
print("%d of %d checks passed in %.0f s" % (N_OK, N_ALL, time.time() - T0))
