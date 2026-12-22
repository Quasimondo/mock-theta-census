"""Independent check of docs/addendum-v262.md (Claude Opus 5.5, 22 Dec 2026). Own code; nothing from crossover.py or
psi_star/v254/faddeev.py. Faddeev's function is my psi_star/v258/phib_indep.py; the line integrals, Pi, K(a) and the
exact sums are those of my check_v260.py (copied).
  1. Lemma P356 as an integral: int over the -45 degree line of e^{(a - i gamma)s} sigma(s) ds = -pi/sin(pi(a - i gamma)),
     by quadrature, for a from -0.8 up to 0.11 (just below gamma), and the closed form 1/(1 - 2z).
  2. The decay used in the proof: on l, Im G_0(w) >= (log 2/sqrt 2)|w| (both halves), G_0 = -w^2/2 + Li_2(-e^w),
     i.e. the rate gamma/sqrt 2 of the endpoint integrand is the worst one, not only near 0.
  3. The start of the proof: J(a/b) - I(a/b) = -int_l f(w) sigma(Xw) dw, with J and I each computed on lines of
     their own (J on the -45 degree line through 0, I on the line of least cancellation, both away from l's role).
  4. Theorem 294 with the complex first correction: X (i P e^{-pi i a}(J - I) - 1/(1 - 2z)) -> -2 pi i c_1,
     c_1 = -3z/(1 - 2z)^3, for a = 2/X, 0.02, 0.06, 0.1, 0.105 (closer to gamma than in v262), X up to 800.
  5. Theorem 295 / Corollary 129 with the exact sums at points not used in v262 (X = 300, 301, 600, 601, 1200, 1201;
     a = 0.005, 0.02, 0.06, 0.1 and the crossover u = 0.5): X R/Pi -> K(a), and the bound of Corollary 129 (2).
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
mp.mp.dps = 30
e1 = 0
for a in (-0.8, -0.3, 0.0, 0.05, 0.1, 0.11):
    mu = mp.mpc(a, -G); R0 = 40      # numerically on [-60, R0]; the tail exactly, sigma(s) = sum_k (-1)^k e^{-ks}
    f = lambda r: mp.exp(mu*r*D)*mp.exp(r*D)/(1 + mp.exp(r*D))*D
    val = mp.quad(f, [-R0, -20, -5, 0, 5, 20, R0])
    val += sum((-1)**k*mp.exp((mu + 1 + k)*(-R0)*D)/(mu + 1 + k) for k in range(40))   # left tail, sigma = sum (-1)^k e^{(k+1)s}
    val += sum((-1)**k*(-mp.exp((mu - k)*R0*D))/(mu - k) for k in range(40))
    e1 = max(e1, abs(val + mp.pi/mp.sin(mp.pi*mu))/abs(val))
    z = cmath.exp(2j*PI*a)
    e1 = max(e1, abs(1j*cmath.exp(-1j*PI*a)/(2*2**0.5*cmath.sin(PI*(a - 1j*G))) - 1/(1 - 2*z)))
ok(e1 < 1e-12, "1. Lemma P356 by quadrature on the line (both tails beyond |s| = 40 summed exactly), a = -0.8 ... 0.11: rel. err %.1e; closed form 1/(1 - 2z)" % e1)

# ---------------------------------------------------------------- helpers (from my check_v260.py)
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
    cs = np.linspace(-2.9, 4.6, 39)          # the saddle log W -> log(-phi) = 0.48 + i pi meets the real axis near 3.6
    loss = []
    for c in cs:
        v, l = line(alpha, X, c, h=min(0.02, 0.4/math.sqrt(X)))
        loss.append(l if (np.isfinite(l) and cmath.isfinite(v) and v != 0) else np.inf)   # lines that overflow are skipped
    return line(alpha, X, cs[int(np.argmin(loss))])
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

# ---------------------------------------------------------------- 2
# The proof bounds |f(w) sigma(Xw)| <= C' (2 pi b)^{-1} e^{X psi(w)} on l with psi(w) <= -(gamma/sqrt 2)|w| (v256 P346,
# v19 Lemma B, v16 Lemma D). Tested on the actual integrand (my Phi_b, alpha = 0), X = 500, 2000:
# (log|f sigma(Xw)| - log|f sigma(0)|)/X against -(gamma/sqrt 2)|w|, 0.02 <= |w| <= 12.
worst2 = -1e9
for X in (500, 2000):
    b = X**-0.5; tt = np.concatenate([-np.logspace(math.log10(0.02), math.log10(12), 800)[::-1], [0.0], np.logspace(math.log10(0.02), math.log10(12), 800)])
    w = D*tt; sx = X*w
    lg = (-w*w/2)*(1j*X/(2*PI)) - Fb(X).log(w/(2*PI*b)) + np.where(sx.real > 0, -np.log1p(np.exp(-sx)), sx - np.log1p(np.exp(sx)))
    l0 = lg[800].real; ps = (lg.real - l0)/X; ab = np.abs(w)
    m = ab > 0
    worst2 = max(worst2, float(np.max(ps[m] + 0.5*math.log(1)/X - (-(G/2**0.5)*ab[m]) - math.log(4)/X)))
ok(worst2 <= 0, "2. on l, X = 500, 2000: log|f sigma(Xw)| - log|f sigma(0)| <= -X (gamma/sqrt 2)|w| + log 4 for 0.02 <= |w| <= 12 (the rate of the proof, with the actual Phi_b) [max excess %.2e]" % worst2)

# ---------------------------------------------------------------- 3
e3 = 0
for a, X in ((0.02, 200), (0.06, 300), (0.1, 400), (3/250, 250)):
    J = line(a, X, 0.0, kernel=True)[0]; Ia = I(a, X)[0]
    E = line(a, X, 0.0, sig=True)[0]                       # int_l f sigma(Xw) dw
    e3 = max(e3, abs((J - Ia) + E)/abs(J - Ia))
ok(e3 < 1e-8, "3. the start of the proof: J - I = -int_l f(w) sigma(Xw) dw, four cases (rel. err %.1e)" % e3)

# ---------------------------------------------------------------- 4
print("   a      X: X(i P e^{-pi i a}(J - I) - 1/(1 - 2z))  against  -2 pi i c_1")
d4 = {}
for lab in ("2/X", "0.02", "0.06", "0.10", "0.105"):
    row = []
    for X in (200, 400, 800):
        a = 2.0/X if lab == "2/X" else float(lab); z = cmath.exp(2j*PI*a)
        lP = logPi(a, 1.0/X); W = Wof(a); kap = lP.real - math.log(abs(1 + W)*abs(W)**0.5*(X/(2*abs(1 + 2*W)))**0.5)
        J = line(a, X, 0.0, kernel=True)[0]
        Ia = 0 if math.exp(lP.real)*abs(W)*math.exp(-2*kap) < 1e-9/X else I(a, X)[0]     # |i P e^{-pi i a} I| = |E_0|
        v = X*(1j*Pf(X)*cmath.exp(-1j*PI*a)*(J - Ia) - 1/(1 - 2*z))
        lim = -2j*PI*(-3*z/(1 - 2*z)**3); row.append(abs(v - lim))
    d4[lab] = row
    print("   %-5s  dist at X = 200, 400, 800: %s   (|limit| %.2f)" % (lab, " ".join("%.3f" % x for x in row), abs(lim)), flush=True)
ok(all(r[2] < 0.6*r[1] < 0.36*r[0] for r in d4.values()) and max(r[2] for r in d4.values()) < 1.5,
   "4. Theorem 294: X times the error tends to the complex value -2 pi i c_1 (the c_1 t term of v33), the distance falling like 1/X, also at a = 0.105 (closer to gamma than in v262)")

# ---------------------------------------------------------------- 5
print("   a          X     |X R/Pi - K(a)|   |Y/Pi - 1|/bound")
w5 = 0; rat = 0; last = []
for lab in ("0.005", "0.02", "0.06", "0.10", "u=0.5"):
    for X in (300, 301, 600, 601, 1200, 1201):
        a = (math.log(X)/(2*math.log(PHI)) + 0.5)/X if lab == "u=0.5" else float(lab)
        z = cmath.exp(2j*PI*a); lP = logPi(a, 1.0/X); Pi = cmath.exp(lP)
        pre = 1j*Pf(X)*cmath.exp(-1j*PI*a); Iv = None
        W = Wof(a); kap = lP.real - math.log(abs(1 + W)*abs(W)**0.5*(X/(2*abs(1 + 2*W)))**0.5)
        if abs(Pi)*abs(W)*math.exp(-2*kap) < 1e-9/X: Iv = 0      # |E_0| = |Pi||W|e^{-2 kappa}: negligible here
        if Iv is None: Iv = I(a, X)[0]
        tI = pre*Iv
        if X % 2 == 0: Y = Psum(a, X, X//2); tau = 1/(1 - 2*z)
        else: Y = Psum(a, X, X); tau = (1 - 2*z**X)/(1 - 2*z)
        R = Y - Pi - tI - tau; dv = abs(X*R/Pi - Kc(a))
        bnd = 1.0/X + abs(W)*math.exp(-2*kap) + math.exp(-kap)/X**0.5
        rat = max(rat, abs(Y/Pi - 1)/bnd)
        if X >= 1200: last.append(dv)
        print("   %-6s %5d   %.3f   %.2f" % (lab, X, dv, abs(Y/Pi - 1)/bnd), flush=True)
ok(max(last) < 0.1 and rat < 3, "5. Theorem 295 at both parities: |X R/Pi - K(a)| <= %.3f at X = 1200, 1201; Corollary 129 (2): ratio to the bound <= %.2f" % (max(last), rat))
print("%d of %d checks passed in %.0f s" % (N_OK, N_ALL, time.time() - T0))
