"""Addendum v256 (Claude Opus 5.5, 21 Dec 2026): the kernel integral J in the boundary layer a = c/X.

The proofs do not use this script. Checks:
 1. Lemma P345: J(a/b) - I(a/b) = -(1/(2 pi b)) int_L f(w) sigma(Xw) dw, sigma(s) = e^s/(1 + e^s),
    with J from the real line (v23) and I on the -45 degree line through its saddle.
 2. Theorem 285: J/I - 1 = (2 sqrt5/phi)^{1/2} phi^c e^{i(3 pi/4 - pi X/120)} X^{-1/2} (1 + O(1/X)), complex,
    for c = 0.3, 1, 3 and X = 101 ... 1601 (J - I from check 1's endpoint integral).
 3. Corollary 117: |P(J - I)|/|Pi| against (2 sqrt5/phi)^{1/2} phi^{1-c} X^{-1/2}.
 4. Corollary 118: S_X/Pi - 1 (odd X) and F/Pi - 1 (even X) against e^{-2 pi i c} E_0/Pi, with and without the
    X^{-1/2} term; moduli against phi^{1-2c}.
 5. Lemma P346 (proved in the addendum; checked here on a grid): the rate psi(w) = -Im G_0(w)/(2 pi) + min(Re w, 0)
    of the endpoint integrand satisfies psi <= -beta|w|, beta = log 2/(2 pi sqrt 2), on the whole -45 degree line
    through 0, and |sigma(s)| <= 1.075 e^{min(Re s, 0)} there.
State integrals from psi_star/v254/faddeev.py; S_X and F in python-flint ball arithmetic.
"""
import sys, os, time, math, cmath, warnings
warnings.filterwarnings("ignore")
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'v254'))
from faddeev import P_of, logI, logJ, saddles, logint_I
from flint import acb, arb, ctx
from scipy.special import spence
T0 = time.time(); N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
PI = math.pi; PHI = (1 + 5**0.5)/2; KAPPA_E = (2*5**0.5/PHI)**0.5
def Wof(a):
    s = cmath.sqrt(1 + 4*cmath.exp(-2j*PI*a)); W1 = (-1 + s)/2; W2 = (-1 - s)/2
    return W1 if W1.imag > 0 else W2
def logPi(a, X):
    W = Wof(a); w0 = cmath.log(W); t = -2j*PI/X
    V = -w0*w0/2 - 2j*PI*(a - 1)*w0 + complex(spence(1 + cmath.exp(w0)))
    return cmath.log(1 + W) + 0.5*cmath.log(W) + 0.5*cmath.log(PI/(t*(1 + 2*W))) + (V + PI**2/12)/t
def logS(a, X, nmax):
    ctx.prec = int(0.6*X) + 300
    I = acb(0, 1); q = (2*arb.pi()*I/X).exp(); z = (2*arb.pi()*I*arb(a)).exp()
    s = acb(0); p = acb(1); zn = acb(1); qt = acb(1); qn = acb(1)
    for n in range(nmax):
        s += zn*qt*p; qn *= q; p *= 1 + qn; zn *= z; qt *= qn
    assert float(s.rad()) < 1e-12*float(abs(s).mid())
    return complex(s.log())
def J_minus_I(a, X):
    """-(1/(2 pi b)) int over the -45 degree line through 0 of f(w) sigma(Xw) dw (Lemma P345)."""
    b = X**-0.5; d = (1 - 1j)/2**0.5
    Rr = min(6.0, 900.0/X + 0.5); Rl = min(6.0, 120.0/X + 0.3)
    h = 0.04/(X*(1 + Rr/(2*PI)))
    r = np.arange(-Rl, Rr + h/2, h); w = r*d; s = X*w
    lsig = np.where(s.real > 0, -np.log1p(np.exp(-s)), s - np.log1p(np.exp(s)))
    lf = logint_I(w, a, X) + lsig
    m = lf.real.max()
    return -np.exp(m)*np.sum(np.exp(lf - m))*h*d/(2*PI*b)
def pred_delta(c, X):
    return KAPPA_E*PHI**c*cmath.exp(1j*(3*PI/4 - PI*X/120))/X**0.5

# ---------------------------------------------------------------- 1
e1 = 0
for c in (0.3, 1.0, 3.0):
    for X in (101, 201):
        a = c/X; w0, w1, wp = saddles(a)
        lI = logI(a, X, w1); lJ = logJ(a, X)
        d_direct = cmath.exp(lJ - lI) - 1
        d_end = J_minus_I(a, X)/cmath.exp(lI)
        e1 = max(e1, abs(d_direct - d_end)/abs(d_direct))
        print("   c = %.1f X = %d: (J - I)/I from J on the real line %.6f%+.6fi, from the endpoint integral %.6f%+.6fi" % (c, X, d_direct.real, d_direct.imag, d_end.real, d_end.imag))
ok(e1 < 1e-6, "1. Lemma P345: J - I = -(1/2 pi b) int_L f sigma(Xw) dw at c = 0.3, 1, 3, X = 101, 201 (max rel. err %.1e)" % e1)

# ---------------------------------------------------------------- 2, 3
print("   c     X      (J/I - 1)/prediction     X|ratio - 1|     X^{1/2}|P(J-I)|/|Pi| / (kappa_e phi^{1-c})")
res2 = {}; e3 = 0
for c in (0.3, 1.0, 3.0):
    for X in (101, 201, 401, 801, 1601):
        a = c/X; w0, w1, wp = saddles(a)
        lI = logI(a, X, w1); dlt = J_minus_I(a, X)/cmath.exp(lI)
        q = dlt/pred_delta(c, X); res2[(c, X)] = X*abs(q - 1)
        rel = abs(P_of(X)*J_minus_I(a, X))/abs(cmath.exp(logPi(a, X)))
        q3 = X**0.5*rel/(KAPPA_E*PHI**(1 - c)); e3 = max(e3, abs(q3 - 1)) if X >= 401 else e3
        print("   %.1f  %5d   %.5f%+.5fi      %7.2f          %.5f" % (c, X, q.real, q.imag, X*abs(q - 1), q3))
ok(all(res2[(c, 1601)] < 1.3*res2[(c, 401)] + 1 and res2[(c, 1601)] < 40 for c in (0.3, 1.0, 3.0)),
   "2. Theorem 285: J/I - 1 = kappa_e phi^c e^{i(3pi/4 - pi X/120)} X^{-1/2} (1 + O(1/X)), kappa_e = (2 sqrt5/phi)^{1/2} = %.6f: X|ratio - 1| at X = 1601: %.2f, %.2f, %.2f" % (KAPPA_E, res2[(0.3, 1601)], res2[(1.0, 1601)], res2[(3.0, 1601)]))
ok(e3 < 0.03, "3. Corollary 117: X^{1/2}|P(J - I)|/|Pi| = kappa_e phi^{1-c}(1 + O(1/X)) (max deviation %.4f at X >= 401)" % e3)

# ---------------------------------------------------------------- 4
print("   c   X     odd: |S/Pi-1|  |lead|=phi^(1-2c)  |S/Pi-1-lead|  |S/Pi-1-lead2|   even X+1: |F/Pi-1|  |F/Pi-1-lead2|")
r4 = {}
for c in (0.3, 1.0, 3.0):
    for X in (101, 201, 401, 801):
        row = []
        for Y, odd in ((X, True), (X + 1, False)):
            a = c/Y; w0, w1, wp = saddles(a); zY = cmath.exp(2j*PI*a*Y)
            lP = logPi(a, Y); pre = 1j*P_of(Y)*cmath.exp(-1j*PI*a)
            lI = logI(a, Y, w1); E0 = pre*zY*cmath.exp(lI - lP); dlt = J_minus_I(a, Y)/cmath.exp(lI)
            r = cmath.exp(logS(a, Y, Y if odd else Y//2) - lP) - 1
            lead = E0/zY
            lead2 = E0*(1/zY + (1/zY - 2)*dlt) if odd else E0/zY*(1 + dlt)
            row.append((abs(r), abs(lead), abs(r - lead), abs(r - lead2)))
        r4[(c, X)] = row
        (o1, o2, o3, o4), (e1_, e2_, e3_, e4_) = row
        print("   %.1f %4d   %.4f   %.4f (%.4f)    %.4f        %.5f          %.4f        %.5f" % (c, X, o1, o2, PHI**(1 - 2*c), o3, o4, e1_, e4_))
good4 = all(r4[(c, 801)][0][3]*801 < 1.3*r4[(c, 401)][0][3]*401 + 1 and r4[(c, 801)][1][3]*801 < 1.3*r4[(c, 401)][1][3]*401 + 1 for c in (0.3, 1.0, 3.0))
good4 &= all(abs(r4[(c, 801)][0][1] - PHI**(1 - 2*c)) < 0.01 for c in (0.3, 1.0, 3.0))
ok(good4, "4. Corollary 118: S_X/Pi - 1 (odd X) and F/Pi - 1 (even X) = e^{-2 pi i c} E_0/Pi (1 + O(X^{-1/2})) with |E_0/Pi| -> phi^{1-2c}; with the explicit X^{-1/2} term the remainder is O(1/X) at both parities")
# ---------------------------------------------------------------- 5
import mpmath as mp
def G0(w):        # principal Li_2(-e^w) for Re w <= 0, the inversion form for Re w > 0 (equal in the strip)
    if w.real <= 0:
        return -w*w/2 + complex(mp.polylog(2, -mp.exp(mp.mpc(w.real, w.imag))))
    return -w*w - PI**2/6 - complex(mp.polylog(2, -mp.exp(mp.mpc(-w.real, -w.imag))))
def psi(w):
    return -G0(w).imag/(2*PI) + min(w.real, 0.0)
d45 = cmath.exp(-1j*PI/4); BETA = math.log(2)/(2*PI*2**0.5)
worst = -1e9; rs = np.concatenate([-np.geomspace(30, 1e-4, 4000), np.geomspace(1e-4, 30, 4000)])
for r in rs:
    worst = max(worst, psi(r*d45)/(BETA*abs(r)))
sig = max(abs(1/(1 + cmath.exp(-r*d45))) if r > 0 else abs(cmath.exp(r*d45)/(1 + cmath.exp(r*d45)))/math.exp((r*d45).real) for r in np.linspace(-40, 40, 80001))
print("   max psi(w)/(beta|w|) on the -45 degree line through 0, |w| <= 30: %.5f (beta = log 2/(2 pi sqrt2) = %.5f); max |sigma(s)| e^{-min(Re s, 0)}: %.4f" % (worst, BETA, sig))
ok(worst <= -0.9999 and sig <= 1.075, "5. Lemma P346 (proved in the addendum; here on a grid as a check): psi <= -beta|w| on the whole -45 degree line through 0, and |sigma(s)| <= 1.075 e^{min(Re s, 0)} there")
print("\n%d of %d checks passed in %.1f s" % (N_OK, N_ALL, time.time() - T0))
