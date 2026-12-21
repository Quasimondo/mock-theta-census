"""Independent check of addendum v258 (Claude Opus 5.5, 22 Dec 2026). Own code throughout: Faddeev's function is
computed here from its integral representation (phib_indep.py), not with psi_star/v254/faddeev.py, which v258's
nonvanishing.py uses; the state integrals are taken on -45 degree lines of our own choice.
 1. phib_indep: the two functional equations and the inversion relation; double-precision version against mpmath.
 2. Lemma P350: c_X(a) = -I((a-1)/b) + z^X I(a/b)/Y_+ = Y_+ I(a/b) - z^X I((a+1)/b) = z^X (lambda_+ - lambda_-) B,
    with A, B from I_0, I_1, and the recurrence I_{n+1} = I_n + z^{-X} I_{n-1} for n = -1, 0, 1 (a = 0.3, 0.62; X = 7, 9).
 3. Observation M104: phi I(b) / I(b + 1/b) = e^{3 pi i (X - 5)/5} at x = 1/X for odd X = 3, ..., 45, two lines per
    integral (this quotient is well conditioned); c_X(1/X) computed directly with I(b - 1/b), whose accuracy is limited
    by cancellation (column "cancellation"); negative controls at a = 2/X and 1 - 1/X.
 4. Lemma P351 (3), Theorem 288: X(|I(a/b)|/|I((a-1)/b)| / (|W_0| e^{-Vol X/pi}) - 1) and |rho_X(a)| against
    2 phi e^{-Vol X/pi}, a = 0.1, 0.3, 0.5, 0.7, 0.9, X = 17, 33, 65.
 5. Corollary 119 at z = zeta from the series: F / (i P e^{-pi i a} saddle) -> c_X(1/X) = (omega_X - 1) I(b + 1/b)
    for X = 7 (here c != 0), and -> 0 like |tau| for X = 5 (c = 0).
"""
import sys, os, time, math, cmath, warnings
warnings.filterwarnings("ignore")
import numpy as np
import mpmath as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from phib_indep import Phib, PhibFast
from flint import acb, arb, ctx
T0 = time.time(); N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
PI = math.pi; PHI = (1 + 5**0.5)/2
_FC = {}
def Fb(X):
    if X not in _FC: _FC[X] = PhibFast(X**-0.5)
    return _FC[X]
def I_line(alpha, X, c, h=None):
    b = X**-0.5; d = cmath.exp(-1j*PI/4)
    T = 12*math.sqrt(4*PI/X) + 6
    h = h or min(0.01, 0.2/math.sqrt(X))/2
    tt = np.arange(-T, T + h/2, h); w = c + d*tt
    lg = (-w*w/2 - 2j*PI*alpha*w)*(1j*X/(2*PI)) - Fb(X).log(w/(2*PI*b))
    m = lg.real.max()
    val = np.exp(m)*np.sum(np.exp(lg - m))*h*d/(2*PI*b)
    return val, m - math.log(abs(val))              # value, digits lost (in e-units) to cancellation
def I(alpha, X, second=False):
    """the state integral I(alpha/b) at x = 1/X; the line {x + y = c} with the least cancellation
    (c > -pi(1 + 1/X), so no pole of 1/Phi_b is crossed); second=True: the next-best line, as a control"""
    cs = np.linspace(-2.9, 2.5, 28)
    loss = [I_line(alpha, X, c, h=min(0.02, 0.4/math.sqrt(X)))[1] for c in cs]
    order = np.argsort(loss)
    c = cs[order[0]] if not second else cs[order[3]]
    return I_line(alpha, X, c)
def Yp(th):
    h = cmath.exp(1j*th/2); return h*(h + cmath.sqrt(4 + h*h))/2

# ---------------------------------------------------------------- 1
e1 = 0; e1b = 0
for X in (5, 15, 35):
    P = Phib(X**-0.5, 25); b = P.b; F = Fb(X)
    zs = [mp.mpc(0.3, 0.1), mp.mpc(-1.2, 0.4), mp.mpc(2.0, -0.7), mp.mpc(4.5, 3.2), mp.mpc(-3, -6)]
    v = F.log(np.array([complex(z) for z in zs]))
    e1b = max(e1b, max(abs(complex(mp.exp(P.log(z) - v[i])) - 1) for i, z in enumerate(zs)))
    for z in zs[:3]:
        f1 = 1 + mp.exp(2*mp.pi*b*z); f2 = 1 + mp.exp(2*mp.pi*z/b)
        e1 = max(e1, abs(mp.exp(P.log(z - 1j*b/2) - P.log(z + 1j*b/2))/f1 - 1),
                 abs(mp.exp(P.log(z - 1j/(2*b)) - P.log(z + 1j/(2*b)))/f2 - 1),
                 abs(mp.exp(P.log(z) + P.log(-z) - mp.pi*1j*z*z - mp.pi*1j*(b*b + 1/(b*b))/12) - 1))
ok(e1 < 1e-20 and e1b < 1e-10, "1. Phi_b from the integral representation: functional equations and inversion to %.1e (relative), double precision against mpmath to %.1e (X = 5, 15, 35)" % (e1, e1b))

# ---------------------------------------------------------------- 2
e2 = 0
for X, a in ((7, 0.3), (9, 0.62), (7, 0.62)):
    zX = cmath.exp(2j*PI*a*X); th = cmath.phase(zX); Y = Yp(th)
    In = {n: I(a + n, X)[0] for n in (-2, -1, 0, 1, 2)}
    for n in (-1, 0, 1):
        e2 = max(e2, abs(In[n + 1] - In[n] - In[n - 1]/zX)/abs(In[n + 1]))
    lp, lm = Y/zX, -1/Y
    B = (In[1] - lp*In[0])/(lm - lp)
    c1 = -In[-1] + zX*In[0]/Y; c2 = Y*In[0] - zX*In[1]; c3 = zX*(lp - lm)*B
    e2 = max(e2, abs(c1 - c2)/abs(c1), abs(c1 - c3)/abs(c1), abs(abs(lp) - abs(Y)), abs(lp**2 - lp - 1/zX), abs(lm**2 - lm - 1/zX))
ok(e2 < 1e-6, "2. Lemma P350: the recurrence, the three forms of c_X(a) and the two roots (max rel. err %.1e; I((a-2)/b), I((a-1)/b) lose up to e^15 to cancellation on the lines)" % e2)

# ---------------------------------------------------------------- 3
print("   X   phi I(b)/I(b + 1/b) - omega_X   (two lines)   |c_X(1/X)|/|I(b + 1/b)|   |omega_X - 1|   cancellation (e-units)")
e3 = 0; rows = []
for X in range(3, 47, 2):
    a = 1/X; om = cmath.exp(3j*PI*(X - 5)/5)
    I0, l0 = I(a, X); Ip, lp_ = I(a + 1, X); Im, lm_ = I(a - 1, X)
    I0b, _ = I(a, X, True); Ipb, _ = I(a + 1, X, True)
    r1 = PHI*I0/Ip; r2 = PHI*I0b/Ipb
    cX = -Im + I0/PHI
    e3 = max(e3, abs(r1 - om), abs(r2 - om))
    rows.append((X, abs(r1 - om), abs(r2 - om), abs(cX)/abs(Ip), abs(om - 1), max(l0, lp_, lm_)))
    print("   %2d   %.1e   %.1e      %.3e      %.4f    %.1f" % rows[-1])
ctrl = []
for X in (9, 15, 25):
    for a in (2/X, 1 - 1/X):
        zX = cmath.exp(2j*PI*a*X); Y = Yp(cmath.phase(zX))
        r = Y*I(a, X)[0]/(zX*I(a + 1, X)[0]); ctrl.append(abs(r))
print("   controls |Y_+ I(a/b)/(z^X I((a+1)/b))| at a = 2/X, 1 - 1/X (X = 9, 15, 25): " + ", ".join("%.4f" % v for v in ctrl))
ok(e3 < 1e-12 and all(r[3] < 1e-14*math.exp(r[5]) for r in rows if r[0] % 5 == 0) and all(abs(r[3] - r[4]) < 1e-14*math.exp(r[5]) for r in rows) and all(abs(v - 1) > 1e-3 for v in ctrl),
   "3. Observation M104 for odd X = 3, ..., 45 (max deviation %.1e); c_X(1/X) = -I(b - 1/b) + I(b)/phi = 0 for X = 5, ..., 45 to within the cancellation of the direct I(b - 1/b) (10^-14 e^{loss}); |c_X|/|I(b + 1/b)| = |omega_X - 1| otherwise; no such relation at a = 2/X, 1 - 1/X" % e3)

# ---------------------------------------------------------------- 4
def W0Vol(a):
    s = cmath.sqrt(1 + 4*cmath.exp(-2j*PI*a)); W = [(-1 + s)/2, (-1 - s)/2]
    W0 = W[0] if W[0].imag > 0 else W[1]; w0 = cmath.log(W0)
    V = -w0*w0/2 - 2j*PI*(a - 1)*w0 + complex(mp.polylog(2, -W0))
    return W0, -V.imag
print("   a      X(ratio/(|W0| e^{-Vol X/pi}) - 1) at X = 17, 33, 65      |rho_X(a)|/(2 phi e^{-Vol X/pi}) at X = 65")
e4 = 0; r4 = 0
for a in (0.1, 0.3, 0.5, 0.7, 0.9):
    W0, Vol = W0Vol(a); vals = []
    for X in (17, 33, 65):
        Im = I(a - 1, X)[0]; I0 = I(a, X)[0]
        q = abs(I0)/abs(Im)/(abs(W0)*math.exp(-Vol*X/PI)); vals.append(X*(q - 1))
        if X == 65:
            Y = Yp(cmath.phase(cmath.exp(2j*PI*a*X))); rho = abs(I0)/(abs(Y)*abs(Im)); r4 = max(r4, rho/(2*PHI*math.exp(-Vol*X/PI)))
    e4 = max(e4, abs(vals[-1]))
    print("   %.1f    %8.3f %8.3f %8.3f" % (a, *vals))
ok(e4 < 5 and r4 <= 1, "4. Lemma P351 (3): X|ratio - 1| <= %.2f at X = 65; Theorem 288: |rho_X(a)| <= %.3f x 2 phi e^{-Vol X/pi}" % (e4, r4))

# ---------------------------------------------------------------- 5
def F_ball(a, X, s):
    ctx.prec = int(0.6/s) + 200
    N = int((math.log(2) + math.sqrt(math.log(2)**2 + 300*s))/s) + 2
    Ii = acb(0, 1); q = (2*arb.pi()*Ii/X).exp()*arb(-s).exp(); z = (2*arb.pi()*Ii*arb(a)).exp()
    tot = acb(0); p = acb(1); zn = acb(1); qt = acb(1); qn = acb(1)
    for n in range(N):
        tot += zn*qt*p; qn *= q; p *= 1 + qn; zn *= z; qt *= qn
    return complex(tot)
def Ssad(c, tau):        # theta = 0: Y_+ = phi, u_+ = log(phi)/2, S_0(u_+) = pi^2/120
    u = math.log(PHI)/2
    return cmath.sqrt(PI*(PHI + 1)/(tau*(PHI + 2)))*cmath.exp(-c*u)*cmath.exp(PI**2/120/tau)
def Pfac(X):
    t = -2j*PI/X; return 2**-0.5*cmath.exp(PI**2/(12*t) + t/6)*X**0.5
res5 = {}
for X in (7, 5):
    a = 1/X; om = cmath.exp(3j*PI*(X - 5)/5); cX = (om - 1)*I(a + 1, X)[0]; vals = []
    for g in (0.02, 0.01, 0.005, 0.0025):
        s = 2*g/(X*X); tau = X*X*s/(2*(1 + 1j*X*s/(2*PI)))
        rat = F_ball(a, X, s)/(1j*Pfac(X)*cmath.exp(-1j*PI*a)*Ssad(2 - 2*a, tau))
        vals.append(abs(rat/cX - 1) if X == 7 else abs(rat)/abs(tau))
    res5[X] = vals
    print("   X = %d: %s %s" % (X, "|ratio/c_X - 1| =" if X == 7 else "|ratio|/|tau| =", ", ".join("%.4g" % v for v in vals)))
ok(res5[7][3] < 0.5*res5[7][0] and res5[7][3] < 0.01 and abs(res5[5][3]/res5[5][2] - 1) < 0.05,
   "5. Corollary 119 at z = zeta: X = 7 tends to c_7(1/7) = (omega_7 - 1) I(b + 1/b); X = 5: the ratio is O(|tau|), with a limit of ratio/|tau|")
print("\n%d of %d checks passed in %.1f s" % (N_OK, N_ALL, time.time() - T0))
