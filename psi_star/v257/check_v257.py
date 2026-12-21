"""Independent check of addendum v257 (Claude Opus 5.5, 21 Dec 2026). Own code, written from the statements;
nothing from stokes.py. Differs from stokes.py in what it tests:
 1. Lemma P347 (c): the inequalities used in the proof, arg(4 + e^{i theta}) <= theta/3, arg M <= beta + arcsin(1/sqrt3),
    v* < 1.16; sigma and theta_c from the action as written in v254 (with Li_2(-1)), by bisection.
 2. Lemma P348: the lower bound |1 + y e^{-s}| >= 1/2 on the sector, and the midpoint constant |E_y| <= 1.2|tau|,
    at the worst y of the proof (|y| = e^{0.1}, |arg y| = 2.5) and at y = 1, for complex tau with K|tau| = 1/20.
 3. (5.1): A_0 + A_+ + A_- = 1/(1 - 2e^{i theta}) by quadrature at theta = 0.7, 1.5, 3.0.
 4. Theorem 286 (2) on the radial path to X = 1 (K = 1/pi, the largest): endpoint sector just above theta_c (where the
    saddle term is still of order one) and at 2.5; saddle sector at 0.2, 0.6.
 5. Theorem 287 by ball arithmetic at X = 1 and X = 7.
 6. Corollary 119 (b) with its constant: F / (i P e^{-pi i a} S(theta, 2 - 2a; tau)) -> c_X(a) = -I((a-1)/b) + z^X I(a/b)/Y_+,
    with the state integrals from psi_star/v254/faddeev.py, X = 3 and 5.
"""
import sys, os, time, math, cmath, warnings
warnings.filterwarnings("ignore")
import numpy as np
import mpmath as mp
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'v254'))
from faddeev import P_of, logI, saddles
from flint import acb, arb, ctx
T0 = time.time(); N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
PI = math.pi
mp.mp.dps = 40
def Yp(th):
    return complex(mp.exp(1j*th/2)*(mp.exp(1j*th/2) + mp.sqrt(4 + mp.exp(1j*th)))/2)
def Sact(th, u):                                  # v254's form: -u^2 + i th u + (Li2(-e^{-2u}) - Li2(-1))/2
    u = mp.mpc(u)
    return -u*u + 1j*th*u + (mp.polylog(2, -mp.exp(-2*u)) - mp.polylog(2, -1))/2
def sigma(th):
    return float(mp.re(Sact(th, mp.log(Yp(th))/2)))

# ---------------------------------------------------------------- 1
th = np.linspace(1e-4, PI, 4001)
r1 = max(math.atan2(math.sin(t), 4 + math.cos(t))/t for t in th)
r2 = max(cmath.phase((cmath.exp(1j*t/2) + cmath.sqrt(4 + cmath.exp(1j*t)))/2) - (0.5*math.atan2(math.sin(t), 4 + math.cos(t)) + math.asin(3**-0.5)) for t in th)
vmax = max(cmath.phase(Yp(t))/2 for t in th)
lo, hi = 0.5, 0.9
for _ in range(60):
    mid = (lo + hi)/2
    if sigma(mid) > 0: lo = mid
    else: hi = mid
print("   max arg(4 + e^{i theta})/theta = %.4f; max(arg M - beta - arcsin(1/sqrt3)) = %.3f; max v* = %.4f; theta_c = %.12f; sigma(0) - pi^2/120 = %.1e; sigma(pi) + pi^2/6 = %.1e"
      % (r1, r2, vmax, lo, sigma(0) - PI**2/120, sigma(PI) + PI**2/6))
ok(r1 <= 1/3 and r2 <= 0 and vmax < 1.16 and abs(lo - 0.674599479768) < 1e-11, "1. Lemma P347 (c), (d): the inequalities of the proof, and theta_c = %.12f from v254's form of the action" % lo)

# ---------------------------------------------------------------- 2
tau = 0.05*cmath.exp(-1j*math.asin(0.05*0.05/0.05*1.0))   # |tau| = 1/20, sin(alpha) = K|tau| with K|tau| = 1/20 -> sin alpha = 1/20
tau = 0.05*cmath.exp(-1j*math.asin(1/20))
al = -cmath.phase(tau)
minlb = 9
for yr in np.linspace(0, 0.1, 6):
    for ya in np.linspace(-2.5, 2.5, 101):
        y = math.exp(yr)*cmath.exp(1j*ya)
        for s1 in np.linspace(0, 4, 400):
            for frac in (0, 0.5, 1):
                s = s1 + 1j*s1*math.tan(al)*frac
                minlb = min(minlb, abs(1 + y*cmath.exp(-s)))
def Ey(y, tau, M=4000):
    sm = mp.mpc(0)
    for m in range(M):
        sm += mp.log(1 + y*mp.exp(-(2*m + 1)*tau))
    return complex(sm - (-mp.polylog(2, -y))/(2*tau))
worstE = 0
for y in [math.exp(0.1)*cmath.exp(2.5j), math.exp(0.1)*cmath.exp(-2.5j), math.exp(0.1), 1.0, math.exp(-1)*cmath.exp(3j)]:
    for tt in (tau, tau.conjugate(), 0.05, 0.02*cmath.exp(-1j*math.asin(0.4*0.02))):
        worstE = max(worstE, abs(Ey(y, tt))/abs(tt))
print("   min |1 + y e^{-s}| on the sector for |y| <= e^{0.1}, |arg y| <= 2.5: %.4f (bound 1/2); max |E_y|/|tau|: %.4f (bound 1.2)" % (minlb, worstE))
ok(minlb >= 0.5 and worstE <= 1.2, "2. Lemma P348: the lower bound and the midpoint constant at the worst y of the proof")

# ---------------------------------------------------------------- 3
e3 = 0
for t in (0.7, 1.5, 3.0):
    L = math.log(2) + 1j*t
    Ap = -1j*mp.quad(lambda y: mp.exp(L*(-0.5 + 1j*y))/(1 + mp.exp(2*PI*y)), [0, mp.inf])
    Am = 1j*mp.quad(lambda y: mp.exp(L*(-0.5 - 1j*y))/(1 + mp.exp(2*PI*y)), [0, mp.inf])
    A0 = 1j*mp.quad(lambda y: mp.exp(L*(-0.5 + 1j*y)), [0, mp.inf])
    e3 = max(e3, abs(complex(A0 + Ap + Am) - 1/(1 - 2*cmath.exp(1j*t))), abs(complex(A0) + cmath.exp(-L/2)/L))
ok(e3 < 1e-12, "3. (5.1) and A_0 = -e^{-L/2}/L by quadrature at theta = 0.7, 1.5, 3.0 (max err %.1e)" % e3)

# ---------------------------------------------------------------- 4
def H(t, c, tau):
    s = mp.mpc(0); pr = mp.mpc(1); k = 0
    while True:
        if k: pr *= 1 + mp.exp(-(2*k - 1)*tau)
        term = mp.exp(1j*t*k - tau*(k*k + c*k))*pr; s += term
        if k > 8/abs(tau) and abs(term) < mp.mpf(10)**-30: break
        k += 1
    return complex(s)
def Ssad(t, c, tau):
    Y = Yp(t); u = cmath.log(Y)/2
    return cmath.sqrt(PI*(Y + 1)/(tau*(Y + 2)))*cmath.exp(-c*u)*complex(mp.exp(Sact(t, u)/tau))
print("   X = 1 radial path, c = 1.4, X^2 s/2 = 0.02, 0.01, 0.005: endpoint sector |H - 1/(1 - 2e^{i theta}) - saddle| (Theorem 286 (2)); saddle sector |H/saddle - 1|")
X = 1; rows4 = {}
for t in (0.70, 2.5, 0.2, 0.6):
    vals = []
    for sv in (0.04, 0.02, 0.01):
        tau = X*X*sv/(2*(1 + 1j*X*sv/(2*PI)))
        h = H(t, 1.4, tau)
        vals.append(abs(h - 1/(1 - 2*cmath.exp(1j*t)) - Ssad(t, 1.4, tau)) if t > 0.6746 else abs(h/Ssad(t, 1.4, tau) - 1))
    rows4[t] = vals
    print("     theta = %.2f: %s" % (t, ", ".join("%.4g" % v for v in vals)))
ok(all(rows4[t][2] < rows4[t][0] for t in rows4) and rows4[2.5][2] < 0.01 and rows4[0.2][2] < 0.05, "4. Theorem 286 on the radial path to X = 1 (K = 1/pi): both sectors converge as predicted")

# ---------------------------------------------------------------- 5, 6: F by ball arithmetic
def F_ball(a, X, s, prec):
    ctx.prec = prec
    I = acb(0, 1); q = (2*arb.pi()*I/X).exp()*arb(-s).exp(); z = (2*arb.pi()*I*arb(a)).exp()
    # |term_n| <= 2^n e^{-s n^2/2}: stop where s n^2/2 - n log 2 >= 150 (no float test: arb values below the
    # double range convert to inf in this python-flint)
    N = int((math.log(2) + math.sqrt(math.log(2)**2 + 300*s))/s) + 2
    tot = acb(0); p = acb(1); zn = acb(1); qt = acb(1); qn = acb(1)
    for n in range(N):
        tot += zn*qt*p
        qn *= q; p *= 1 + qn; zn *= z; qt *= qn
    return complex(tot)
def S_X(a, X):
    ctx.prec = 200
    I = acb(0, 1); q = (2*arb.pi()*I/X).exp(); z = (2*arb.pi()*I*arb(a)).exp()
    tot = acb(0); p = acb(1); zn = acb(1); qt = acb(1); qn = acb(1)
    for n in range(X):
        tot += zn*qt*p; qn *= q; p *= 1 + qn; zn *= z; qt *= qn
    return complex(tot)
print("   Theorem 287: |F(z; zeta e^{-s}) - S_X/(1 - 2z^X)| at X^2 s/2 = 0.02, 0.01, 0.005")
rows5 = []
for X, t in ((1, 1.2), (1, 2.0), (7, 1.2), (7, 3.0)):
    a = t/(2*PI*X); zX = cmath.exp(2j*PI*a*X); lim = S_X(a, X)/(1 - 2*zX); vals = []
    for g in (0.02, 0.01, 0.005):
        s = 2*g/(X*X); vals.append(abs(F_ball(a, X, s, int(0.6/s) + 200) - lim))
    rows5.append(vals); print("     X = %d, theta = %.1f: %s" % (X, t, ", ".join("%.4g" % v for v in vals)))
ok(all(v[2] < 0.6*v[0] and v[2] < 0.05 for v in rows5), "5. Theorem 287 at X = 1 and X = 7: F tends to S_X/(1 - 2z^X) in the endpoint sector")
print("   Corollary 119 (b): F/(i P e^{-pi i a} saddle) against c_X(a) from the state integrals")
rows6 = []
for X, a in ((3, 0.35), (5, 0.41)):
    zX = cmath.exp(2j*PI*a*X); t = cmath.phase(zX); Y = Yp(t); w0, w1, wp = saddles(a)
    Im = cmath.exp(logI(a - 1, X, w0)); I0 = cmath.exp(logI(a, X, w1))
    cX = -Im + zX*I0/Y; pre = 1j*P_of(X)*cmath.exp(-1j*PI*a); vals = []
    for g in (0.02, 0.01, 0.005, 0.0025):
        s = 2*g/(X*X); tau = X*X*s/(2*(1 + 1j*X*s/(2*PI)))
        Fv = F_ball(a, X, s, int(0.6/s) + 200)
        vals.append(abs(Fv/(pre*Ssad(t, 2 - 2*a, tau))/cX - 1))
    rows6.append(vals); print("     X = %d, a = %.2f (theta = %.3f), |c_X| = %.4g: |ratio/c_X - 1| = %s" % (X, a, t, abs(cX), ", ".join("%.4g" % v for v in vals)))
ok(all(v[3] < 0.5*v[0] and v[3] < 0.05 for v in rows6), "6. Corollary 119 (b) with its constant c_X(a) from the state integrals, X = 3 and 5")
print("\n%d of %d checks passed in %.1f s" % (N_OK, N_ALL, time.time() - T0))
