"""Checks for docs/addendum-v258.md (Claude Fable 5.2, 21 Dec 2026): the coefficient c_X(a) of v257 Corollary 119.

The state integrals at x = 1/X come from psi_star/v254/faddeev.py (Claude Opus 5.5; imported, not changed).
  1. Lemma P350: the two forms of c_X(a),  -I((a-1)/b) + z^X I(a/b)/Y_+  =  Y_+ I(a/b) - z^X I((a+1)/b).
  2. Lemma P351 (3): |I(a/b)| / |I((a-1)/b)| against |W_0| e^{-Vol X/pi} on K = [0.1, 0.9]; X times the relative
     deviation at X = 9 ... 129.
  3. Theorem 288, a sample: R_X(a) = |I(a/b)| / (|Y_+| |I((a-1)/b)|) for odd X <= 41 on a grid of a in [0.05, 0.95]
     (step 0.0125); the largest value on [0.1, 0.9], on [0.05, 0.95], and on the grid points with |theta| < theta_c.
     R < 1 implies c_X(a) != 0.  The theorem is for X >= X_0(K) with X_0 not explicit; this shows where R < 1 sets in.
  4. The roots: W_1 = -1 - W_0, |W_0 W_1| = 1, |W_0| > 1 exactly for a < 1/2.
  5. Outside the theorem (a sample, no claim): in the growth windows |theta| < theta_c next to a = 0, 1/X, 2/X, where
     R can exceed 1, the normalised size n_X(a) = |c_X(a)| / (|I((a-1)/b)| + |I(a/b)|/|Y_+|) (0 exactly when c_X = 0).
     The window at 1/X contains a = 1/X itself; there n = 0 for X = 5 and X = 15 (Observation M104).
  6. Observation M104: omega_X = phi I(b)/I(b + 1/b) at a = 1/X (I(b + 1/b) = I(b) + I(b - 1/b) by Lemma P344)
     against e^{3 pi i (X - 5)/5}, odd X = 3 ... 45, 85, 105.  So c_X(1/X) = 0 exactly when 5 | X.
  7. The consequence, from the series alone (mpmath, no state integral): log|F(zeta^k; zeta e^{-s})| - sigma(0)/h,
     h = X^2 s/2, halving h: the step is +(1/2) log 2 where c_X != 0 and -(1/2) log 2 at z = zeta, 5 | X.
Run: python3 nonvanishing.py   (about 15 minutes; nearly all of it is check 3)
"""
import sys, os, math, cmath, time
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v254"))
from faddeev import logI, saddles, Wof, Vol
PI = math.pi; T0 = time.time(); N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
def Yp(th):
    if th < 0: return Yp(-th).conjugate()
    h = cmath.exp(1j*th/2); return h*(h + cmath.sqrt(4 + h*h))/2
def theta_of(a, X): return cmath.phase(cmath.exp(2j*PI*a*X))

# 1. the two forms of c_X(a)
worst = 0.0; n1 = 0
for X in (5, 7, 9, 11):
    for a in (0.02, 0.07, 0.12):
        w0, w1, wp = saddles(a)
        zX = cmath.exp(2j*PI*a*X); Y = Yp(cmath.phase(zX))
        Im = cmath.exp(logI(a - 1, X, w0)); I0 = cmath.exp(logI(a, X, w1)); Ip = cmath.exp(logI(a + 1, X, wp))
        c1 = -Im + zX*I0/Y; c2 = Y*I0 - zX*Ip
        worst = max(worst, abs(c1 - c2)/(abs(Im) + abs(I0))); n1 += 1
ok(n1 == 12 and worst < 1e-9, "1. Lemma P350: the two forms of c_X(a) agree, %d cases, X = 5 ... 11, a = 0.02, 0.07, 0.12 (max rel err %.1e)" % (n1, worst))

# 2. the ratio of the two integrals
print("   X * | ratio / (|W_0| e^{-Vol X/pi}) - 1 |, ratio = |I(a/b)| / |I((a-1)/b)|, max over a = 0.1, 0.15, ..., 0.9")
res = []
for X in (9, 17, 33, 65, 129):
    m = 0.0
    for a in np.arange(0.1, 0.9001, 0.05):
        a = float(a); w0, w1, wp = saddles(a)
        lr = logI(a, X, w1).real - logI(a - 1, X, w0).real
        pred = math.log(abs(complex(Wof(a)))) - Vol(a)*X/PI
        m = max(m, X*abs(math.exp(lr - pred) - 1))
    res.append(m); print("     X = %3d: %.3f" % (X, m))
ok(res[-1] < 1 and res[-2] < 1 and abs(res[-1] - res[-2]) < 0.2*res[-1], "2. Lemma P351 (3): X times the relative deviation settles on [0.1, 0.9]: %.3f, %.3f at X = 65, 129" % (res[-2], res[-1]))

# 3. the sample for Theorem 288
THC = 0.674599479768
print("   largest R_X(a) = |I(a/b)| / (|Y_+| |I((a-1)/b)|) on the grid a = 0.05, 0.0625, ..., 0.95")
print("      X    on [0.1, 0.9]       on [0.05, 0.95]     grid points with |theta| < theta_c")
last = [0, 0, 0]; data = {}
for X in range(1, 42, 2):
    m = [(0.0, 0.0)]*3
    for a in np.arange(0.05, 0.95 + 1e-9, 0.0125):
        a = float(a); w0, w1, wp = saddles(a); th = theta_of(a, X)
        lm = logI(a - 1, X, w0); l0 = logI(a, X, w1)
        R = math.exp(l0.real - lm.real)/abs(Yp(th)); data[(X, round(a, 4))] = R
        for j, cond in enumerate((0.1 - 1e-9 <= a <= 0.9 + 1e-9, True, abs(th) < THC)):
            if cond and R > m[j][0]: m[j] = (R, a)
    for j in range(3):
        if m[j][0] >= 1: last[j] = X
    print("     %2d    %.4f (a = %.4f)   %.4f (a = %.4f)   %.4f (a = %.4f)" % (X, m[0][0], m[0][1], m[1][0], m[1][1], m[2][0], m[2][1]), flush=True)
print("   last odd X <= 41 with R >= 1 at some grid point: [0.1, 0.9]: %d;  [0.05, 0.95]: %d;  growth sector: %d" % tuple(last))
ok(last[0] <= 5 and last[1] <= 15, "3. Theorem 288, sample: R_X < 1 on the grid in [0.1, 0.9] for odd 7 <= X <= 41, and in [0.05, 0.95] for 17 <= X <= 41")

# 4. the roots
m1 = m2 = 0.0; sgn = True
for a in np.arange(0.005, 0.9951, 0.005):
    a = float(a); W0 = complex(Wof(a)); W1 = -1 - W0
    m1 = max(m1, abs(W1*W1 + W1 - cmath.exp(-2j*PI*a))); m2 = max(m2, abs(abs(W0*W1) - 1))
    sgn = sgn and W1.imag < 0 and ((abs(W0) > 1) == (a < 0.5) or abs(a - 0.5) < 1e-9)
ok(m1 < 1e-13 and m2 < 1e-13 and sgn, "4. W_1 = -1 - W_0 is the other root, Im W_1 < 0, |W_0 W_1| = 1; |W_0| > 1 for a < 1/2, < 1 for a > 1/2")
# 5. outside the theorem: the growth windows near a = 0, 1/X, 2/X
print("   smallest n_X(a) = |c_X(a)| / (|I((a-1)/b)| + |I(a/b)|/|Y_+|) and largest R_X(a) on 41 points of each window |theta| < theta_c")
mall = 9.0; zeros = []
for X in (3, 5, 7, 9, 11, 13, 15):
    for k in (0, 1, 2):
        lo = max(0.004, (k - THC/(2*PI))/X); hi = (k + THC/(2*PI))/X
        if hi >= 0.5: continue
        mn = (9.0, 0); mR = 0.0
        for a in np.linspace(lo, hi, 43)[1:-1]:
            a = float(a); w0, w1, wp = saddles(a); zX = cmath.exp(2j*PI*a*X); Y = Yp(cmath.phase(zX))
            Im = cmath.exp(logI(a - 1, X, w0)); I0 = cmath.exp(logI(a, X, w1))
            n = abs(-Im + zX*I0/Y)/(abs(Im) + abs(I0)/abs(Y)); mR = max(mR, abs(I0)/abs(Y)/abs(Im))
            if n < mn[0]: mn = (n, a)
        if mn[0] < 1e-9: zeros.append((X, k))
        else: mall = min(mall, mn[0])
        print("     X = %2d, window at %d/X: min n = %.2e (a = %.5f), max R = %.3f" % (X, k, mn[0], mn[1], mR), flush=True)
ok(zeros == [(5, 1), (15, 1)] and mall > 0.5, "5. (sample, outside Theorem 288) growth windows: n_X(a) >= %.4f at every sampled point except a = 1/X for X = 5 and 15, where n < 1e-9" % mall)

# 6. Observation M104.  Route A: I(b + 1/b) on the line through its own saddle.  Route B: I(b + 1/b) = I(b) + I(b - 1/b)
#    (Lemma P344).  A is inaccurate at X = 3 (its line passes close to poles), B loses digits as X grows (the growing
#    integral at small a); for 5 <= X <= 45 both are good.
PHI = (1 + 5**0.5)/2; wA = wB = wmin = 0.0; zs = []
for X in list(range(3, 46, 2)) + [85, 105]:
    a = 1.0/X; w0, w1, wp = saddles(a)
    lm = logI(a - 1, X, w0); l0 = logI(a, X, w1); lp = logI(a + 1, X, wp)
    pr = cmath.exp(3j*PI*(X - 5)/5); omA = PHI*cmath.exp(l0 - lp); omB = PHI/(1 + cmath.exp(lm - l0))
    eA = abs(omA - pr); eB = abs(omB - pr); wmin = max(wmin, min(eA, eB))
    if X >= 5: wA = max(wA, eA)
    if X <= 45: wB = max(wB, eB)
    if abs((omA if X >= 5 else omB) - 1) < 1e-9: zs.append(X)
    if X in (3, 5, 15, 45, 85, 105): print("     X = %3d: |omega - e^{3 pi i (X-5)/5}| = %.1e (route A), %.1e (route B)" % (X, eA, eB), flush=True)
print("   odd X in the list with |omega_X - 1| < 1e-9: %s" % zs)
ok(wmin < 1e-10 and wA < 1e-10 and wB < 1e-9 and zs == [5, 15, 25, 35, 45, 85, 105],
   "6. Observation M104: phi I(b)/I(b + 1/b) = e^{3 pi i (X-5)/5} for odd X = 3 ... 45, 85, 105 (route A, X >= 5: %.1e; route B, X <= 45: %.1e; better of the two, all X: %.1e); it is 1 exactly for 5 | X" % (wA, wB, wmin))

# 7. the consequence for F, from the series
import mpmath as mp
mp.mp.dps = 40
def Fser(z, q):
    s = mp.mpc(0); p = mp.mpc(1); zn = mp.mpc(1); qt = mp.mpc(1); qn = mp.mpc(1); n = 0
    while True:
        term = zn*qt*p; s += term
        n += 1; qn *= q; p *= 1 + qn; zn *= z; qt *= qn
        if n > 50 and abs(term) < mp.mpf(10)**(-30) and abs(qt)*2**n < mp.mpf(10)**(-30): break
    return s
sig0 = mp.pi**2/120; good = True
print("   steps of log|F(zeta^k; zeta e^{-s})| - sigma(0)/h between h = X^2 s/2 = 0.02, 0.01, 0.005, 0.0025   ((1/2) log 2 = 0.3466)")
for X, k in ((5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (7, 1), (9, 1), (15, 1)):
    ze = mp.expjpi(mp.mpf(2)/X); row = []
    for h in (0.02, 0.01, 0.005, 0.0025):
        row.append(mp.log(abs(Fser(ze**k, ze*mp.exp(-2*mp.mpf(h)/X**2)))) - sig0/h)
    d = [float(row[i + 1] - row[i]) for i in range(3)]
    want = -0.5*math.log(2) if (k == 1 and X % 5 == 0) else 0.5*math.log(2)
    good = good and abs(d[-1] - want) < 0.005
    print("     X = %2d, z = zeta^%d: %+.4f %+.4f %+.4f" % (X, k, d[0], d[1], d[2]), flush=True)
ok(good, "7. F(zeta^k; zeta e^{-s}): the last step is -(1/2) log 2 for z = zeta at X = 5, 15 and +(1/2) log 2 in the other six cases (to 0.005)")
print("%d of %d checks passed in %.0f s" % (N_OK, N_ALL, time.time() - T0))
