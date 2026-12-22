"""Checks for docs/addendum-v262.md (Claude Fable 5.2, 22 Dec 2026): the kernel term near z = 1 is 1/(1 - 2z), and the
volume rule through the crossover. The proofs do not use this script.

  1. The constant: 2 sqrt2 sin(pi(a - i gamma)) = 3 sin(pi a) - i cos(pi a), gamma = log 2/(2 pi), and
     i e^{-pi i a}/(3 sin(pi a) - i cos(pi a)) = 1/(1 - 2z).
  2. Theorem 294: d(a, X) = i P e^{-pi i a} (J(a/b) - I(a/b)) - 1/(1 - 2z) is O(1/X), uniformly for 0 < a <= 0.1:
     a = 1/X, 3/X, 0.01, 0.03, 0.05, 0.08, 0.1 and X = 100, 200, 400, 800. J on the real line, I on the -45 degree
     line through its own saddle (psi_star/v254/faddeev.py); the endpoint line of the proof is not used. X|d| is
     compared with 2 pi |c_1|, c_1 = -3z/(1 - 2z)^3, the second coefficient of the trivial series (v33).
  3. Theorem 295, even X: R = F - Pi - i P e^{-pi i a} I(a/b) - 1/(1 - 2z) equals rho_+ Pi + O(1/X). Tested as
     |X R/Pi - K(a)| <= 22 m/|Pi| + 40/X with m = 1, for a through the crossover, a = (log X/(2 log phi) + u)/X,
     u = -1, 0, 1, 3, and for a = 0.03, 0.08. The first term of the tolerance is the proved O(1/X) (its constant is
     2 pi |c_1| <= 18.85 by check 2); the second allows rho_+ = K(a)/X + O(1/X^2), K(a) of v252 Theorem 279 (3),
     which is proved for fixed a only.
  4. The same at odd X with S_X, the term (1 - 2z^X)/(1 - 2z) and m = |1 - 2z^X|.
  5. Corollary 129: |F/Pi - 1| against 1/X + |W| e^{-2 kappa} + X^{-1/2} e^{-kappa}, on the same points and both
     parities, and against the bound with T_J of v252 (which is larger by the factor 1/sin(pi a)).
  6. Observation M108: i P e^{-pi i a} J(a/b) against 1/(1 - 2z) + c_1 t for a = 0.2, 0.35, 0.5, 0.65, 0.8, 0.95
     (outside the range of the proof).
Run: python3 crossover.py   (about 2 minutes)
"""
import sys, os, time, math, cmath, warnings
warnings.filterwarnings("ignore")
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'v254'))
from faddeev import P_of, logI, logJ, Wof, logPi_of, Vol, saddles
from flint import acb, arb, ctx
T0 = time.time(); N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
PI = math.pi; PHI = (1 + 5**0.5)/2; GAMMA = math.log(2)/(2*PI)
def Ssum(a, X, nmax):               # first nmax terms of F(z; e^{2 pi i/X}), ball arithmetic (as in v256/kernel_layer.py)
    ctx.prec = int(0.6*X) + 300
    I = acb(0, 1); q = (2*arb.pi()*I/X).exp(); z = (2*arb.pi()*I*arb(a)).exp()
    s = acb(0); p = acb(1); zn = acb(1); qt = acb(1); qn = acb(1)
    for n in range(nmax):
        s += zn*qt*p; qn *= q; p *= 1 + qn; zn *= z; qt *= qn
    assert float(s.rad()) < 1e-12*float(abs(s).mid())
    return complex(s)
def K(a):
    W = complex(Wof(a)); return -1j*PI*(W + 1)*(20*W*W + 9*W + 2)/(6*(2*W + 1)**3)
def parts(a, X):
    z = cmath.exp(2j*PI*a); pre = 1j*P_of(X)*cmath.exp(-1j*PI*a)
    return z, pre*cmath.exp(logI(a, X, wstar=saddles(a)[1])), pre*cmath.exp(logJ(a, X))

# ---------------------------------------------------------------- 1
e1 = 0
for a in (0.001, 0.03, 0.07, 0.11, 0.3, 0.77):
    z = cmath.exp(2j*PI*a); s = 2*2**0.5*cmath.sin(PI*(a - 1j*GAMMA))
    e1 = max(e1, abs(s - (3*math.sin(PI*a) - 1j*math.cos(PI*a))), abs(1j*cmath.exp(-1j*PI*a)/s - 1/(1 - 2*z)))
ok(e1 < 1e-14, "1. the constant: i e^{-pi i a}/(2 sqrt2 sin(pi(a - i gamma))) = 1/(1 - 2z)   (max error %.1e)" % e1)

# ---------------------------------------------------------------- 2
print("   X |d(a, X)| for X = 100, 200, 400, 800, and 2 pi |c_1|:")
worst = 0; lastdev = 0
for lab, af in (("1/X", lambda X: 1.0/X), ("3/X", lambda X: 3.0/X), ("0.01", lambda X: 0.01), ("0.03", lambda X: 0.03),
                ("0.05", lambda X: 0.05), ("0.08", lambda X: 0.08), ("0.10", lambda X: 0.10)):
    row = []
    for X in (100, 200, 400, 800):
        a = af(X); z, tI, tJ = parts(a, X); d = tJ - tI - 1/(1 - 2*z)
        row.append(X*abs(d)); lim = 6*PI/abs(1 - 2*z)**3
    worst = max(worst, max(row)); lastdev = max(lastdev, abs(row[-1]/lim - 1))
    print("     a = %-5s %s   %.2f" % (lab, "  ".join("%6.2f" % v for v in row), lim), flush=True)
ok(worst < 25 and lastdev < 0.12, "2. Theorem 294: X|i P e^{-pi i a}(J - I) - 1/(1 - 2z)| <= %.1f on the grid; at X = 800 within %.0f%% of 2 pi |c_1|" % (worst, 100*lastdev))

# ---------------------------------------------------------------- 3, 4, 5
def three_term(a, X):
    z, tI, tJ = parts(a, X); Pi = cmath.exp(logPi_of(a, X))
    if X % 2 == 0: F = Ssum(a, X, X//2); triv = 1/(1 - 2*z)
    else: F = Ssum(a, X, X); triv = (1 - 2*z**X)/(1 - 2*z)
    R = F - Pi - tI - triv
    W = complex(Wof(a)); kap = X*Vol(a)/(2*PI)
    bound = 1.0/X + abs(W)*math.exp(-2*kap) + math.exp(-kap)/X**0.5
    TJ = math.exp(-kap)*abs((1 + 2*W)/(1 + W))**0.5/(2*X**0.5*math.sin(PI*a))
    m = 1.0 if X % 2 == 0 else abs(1 - 2*z**X)
    return X*R/Pi, abs(F/Pi - 1), bound, TJ, abs(tI/Pi), abs(triv/Pi), 22*m/abs(Pi) + 40.0/X
for par, name, num in ((0, "even X: F", 3), (1, "odd X: S_X", 4)):
    print("   %s;  a | X | X R/Pi | K(a) | |F/Pi - 1| | decaying term/Pi | trivial term/Pi" % name)
    worst34 = 0; dev = 0; rat = 0; ratJ = 0
    pts = [("u=%+d" % u, (lambda X, u=u: (math.log(X)/(2*math.log(PHI)) + u)/X)) for u in (-1, 0, 1, 3)] + [("0.03", lambda X: 0.03), ("0.08", lambda X: 0.08)]
    for lab, af in pts:
        for X0 in (200, 400, 800):
            X = X0 + par; a = af(X); xr, rel, bound, TJ, dI, dT, tol = three_term(a, X); k = K(a)
            worst34 = max(worst34, abs(xr - k)/tol); rat = max(rat, rel/bound); ratJ = max(ratJ, TJ/bound)
            if X0 == 800: dev = max(dev, abs(xr - k))
            print("     %-5s %4d  %+.3f%+.3fi  %+.3f%+.3fi  %.2e  %.2e  %.2e" % (lab, X, xr.real, xr.imag, k.real, k.imag, rel, dI, dT), flush=True)
    ok(worst34 < 1, "%d. Theorem 295, %s: |X R/Pi - K(a)| is at most %.2f of the tolerance 22 m/|Pi| + 40/X on the 18 points; at X = 800 it is <= %.3f" % (num, name, worst34, dev))
    if par == 0: r5 = [rat, ratJ]
    else: r5 += [rat, ratJ]
ok(max(r5[0], r5[2]) < 3, "5. Corollary 129: |F/Pi - 1|/(1/X + |W|e^{-2 kappa} + X^{-1/2}e^{-kappa}) <= %.2f (even), %.2f (odd); T_J of v252 is up to %.0f times this bound on these points" % (r5[0], r5[2], max(r5[1], r5[3])))

# ---------------------------------------------------------------- 6
print("   Observation M108: X|v - c_0| and 2 pi |c_1|, v = i P e^{-pi i a} J(a/b), X = 100, 200:")
dev6 = 0
for a in (0.2, 0.35, 0.5, 0.65, 0.8, 0.95):
    z = cmath.exp(2j*PI*a); c0 = 1/(1 - 2*z); lim = 6*PI/abs(1 - 2*z)**3; row = []
    for X in (100, 200):
        v = 1j*P_of(X)*cmath.exp(-1j*PI*a)*cmath.exp(logJ(a, X)); row.append(X*abs(v - c0))
    dev6 = max(dev6, abs(row[-1]/lim - 1))
    print("     a = %.2f  %.3f  %.3f   %.3f" % (a, row[0], row[1], lim), flush=True)
ok(dev6 < 0.2, "6. Observation M108 (not proved): for a = 0.2 ... 0.95, X|i P e^{-pi i a} J - 1/(1 - 2z)| is within %.0f%% of 2 pi |c_1| at X = 200" % (100*dev6))
print("%d of %d checks passed in %.0f s" % (N_OK, N_ALL, time.time() - T0))
