"""Addendum v255 (Claude Opus 5.5, 21 Dec 2026): the uniform volume rule at odd X (Theorem 284), numerically.

The proof of Theorem 284 does not use this script. Checks:
 1. The two exact decompositions (the first by direct quadrature of I((a-1)/b): for a < 0.15 only at X = 51 (at X = 101 the error there is already 3e-5),
    where the -45 degree line through w_0 still serves as a contour) of S_X (Theorem 282 times 1 - 2z^X, with and without Lemma P344):
      S_X = Pi(1 + rho_1) + E_0 + E_J',  S_X = Pi(1 + rho_+) + 2 E_0 + E_J'.
 2. The relative errors of the three state integrals, X|rho_1| on [0.15, 1), X|rho_+| on (0, 0.15], and
    X|rho_2| = X | |E_0|/(|Pi| T_dec) - 1 | (rho_2 real, as in the addendum) on (0, 1), at odd X: bounded.
 3. The sharpened kernel bound |E_J'| <= |1 - 2z^X| T_J |Pi|, and the bound of Theorem 284 (1):
    X(|S_X/Pi - 1| - |1 - 2z^X| T_J - m T_dec |1 + rho_2|) bounded, m = 2 on (0, 0.15], m = 1 on [0.15, 1).
 4. The leading correction: X(S_X/Pi - 1) -> K(a) (Theorem 284 (2)), and X(X(S_X/Pi - 1) - K(a)) bounded.
 5. The boundary layer a = c/X (Observation M103): S_X/Pi - 1, 2E_0/Pi, E_J'/Pi at odd X, and F/Pi - 1 at even X.
State integrals from psi_star/v254/faddeev.py (own Faddeev function, each integral on the -45 degree line
through its saddle); S_X and F in python-flint ball arithmetic.
"""
import sys, os, time, math, cmath, warnings
warnings.filterwarnings("ignore")
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'v254'))
from faddeev import P_of, logI, logJ, saddles
from flint import acb, arb, ctx
from scipy.special import spence
T0 = time.time(); N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
PI = math.pi
def Wof(a):
    s = cmath.sqrt(1 + 4*cmath.exp(-2j*PI*a)); W1 = (-1 + s)/2; W2 = (-1 - s)/2
    return W1 if W1.imag > 0 else W2
def Vw0(a):
    W = Wof(a); w0 = cmath.log(W)
    return W, -w0*w0/2 - 2j*PI*(a - 1)*w0 + complex(spence(1 + cmath.exp(w0)))
def logPi(a, X):
    W, V = Vw0(a); t = -2j*PI/X
    return cmath.log(1 + W) + 0.5*cmath.log(W) + 0.5*cmath.log(PI/(t*(1 + 2*W))) + (V + PI**2/12)/t
def TJ_Tdec(a, X):
    W, V = Vw0(a); kappa = X*(-V.imag)/(2*PI)
    TJ = math.exp(-kappa)*abs((1 + 2*W)/(1 + W))**0.5/(2*X**0.5*math.sin(PI*a))
    return TJ, abs(W)*math.exp(-2*kappa)
def K(a):
    W = Wof(a); return -PI*1j*(W + 1)*(20*W*W + 9*W + 2)/(6*(2*W + 1)**3)
def logS(a, X, nmax=None):           # sum_{n < nmax} z^n zeta^{n(n+1)/2} (-zeta; zeta)_n, zeta = e^{2 pi i/X}
    nmax = X if nmax is None else nmax
    ctx.prec = int(0.6*X) + 300
    I = acb(0, 1); q = (2*arb.pi()*I/X).exp(); z = (2*arb.pi()*I*arb(a)).exp()
    s = acb(0); p = acb(1); zn = acb(1); qt = acb(1); qn = acb(1)
    for n in range(nmax):
        s += zn*qt*p; qn *= q; p *= 1 + qn; zn *= z; qt *= qn
    assert float(s.rad()) < 1e-12*float(abs(s).mid())
    return complex(s.log())
def parts(a, X):
    """rho_1, rho_+, E_0/Pi, E_J'/Pi, S_X/Pi - 1 at odd X."""
    w0, w1, wp = saddles(a); zX = cmath.exp(2j*PI*a*X); lP = logPi(a, X)
    pre = 1j*P_of(X)*cmath.exp(-1j*PI*a)
    # I((a-1)/b) by quadrature only where the -45 degree line through w_0 is a usable contour (cf. psi_star/v252/check_v252_part2.py)
    r1 = -pre*cmath.exp(logI(a - 1, X, w0) - lP) - 1 if (a >= 0.15 or X <= 51) else None
    rp = -pre*zX*cmath.exp(logI(a + 1, X, wp) - lP) - 1 if a <= 0.15 else None   # Case A region only (saddles() gives w_+ only there)
    E0 = pre*zX*cmath.exp(logI(a, X, w1) - lP)
    EJ = pre*(1 - 2*zX)*cmath.exp(logJ(a, X) - lP)
    return r1, rp, E0, EJ, cmath.exp(logS(a, X) - lP) - 1

# ---------------------------------------------------------------- 1, 2, 3 on a grid
grid_a = [0.3/101, 0.01, 0.03, 0.08, 0.15, 0.25, 0.4, 0.5, 0.6, 0.75, 0.85, 0.92, 0.97]
grid_X = [51, 101, 201, 401]
dec1 = dec2 = 0; m1 = mp = m2 = 0; kb = 0; bnd = 0; rows = []
for X in grid_X:
    for a in grid_a:
        r1, rp, E0, EJ, r = parts(a, X); TJ, Td = TJ_Tdec(a, X); zX = cmath.exp(2j*PI*a*X)
        if r1 is not None: dec1 = max(dec1, abs(r - (r1 + E0 + EJ)))
        if rp is not None: dec2 = max(dec2, abs(r - (rp + 2*E0 + EJ)))
        if a >= 0.15: m1 = max(m1, X*abs(r1))
        if a <= 0.15: mp = max(mp, X*abs(rp))
        m2 = max(m2, X*abs(abs(E0)/Td - 1))
        kb = max(kb, abs(EJ)/(abs(1 - 2*zX)*TJ))
        m = 2 if a <= 0.15 else 1
        bnd = max(bnd, X*(abs(r) - abs(1 - 2*zX)*TJ - m*abs(E0)))
        rows.append((X, a, X*abs(r1) if r1 is not None else float('nan'), X*abs(rp) if rp is not None else float('nan'), abs(E0)/Td, abs(EJ)/(abs(1 - 2*zX)*TJ), abs(r)))
print("   X     a        X|rho_1|  X|rho_+|  |E_0|/(|Pi|T_dec)  |E_J'|/(|1-2z^X|T_J|Pi|)  |S_X/Pi - 1|")
for X, a, x1, xp, e0, ej, rr in rows:
    print("  %4d  %.5f  %8.3f  %8.3f  %10.4f  %16.4f  %14.3e" % (X, a, x1, xp, e0, ej, rr))
ok(dec1 < 1e-6 and dec2 < 1e-6, "1. S_X = Pi(1 + rho_1) + E_0 + E_J' (all a at X = 51, a >= 0.15 at X = 101 ... 401) = Pi(1 + rho_+) + 2E_0 + E_J' (a <= 0.15) at odd X = 51 ... 401, %d values of a (max err %.1e, %.1e)" % (len(grid_a), dec1, dec2))
ok(m1 < 3 and mp < 3 and m2 < 3, "2. odd X = 51 ... 401: max X|rho_1| on [0.15, 1) = %.3f, max X|rho_+| on (0, 0.15] = %.3f, max X| |E_0|/(|Pi| T_dec) - 1 | = %.3f" % (m1, mp, m2))
ok(kb <= 1 and bnd < 3, "3. |E_J'| <= |1 - 2z^X| T_J |Pi| (max ratio %.3f); X(|S_X/Pi - 1| - |1 - 2z^X| T_J - m|E_0/Pi|) <= %.3f (m = 2 on (0, 0.15], 1 on [0.15, 1))" % (kb, bnd))

# ---------------------------------------------------------------- 4: K(a)
d4 = 0; lines = []
for a in (0.1, 0.21, 0.5, 0.62, 0.9):
    v = []
    for X in (401, 1601):
        v.append(X*(cmath.exp(logS(a, X) - logPi(a, X)) - 1))
    lines.append("a = %.2f: K = %.5f%+.5fi; X(S/Pi - 1) = %.5f%+.5fi (X = 401), %.5f%+.5fi (X = 1601)" % (a, K(a).real, K(a).imag, v[0].real, v[0].imag, v[1].real, v[1].imag))
    d4 = max(d4, abs(v[1] - K(a))/abs(v[0] - K(a)))
print("   " + "\n   ".join(lines))
ok(d4 < 0.4, "4. X(S_X/Pi - 1) -> K(a) at odd X: the distance falls by a factor <= %.2f from X = 401 to 1601 (O(1/X): 0.25)" % d4)

# ---------------------------------------------------------------- 5: boundary layer a = c/X
print("   boundary layer a = c/X:  odd X: |S_X/Pi - 1|, |2E_0/Pi|, |E_J'/Pi|;  even X+1: |F/Pi - 1|")
lay = {}
for c in (0.3, 1.0, 3.0):
    for X in (101, 201, 401):
        r1, rp, E0, EJ, r = parts(c/X, X)
        Xe = X + 1; re = cmath.exp(logS(c/Xe, Xe, Xe//2) - logPi(c/Xe, Xe)) - 1
        lay[(c, X)] = (abs(r), abs(2*E0), abs(EJ), abs(re))
        print("   c = %.1f  X = %4d:  %.4f  %.4f  %.4f   |  X = %4d: %.4f" % (c, X, abs(r), abs(2*E0), abs(EJ), Xe, abs(re)))
good5 = all(abs(lay[(c, 401)][1] - lay[(c, 201)][1]) < 0.01 for c in (0.3, 1.0, 3.0)) and lay[(1.0, 401)][0] > 0.3
ok(good5, "5. at a = c/X the term 2E_0/Pi tends to a nonzero limit (c = 0.3, 1, 3: %.3f, %.3f, %.3f at X = 401) and S_X/Pi - 1 stays of order one (Observation M103)" % tuple(lay[(c, 401)][1] for c in (0.3, 1.0, 3.0)))
print("\n%d of %d checks passed in %.1f s" % (N_OK, N_ALL, time.time() - T0))
