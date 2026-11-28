"""Addendum v37, Theorem 29: the cocycle of SL_2(Z) on the frame J(P) with two Jacobi variables.
   (a) (i) for Im x > 0:   max|J(g^.P) - Lambda J(P) Omega|,   Omega = W(P_1)^-1 ... W(P_k)^-1 along the word of g   (20 digits).
       The table gives the moduli xi_j of the points P_j and the type of the end point (kappa of g^.P modulo the lattice).
   (b) (ii) in double precision: Omega on a circle in x around a real point of the domain C x + D > 0:
       against the 20-digit value at a point of the upper half-plane, and the negative Fourier modes.
   (c) y = -q, g = gamma = (1 0; 2 1): Omega of this addendum against Omega_gamma of v30-v32 (computed from the frames):
       Omega_gamma^-1 Omega = M, the rational matrix of the lattice shift (z', y') -> (z' q', y'/q'^2).
Usage: python3 k1_cocycle.py [a b c]"""
import sys, time
from mpmath import mp, mpf, mpc, nstr, matrix, exp, pi, sqrt
from cocy2 import *
from geny import Pt, frame, mnorm, FF
parts = sys.argv[1:] or ["a", "b", "c"]
half = mpf(1)/2
one = matrix([[1, 0, 0], [0, 1, 0], [0, 0, 1]])


def kind(Q):
    """kappa of Q written as t x + s; returns (t mod 1, s mod 1) when both are real"""
    kap = Q.c0 + Q.x/2
    t = kap.imag/Q.x.imag; s = (kap - t*Q.x).real
    return nstr(t % 1, 4), nstr(s % 1, 4)

if "a" in parts:
    mp.dps = 20
    print("(a) Theorem 29 (i), 20 digits")
    x1 = mpc("0.3", "0.6"); x2 = mpc("-0.2", "0.7"); x3 = mpc("0.45", "0.9")
    tests = [((1, 0, 2, 1), x1, mpc("0.3", "0.05"), x1/2, "y = -q"),
             ((2, 1, 3, 2), x1, mpc("0.3", "0.05"), x1/2, "y = -q"),
             ((1, 0, 3, 1), x1, mpf("0.4"), mpc("0.2", "0.1"), "generic"),
             ((0, -1, 1, 0), x2, mpf("0.3"), mpf(0), "y = -q^(1/2)"),
             ((1, -1, 1, 0), x2, mpc("0.2", "-0.1"), x2/2, "y = -q"),
             ((3, 1, 5, 2), x3, mpf("0.35"), x3/2, "y = -q"),
             ((2, -1, 5, -2), x3, mpf("0.35"), mpf(0), "y = -q^(1/2)"),
             ((3, 2, 4, 3), x1, mpc("0.25", "0.05"), mpc("-0.15", "0.25"), "generic"),
             ((1, 1, 2, 3), x3, mpf("0.3"), half, "y = q^(1/2)")]
    for g, x, a, kap, note in tests:
        t0 = time.time(); P = Pt(a, kap - x/2, x)
        Om, Lam, Q, pts, ns = cocycle(P, g)
        err = mnorm(frame(Q) - Lam*frame(P)*Om)
        print(f"   g = {g}, word {ns}, x = {nstr(x, 3)}, a = {nstr(a, 3)}, {note}: moduli " + ", ".join(nstr(p.x, 3) for p in pts)
              + f"; strips {[strip(p) for p in pts]}; end point kappa = t x' + s with (t, s) mod 1 = {kind(Q)};  {nstr(err, 3)}   (max|Omega| {nstr(mnorm(Om), 3)}, {time.time() - t0:.0f} s)")

if "b" in parts:
    import numpy as np
    from wnp import Omega_np
    mp.dps = 20
    tonp = lambda M: np.array([[complex(M[i, j]) for j in range(3)] for i in range(3)])
    print("(b) Theorem 29 (ii): Omega in double precision on circles around real points; all numbers relative to max|Omega| on the circle")
    for g, a, kapf, note, x0, r, n in (((1, 0, 2, 1), 0.3, lambda x: x/2, "y = -q", -0.15, 0.12, 48),
                                       ((2, 1, 3, 2), 0.3, lambda x: x/2, "y = -q", -0.3, 0.1, 32),
                                       ((2, -1, 5, -2), 0.35, lambda x: 0.0, "y = -q^(1/2)", 0.8, 0.1, 32),
                                       ((1, 0, 3, 1), 0.4, lambda x: 0.2 + 0.1j, "kappa = 0.2 + 0.1i", 0.2, 0.05, 32)):
        ns = word(g); A, B, C, D = g
        th = 2*np.pi*(np.arange(n) + 0.5)/n; xs = x0 + r*np.exp(1j*th)
        vals = np.array([Omega_np(a, kapf(x) - x/2, x, ns) for x in xs]); big = np.abs(vals).max()
        xr = x0 + 3j*r                                                   # a point of the upper half-plane, for the comparison with 20 digits
        P = Pt(mpc(a), mpc(kapf(xr) - xr/2), mpc(xr)); ref = tonp(cocycle(P, g)[0]); dbl = Omega_np(a, kapf(xr) - xr/2, xr, ns)
        neg = [np.abs((vals*np.exp(1j*k*th)[:, None, None]).mean(axis=0)).max()/big for k in (1, 2, 3)]
        cen = Omega_np(a, kapf(x0) - x0/2, x0, ns)
        print(f"   g = {g}, {note}, a = {a}: circle |x - ({x0})| = {r} (the domain is x > {-D/C:.4g}), {n} points, max|Omega| = {big:.3g}: double precision against 20 digits at x = {xr:.3g}: {np.abs(dbl - ref).max()/np.abs(ref).max():.1e};"
              f"  |mean - value at the centre| {np.abs(vals.mean(axis=0) - cen).max()/big:.1e};  negative Fourier modes " + ", ".join(f"{v:.1e}" for v in neg))
    print("    g = (1, 0, 2, 1), y = -q, a = 0.3: at x = -1/4 the modulus of P_2 is 2/3 and nu(P_2) has a pole; |det Omega| at x = -1/4 + eps:")
    ns = word((1, 0, 2, 1))
    print("    " + ";  ".join(f"eps = {e}: {abs(np.linalg.det(Omega_np(0.3, 0.0, -0.25 + e, ns))):.3e}" for e in (0.04, 0.02, 0.01, 0.005)))

if "c" in parts:
    mp.dps = 20
    print("(c) y = -q, g = (1 0; 2 1): max|Omega_gamma^-1 Omega - M|, Omega_gamma = J(P)^-1 diag(1, 1/lambda, -1/lambda) J(P') from the frames (v30, Theorem 21)")
    def Ay(z, y, q): return matrix([[1, 0, 1/(z*q*y)], [0, 0, -1/(z*q*y)], [0, 1, 1/y]])
    def Alat(z, y, q):
        r = q/y - 1
        return matrix([[1, q/y, (q/y)**2], [0, -r, -r*q/y], [0, r*z*q, r*(z*q*q/y - 1)]])
    for x, a in ((mpc("0.3", "0.6"), mpc("0.3", "0.05")), (mpc("-0.2", "0.5"), mpf("0.4"))):
        P = Pt(a, mpf(0), x); xp = x/(1 + 2*x); ap = a/(1 + 2*x); Pp = Pt(ap, mpf(0), xp)
        lam = exp(I*pi/12 - 5*I*pi*x*xp/6 - I*pi*(a - ap) - I*pi*a*ap)/sqrt(1 + 2*x)
        Og = frame(P)**-1*matrix([[1, 0, 0], [0, 1/lam, 0], [0, 0, -1/lam]])*frame(Pp)
        Om, Lam, Q, pts, ns = cocycle(P, (1, 0, 2, 1))
        z, q = Pp.z, Pp.q; y = -q
        M = Ay(z/q, y, q)**-1*Alat(z/q, y, q)*Alat(z, y/q, q)
        row = matrix([[1, FF(z*q, -1/q, q), FF(z*q*q, -1/q, q)]]) - matrix([[1, FF(z, y, q), FF(z*q, y, q)]])*M
        print(f"   x = {nstr(x, 3)}, a = {nstr(a, 3)}: end point (z, y) = (z' q', -1/q') to {nstr(max(abs(Q.z - z*q), abs(Q.y + 1/q)), 2)};  first-row law of M {nstr(mnorm(row), 3)};  max|Omega_gamma^-1 Omega - M| = {nstr(mnorm(Og**-1*Om - M), 3)}   (max|M| {nstr(mnorm(M), 3)})")
