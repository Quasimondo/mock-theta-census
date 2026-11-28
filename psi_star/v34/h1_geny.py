"""Addendum v34: FF(z, y; q) = sum_n z^n q^(n(n+1)/2) (y;q)_n with a free second argument y.
   (a) Theorem Y:   FF(z,y;q) = nu [ J(a1/b; wt) - wt I((a1-1)/b) FF(-T, wt p; p^2) + wt p T I(a1/b) FF(-p^2 T, wt p; p^2) ]
   (b) Theorem 26:  K J(S.P) R S_y(P) = Delta_y(P) J(P)   (one frame function J at P and at the dual point S.P)
   (c) T-law J(a, c0; x+1) = C_T J(a, c0; x);  the lattice shift (z, y) -> (zq, y/q):  first row of J(Q+) = first row of J(Q) A_lat
   (d) Proposition I:  conj W(rho S~ Q) W(Q) A_lat(Q) = 1,  W = R S_y   (the inverse of the state-integral matrix)
   (e) continuation in x for c0 != 0: Fourier modes of the first row of S_y on a circle around a real point (numpy)
Usage: python3 h1_geny.py [a b c d e]"""
import sys
from mpmath import mp, mpf, mpc, nstr, matrix, exp, pi
from geny import *
parts = sys.argv[1:] or ["a", "b", "c", "d", "e"]
half = mpf(1)/2

def Alat(Q):
    z, q, y = Q.z, Q.q, Q.y; r = q/y - 1
    return matrix([[1, q/y, 1 + r*(1 + q/y)], [0, -r, -r*q/y], [0, r*z*q, r*(z*q*q/y - 1)]])

if "a" in parts:
    mp.dps = 25
    print("(a) Theorem Y: |FF(z,y;q) - right side|   (25 digits)")
    tests = [(mpc("0.3", "0.2"), mpf(1)/4, mpf(0), "y = -q (v18)"),
             (mpc("0.3", "0.2"), mpf(1)/4, mpc("0.05", "0.02"), ""),
             (mpc("0.45", "0.3"), mpc("0.3", "0.1"), mpc("-0.08", "0.03"), ""),
             (mpc("0.6", "0.4"), mpf("0.8"), mpf("0.15"), ""),
             (mpc("-0.3", "0.7"), mpf("0.4"), mpc("0.1", "-0.1"), "Re x < 0"),
             (mpc("1.2", "0.5"), mpf("0.3"), half - mpc("1.2", "0.5")/2, "y = q^(1/2)")]
    for x, a, c0, note in tests:
        P = Pt(a, c0, x); S = P.S; b = P.b; a1 = P.a1; p = P.p; wt = P.wt; T = P.T
        lhs = FF(P.z, P.y, P.q)
        rhs = P.nu()*(Jw(S, a1/b, wt) - wt*S.Iu((a1 - 1)/b)*FF(-T, wt*p, p*p) + wt*p*T*S.Iu(a1/b)*FF(-p*p*T, wt*p, p*p))
        print(f"   x = {nstr(x, 4)}, a = {nstr(a, 4)}, c0 = {nstr(c0, 4)} {note}: FF = {nstr(lhs, 12)},  difference {nstr(abs(lhs - rhs), 3)}")

if "b" in parts:
    mp.dps = 25
    print("(b) Theorem 26: max|K J(S.P) R S_y(P) - Delta_y(P) J(P)|;  the dual point: Z = -T, Y = wt p")
    for x, a, c0 in ((mpc("0.3", "0.2"), mpf(1)/4, mpf(0)), (mpc("0.3", "0.2"), mpf(1)/4, mpc("0.05", "0.02")), (mpc("0.45", "0.3"), mpc("0.3", "0.1"), mpc("-0.08", "0.03")), (mpc("0.6", "0.4"), mpf("0.8"), mpf("0.15"))):
        P = Pt(a, c0, x); Q = P.image()
        lhs = Kmat(P)*frame(Q)*Rmat(P)*Smat(P); rhs = Deltay(P)*frame(P)
        print(f"   x = {nstr(x, 4)}, a = {nstr(a, 4)}, c0 = {nstr(c0, 4)}: {nstr(mnorm(lhs - rhs), 3)} (max entry {nstr(mnorm(rhs), 3)});  |Z + T| = {nstr(abs(Q.z + P.T), 3)}, |Y - wt p| = {nstr(abs(Q.y - P.wt*P.p), 3)}")

if "c" in parts:
    mp.dps = 25
    CT = matrix([[1, 0, 0], [0, (1 + I)/2, (1 - I)/2], [0, (1 - I)/2, (1 + I)/2]])
    print("(c) T-law: max|J(a, c0; x+1) - C_T J(a, c0; x)|;  lattice shift: |first row of J(Q+) - first row of J(Q) A_lat|;  S.S: (z, y) -> (1/z, q/y);  (S o T)^3: (z, y) -> (1/z, 1/y)")
    for x, a, c0 in ((mpc("0.3", "0.2"), mpf(1)/4, mpc("0.05", "0.02")), (mpc("-0.2", "0.6"), mpc("0.3", "0.1"), mpf("0.4"))):
        Q = Pt(a, c0, x); Qp = Pt(a + x - 1, c0 - x, x); J = frame(Q); Jp = frame(Qp); A = Alat(Q)
        row = [sum(J[0, k]*A[k, j] for k in range(3)) for j in range(3)]
        S2 = Q.image().image()
        P3 = Q
        for _ in range(3): P3 = Pt(P3.a, P3.c0, P3.x + 1).image()          # (S o T)^3
        print(f"   x = {nstr(x, 4)}, a = {nstr(a, 4)}, c0 = {nstr(c0, 4)}: {nstr(mnorm(frame(Pt(a, c0, x + 1)) - CT*J), 3)};  {nstr(max(abs(row[j] - Jp[0, j]) for j in range(3)), 3)};"
              f"  |z(S.S.P) - 1/z| = {nstr(abs(S2.z - 1/Q.z), 3)}, |y(S.S.P) - q/y| = {nstr(abs(S2.y - Q.q/Q.y), 3)};  (S o T)^3: |x' - x| = {nstr(abs(P3.x - Q.x), 3)}, |z' - 1/z| = {nstr(abs(P3.z - 1/Q.z), 3)}, |y' - 1/y| = {nstr(abs(P3.y - 1/Q.y)/abs(1/Q.y), 3)}")

if "d" in parts:
    mp.dps = 25
    print("(d) Proposition I: max|conj W(rho S~ Q) W(Q) A_lat(Q) - 1|,  W = R S_y,  S~ Q = ((a-1/2)/x + 1/2, (c0+1/2)/x - 1/2, -1/x),  rho(a, c0, x) = (-conj a, -conj c0, -conj x)")
    for x, a, t, s_ in ((mpc("0.5", "1.9"), mpf("0.3"), mpf("0.9"), mpf("-0.5")), (mpc("1.6", "1.2"), mpc("0.2", "0.1"), mpf("0.88"), mpf("-0.5")), (mpc("-0.4", "2.0"), mpf("0.7"), mpf("0.95"), mpf("-0.5"))):
        c0 = t*x + s_ - x/2                      # kappa = t x + s
        Q = Pt(a, c0, x); W = Rmat(Q)*Smat(Q)
        at = (a - half)/x + half; ct = (c0 + half)/x - half; xt = -1/x
        Pr = Pt(-at.conjugate(), -ct.conjugate(), -xt.conjugate())
        Wc = (Rmat(Pr)*Smat(Pr)).conjugate()
        U = Wc*W*Alat(Q)
        print(f"   x = {nstr(x, 4)}, a = {nstr(a, 4)}, kappa = {nstr(t, 3)} x + ({nstr(s_, 3)}): {nstr(mnorm(U - matrix([[1, 0, 0], [0, 1, 0], [0, 0, 1]])), 3)}   (max entries of W, W^c: {nstr(mnorm(W), 3)}, {nstr(mnorm(Wc), 3)};  margins {nstr(margin(Q, best_delta(Q)), 3)}, {nstr(margin(Pr, best_delta(Pr)), 3)})")

if "e" in parts:
    import numpy as np
    from npint import NP
    from fad import logPhi_np
    a, c0 = 0.3, 0.04 + 0.02j
    def row(x):
        N = NP(x); b = N.b; kap = c0 + x/2; wt = np.exp(2j*np.pi*c0/x)
        kern = 1.0/(1.0 + np.exp(2*np.pi*N.y/b)/wt)
        def Jv(v): return np.sum(N.base*kern*np.exp(2*np.pi*v*N.y))*N.h*N.e
        def nu(aa): return 1j*np.exp(logPhi_np(2j*np.pi*kap, x))*np.exp(-1j*np.pi*aa + 1j*np.pi*c0*c0/x - 2j*np.pi*aa*c0/x)/(b*np.exp(2j*np.pi*x/8))
        return np.array([nu(a)*Jv((a - c0)/b), nu(a + x)*Jv((a + x - c0)/b)])
    def row_theta(x, t=0.8):
        global c0
        keep = c0; c0 = (t - 0.5)*x
        try: return row(x)
        finally: c0 = keep
    print("(e) c0 = 0.04 + 0.02i, a = 0.3: the first row (Jc(a), Jc(a+x)) of S_y in double precision")
    mp.dps = 20
    for x in (0.5 + 0.15j, 0.35 + 0.05j):
        P = Pt(mpf(a), mpc(c0), mpc(x)); S = P.S
        ref = [complex(P.nu(aa)*Jw(S, (aa - P.c0)/P.b, P.wt)) for aa in (P.a, P.a + P.x)]
        print(f"   x = {x}: against the 20-digit quadrature: {np.abs(row(x) - np.array(ref)).max():.1e}")
    for x0, r, n in ((0.5, 0.15, 32), (1.0, 0.25, 32)):
        th = 2*np.pi*np.arange(n)/n
        vals = np.array([row(x0 + r*np.exp(1j*t)) for t in th])
        neg = [np.abs((vals*np.exp(1j*k*th)[:, None]).mean(axis=0)).max() for k in (1, 2, 3)]
        pos = [np.abs((vals*np.exp(-1j*k*th)[:, None]).mean(axis=0)).max() for k in (0, 1, 2)]
        print(f"   circle |x - {x0}| = {r}, {n} points: |mean - value at the centre| = {np.abs(vals.mean(axis=0) - row(x0)).max():.1e};  negative Fourier modes: " + ", ".join(f"{v:.1e}" for v in neg) + ";  modes 0, 1, 2: " + ", ".join(f"{v:.2g}" for v in pos))

    print("    y = -q^theta with theta = 1.3 fixed (c0 = 0.3 x), a = 0.3:")
    for x0, r, n in ((0.5, 0.3, 48), (0.25, 0.15, 48)):
        th = 2*np.pi*np.arange(n)/n
        vals = np.array([row_theta(x0 + r*np.exp(1j*t)) for t in th])
        neg = [np.abs((vals*np.exp(1j*k*th)[:, None]).mean(axis=0)).max() for k in (1, 2, 3)]
        print(f"   circle |x - {x0}| = {r}, {n} points: |mean - value at the centre| = {np.abs(vals.mean(axis=0) - row_theta(x0)).max():.1e};  negative Fourier modes: " + ", ".join(f"{v:.1e}" for v in neg))
