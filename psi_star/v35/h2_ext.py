"""Addendum v35: the formula for FF(z, y; q) on lines that do not pass through 0; the inverse of the matrix of state integrals.
   Point P = (a, c0, x), kappa = c0 + x/2, y = -q^(1/2) e^(2 pi i kappa);  the tables give kappa.
   (a) Theorem Y':  nu [ J_k - wt I((a1-1)/b) FF(-T, wt p; p^2) + wt p T I(a1/b) FF(-p^2 T, wt p; p^2) ] = sum_{n >= k} z^n q^(n(n+1)/2) (y;q)_n,
       J_k the kernel integral over a line between the kernel poles s_(k-1) and s_k (and above the poles of 1/Phi_b);  k = 0 is Theorem Y.
       A line exists iff  kappa + k x  is outside the sector  -(x+1)/2 + cone(i b, -1, -x).
   (b) Theorem 26 (S) with the shifted lines, the frame under the lattice shift,  J(Q+) = Lambda_lat J(Q) A_lat  (all rows),
       the scalar identity  delta_y(Q) conj delta_y(Q') / (2 k(Q) conj k(Q')) = 1/(1 - q/y),  and
       Theorem 27:  conj W(Q') W(Q) A_lat(Q) = 1,   Q' = rho S~ Q,   W = R S_y.
   (c) kappa = 0 (y = -q^(1/2), the fixed point of S) in double precision: Fourier modes of the first row of S_y on circles in x around real points.
Usage: python3 h2_ext.py [a b c]"""
import sys, time
from mpmath import mp, mpf, mpc, nstr, qp, matrix, conj
from geny import *
from lines import *
parts = sys.argv[1:] or ["a", "b", "c"]
half = mpf(1)/2


def tail(P, k):
    z, y, q = P.z, P.y, P.q
    if k >= 0: return FF(z, y, q) - sum(z**n*q**(n*(n + 1)//2)*qp(y, q, n) for n in range(k))
    return FF(z, y, q) + sum(z**n*q**(n*(n + 1)//2)/qp(y*q**n, q, -n) for n in range(k, 0))

def rhs(P, k):
    b = P.b; a1 = P.a1; p = P.p; wt = P.wt; T = P.T
    line = choose(P, k); d = line[0]
    return P.nu()*(Jk(P, a1/b, k, line) - wt*Ifree(P, (a1 - 1)/b, d)*FF(-T, wt*p, p*p) + wt*p*T*Ifree(P, a1/b, d)*FF(-p*p*T, wt*p, p*p)), line

def Alat(Q):
    z, q, y = Q.z, Q.q, Q.y; r = q/y - 1
    return matrix([[1, q/y, (q/y)**2], [0, -r, -r*q/y], [0, r*z*q, r*(z*q*q/y - 1)]])

def Lamlat(Q):
    r = Q.q/Q.y - 1
    return matrix([[1, 0, 0], [0, 0, -1/r], [0, -1/r, 0]])

def cj(M): return matrix([[conj(M[i, j]) for j in range(M.cols)] for i in range(M.rows)])

if "a" in parts:
    mp.dps = 20
    print("(a) Theorem Y': |sum_{n >= k} z^n q^(n(n+1)/2) (y;q)_n - nu [J_k - ...]|   (20 digits; the line is  i e^(-i delta) h0 + e^(-i delta) R)")
    x1 = mpc("0.3", "0.2"); x2 = mpc("0.7", "0.5"); x3 = mpc("0.5", "0.4"); x4 = mpc("-0.3", "0.7")
    tests = [(x1, mpf("0.25"), mpf(0), 0, "y = -q^(1/2)"), (x2, mpc("0.3", "0.1"), mpf(0), 0, "y = -q^(1/2)"), (x4, mpf("0.4"), mpf(0), 0, "y = -q^(1/2), Re x < 0"),
             (x1, mpf("0.25"), 2*x1, 0, "y = -q^(5/2)"), (x1, mpf("0.25"), -x1/4, 0, "y = -q^(1/4)"), (x2, mpf("0.3"), half, 0, "y = q^(1/2)"),
             (x1, mpf("0.25"), x1/2, 1, "y = -q"), (x1, mpf("0.25"), x1/2, 3, "y = -q"), (x1, mpf("0.25"), x1/2, -1, "y = -q"),
             (x3, mpf("0.6"), mpc("-1.2", "0.3"), 0, ""), (x3, mpf("0.6"), mpc("-1.2", "0.3"), 1, ""), (x3, mpf("0.6"), mpc("-1.2", "0.3"), 2, ""),
             (x3, mpf("0.6"), mpc("-1.2", "0.3"), 3, "")]
    for x, a, kap, k, note in tests:
        P = Pt(a, kap - x/2, x); t0 = time.time()
        head = f"   x = {nstr(x, 3)}, a = {nstr(a, 3)}, kappa = {nstr(kap, 4)} {note}, k = {k}: in the sector: {'yes' if in_sector(P, k) else 'no'};"
        if in_sector(P, k):
            try: choose(P, k); print(head, " A LINE WAS FOUND")
            except AssertionError: print(head, " no admissible line (as predicted)")
            continue
        r, line = rhs(P, k); l = tail(P, k)
        print(head, f" delta = {nstr(line[0], 2)}, h0 = {nstr(line[1], 3)}, distance to the poles {nstr(line[2], 2)};  sum = {nstr(l, 10)},  difference {nstr(abs(l - r), 3)}   ({time.time() - t0:.0f} s)")

if "b" in parts:
    mp.dps = 20
    print("(b) Theorem 26 (S): max|K J(S.Q) W(Q) - Delta_y(Q) J(Q)|;  lattice shift: max|J(Q+) - Lambda_lat J(Q) A_lat|;  scalar: |delta_y(Q) conj delta_y(Q')/(2 k(Q) conj k(Q')) - 1/(1 - q/y)|;")
    print("    Theorem 27: max|conj W(Q') W(Q) A_lat(Q) - 1|,  Q' = rho S~ Q")
    x1 = mpc("0.3", "0.2"); x2 = mpc("0.8", "0.6"); x3 = mpc("0.5", "0.4"); x4 = mpc("-0.3", "0.7")
    one = matrix([[1, 0, 0], [0, 1, 0], [0, 0, 1]])
    for x, a, kap, note in ((x1, mpf("0.25"), mpf(0), "y = -q^(1/2)"), (x1, mpf("0.25"), x1/2, "y = -q"), (x2, mpc("0.4", "0.1"), x2/2, "y = -q"), (x4, mpf("0.4"), x4/2, "y = -q, Re x < 0"),
                            (x3, mpc("0.6", "-0.1"), mpc("0.2", "0.3"), ""), (x2, mpf("0.3"), half, "y = q^(1/2)")):
        t0 = time.time(); c0 = kap - x/2
        Q = Pt(a, c0, x); SQ = Q.image(); W = Rmat(Q)*Smat2(Q)
        e26 = mnorm(Kmat(Q)*frame(SQ)*W - Deltay(Q)*frame(Q))
        Qp = Pt(a + x - 1, c0 - x, x)
        elat = mnorm(frame(Qp) - Lamlat(Q)*frame(Q)*Alat(Q))
        Qr = Pt(-conj((a - half)/x + half), -conj((c0 + half)/x - half), 1/conj(x))
        sc = Deltay(Q)[1, 1]*conj(Deltay(Qr)[1, 1])/(2*Kmat(Q)[1, 1]*conj(Kmat(Qr)[1, 1])) - 1/(1 - Q.q/Q.y)
        head = f"   x = {nstr(x, 3)}, a = {nstr(a, 3)}, kappa = {nstr(kap, 4)} {note}: {nstr(e26, 3)};  {nstr(elat, 3)};  {nstr(abs(sc), 3)};"
        if in_sector(Qr): print(head, " Q' has no admissible line"); continue
        Wc = cj(Rmat(Qr)*Smat2(Qr))
        print(head, f" {nstr(mnorm(Wc*W*Alat(Q) - one), 3)}  (max entries of W, conj W(Q'): {nstr(mnorm(W), 3)}, {nstr(mnorm(Wc), 3)};  kappa(Q') = {nstr(Qr.c0 + Qr.x/2, 4)})   ({time.time() - t0:.0f} s)")

if "c" in parts:
    import numpy as np
    from fad import logPhi_np
    a = 0.3
    def row(x, delta=0.4, R=9.0, h=0.02):
        """(nu(a) J(a1/b; wt), nu(a+x) J((a1+x)/b; wt)) at kappa = 0, on the line of height h0 = half the lower end of the window"""
        b = np.sqrt(complex(x)); c0 = -x/2; wt = np.exp(2j*np.pi*c0/x); e = np.exp(-1j*delta)
        ht = lambda s: (s*np.exp(1j*delta)).imag
        h0 = max(ht(-1j*b), ht(-1j*(b + 1/b)/2))/2
        y = 1j*e*h0 + np.arange(-R, R + h/2, h)*e
        lp = np.array([logPhi_np(2*np.pi*b*yy, x) for yy in y])
        base = np.exp(-1j*np.pi*y*y - lp)/(1.0 + np.exp(2*np.pi*y/b)/wt)
        def Jv(v): return np.sum(base*np.exp(2*np.pi*v*y))*h*e
        def nu(aa): return 1j*np.exp(logPhi_np(0j, x))*np.exp(-1j*np.pi*aa + 1j*np.pi*c0*c0/x - 2j*np.pi*aa*c0/x)/(b*np.exp(2j*np.pi*x/8))
        return np.array([nu(a)*Jv((a - c0)/b), nu(a + x)*Jv((a + x - c0)/b)])
    print("(c) kappa = 0 (y = -q^(1/2)), a = 0.3: the first row of S_y in double precision")
    mp.dps = 20
    for x in (0.5 + 0.15j, 0.35 + 0.05j):
        P = Pt(mpf(a), -mpc(x)/2, mpc(x)); line = choose(P, 0)
        ref = [complex(P.nu(aa)*Jk(P, (aa - P.c0)/P.b, 0, line)) for aa in (P.a, P.a + P.x)]
        print(f"   x = {x}: against the 20-digit quadrature: {np.abs(row(x) - np.array(ref)).max():.1e}")
    for x0, r, n in ((0.5, 0.15, 32), (1.0, 0.25, 32)):
        th = 2*np.pi*np.arange(n)/n
        vals = np.array([row(x0 + r*np.exp(1j*t)) for t in th])
        neg = [np.abs((vals*np.exp(1j*k*th)[:, None]).mean(axis=0)).max() for k in (1, 2, 3)]
        pos = [np.abs((vals*np.exp(-1j*k*th)[:, None]).mean(axis=0)).max() for k in (0, 1, 2)]
        print(f"   circle |x - {x0}| = {r}, {n} points: |mean - value at the centre| = {np.abs(vals.mean(axis=0) - row(x0)).max():.1e};  negative Fourier modes: " + ", ".join(f"{v:.1e}" for v in neg) + ";  modes 0, 1, 2: " + ", ".join(f"{v:.2g}" for v in pos))
