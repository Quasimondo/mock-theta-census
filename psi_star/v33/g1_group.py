"""Addendum v33: the cocycle on all of Gamma_0(2), the natural boundary, and the Taylor series at x = 0.
   (a) Theorem 24, Im x > 0: Omega_g along the Euclid word (state integrals) against J^-1 Lambda_g^-1 J(g.), six elements g
   (b) Theorem 24 at real points of the domain cx + d > 0: the value by the formula, approached by the series from above; a circle around a real point
   (c) Theorem 25: the two monodromy traces of the block of S at x = +h/k (equal) and at x = -h/k (one constant in a, the other not)
   (d) Proposition T: the trivial asymptotic series of F and the Taylor series of Omega_gamma at x = 0, orders 0 to 5
   (e) the left factors Lambda around the relation E2^4 = 1 and for E2^2 = -1 (30 digits); Euclid word against a word in T, gamma, -1
Usage: python3 g1_group.py [a b c d e]"""
import sys
import numpy as np
from cocy import *
from words import *
from smat import Om3
np.set_printoptions(linewidth=220)
parts = sys.argv[1:] or ["a", "b", "c", "d", "e"]

if "a" in parts:
    gs = ((1, 0, 2, 1), (1, 0, 4, 1), (3, 2, 4, 3), (5, 2, 12, 5), (7, -2, 4, -1), (17, 5, 44, 13))
    print("(a) Im x > 0: max|Omega_g (state integrals along the Euclid word) - J^-1 Lambda_g^-1 J(g.)|")
    for g in gs:
        out = []
        for x, a in ((0.3 + 0.25j, 0.3), (0.9 + 0.4j, 0.25 + 0.1j)):
            O = Omega_g(g, a, x); Os = Omega_series(g, a, x)
            out.append(f"{np.abs(O - Os).max():.1e} (size {np.abs(Os).max():.2g})")
        print(f"   g = {g}, word n0 = {euclid(g)[0]}, (m, n) = {euclid(g)[1]}:  " + ";  ".join(out))

if "b" in parts:
    print("(b) real points of the domain: Omega_g(x0) by the formula; distance of the series at x0 + i eps, eps = 0.04, 0.02, 0.01")
    for g, xs in (((3, 2, 4, 3), (-0.7, -0.5, 0.1)), ((5, 2, 12, 5), (-0.3, 0.1)), ((7, -2, 4, -1), (0.3, 1.1)), ((1, 0, 4, 1), (-0.2, 0.1))):
        for x0 in xs:
            a = 0.3; O0 = Omega_g(g, a, x0)
            d = [np.abs(Omega_series(g, a, x0 + 1j*e) - O0).max() for e in (0.04, 0.02, 0.01)]
            print(f"   g = {g}, -d/c = {-g[3]/g[2]:.4g}, x0 = {x0}: |Omega_g(x0)| = {np.abs(O0).max():.3g};  " + ", ".join(f"{v:.3g}" for v in d))
    g, x0, r, n, a = (3, 2, 4, 3), -0.5, 0.1, 24, 0.3
    th = 2*np.pi*(np.arange(n) + 0.5)/n
    vals = np.array([Omega_series(g, a, x0 + r*np.exp(1j*t)) if np.sin(t) > 0 else Omega_g(g, a, x0 + r*np.exp(1j*t)) for t in th])
    neg = [np.abs((vals*np.exp(1j*k*th)[:, None, None]).mean(axis=0)).max() for k in (1, 2, 3)]
    print(f"   g = {g}, circle |x + 0.5| = {r}, {n} points (series above, formula below): |mean - Omega_g(-0.5)| = {np.abs(vals.mean(axis=0) - Omega_g(g, a, x0)).max():.1e};  negative Fourier modes: " + ", ".join(f"{v:.1e}" for v in neg))

if "c" in parts:
    print("(c) the two monodromy traces at rational x = +-h/k (block of S):  tr A_b(z) A_b(zq) ... A_b(zq^(k-1))  and the trace of the dual-shift product")
    def Ab(z, q): return np.array([[0, 1/(z*q*q)], [1, -1/q]])
    def Cb(a, x):
        p = np.exp(-1j*np.pi/x); T = np.exp(1j*np.pi*(2*a - 1)/x)
        return np.array([[p, -p/T], [-1, 0]])
    for h, k in ((1, 1), (1, 2), (1, 3), (2, 3), (3, 2), (3, 5)):
        res = []
        for sgn in (1, -1):
            x = sgn*h/k; q = np.exp(2j*np.pi*x); tA = []; tC = []
            for a in (0.3 + 0.1j, -0.45 + 0.2j):
                z = np.exp(2j*np.pi*a)
                M = np.eye(2, dtype=complex)
                for j in range(k): M = M @ Ab(z*q**j, q)
                tA.append(np.trace(M))
                if sgn > 0:      # B(a + h) = C_b(a+h-1) ... C_b(a) B(a)
                    C = np.eye(2, dtype=complex)
                    for j in range(h): C = Cb(a + j, x) @ C
                else:            # B(a - h) = C_b(a-h)^-1 ... C_b(a-1)^-1 B(a)
                    C = np.eye(2, dtype=complex)
                    for j in range(1, h + 1): C = np.linalg.inv(Cb(a - j, x)) @ C
                tC.append(np.trace(C))
            res.append(f"x = {'+' if sgn > 0 else '-'}{h}/{k}: tr A-product at two a: {tA[0]:.6f}, {tA[1]:.6f};  tr C-product: {tC[0]:.6f}, {tC[1]:.6f}")
        print("   " + "\n   ".join(res))

if "d" in parts:
    K = 5; a = 0.3 + 0.4j
    def smul(u, v): return np.convolve(u, v)[:K + 1]
    def sexp(u):
        c0 = np.exp(u[0]); v = u.copy(); v[0] = 0
        out = np.zeros(K + 1, dtype=complex); out[0] = 1; t = out.copy()
        for j in range(1, K + 1):
            t = smul(t, v)/j; out = out + t
        return c0*out
    def sinv(u):
        out = np.zeros(K + 1, dtype=complex); out[0] = 1/u[0]
        for j in range(1, K + 1): out[j] = -sum(u[i]*out[j - i] for i in range(1, j + 1))/u[0]
        return out
    X = np.zeros(K + 1, dtype=complex); X[1] = 1
    one = np.zeros(K + 1, dtype=complex); one[0] = 1
    def Ftriv(u, w, N=70):
        """sum_n z^n prod_{j<=n} (q^j + q^(2j)) as a truncated series in x; u = log z, w = log q (series, w[0] = 0)"""
        tot = one.copy(); T = one.copy()
        for n in range(1, N):
            e = sexp(n*w)
            T = smul(T, smul(sexp(u + n*w), one + e)); tot = tot + T
        return tot
    w = 2j*np.pi*X; u = 2j*np.pi*a*one
    den = sinv(one + 2*X)
    wp = 2j*np.pi*smul(X, den); up = 2j*np.pi*a*den
    F0 = Ftriv(u, w); F1 = Ftriv(u + w, w); Fp0 = Ftriv(up, wp); Fp1 = Ftriv(up + wp, wp)
    r, n = 0.15, 48
    th = 2*np.pi*np.arange(n)/n
    vals = np.array([Om3(a, r*np.exp(1j*t)) for t in th])
    tay = np.array([(vals*np.exp(-1j*k*th)[:, None, None]).mean(axis=0)/r**k for k in range(K + 1)])     # Taylor coefficients of Omega_gamma at 0
    O = lambda i, j: tay[:, i, j]
    print(f"(d) a = {a}: the trivial series c_k(z) of F(z; e^(2 pi i x)) and the Taylor series of Omega_gamma at x = 0")
    print("    c_0 .. c_3 of F(z;q):", np.array2string(F0[:4], precision=8), "   1/(1-2z) =", np.array2string(1/(1 - 2*np.exp(2j*np.pi*a)), precision=8))
    lhs2 = Fp0; rhs2 = O(0, 1) + smul(F0, O(1, 1)) + smul(F1, O(2, 1))
    lhs3 = Fp1; rhs3 = O(0, 2) + smul(F0, O(1, 2)) + smul(F1, O(2, 2))
    print("    order k:  |[x^k](F(z';q') - Om12 - F(z;q) Om22 - F(zq;q) Om32)|   |[x^k](F(z'q';q') - Om13 - F(z;q) Om23 - F(zq;q) Om33)|   (size of [x^k] F(z';q'))")
    for k in range(K + 1):
        print(f"      {k}:  {abs(lhs2[k] - rhs2[k]):.2e}   {abs(lhs3[k] - rhs3[k]):.2e}   ({abs(lhs2[k]):.3g})")

if "e" in parts:
    from mpmath import mp, mpf, mpc, exp, pi, sqrt, matrix, nstr
    from common import Setup, I
    import frames
    mp.dps = 30
    print("(e) the left factor of the word E2 E2 (E2 = gamma T^-1, E2^2 = -1) and of E2^4, 30 digits")
    CTm = matrix([[1, 0, 0], [0, (1 + I)/2, (1 - I)/2], [0, (1 - I)/2, (1 + I)/2]])
    def lam(a, x):
        xp = x/(1 + 2*x); ap = a/(1 + 2*x)
        return exp(I*pi/12)*exp(-5*pi*I*x*xp/6)*exp(-pi*I*(a - ap) - pi*I*a*ap)/sqrt(1 + 2*x)
    def Lam(a, x):
        l = lam(a, x); return matrix([[1, 0, 0], [0, l, 0], [0, 0, -l]])
    def Lminus(a, x):
        """Lambda of the word E2 E2, E2 = gamma T^-1:  J(-a; x) = Lminus(a,x) J(a;x) Omega"""
        x1 = (x - 1)/(2*x - 1); a1 = a/(2*x - 1); Ci = CTm**-1
        return Lam(a1, x1 - 1)*Ci*Lam(a, x - 1)*Ci
    for x, a in ((mpc("0.3", "0.4"), mpf(1)/4), (mpc("0.6", "0.5"), mpc("0.3", "0.1")), (mpc("-0.4", "0.3"), mpf("0.7"))):
        L4 = Lminus(-a, x)*Lminus(a, x)
        D = matrix([[1, 0, 0], [0, exp(-2*pi*I*a), 0], [0, 0, exp(-2*pi*I*a)]])
        print(f"   x = {nstr(x, 4)}, a = {nstr(a, 4)}: max|Lambda(E2^4) - 1| = {nstr(frames.mnorm(L4 - matrix([[1, 0, 0], [0, 1, 0], [0, 0, 1]])), 3)};  max|Lambda(E2^2) - diag(1, e^(-2 pi i a), e^(-2 pi i a))| = {nstr(frames.mnorm(Lminus(a, x) - D), 3)}")
    from smat import lam_np
    def Lg(a, x):
        l = lam_np(a, x); return np.diag([1, l, -l])
    def ginv(a, x): return a/(1 - 2*x), x/(1 - 2*x)
    def Lm1(a): return np.diag([1, np.exp(-2j*np.pi*a), np.exp(-2j*np.pi*a)])
    print("    the left factor of the Euclid word against the one of a word in T, gamma, -1")
    for g, pre, post in (((3, 2, 4, 3), 1, 1), ((7, -2, 4, -1), 2, 0)):
        for x, a in ((0.3 + 0.25j, 0.3), (0.9 + 0.4j, 0.25 + 0.1j)):
            P1 = (a, x + post)                       # T^post
            P2 = ginv(*P1); P3 = ginv(*P2)           # gamma^-1 twice
            P4 = (P3[0], P3[1] + pre)                # T^pre
            fin = (-P4[0], P4[1])                    # -1
            A, B, C, D = g
            assert abs(fin[0] - a/(C*x + D)) < 1e-12 and abs(fin[1] - (A*x + B)/(C*x + D)) < 1e-12
            Lgen = Lm1(P4[0]) @ np.linalg.matrix_power(CT, pre) @ np.linalg.inv(Lg(*P3)) @ np.linalg.inv(Lg(*P2)) @ np.linalg.matrix_power(CT, post)
            Le = Lambda_g(g, a, x)
            print(f"   g = {g} = -T^{pre} gamma^-2 T^{post}, x = {x}, a = {a}: max|Lambda_Euclid - Lambda_word| = {np.abs(Le - Lgen).max():.1e}  (size {np.abs(Le).max():.3g})")
