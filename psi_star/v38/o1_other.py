"""Addendum v38: the other side of the real axis.
   (a) the solution of the continued law of Theorem 28 on Im tau < 0,  G = (N(tau) + (-i tau)^(-1/2) S N(-1/tau))/2  (N from kernel integrals),
       against the false theta functions:  G_0 = Theta_1/2,  G_1 = -Theta_7/2,  Theta_j = sum_{n >= 1} chi_j(n) R^(n^2/120),  R = e^(-pi i tau)
   (b) the kernel integrals below the axis by two methods: 20 digits with Phi_b = 1/conj(Phi_bbar(conj s)), and double precision with
       Faddeev's integral for Phi_b (fad.py), which is analytic across the positive real axis; and the same two above the axis
   (c) psi_0, psi_1 (y = -q, z = 1) on the other side: expansion in Q = 1/q from 8 points on a horizontal line, and directly against
       -A(Q^2)/2 and -Q B(Q^2)/2 with the Lawrence-Zagier functions A, B
   (d) the sine matrix of level 60, sqrt(2/60) sin(pi a b/60), on the two 8-term combinations u_1, u_7
Usage: python3 o1_other.py [a b c d] [digits]"""
import sys
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, matrix
from other import *
args = sys.argv[1:]
mp.dps = int(args[-1]) if args and args[-1].isdigit() else 20
parts = [s for s in args if not s.isdigit()] or ["a", "b", "c", "d"]
print(f"{mp.dps} digits")

if "a" in parts:
    N = Nvec(mpc(0, 1))
    print(f"(a) N(i) = ({nstr(N[0], 13)}, {nstr(N[1], 13)})   (v36: 0.07827368345, -0.275534873646)")
    print("    Im tau < 0: |G_0 - Theta_1/2|, |G_1 + Theta_7/2|")
    for tau in (mpc("0.6", "-0.7"), mpc("1.1", "-0.5"), mpc("-0.3", "-0.9"), mpc("0.2", "-0.4"), mpc("2.3", "-0.8")):
        G = Gvec(tau); t1 = false_theta(CH1, tau); t7 = false_theta(CH7, tau)
        print(f"   tau = {nstr(tau, 3)}: G = ({nstr(G[0], 12)}, {nstr(G[1], 12)});  {nstr(abs(G[0] - t1/2), 3)}, {nstr(abs(G[1] + t7/2), 3)}")

if "b" in parts:
    import numpy as np
    from fad import logPhi_np
    def N_np(tau, delta=0.4, R=10.0, h=0.02):
        b = np.sqrt(complex(tau)); e = np.exp(-1j*delta); ht = lambda s: (s*np.exp(1j*delta)).imag
        h0 = max(max(ht(-1j*b), ht(-1j*(b + 1/b)/2))/2, -0.6)
        s = 1j*e*h0 + np.arange(-R, R + h/2, h)*e
        lp = np.array([logPhi_np(2*np.pi*b*ss, tau) for ss in s])
        base = np.exp(-1j*np.pi*s*s - lp)/(1.0 - np.exp(2*np.pi*s/b))
        J = lambda v: np.sum(base*np.exp(2*np.pi*v*s))*h*e
        pre = 1j/b*np.exp(1j*np.pi/(24*tau))
        return np.array([pre*np.exp(2j*np.pi*tau/60)*J(1/b), pre*np.exp(2j*np.pi*tau*19/60)*J(b + 1/b)])
    print("(b) N(tau): double precision (Faddeev integral) against 20 digits (product formula, by unitarity below the axis); and N at a real point")
    for tau in (0.9 + 0.3j, 0.9 - 0.3j, 1.4 + 0.2j, 1.4 - 0.2j, 0.5 - 0.6j):
        ref = Nvec(mpc(tau)); dbl = N_np(tau)
        print(f"   tau = {tau}: {max(abs(dbl[0] - complex(ref[0])), abs(dbl[1] - complex(ref[1]))):.1e}   (|N| = {abs(complex(ref[0])):.3g}, {abs(complex(ref[1])):.3g})")
    for t0 in (0.9, 1.4):
        vals = [N_np(t0 + 1j*eps) for eps in (0.02, 0.0, -0.02)]
        print(f"   tau = {t0}: N(tau) = ({vals[1][0]:.10f}, {vals[1][1]:.10f});  |N(tau + 0.02i) + N(tau - 0.02i) - 2 N(tau)| = {np.abs(vals[0] + vals[2] - 2*vals[1]).max():.1e}  (second difference, of order 4e-4 |N''|)")

if "c" in parts:
    print("(c) the other side of psi_1, psi_0:  g_1 = Q^(-1) psi_1, g_0 = psi_0 as power series in Q = e^(-2 pi i x); coefficients from 8 points x = 0.3 - 0.5i + j/8")
    x0 = mpc("0.3", "-0.5"); n = 8; g1 = []; g0 = []
    for j in range(n):
        x = x0 + mpf(j)/n; p1, p0 = psi_formula(x)
        g1.append(exp(2*pi*I*x)*p1); g0.append(p0)
    for name, g in (("g_1", g1), ("g_0", g0)):
        cs = [sum(g[j]*exp(2*pi*I*m*(x0 + mpf(j)/n)) for j in range(n))/n for m in range(n)]
        print(f"   {name}: " + ", ".join(f"Q^{m}: {nstr(cs[m].real, 6)}" for m in range(n)) + f";  largest imaginary part {nstr(max(abs(c.imag) for c in cs), 2)}")
    print("    the formula above the axis, against the series psi_1(q), psi_0(q):")
    for x in (mpc("0.3", "0.5"), mpc("-0.4", "0.35")):
        p1, p0 = psi_formula(x); e1, e0 = psis(exp(2*pi*I*x))
        print(f"   x = {nstr(x, 3)}: {nstr(abs(p1 - e1), 3)}, {nstr(abs(p0 - e0), 3)}")
    print("    below the axis, directly: |psi_1 + Q B(Q^2)/2|, |psi_0 + A(Q^2)/2|")
    for x in (mpc("0.3", "-0.5"), mpc("-0.4", "-0.35"), mpc("1.2", "-0.6"), mpc("0.7", "-0.25")):
        p1, p0 = psi_formula(x); Q = exp(-2*pi*I*x); A, B = LZ(Q*Q)
        print(f"   x = {nstr(x, 3)}: {nstr(abs(p1 + Q*B/2), 3)}, {nstr(abs(p0 + A/2), 3)}   (psi_1 = {nstr(p1, 8)}, psi_0 = {nstr(p0, 8)})")

if "d" in parts:
    import numpy as np
    p = 60
    M = np.array([[np.sqrt(2/p)*np.sin(np.pi*a*b/p) for b in range(1, p)] for a in range(1, p)])
    def vec(tab):
        v = np.zeros(p - 1)
        for a, s in tab.items(): v[a - 1] = s
        return v
    u1 = vec(CH1); u7 = vec(CH7)
    s1, s2 = np.sin(np.pi/5), np.sin(2*np.pi/5)
    w1 = M @ u1; w7 = M @ u7
    mat = np.array([[w1 @ u1, w1 @ u7], [w7 @ u1, w7 @ u7]])/8
    res = max(np.abs(w1 - mat[0, 0]*u1 - mat[0, 1]*u7).max(), np.abs(w7 - mat[1, 0]*u1 - mat[1, 1]*u7).max())
    print("(d) level 60: u_1 = e_1 - e_11 - e_19 - e_29 - e_31 - e_41 - e_49 + e_59,  u_7 = e_7 - e_13 + e_17 + e_23 + e_37 + e_43 - e_47 + e_53")
    print(f"    the sine matrix maps span(u_1, u_7) to itself (residual {res:.1e}); in the basis (u_1, -u_7) it is")
    T = np.array([[mat[0, 0], -mat[0, 1]], [-mat[1, 0], mat[1, 1]]])
    import itertools
    cls = [1, 11, 19, 29, 31, 41, 49, 59]; other7 = [7, 13, 17, 23, 37, 43, 47, 53]; good = []
    for sg in itertools.product((1, -1), repeat=7):
        v = np.zeros(p - 1)
        for a, s in zip(cls, (1,) + sg): v[a - 1] = s
        w = M @ v; rest = [i for i in range(p - 1) if (i + 1) not in cls + other7]
        x1 = w[[a - 1 for a in cls]]; x7 = w[[a - 1 for a in other7]]
        if np.abs(w[rest]).max() < 1e-12 and np.abs(x1 - x1[0]*v[[a - 1 for a in cls]]).max() < 1e-12 and np.abs(np.abs(x7) - abs(x7[0])).max() < 1e-12: good.append((1,) + sg)
    print(f"    sign patterns (first sign +) on the classes {cls} whose image is a multiple of itself plus a sign pattern on {other7}: {good}")
    print(f"    [[{T[0,0]:.12f}, {T[0,1]:.12f}], [{T[1,0]:.12f}, {T[1,1]:.12f}]],  and -(2/sqrt 5) [[s2, s1], [s1, -s2]] = [[{-2/np.sqrt(5)*s2:.12f}, {-2/np.sqrt(5)*s1:.12f}], [{-2/np.sqrt(5)*s1:.12f}, {2/np.sqrt(5)*s2:.12f}]]")
