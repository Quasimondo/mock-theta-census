"""Priority 2: the rest of the matrix chapter (v30, v31, v33).

 (a) v30 Lemma E: the constants C of the three bounds on the line, as |arg b| -> 90 deg (x -> negative axis)
     and on compact sets near the negative axis;
 (b) v30 Theorem 20 and the det formula at |q| near 1 and arg x near 0 and 180 deg; Theorem 21 (T), (gamma);
     E2^2 = -1 as a cocycle relation (J(-a; x) from J(a; x)); Proposition Q (ii) I(u; x) = I(u; 1/x);
 (c) (R1)-(R4), (A0), (A1) as exact power series (to q^600) and the two-line derivation of (R3), (R4);
 (d) v31 Proposition 1 at random points; Proposition 2's domain (sympy);
 (e) v33: the trivial series c_k(z) as exact rational functions (sympy), against v3 at z = -1 and against
     F(z; e^{-t}) for small t; Proposition T to order 8 at three a, one of them near the pole z = 1/2;
 (f) v33: E2^4 = 1, E2^2 T = T E2^2, and the presentation <T, E2 | E2^2 = -1> of Gamma_0(2): no reduced word
     of length <= 14 in T^{+-1}, E2 is +-1; every g with c <= 60 is a word (via Lemma W).
Run:  python3 p2.py [parts]
"""
import sys
import time
import random
from math import gcd
import sympy as sp
import mpmath as mp
import core3 as c

random.seed(2)
T0 = time.time()
I = mp.mpc(0, 1)


def part_a():
    print("(a) Lemma E: C1 = sup_{s<=0} |1/Phi_b|, C2 = sup_{s>=0} |e^{pi i y^2}/Phi_b|, C3 = sup |1/(1+e^{2 pi y/b})| on the line")
    mp.mp.dps = 15
    print("   %-12s %-8s %-8s %10s %10s %10s" % ("|x|", "arg x", "line", "C1", "C2", "C3"))
    for r in (0.3, 1.0, 3.0):
        for ang in (10, 60, 120, 150, 165, 172, 176, 178):
            x = r * mp.exp(I * ang * mp.pi / 180)
            ln = c.Line(x, umax=0.5, dfrac=mp.mpf(0.5))
            C1 = C2 = C3 = 0
            h = ln.h
            for k, (g, kk, y) in enumerate(zip(ln.G, ln.K, ln.fy)):
                yy = c.to_mpc(y)
                gg = c.to_mpc(g) / (h * ln.em)
                e = mp.exp(-mp.pi * I * yy * yy)
                if k <= ln.N:
                    C1 = max(C1, abs(gg / e))
                else:
                    C2 = max(C2, abs(gg / (e * e)))
                C3 = max(C3, abs(c.to_mpc(kk)))
            print("   %-12.2f %-8d %-8.2f %10.3e %10.3e %10.3e" % (r, ang, float(ln.d * 180 / mp.pi), float(C1), float(C2), float(C3)))
    print("   (line angle d = (90 - |arg b|)/2 in degrees; C grows as the zeros/poles close in on the line)")


def part_b():
    print("\n(b) Theorem 20 / det S at the edges (22 digits); Theorem 21; E2^2 = -1; Proposition Q (ii)")
    mp.mp.dps = 22
    for a, x in [(0.3, 0.5 + 0.01j), (0.2 + 0.1j, 2 + 0.003j), (0.3, -0.5 + 0.09j), (0.4, -2 + 0.35j),
                 (0.25, 0.01 + 0.01j), (0.3, 5 + 5j), (0.6, -0.9 + 0.16j), (1.7, 0.3 + 0.2j), (-0.8 + 0.5j, 0.4 + 0.3j)]:
        a, x = mp.mpc(a), mp.mpc(x)
        t = time.time()
        try:
            S = c.Smat(a, x)
            R = c.Jdual(a, x) * S - c.Delta(a, x) * c.Jframe(a, x)
            e1 = c.mnorm(R) / c.mnorm(c.Delta(a, x) * c.Jframe(a, x))
            e2 = abs(mp.det(S) / c.detS_formula(a, x) - 1)
            print("   a = %-12s x = %-16s |q| = %.4f, arg x = %6.2f deg: Thm 20 %.1e, det %.1e  [%.0f s]" %
                  (mp.nstr(a, 3), mp.nstr(x, 4), float(abs(c.qpow(x, 1))), float(mp.arg(x) * 180 / mp.pi), float(e1), float(e2), time.time() - t))
        except Exception as ex:
            print("   a = %s x = %s: %s" % (mp.nstr(a, 3), mp.nstr(x, 4), ex))
    w = 0
    for a, x in [(0.3, 0.2 + 0.3j), (0.1 + 0.3j, -0.4 + 0.1j), (0.7, 0.9 + 0.05j)]:
        a, x = mp.mpc(a), mp.mpc(x)
        w = max(w, c.mnorm(c.Jframe(a, x + 1) - c.CT() * c.Jframe(a, x)) / c.mnorm(c.Jframe(a, x)))
    print("   Theorem 21 (T): %.1e" % float(w))
    w = 0
    for a, x in [(0.3, 0.2 + 0.3j), (0.1 + 0.3j, -0.4 + 0.1j), (0.7, 0.9 + 0.25j)]:
        a, x = mp.mpc(a), mp.mpc(x)
        xp, ap = x / (1 + 2 * x), a / (1 + 2 * x)
        O1 = c.Omega1(a, x)
        w = max(w, c.mnorm(c.Jframe(ap, xp) - c.Lam(a, x) * c.Jframe(a, x) * O1) / c.mnorm(c.Jframe(ap, xp)))
        w = max(w, abs(c.Lam(a, x)[1, 1] / c.lam_formula(a, x) - 1))
    print("   Theorem 21 (gamma) with Omega = S^{-1} S' and lambda = delta/delta' against its formula: %.1e" % float(w))
    # E2 = gamma T^{-1}: J(E2 P) = Lam(T^{-1}P) C_T^{-1} J(P) Omega(T^{-1}P); E2^2 = -1 acts as a -> -a
    w = 0
    for a, x in [(0.3, 0.4 + 0.6j), (0.2 + 0.1j, 0.7 + 0.5j)]:
        a, x = mp.mpc(a), mp.mpc(x)
        CTi = c.inv(c.CT())

        def E2(a_, x_):
            a0, x0 = a_, x_ - 1
            return a0 / (1 + 2 * x0), x0 / (1 + 2 * x0)

        a1, x1 = E2(a, x)
        a2, x2 = E2(a1, x1)
        L1 = c.Lam(a, x - 1) * CTi
        O1 = c.Omega3(a, x - 1)
        L2 = c.Lam(a1, x1 - 1) * CTi
        O2 = c.Omega3(a1, x1 - 1)
        lhs = c.Jframe(a2, x2)
        rhs = L2 * L1 * c.Jframe(a, x) * O1 * O2
        w = max(w, c.mnorm(lhs - rhs) / c.mnorm(lhs))
        w = max(w, abs(a2 + a) + abs(x2 - x))
        Lt = L2 * L1
        w = max(w, c.mnorm(Lt - mp.diag([1, mp.exp(-2 * mp.pi * I * a), mp.exp(-2 * mp.pi * I * a)])))
    print("   E2^2 = -1: E2^2 P = (-a, x); J(-a; x) = Lam Lam' C_T^-1.. J Omega Omega'; Lam(E2^2) = diag(1, e^{-2 pi i a}, ..): %.1e" % float(w))
    w = 0
    for u, x in [(0.3, 0.3 + 0.2j), (0.2 + 0.4j, 0.5 - 0.3j), (-0.6, -0.4 + 0.3j), (0.1, 1.5 - 0.1j)]:
        u, x = mp.mpc(u), mp.mpc(x)
        l1 = c.Line(x, umax=abs(u) + 0.5)
        l2 = c.Line(1 / x, umax=abs(u) + 0.5)
        w = max(w, abs(l1.I(u) - l2.I(u)) / abs(l1.I(u)))
    print("   Proposition Q (ii): |I(u; x) - I(u; 1/x)| / |I| at four points (two with Im x < 0): %.1e" % float(w))


def part_c():
    print("\n(c) (R1)-(R4), (A0), (A1): exact power series (integer coefficients)")
    N = 800

    def term(e0, factors):
        """q^{e0} * prod over (e, sign, inverse?) of (1 + sign q^e)^{+-1}, truncated at q^N."""
        v = [0] * N
        if e0 >= N:
            return v
        v[e0] = 1
        for e, sg, invf in factors:
            if e0 + e >= N:
                continue
            if invf:                         # v / (1 + sg q^e)
                for i in range(e0 + e, N):
                    v[i] -= sg * v[i - e]
            else:                            # v * (1 + sg q^e)
                for i in range(N - 1, e0 + e - 1, -1):
                    v[i] += sg * v[i - e]
        return v

    def ssum(gen):
        out = [0] * N
        for e0, fac in gen:
            if e0 >= N:
                break
            t = term(e0, fac)
            for i in range(e0, N):
                out[i] += t[i]
        return out

    def sub_q(a, k, sign=1):
        out = [0] * N
        for i, ai in enumerate(a):
            if i * k < N:
                out[i * k] += ai * (sign ** i)
        return out

    add = lambda *xs: [sum(t) for t in zip(*xs)]
    sc = lambda k, a: [k * t for t in a]
    mono = lambda e: [1 if i == e else 0 for i in range(N)]
    t = time.time()
    rng = range(0, N)
    S = {}
    S["f0"] = ssum((n * n, [(j, 1, True) for j in range(1, n + 1)]) for n in rng)
    S["f1"] = ssum((n * n + n, [(j, 1, True) for j in range(1, n + 1)]) for n in rng)
    S["F0"] = ssum((2 * n * n, [(2 * j + 1, -1, True) for j in range(n)]) for n in rng)
    S["F1"] = ssum((2 * n * n + 2 * n, [(2 * j + 1, -1, True) for j in range(n + 1)]) for n in rng)
    S["phi0"] = ssum((n * n, [(2 * j + 1, 1, False) for j in range(n)]) for n in rng)
    S["phi1"] = ssum(((n + 1) ** 2, [(2 * j + 1, 1, False) for j in range(n)]) for n in rng)
    S["psi0"] = ssum(((n + 1) * (n + 2) // 2, [(j, 1, False) for j in range(1, n + 1)]) for n in rng)
    S["psi1"] = ssum((n * (n + 1) // 2, [(j, 1, False) for j in range(1, n + 1)]) for n in rng)
    S["chi0"] = ssum((n, [(n + 1 + j, -1, True) for j in range(n)]) for n in rng)
    S["chi1"] = ssum((n, [(n + 1 + j, -1, True) for j in range(n + 1)]) for n in rng)
    M = N - 2
    eq = lambda a, b: all(x == y for x, y in zip(a[:M], b[:M]))
    R1 = eq(S["chi0"], add(sc(2, S["F0"]), sc(-1, sub_q(S["phi0"], 1, -1))))
    R2 = eq([0] + S["chi1"][:-1], add(sc(2, [0] + S["F1"][:-1]), sub_q(S["phi1"], 1, -1)))
    R3 = eq(add(S["psi1"], sc(-1, S["f1"])), [0] + sub_q(S["chi1"], 2)[:-1])
    R4 = eq(add(S["psi0"], sc(-1, S["f0"]), sc(2, mono(0))), sub_q(S["chi0"], 2))
    A0 = eq(add(S["f0"], sc(2, sub_q(S["F0"], 2)), sc(-2, mono(0))), add(sub_q(S["phi0"], 2, -1), S["psi0"]))
    ph = sub_q(S["phi1"], 2, -1)
    A1 = eq(add(S["f1"], sc(2, [0] + sub_q(S["F1"], 2)[:-1])), add(S["psi1"], sc(-1, ph[1:] + [0])))
    print("   to q^%d: (R1) %s, (R2) %s, (R3) %s, (R4) %s, (A0) %s, (A1) %s  [%.0f s]" % (M - 1, R1, R2, R3, R4, A0, A1, time.time() - t))
    print("   first coefficients: f0 %s, psi1 %s, chi0 %s" % (S["f0"][:8], S["psi1"][:8], S["chi0"][:8]))
    f0s, F0q2, phi0m, chi0q2 = sp.symbols('f0 F0q2 phi0m chi0q2')
    psi0_from_A0 = f0s + 2 * F0q2 - 2 - phi0m                   # (A0)
    chi0_from_R1 = 2 * F0q2 - phi0m                             # (R1) at q^2
    f1s, F1q2, phi1m = sp.symbols('f1 F1q2 phi1m')              # F1q2 = q F1(q^2), phi1m = phi1(-q^2)/q
    psi1_from_A1 = f1s + 2 * F1q2 + phi1m                       # (A1)
    qchi1_from_R2 = 2 * F1q2 + phi1m                            # (R2) at q^2, divided by q
    print("   derivation: (A0) & (R1)(q^2) => psi0 - f0 + 2 - chi0(q^2) =", sp.simplify(psi0_from_A0 - f0s + 2 - chi0_from_R1),
          "; (A1) & (R2)(q^2)/q => psi1 - f1 - q chi1(q^2) =", sp.simplify(psi1_from_A1 - f1s - qchi1_from_R2))
    return S


def part_d():
    print("\n(d) v31 Proposition 1 at random points (22 digits); Proposition 2's domain")
    mp.mp.dps = 22
    worst = (0, None)
    for _ in range(8):
        a = mp.mpc(random.uniform(-1, 1.5), random.uniform(-0.5, 0.5))
        x = mp.mpc(random.uniform(-1.5, 1.5), 10 ** random.uniform(-1, 0.3))
        R = c.Jdual(-a, x) * c.Sc(a, x) - c.Delta(a, x) * c.Jframe(a, x)
        e = c.mnorm(R) / c.mnorm(c.Delta(a, x) * c.Jframe(a, x))
        if e > worst[0]:
            worst = (e, (a, x))
    print("   8 random (a, x), Re a in [-1, 1.5], Im x in [0.1, 2]: max relative %.1e at a = %s, x = %s" %
          (float(worst[0]), mp.nstr(worst[1][0], 3), mp.nstr(worst[1][1], 3)))
    x = sp.Symbol('x', real=True)
    s = sp.solveset(x / (1 + 2 * x) >= 0, x, sp.S.Reals)
    print("   {x real: x' >= 0} =", s, "(Proposition 2: [0, inf) and (-inf, -1/2))")


def trivial_ck(K):
    """c_k(z) in the variable t (q = e^{-t}) as exact rational functions, k = 0..K."""
    z, t, n, wv = sp.symbols('z t n w')
    # log of the n-th term minus n log(2z): -3 t n(n+1)/4 + sum_j log cosh(j t / 2)
    lc = sp.series(sp.log(sp.cosh(sp.Symbol('u'))), sp.Symbol('u'), 0, 2 * K + 2).removeO()
    u = sp.Symbol('u')
    expo = -sp.Rational(3, 4) * t * n * (n + 1)
    for m in range(1, K + 1):
        am = lc.coeff(u, 2 * m)
        jj = sp.Symbol('j')
        fa = sp.summation(jj ** (2 * m), (jj, 1, n))
        expo += am * (t / 2) ** (2 * m) * sp.expand(fa)
    ser = sp.series(sp.exp(expo), t, 0, K + 1).removeO()
    ser = sp.expand(ser)
    out = []
    for k in range(K + 1):
        pk = sp.Poly(sp.expand(ser.coeff(t, k)), n)
        # sum_n w^n n^r = (w d/dw)^r 1/(1-w)
        tot = 0
        base = 1 / (1 - wv)
        cur = base
        powers = [base]
        for r in range(1, pk.degree() + 1):
            cur = sp.simplify(wv * sp.diff(cur, wv))
            powers.append(cur)
        for (r,), cf in pk.terms():
            tot += cf * powers[r]
        out.append(sp.factor(sp.simplify(tot.subs(wv, 2 * z))))
    return out, z


class Ser:
    """truncated power series in x with mpmath coefficients."""

    def __init__(self, cf, K):
        self.K = K
        self.c = (list(cf) + [mp.mpf(0)] * (K + 1))[:K + 1]

    @staticmethod
    def const(v, K):
        return Ser([v], K)

    def __add__(self, o):
        o = o if isinstance(o, Ser) else Ser.const(o, self.K)
        return Ser([a + b for a, b in zip(self.c, o.c)], self.K)

    __radd__ = __add__

    def __sub__(self, o):
        o = o if isinstance(o, Ser) else Ser.const(o, self.K)
        return Ser([a - b for a, b in zip(self.c, o.c)], self.K)

    def __rsub__(self, o):
        return Ser.const(o, self.K) - self

    def __mul__(self, o):
        if not isinstance(o, Ser):
            return Ser([a * o for a in self.c], self.K)
        out = [mp.mpf(0)] * (self.K + 1)
        for i, a in enumerate(self.c):
            for j in range(self.K + 1 - i):
                out[i + j] += a * o.c[j]
        return Ser(out, self.K)

    __rmul__ = __mul__

    def inv(self):
        out = [mp.mpf(0)] * (self.K + 1)
        out[0] = 1 / self.c[0]
        for n in range(1, self.K + 1):
            s = sum(self.c[k] * out[n - k] for k in range(1, n + 1))
            out[n] = -s / self.c[0]
        return Ser(out, self.K)

    def __truediv__(self, o):
        o = o if isinstance(o, Ser) else Ser.const(o, self.K)
        return self * o.inv()

    def exp(self):
        # exp(c0 + f), f(0) = 0
        e0 = mp.exp(self.c[0])
        f = Ser([0] + self.c[1:], self.K)
        out = Ser.const(1, self.K)
        term = Ser.const(1, self.K)
        for k in range(1, self.K + 1):
            term = term * f * (mp.mpf(1) / k)
            out = out + term
        return out * e0

    def __pow__(self, n):
        out = Ser.const(1, self.K)
        for _ in range(n):
            out = out * self
        return out


def eval_rat(expr, z, Zser):
    """evaluate a rational function of z at a power series."""
    num, den = sp.fraction(sp.together(expr))
    def ev(poly):
        P = sp.Poly(sp.expand(poly), z)
        out = Ser.const(0, Zser.K)
        for (e,), cf in P.terms():
            cr = sp.Rational(cf)
            out = out + (Zser ** e) * (mp.mpf(cr.p) / cr.q)
        return out
    return ev(num) / ev(den)


def part_e():
    print("\n(e) v33 §4: the trivial series and Proposition T")
    K = 8
    t0 = time.time()
    cks, z = trivial_ck(K)
    print("   c_k(z) for k <= %d in %.0f s; c0 = %s, c1 = %s, c2 = %s" % (K, time.time() - t0, cks[0], cks[1], sp.factor(cks[2])))
    vals = [cks[k].subs(z, -1) for k in range(7)]
    print("   at z = -1: %s  (v3: 1/3, 1/9, 5/162, 5/486, 29/17496, -1937/262440, -23207/944784)" % vals)
    dens = [sp.factor(sp.denom(sp.together(cks[k]))) for k in range(K + 1)]
    print("   denominators:", [str(d) for d in dens[:5]], "... (only pole z = 1/2)")
    # against F(z; e^{-t}) for small real t at |z| < 1/2
    mp.mp.dps = 40
    w = []
    for zz in (mp.mpf(0.3), mp.mpc(-0.2, 0.25)):
        for tt in (mp.mpf(0.02), mp.mpf(0.01)):
            Fv = c.Fser(zz, mp.exp(-tt))
            approx = sum(complex(cks[k].subs(z, complex(zz))) * tt ** k for k in range(K + 1))
            w.append((float(abs(Fv - approx)), float(tt ** (K + 1))))
    print("   |F(z; e^{-t}) - sum_{k<=8} c_k t^k| at z = 0.3, -0.2+0.25i, t = 0.02, 0.01: %s  (t^9 = 5e-16, 1e-18)" %
          ", ".join("%.1e" % v[0] for v in w))
    # Proposition T
    import os
    mp.mp.dps = int(os.environ.get('PT_DPS', '40'))
    r, N = mp.mpf(os.environ.get('PT_R', '0.2')), int(os.environ.get('PT_N', '64'))
    ck_x = [cks[k] * (-2 * sp.pi * sp.I) ** k for k in range(K + 1)]     # coefficients in x (t = -2 pi i x)
    alist = (mp.mpc(0.3, 0.4), mp.mpc(0.1), mp.mpc(0.004, mp.log(2) / (2 * mp.pi)), mp.mpc(0.03, mp.log(2) / (2 * mp.pi)))
    if os.environ.get('PT_ONLY'):
        alist = alist[int(os.environ['PT_ONLY']):]
    for a in alist:
        tt = time.time()
        vals = []
        for j in range(N):
            th = 2 * mp.pi * (j + mp.mpf(1) / 2) / N
            vals.append(c.Omega3(a, r * mp.exp(I * th)))
        def coef(k, i, jj):
            s = 0
            for j, v in enumerate(vals):
                th = 2 * mp.pi * (j + mp.mpf(1) / 2) / N
                s += v[i, jj] * mp.exp(-I * k * th)
            return s / N / r ** k
        Om = {(i, jj): Ser([coef(k, i, jj) for k in range(K + 1)], K) for i in range(3) for jj in range(3)}
        zz = mp.exp(2 * mp.pi * I * a)
        xs = Ser([0, 1], K)
        xp = xs / (1 + 2 * xs)
        zp = ((xs * (-4 * mp.pi * I * a)) / (1 + 2 * xs)).exp() * zz
        zq = (xs * (2 * mp.pi * I)).exp() * zz
        zpqp = zp * (xp * (2 * mp.pi * I)).exp()

        def calF(Zs, Xs):
            out = Ser.const(0, K)
            for k in range(K + 1):
                out = out + eval_rat(cks[k], z, Zs) * ((Xs * (-2 * mp.pi * I)) ** k)
            return out
        lhs2 = calF(zp, xp)
        lhs3 = calF(zpqp, xp)
        Fz = calF(Ser.const(zz, K), xs)
        Fzq = calF(zq, xs)
        rhs2 = Om[(0, 1)] + Fz * Om[(1, 1)] + Fzq * Om[(2, 1)]
        rhs3 = Om[(0, 2)] + Fz * Om[(1, 2)] + Fzq * Om[(2, 2)]
        T2 = [abs(Om[(0, 1)].c[k]) + abs((Fz * Om[(1, 1)]).c[k]) + abs((Fzq * Om[(2, 1)]).c[k]) for k in range(K + 1)]
        T3 = [abs(Om[(0, 2)].c[k]) + abs((Fz * Om[(1, 2)]).c[k]) + abs((Fzq * Om[(2, 2)]).c[k]) for k in range(K + 1)]
        res = [max(abs(lhs2.c[k] - rhs2.c[k]), abs(lhs3.c[k] - rhs3.c[k])) /
               max(abs(lhs2.c[k]), abs(lhs3.c[k]), T2[k], T3[k], 1) for k in range(K + 1)]
        o0 = abs((1 - 2 * zz) * Om[(0, 1)].c[0] - (1 - Om[(1, 1)].c[0] - Om[(2, 1)].c[0]))
        print("   a = %s (|1 - 2z| = %.3f): residuals relative to the largest term, orders 0..8: %s; order-0 closed form %.1e; "
              "max |coefficient| %.1e  [%.0f s]" % (mp.nstr(a, 4), float(abs(1 - 2 * zz)), " ".join("%.0e" % float(v) for v in res),
                                                    float(o0), float(max(abs(v) for v in lhs2.c + lhs3.c)), time.time() - tt))


def part_f():
    print("\n(f) Gamma_0(2): E2 = gamma T^{-1}")
    T = sp.Matrix([[1, 1], [0, 1]])
    g = sp.Matrix([[1, 0], [2, 1]])
    E2 = g * T.inv()
    print("   E2 =", E2.tolist(), "; E2^2 =", (E2 ** 2).tolist(), "; E2^4 = 1:", E2 ** 4 == sp.eye(2),
          "; E2^2 T = T E2^2:", E2 ** 2 * T == T * E2 ** 2)
    # reduced words T^{n1} E2 T^{n2} E2 ... (n_i != 0 between E2's) of length <= L are never +-1
    import itertools
    Tm = lambda n: ((1, n), (0, 1))
    E = ((1, -1), (2, -1))

    def mul(A, B):
        return ((A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]),
                (A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]))
    found = 0
    count = 0
    exps = [n for n in range(-4, 5) if n != 0]
    for k in range(1, 7):                      # k letters E2, separated by non-zero powers of T
        for ns in itertools.product(exps, repeat=k):
            for lead in (0, 1):
                M = ((1, 0), (0, 1))
                if lead:
                    M = mul(M, Tm(ns[0]))
                for j in range(k):
                    M = mul(M, E)
                    if j + 1 < k:
                        M = mul(M, Tm(ns[j + 1]))
                count += 1
                if M in (((1, 0), (0, 1)), ((-1, 0), (0, -1))):
                    found += 1
    print("   %d reduced words (1..6 letters E2 separated by T^n, 0 < |n| <= 4): equal to +-1: %d" % (count, found))
    print("   (every g in Gamma_0(2) with c > 0 is T^n Sigma_m ... by Lemma W, and Sigma_m = -gamma^{-m}, gamma = E2 T: "
          "so T and E2 generate; see w_block.py for the exact check of the words)")
    Sig = lambda m: sp.Matrix([[-1, 0], [2 * m, -1]])
    print("   Sigma_m = -gamma^{-m} for m = -3..3:", all(Sig(m) == -(g ** (-m)) for m in range(-3, 4)))


if __name__ == "__main__":
    parts = sys.argv[1] if len(sys.argv) > 1 else "abcdef"
    for p in parts:
        {"a": part_a, "b": part_b, "c": part_c, "d": part_d, "e": part_e, "f": part_f}[p]()
    print("\nrun time %.0f s" % (time.time() - T0))
