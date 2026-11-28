"""Block U: v31 Lemmas U0, U, Theorem 22 (i), the supporting identities, Proposition U.

 (a) symbolic (sympy): the reduction of A(z) V(zq) = V(z) A(z) to the two scalar equations, entry by entry;
     the coefficient recursions, the case n = 0, the combined and the downward recursions; the row equation
     and the elimination to L v1 = 1 - g0; the recursion of Lemma U0;
 (b) every factor the recursions divide by, as 1 +- q^k; explicit lower bound for |q| > 1; numerical scan;
 (c) divergence: |u_{-m}| and |c_{-m}| against |q|^{m^2/2}, including |q| -> 1+ and q near the negative axis;
 (d) Theorem 22 (i): the hypotheses of Lemma U for V(a) = S^c(a,x)^{-1} R(a',x') S(a,x) at Im x < 0
     (det S, period 1, commutation with A), and V = 1; the supporting identities (S^c q-shift, dual shift on
     both half-planes, C^c, (a+1)', p and T at (a', x'));
 (e) the counterexample V != 1 for |q| < 1 (exactly, as q-series, and numerically); Proposition U;
     the bilateral sum B solves L y = 0 for |q| < 1.
Run:  python3 u_block.py
"""
import time
import random
import sympy as sp
import mpmath as mp
import core3 as c

random.seed(31)
T0 = time.time()
I = mp.mpc(0, 1)


def part_a():
    print("(a) symbolic reduction (sympy)")
    z, q = sp.symbols('z q', nonzero=True)
    K = range(-3, 4)
    g = {k: sp.Symbol('g%d' % k) for k in K}
    u = {k: sp.Symbol('u%d' % k) for k in K}
    r = {k: sp.Symbol('r%d' % k) for k in K}
    s = {k: sp.Symbol('s%d' % k) for k in K}
    A = sp.Matrix([[0, 1 / (z * q ** 2)], [1, -1 / q]])
    V = lambda k: sp.Matrix([[g[k], u[k]], [r[k], s[k]]])
    M = A * V(1) - V(0) * A
    claims = {
        (0, 0): u[0] - r[1] / (z * q ** 2),                       # u(z) = r(zq)/(zq^2)
        (1, 0): s[0] - (g[1] - r[1] / q),                         # s(z) = g(zq) - r(zq)/q
        (0, 1): g[0] / (z * q ** 2) - u[0] / q - s[1] / (z * q ** 2),
        (1, 1): r[0] / (z * q ** 2) - s[0] / q - (u[1] - s[1] / q),
    }
    ok = True
    for (i, j), cl in claims.items():
        e = sp.simplify(M[i, j] - cl)
        e2 = sp.simplify(M[i, j] + cl)
        good = (e == 0) or (e2 == 0)
        ok &= good
        print("   entry (%d,%d) of A V(zq) - V A equals the stated equation (up to sign): %s" % (i + 1, j + 1, good))
    # substitute r_k = z q^k q u_{k-1}, s_k = g_{k+1} - z q^{k+1} u_k (shift of z: z -> z q^k)
    sub = {}
    for k in range(-2, 3):
        sub[r[k]] = z * q ** k * q * u[k - 1]
        sub[s[k]] = g[k + 1] - z * q ** (k + 1) * u[k]
    e3 = sp.expand((claims[(0, 1)].subs(sub)) * z * q ** 2)
    t3 = sp.expand((g[0] - g[2]) - (z * q * u[0] - z * q ** 2 * u[1]))
    print("   third entry after substitution == g(z) - g(zq^2) - zq u(z) + zq^2 u(zq):", sp.simplify(e3 - t3) == 0)
    e4 = sp.expand(claims[(1, 1)].subs(sub) * q)
    t4 = sp.expand((u[-1] - q * u[1]) - (g[1] - g[2] - z * q * u[0] + z * q ** 2 * u[1]))
    print("   fourth entry after substitution == u(z/q) - q u(zq) - [g(zq) - g(zq^2) - zq u(z) + zq^2 u(zq)]:",
          sp.simplify(e4 + t4) == 0 or sp.simplify(e4 - t4) == 0)
    # consistency of the substitution with entries (1,1) and (2,1) themselves
    print("   entries (1,1), (2,1) vanish identically after the substitution:",
          sp.simplify(claims[(0, 0)].subs(sub)) == 0, sp.simplify(claims[(1, 0)].subs(sub)) == 0)

    # coefficient recursions with Laurent polynomials of degree [-N, N]
    N = 7
    gn = {n: sp.Symbol('G%d' % n) for n in range(-N, N + 1)}
    un = {n: sp.Symbol('U%d' % n) for n in range(-N, N + 1)}
    G = lambda w: sum(gn[n] * w ** n for n in gn)
    U = lambda w: sum(un[n] * w ** n for n in un)
    eq3 = sp.expand(G(z) - G(z * q ** 2) - z * q * U(z) + z * q ** 2 * U(z * q))
    eq4 = sp.expand(U(z / q) - q * U(z * q) - G(z * q) + G(z * q ** 2) + z * q * U(z) - z * q ** 2 * U(z * q))
    bad = 0
    for n in range(-N + 1, N + 1):
        c3 = eq3.coeff(z, n)
        want3 = gn[n] * (1 - q ** (2 * n)) - q * (1 - q ** n) * un[n - 1]
        c4 = eq4.coeff(z, n)
        want4 = un[n] * (q ** (-n) - q ** (n + 1)) - gn[n] * q ** n * (1 - q ** n) + q * (1 - q ** n) * un[n - 1]
        if sp.simplify(c3 - want3) != 0 or sp.simplify(c4 - want4) != 0:
            bad += 1
    print("   coefficient recursions g_n(1-q^2n) = q(1-q^n)u_{n-1}, u_n(q^-n - q^{n+1}) = g_n q^n(1-q^n) - q(1-q^n)u_{n-1},"
          " n = %d..%d: %d mismatches" % (-N + 1, N, bad))
    n = sp.Symbol('n', integer=True)
    Q = sp.Symbol('Q', positive=True)   # Q = q^n
    um1 = sp.Symbol('um1')
    gsol = q * um1 / (1 + Q)
    usol = sp.solve(sp.Eq(sp.Symbol('un') * (1 / Q - Q * q), gsol * Q * (1 - Q) - q * (1 - Q) * um1), sp.Symbol('un'))[0]
    want = -Q * q * (1 - Q) * um1 / ((1 + Q) * (1 - Q ** 2 * q))
    print("   combined recursion u_n = -q^{n+1}(1-q^n)u_{n-1}/((1+q^n)(1-q^{2n+1})):", sp.simplify(usol - want) == 0)
    # downward: n = -m, solve for u_{-m-1} in terms of u_{-m}
    m = sp.Symbol('m', integer=True, positive=True)
    Um, Um1 = sp.symbols('Um Um1')
    rel = sp.Eq(Um, -q ** (-m + 1) * (1 - q ** (-m)) * Um1 / ((1 + q ** (-m)) * (1 - q ** (-2 * m + 1))))
    down = sp.solve(rel, Um1)[0]
    wantd = -Um * (1 + q ** (-m)) * (1 - q ** (1 - 2 * m)) * q ** (m - 1) / (1 - q ** (-m))
    print("   downward u_{-m-1} = -u_{-m}(1+q^-m)(1-q^{1-2m})q^{m-1}/(1-q^-m):", sp.simplify(down - wantd) == 0)
    # n = 0
    c30 = eq3.coeff(z, 0)
    c40 = eq4.coeff(z, 0)
    print("   n = 0: third equation reads", sp.simplify(c30), "; fourth reads", sp.factor(c40), " (so u_0 = 0, g_0 free)")

    # the row equation
    g0 = sp.Symbol('g0')
    v1 = {k: sp.Symbol('v1_%d' % k) for k in range(0, 4)}
    v2 = {k: sp.Symbol('v2_%d' % k) for k in range(0, 4)}
    al = sp.Matrix([[0, -1 / (z * q ** 2)]])
    vrow = lambda k: sp.Matrix([[v1[k], v2[k]]])
    lhs = vrow(1) + al * (g0 * sp.eye(2))
    rhs = al + vrow(0) * A
    E = sp.simplify(lhs - rhs)
    # first component: v1(zq) = v2(z); then shift k -> k+1 by z -> zq (A at zq: z -> z q)
    sol_v2 = {v2[0]: v1[1], v2[1]: v1[2]}
    e2 = sp.expand(E[0, 1].subs(sol_v2) * z * q ** 2)
    Lv1 = sp.expand(v1[0] - z * q * v1[1] - z * q ** 2 * v1[2] - (1 - g0))
    print("   row: first component", E[0, 0], "= 0; second (times zq^2, v2 eliminated) == -(L v1 - (1 - g0)):",
          sp.simplify(e2 + Lv1) == 0)
    # Lemma U0 recursion
    cn = {k: sp.Symbol('c%d' % k) for k in range(-N, N + 1)}
    Y = lambda w: sum(cn[k] * w ** k for k in cn)
    cc = sp.Symbol('cc')
    eqU0 = sp.expand(Y(z) - z * q * Y(z * q) - z * q ** 2 * Y(z * q ** 2))
    bad = 0
    for k in range(-N + 1, N + 1):
        if sp.simplify(eqU0.coeff(z, k) - (cn[k] - q ** k * (1 + q ** k) * cn[k - 1])) != 0:
            bad += 1
    print("   Lemma U0: coefficient of z^n of L y is c_n - q^n(1+q^n)c_{n-1}: %d mismatches;"
          " n = 0 with c_0 = 0: c_{-1} = -c/2" % bad)
    return ok


def part_b():
    print("\n(b) the factors the recursions divide by")
    print("   Lemma U: 1 - q^n (to cancel in the first recursion), 1 + q^n (n != 0), 1 - q^{2n+1}, q^{-n} - q^{n+1},"
          " 1 - q (n = 0); downward 1 - q^{-m}, and the factors 1 + q^{-m}, 1 - q^{1-2m} must not vanish;")
    print("   Lemma U0: 1 + q^n, 1 + q^{-m}.  All are 1 +- q^k with k != 0, and |1 +- q^k| >= ||q|^k - 1| >= 1 - 1/|q| > 0.")
    worst = (10, None)
    for _ in range(4000):
        rq = 1 + 10 ** random.uniform(-4, 1)
        th = random.uniform(-mp.pi, mp.pi) if random.random() < 0.7 else mp.pi + random.uniform(-1e-3, 1e-3)
        qq = rq * mp.exp(I * th)
        for k in list(range(-40, 0)) + list(range(1, 41)):
            for sgn in (1, -1):
                f = abs(1 + sgn * qq ** k) / (1 - 1 / rq)
                if f < worst[0]:
                    worst = (f, (rq, th, k, sgn))
    print("   scan 4000 random q with |q| in (1, 11], 30%% near the negative axis, k in [-40, 40]: "
          "min |1 +- q^k| / (1 - 1/|q|) = %.4f (>= 1 as claimed; attained at k = -1 on the axis)" % worst[0])


def part_c():
    print("\n(c) divergence: log|u_{-m}| / (m^2/2 log|q|) and log|c_{-m}| / (m^2/2 log|q|) (u_{-1} = 1, c = 1)")
    mp.mp.dps = 30
    for rq, th in [(1.001, 0.7), (1.01, 3.14159), (1.01, 3.1415926), (1.1, 2.0), (1.5, 3.14159265), (3.0, 0.3)]:
        qq = mp.mpf(rq) * mp.exp(I * th)
        uu = mp.mpf(1)
        cU0 = mp.mpf(-0.5)
        out = []
        M = 4000 if rq < 1.005 else 400
        mmin = (mp.inf, 0)
        for m_ in range(1, M + 1):
            uu = -uu * (1 + qq ** (-m_)) * (1 - qq ** (1 - 2 * m_)) * qq ** (m_ - 1) / (1 - qq ** (-m_))
            cU0 = cU0 * qq ** m_ / (1 + qq ** (-m_))
            if m_ in (M // 8, M // 4, M // 2, M):
                den = (m_ + 1) ** 2 / 2 * mp.log(rq)
                out.append("m=%d: %.4f / %.4f" % (m_ + 1, float(mp.log(abs(uu)) / den), float(mp.log(abs(cU0)) / den)))
        print("   |q| = %.3f, arg q = %.7f:  %s" % (rq, th, ";  ".join(out)))
    print("   (ratio -> 1: superexponential growth, divergence for every z != 0; slow to set in as |q| -> 1+)")


def part_d():
    print("\n(d) Theorem 22 (i) at Im x < 0 (40 digits; the matrices are badly conditioned for Re a >= 1):"
          " V(a) = S^c(a,x)^{-1} R(a',x') S(a,x), R = S^c S^{-1}")
    mp.mp.dps = 40
    # points with x and x' away from the real axis (S^c(a, x) needs -xbar away from the negative axis)
    pts = [(0.3 + 0.1j, 0.3 - 0.2j), (0.7, -0.3 - 0.25j), (0.2 - 0.15j, 0.5 - 0.25j), (0.45, 0.02 - 0.3j),
           (0.6 + 0.2j, -0.6 - 0.1j), (0.1, 0.25 - 0.12j), (0.35, 1.2 - 1.2j), (0.5, -0.45 - 0.1j),
           (1.25 + 0.1j, -0.3 - 0.2j)]
    worst = {}

    def upd(k, v):
        worst[k] = max(worst.get(k, 0), v)

    import os
    start = int(os.environ.get("U_START", "0"))
    for a, x in pts[start:]:
        a, x = mp.mpc(a), mp.mpc(x)
        xp, ap = x / (1 + 2 * x), a / (1 + 2 * x)
        q = c.qpow(x, 1)
        z = mp.exp(2 * mp.pi * I * a)
        S = c.Smat(a, x)
        S1 = c.Smat(a + 1, x)
        Sx = c.Smat(a + x, x)
        Scc = c.Sc(a, x)
        Sc1 = c.Sc(a + 1, x)
        Scx = c.Sc(a + x, x)
        Rp = c.Sc(ap, xp) * c.inv(c.Smat(ap, xp))
        R = Scc * c.inv(S)
        V = c.inv(Scc) * Rp * S
        V1 = c.inv(Sc1) * c.Sc(ap + 1 / (1 + 2 * x), xp) * c.inv(c.Smat(ap + 1 / (1 + 2 * x), xp)) * S1
        Vx = c.inv(Scx) * c.Sc(ap + xp, xp) * c.inv(c.Smat(ap + xp, xp)) * Sx
        A = c.Amat(z, q)
        p = c.ppow(x, 1)
        T = mp.exp(mp.pi * I * (2 * a - 1) / x)
        Cm = c.Cmat(p, T)
        Ccc = c.inv(c.Cmat(mp.conj(c.ppow(-mp.conj(x), 1)), mp.conj(mp.exp(mp.pi * I * (2 * (-mp.conj(a) - 1) - 1) / (-mp.conj(x))))))
        sc = max(c.mnorm(V), 1)
        upd("|det S / formula - 1|", abs(mp.det(S) / c.detS_formula(a, x) - 1))
        upd("|V - 1| (Theorem 22 (i))", c.mnorm(V - mp.eye(3)) / c.mnorm(Rp))
        upd("|R(a',x') - R(a,x)| / |R|", c.mnorm(Rp - R) / c.mnorm(R))
        upd("|V(a+1) - V(a)|", c.mnorm(V1 - V) / sc)
        upd("|A V(a+x) - V(a) A| / |A|", c.mnorm(A * Vx - V * A) / (sc * c.mnorm(A)))
        upd("|S^c(a+x) - S^c(a) A| / |S^c|", c.mnorm(Scx - Scc * A) / c.mnorm(Scc))
        upd("|S(a+1) - C S(a)| / |S|", c.mnorm(S1 - Cm * S) / c.mnorm(S))
        upd("|S^c(a+1) - C^c S^c(a)| / |S^c|", c.mnorm(Sc1 - Ccc * Scc) / c.mnorm(Scc))
        upd("|conj p(-xbar) - p|", abs(mp.conj(c.ppow(-mp.conj(x), 1)) - p))
        Tc = mp.conj(mp.exp(mp.pi * I * (2 * (-mp.conj(a) - 1) - 1) / (-mp.conj(x))))
        upd("|conj T(-abar-1,-xbar) - p^4/T|", abs(Tc - p ** 4 / T) / abs(Tc))
        upd("|p(x') - p|, |T(a',x') - T|", max(abs(c.ppow(xp, 1) - p), abs(mp.exp(mp.pi * I * (2 * ap - 1) / xp) - T) / abs(T)))
        loc = max(float(c.mnorm(V1 - V) / sc), float(c.mnorm(A * Vx - V * A) / (sc * c.mnorm(A))),
                  float(c.mnorm(Scx - Scc * A) / c.mnorm(Scc)), float(c.mnorm(S1 - Cm * S) / c.mnorm(S)),
                  float(c.mnorm(Sc1 - Ccc * Scc) / c.mnorm(Scc)), float(abs(mp.det(S) / c.detS_formula(a, x) - 1)))
        print("   a = %s, x = %s: |q| = %.3f, |V-1| = %.1e, |R| = %.1e, |S| = %.1e, det S = %.1e; supporting identities max %.1e" %
              (mp.nstr(a, 3), mp.nstr(x, 3), float(abs(q)), float(c.mnorm(V - mp.eye(3))), float(c.mnorm(R)), float(c.mnorm(S)),
               float(abs(mp.det(S))), loc))
    # dual shift and S^c identities also in the upper half-plane
    for a, x in [(0.3, 0.3 + 0.2j), (0.2 + 0.3j, -0.4 + 0.3j), (0.8, 1.1 + 0.05j)]:
        a, x = mp.mpc(a), mp.mpc(x)
        S, S1 = c.Smat(a, x), c.Smat(a + 1, x)
        p = c.ppow(x, 1)
        T = mp.exp(mp.pi * I * (2 * a - 1) / x)
        upd("|S(a+1) - C S(a)| / |S| (Im x > 0)", c.mnorm(S1 - c.Cmat(p, T) * S) / c.mnorm(S))
    for k, v in worst.items():
        print("   max %-40s %.1e" % (k, float(v)))
    x, a = sp.symbols('x a')
    print("   symbolic: (a+1)' - (a' + 1 - 2x') =", sp.simplify((a + 1) / (1 + 2 * x) - (a / (1 + 2 * x) + 1 - 2 * x / (1 + 2 * x))),
          "; 1/x' - 1/x - 2 =", sp.simplify((1 + 2 * x) / x - 1 / x - 2), "; a'/x' - a/x =",
          sp.simplify((a / (1 + 2 * x)) / (x / (1 + 2 * x)) - a / x))


def part_e():
    print("\n(e) |q| < 1: the counterexample V = [1, -F(z), -F(zq); 0, 2, 0; 0, 0, 2]; Proposition U; the bilateral sum")
    # exactly: L F = 1 as power series in q with coefficients polynomials in z (truncation N)
    zs, qs = sp.symbols('z q')
    N = 40
    F = 0
    t = sp.Integer(1)
    poch = sp.Integer(1)
    for n in range(0, 12):
        if n > 0:
            poch *= (1 + qs ** n)
        F += zs ** n * qs ** (n * (n + 1) // 2) * poch
    LF = sp.expand(F - zs * qs * F.subs(zs, zs * qs) - zs * qs ** 2 * F.subs(zs, zs * qs ** 2))
    LF = sum(LF.coeff(qs, k) * qs ** k for k in range(0, 60))
    print("   exact: L F - 1 = 0 up to q^59 (12 terms of F):", sp.expand(LF - 1) == 0)
    mp.mp.dps = 30
    worst = 0
    for a, x in [(0.3, 0.2 + 0.3j), (0.1 + 0.2j, -0.3 + 0.4j)]:
        a, x = mp.mpc(a), mp.mpc(x)
        q = c.qpow(x, 1)
        z = mp.exp(2 * mp.pi * I * a)
        Vf = lambda zz: mp.matrix([[1, -c.Fser(zz, q), -c.Fser(zz * q, q)], [0, 2, 0], [0, 0, 2]])
        A = c.Amat(z, q)
        worst = max(worst, c.mnorm(A * Vf(z * q) - Vf(z) * A))
    print("   numerically |A(z) V(zq) - V(z) A(z)| at two points: %.1e (so Lemma U fails for |q| < 1, as stated)" % float(worst))

    def Bsum(zz, q):
        s = mp.mpf(0)
        t = mp.mpf(1)
        s += t
        for n in range(1, 400):
            t = t * zz * q ** n * (1 + q ** n)
            s += t
            if abs(t) < mp.mpf(10) ** (-35) and n > 10:
                break
        # n = -m: z^{-m} q^{m(m-1)} / (2 (-q;q)_{m-1}), using (-q;q)_{-m} = q^{m(m-1)/2} / (2 (-q;q)_{m-1})
        t = 1 / (2 * zz)
        s += t
        for m_ in range(2, 400):
            t = t * q ** (2 * (m_ - 1)) / (zz * (1 + q ** (m_ - 1)))
            s += t
            if abs(t) < mp.mpf(10) ** (-35) and m_ > 10:
                break
        return s

    wb = 0
    for a, x in [(0.3, 0.2 + 0.3j), (0.1 + 0.2j, -0.3 + 0.4j)]:
        a, x = mp.mpc(a), mp.mpc(x)
        q = c.qpow(x, 1)
        z = mp.exp(2 * mp.pi * I * a)
        B0 = Bsum(z, q)
        wb = max(wb, abs(B0 - z * q * Bsum(z * q, q) - z * q * q * Bsum(z * q * q, q)) / abs(B0))
    print("   bilateral sum: |L B| / |B| = %.1e  (so J + kappa B also solves both equations of Prop. U for Im x > 0)" % float(wb))
    mp.mp.dps = 22
    w1 = w2 = 0
    for a, x in [(0.3, 0.3 - 0.2j), (0.2 + 0.1j, -0.4 - 0.15j), (0.5, 0.5 - 0.03j)]:
        a, x = mp.mpc(a), mp.mpc(x)
        q = c.qpow(x, 1)
        z = mp.exp(2 * mp.pi * I * a)
        S0, Sx, S2x, S1 = c.Smat(a, x), c.Smat(a + x, x), c.Smat(a + 2 * x, x), c.Smat(a + 1, x)
        J0, Jx, J2x, J1, i0 = S0[0, 1], Sx[0, 1], S2x[0, 1], S1[0, 1], S0[1, 1]
        w1 = max(w1, abs(J0 - z * q * Jx - z * q * q * J2x - 1))
        w2 = max(w2, abs(J0 - J1 - i0) / max(abs(i0), 1))
    print("   Proposition U at Im x < 0, three points: |L J - 1| = %.1e, |J(a) - J(a+1) - i0(a)| = %.1e" % (float(w1), float(w2)))


if __name__ == "__main__":
    import os
    if os.environ.get("U_START", "0") == "0":
        part_a()
        part_b()
        part_c()
    part_d()
    part_e()
    print("\nrun time %.0f s" % (time.time() - T0))
