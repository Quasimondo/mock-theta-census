"""Block B: v33 Lemma B and Theorem 25 (the natural boundary).

 (a) tr A(z) at x0 = -h/k, exactly in Q(omega_k)[1/z] (omega_k = e^{2 pi i/k}, q0 = omega_k^{-h}), all
     coprime h <= k <= 12: constant in z; its value; the degree bound <= k/2 with q generic (sympy);
     A(z q0) = A(z)^{-1} A(z) A(z);
 (b) tr C(a) = tr C_b(a-h)^{-1} ... C_b(a-1)^{-1} as a polynomial in T with p generic, h <= 8: degree and
     leading coefficient (-1)^h p^{h(h+1)}; C_b^{-1} formula; the order of the factors, numerically with the
     block of S at a complex x (and that the reversed order fails);
 (c) at x0 = +h/k: tr of C_b(a+h-1) ... C_b(a) constant (exactly, in Q(omega_{2h})), equal to tr A;
     at -h/k: tr C at p = e^{pi i k/h} is not constant;
 (d) the deduction: det S at real x0 < 0 (formula, non-zero); x1 < -1/2 => x1' > 1/2 (sympy);
     J(-a) = Lambda J(a) Omega_{-1}, Omega_{-1} = S(a,x)^{-1} S^c(-a,x), Lambda = diag(1, e^{-2 pi i a}, e^{-2 pi i a});
 (e) the jump of the 2x2 block of Omega_gamma across (-inf, -1/2) by series on both sides: as a function of
     x1 and of eps, and a scan over a for a value where it vanishes; and across (-1/2, 0) for contrast.
Run:  python3 b_block.py
"""
import time
from math import gcd
import sympy as sp
import mpmath as mp
import core3 as c

T0 = time.time()
I = mp.mpc(0, 1)
w = sp.Symbol('w')


def cyc_reduce(expr, k):
    """reduce a polynomial in w modulo the k-th cyclotomic polynomial."""
    P = sp.Poly(sp.cyclotomic_poly(k, w), w)
    return sp.Poly(sp.expand(expr), w).rem(P).as_expr()


def matmul_red(A, B, k):
    return sp.Matrix(2, 2, lambda i, j: cyc_reduce(sum(A[i, l] * B[l, j] for l in range(2)), k))


def part_a():
    print("(a) tr A(z) at x0 = -h/k, exactly (u = 1/z, coefficients in Q(omega_k))")
    u = sp.Symbol('u')
    results = []
    for k in range(1, 13):
        for h in range(1, k + 1):
            if gcd(h, k) != 1:
                continue
            e = (-h) % k                     # q0 = omega^e
            def qp(n):                       # q0^n as a power of w
                return w ** ((e * n) % k)
            M = sp.eye(2)
            for j in range(k):
                # A(z q0^j) = [[0, u q0^{-j} q0^{-2}], [1, -q0^{-1}]]
                Aj = sp.Matrix([[0, u * qp(-j) * qp(-2)], [1, -qp(-1)]])
                M = sp.Matrix(2, 2, lambda i, jj: sp.expand(sum(M[i, l] * Aj[l, jj] for l in range(2))))
                M = M.applyfunc(lambda t: sp.Poly(t, u).as_expr())
            tr = sp.Poly(sp.expand(M[0, 0] + M[1, 1]), u)
            coeffs = [cyc_reduce(cf, k) if k > 1 else cf for cf in tr.all_coeffs()[::-1]]
            const = sp.nsimplify(coeffs[0])
            nonconst = [sp.simplify(cf) for cf in coeffs[1:]]
            results.append((h, k, tr.degree(), all(cf == 0 for cf in nonconst), const))
    bad = [r for r in results if not r[3]]
    vals = sorted(set(str(r[4]) for r in results))
    print("   %d pairs (h, k), k <= 12: non-constant traces: %d; formal degree in 1/z <= k/2: %s; values: %s" %
          (len(results), len(bad), all(r[2] <= r[1] // 2 for r in results), vals))
    print("   value == (-1)^k in every case:", all(sp.simplify(r[4] - (-1) ** r[1]) == 0 for r in results))
    # degree bound with q generic
    q = sp.Symbol('q')
    ok = True
    for k in range(1, 11):
        M = sp.eye(2)
        for j in range(k):
            Aj = sp.Matrix([[0, u * q ** (-j - 2)], [1, -1 / q]])
            M = (M * Aj).applyfunc(sp.expand)
        d = sp.Poly(sp.expand((M[0, 0] + M[1, 1]) * q ** (3 * k * k)), u).degree()
        ok &= d <= k // 2
    print("   q generic, k <= 10: degree of tr A in 1/z <= k/2:", ok)
    # conjugation identity, numerically at a root of unity
    mp.mp.dps = 30
    wst = 0
    for (h, k) in [(1, 3), (2, 5), (3, 7)]:
        q0 = mp.exp(-2 * mp.pi * I * h / k)
        z = mp.mpc(0.37, 0.81)
        Af = lambda zz: mp.matrix([[0, 1 / (zz * q0 ** 2)], [1, -1 / q0]])
        cal = lambda zz: mp.fprod([Af(zz * q0 ** j) for j in range(k)]) if False else None
        def calA(zz):
            M = mp.eye(2)
            for j in range(k):
                M = M * Af(zz * q0 ** j)
            return M
        wst = max(wst, c.mnorm(calA(z * q0) - c.inv(Af(z)) * calA(z) * Af(z)))
    print("   A(z q0) = A(z)^{-1} A(z) A(z) at three roots of unity: %.1e" % float(wst))


def part_b():
    print("\n(b) tr C(a) for x0 = -h/k: polynomial in T, p generic")
    T, p = sp.symbols('T p')
    Cb = lambda TT: sp.Matrix([[p, -p / TT], [-1, 0]])
    Cbi = lambda TT: sp.Matrix([[0, -1], [-TT / p, -TT]])
    print("   C_b^{-1} == [[0, -1], [-T/p, -T]]:", sp.simplify(Cb(T).inv() - Cbi(T)) == sp.zeros(2, 2))
    allok = True
    for h in range(1, 9):
        M = sp.eye(2)
        for j in range(h, 0, -1):           # C_b(a-h)^{-1} ... C_b(a-1)^{-1}, T(a-j) = T p^{2j}
            M = (M * Cbi(T * p ** (2 * j))).applyfunc(sp.expand)
        tr = sp.Poly(sp.expand(M[0, 0] + M[1, 1]), T)
        lc = sp.simplify(tr.LC())
        want = (-1) ** h * p ** (h * (h + 1))
        ok = tr.degree() == h and sp.simplify(lc - want) == 0
        allok &= ok
        print("   h = %d: degree %d, leading coefficient %s  (claim (-1)^h p^{h(h+1)}: %s)" % (h, tr.degree(), lc, ok))
    # order of the factors, numerically with the block of S
    mp.mp.dps = 25
    a, x = mp.mpc(0.3, 0.1), mp.mpc(0.3, 0.4)
    pp = c.ppow(x, 1)
    Tf = lambda aa: mp.exp(mp.pi * I * (2 * aa - 1) / x)
    Cbm = lambda aa: mp.matrix([[pp, -pp / Tf(aa)], [-1, 0]])
    B = lambda aa: c.block_series(aa, x)
    for h in (1, 2, 3):
        prod = mp.eye(2)
        for j in range(h, 0, -1):
            prod = prod * c.inv(Cbm(a - j))
        rev = mp.eye(2)
        for j in range(1, h + 1):
            rev = rev * c.inv(Cbm(a - j))
        e1 = c.mnorm(B(a - h) - prod * B(a)) / c.mnorm(B(a - h))
        e2 = c.mnorm(B(a - h) - rev * B(a)) / c.mnorm(B(a - h))
        print("   B(a - %d) = C_b(a-%d)^{-1}...C_b(a-1)^{-1} B(a) at x = 0.3+0.4i: %.1e;  reversed order: %.1e" % (h, h, float(e1), float(e2)))


def part_c():
    print("\n(c) x0 = +h/k: tr C_b(a+h-1)...C_b(a) exactly in Q(omega_{2h}) (p = e^{-pi i k/h})")
    T = sp.Symbol('T')
    rows = []
    for k in range(1, 9):
        for h in range(1, 9):
            if gcd(h, k) != 1:
                continue
            n = 2 * h
            e = (-k) % n                     # p = omega_{2h}^{-k}
            pw = lambda m: w ** ((e * m) % n)
            M = sp.eye(2)
            for j in range(h - 1, -1, -1):   # C_b(a+h-1) ... C_b(a), T(a+j) = T p^{-2j}
                # 1/T(a+j) = p^{2j}/T
                Cj = sp.Matrix([[pw(1), -sp.expand(pw(1) * pw(2 * j)) / T], [-1, 0]])
                M = (M * Cj).applyfunc(sp.expand)
            tr = sp.expand(sp.expand(M[0, 0] + M[1, 1]) * T ** h)
            P = sp.Poly(tr, T)
            cfs = [cyc_reduce(sp.expand(cf).subs(w ** n, 1), n) for cf in P.all_coeffs()]
            cfs = [sp.simplify(cf) for cf in cfs]
            # constant means only the T^h coefficient survives
            deg = P.degree()
            nonconst = [cf for i, cf in enumerate(cfs) if (deg - i) != h and cf != 0]
            val = cfs[deg - h] if deg - h >= 0 else 0
            rows.append((h, k, len(nonconst) == 0, sp.nsimplify(val)))
    print("   %d pairs (h, k <= 8): constant: %s; value == (-1)^k: %s" %
          (len(rows), all(r[2] for r in rows), all(sp.simplify(r[3] - (-1) ** r[1]) == 0 for r in rows)))
    # at -h/k the trace varies: numerically
    mp.mp.dps = 20
    out = []
    for (h, k) in [(1, 2), (2, 3), (3, 5)]:
        pv = mp.exp(mp.pi * I * k / h)
        vals = []
        for Tv in (mp.mpf(1), mp.mpc(0.3, 0.7), mp.mpf(2.5)):
            M = mp.eye(2)
            for j in range(h, 0, -1):
                Tj = Tv * pv ** (2 * j)
                M = M * mp.matrix([[0, -1], [-Tj / pv, -Tj]])
            vals.append(M[0, 0] + M[1, 1])
        out.append("(%d,%d): %s" % (h, k, ", ".join(mp.nstr(v, 4) for v in vals)))
    print("   tr C at x0 = -h/k for T = 1, 0.3+0.7i, 2.5:  " + ";  ".join(out))


def part_d():
    print("\n(d) the deduction of Theorem 25")
    mp.mp.dps = 25
    vals = []
    for x0 in [-mp.mpf(1) / 3, -mp.mpf(2) / 3, -1, -mp.mpf(7) / 5, -mp.mpf(11) / 2]:
        for a in (mp.mpf(0.3), mp.mpc(0.2, 1.5), mp.mpc(-2, -1)):
            vals.append(abs(c.detS_formula(a, mp.mpc(x0))))
    print("   |det S| from the closed form at real x0 in {-1/3, -2/3, -1, -7/5, -11/2}, three a: min %.3e, max %.3e (never 0)"
          % (float(min(vals)), float(max(vals))))
    x = sp.Symbol('x', real=True)
    print("   {x < -1/2} -> x' - 1/2 =", sp.simplify(x / (1 + 2 * x) - sp.Rational(1, 2)), "> 0 there:",
          sp.solveset(sp.simplify(x / (1 + 2 * x) - sp.Rational(1, 2)) > 0, x, sp.Interval.open(-sp.oo, -sp.Rational(1, 2))) ==
          sp.Interval.open(-sp.oo, -sp.Rational(1, 2)))
    mp.mp.dps = 22
    wst = 0
    for a, x in [(0.3, 0.3 + 0.2j), (0.2 + 0.1j, -0.4 + 0.3j), (0.7, 1.1 + 0.5j)]:
        a, x = mp.mpc(a), mp.mpc(x)
        Om = c.inv(c.Smat(a, x)) * c.Sc(-a, x)
        L = mp.diag([1, mp.exp(-2 * mp.pi * I * a), mp.exp(-2 * mp.pi * I * a)])
        lhs = c.Jframe(-a, x)
        wst = max(wst, c.mnorm(lhs - L * c.Jframe(a, x) * Om) / c.mnorm(lhs))
        lam_alt = c.Delta(a, x)[1, 1] / c.Delta(-a, x)[1, 1]
        wst = max(wst, abs(lam_alt - mp.exp(-2 * mp.pi * I * a)))
    print("   J(-a) = diag(1, e^{-2 pi i a}, e^{-2 pi i a}) J(a) Omega_{-1}, Omega_{-1} = S(a,x)^{-1} S^c(-a,x), three points: %.1e"
          % float(wst))


def part_e():
    print("\n(e) the jump of the 2x2 block of Omega_gamma by series (25 digits after cancellation); |O(x1 + i eps) - O(x1 - i eps)|")
    mp.mp.dps = 40
    a = mp.mpc(0.3, 0.05)
    blk = lambda aa, xx: c.auto_prec(lambda: c.Omega3_block_series(aa, xx), target=25)
    for x1 in [-0.52, -0.55, -0.6, -0.7, -0.8, -0.9, -0.97, -1.05, -1.2, -1.5, -2.0, -3.0, -0.3, -0.1]:
        line = "   x1 = %5.2f:" % x1
        for eps in [0.02, 0.01, 0.005, 0.0025]:
            try:
                d = c.mnorm(blk(a, mp.mpc(x1, eps)) - blk(a, mp.mpc(x1, -eps)))
                line += " %.2e" % float(d)
            except Exception as ex:
                line += " (%s)" % type(ex).__name__
        print(line)
    print("   scan over a at x1 = -0.7 and x1 = -1.5, eps = 0.005: min / median / max of the jump")
    for x1 in (-0.7, -1.5):
        vals = []
        for re in [k / 10 for k in range(0, 10)]:
            for im in (-0.4, 0.0, 0.4):
                aa = mp.mpc(re, im)
                bu, bd = blk(aa, mp.mpc(x1, 0.005)), blk(aa, mp.mpc(x1, -0.005))
                d = c.mnorm(bu - bd) / max(c.mnorm(bu), c.mnorm(bd))
                vals.append((float(d), (re, im)))
        vals.sort()
        print("   x1 = %.2f: relative jump |O+ - O-| / max|O+-|: min %.2e at a = %s, median %.2e, max %.2e (30 values of a)" %
              (x1, vals[0][0], vals[0][1], vals[len(vals) // 2][0], vals[-1][0]))
    for aa in (mp.mpf(0), mp.mpf(0.5), mp.mpf(0.25), mp.mpc(0, 1)):
        bu, bd = blk(aa, mp.mpc(-0.7, 0.005)), blk(aa, mp.mpc(-0.7, -0.005))
        print("   special a = %s at x1 = -0.7, eps = 0.005: jump %.2e, relative %.2e" %
              (mp.nstr(aa, 3), float(c.mnorm(bu - bd)), float(c.mnorm(bu - bd) / max(c.mnorm(bu), c.mnorm(bd)))))


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
    part_d()
    part_e()
    print("\nrun time %.0f s" % (time.time() - T0))
