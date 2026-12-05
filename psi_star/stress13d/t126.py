"""Round 13d, block 5 (Priority 2, part): Theorem 126 (v131), k = 3.

Own code, mpmath 50 digits. A+(x) = sum Q^{n^2}(-r;Q)_n x^n/(Q)_{2n}, r^2 = Q, A- with -r,
E = (A+ + A-)/2, O = (A+ - A-)/(2r); C(x) = sum Q^{n^2}(-Q;Q)_n x^n/(Q)_{2n+1}.
 a  (e1), (e2), (e3) at x = Q^m, m = -5..5, and at three complex x, four values of Q;
    controls with a flipped sign
 b  D(x) = -1 at the same points; the row relation of Step 3; D(0)
 c  the coefficient recurrences of Step 1 exactly (sympy, r symbolic with r^2 = Q), n <= 12
"""
import sys, time
import mpmath as mp
import sympy as sp

mp.mp.dps = 50


def series(Q, r, x, kind, N=None):
    s = mp.mpf(0)
    t = mp.mpf(1)  # running (-a;Q)_n / (Q)_{2n} piece
    n = 0
    tol = mp.mpf(10) ** (-mp.mp.dps - 5)
    a = r if kind == "A+" else (-r if kind == "A-" else Q)
    while True:
        if kind == "C":
            den = 1
            term = Q ** (n * n) * x ** n
            num = 1
            for j in range(n):
                num *= 1 + Q * Q ** j
            for j in range(1, 2 * n + 2):
                den *= 1 - Q ** j
        else:
            term = Q ** (n * n) * x ** n
            num = 1
            for j in range(n):
                num *= 1 + a * Q ** j
            den = 1
            for j in range(1, 2 * n + 1):
                den *= 1 - Q ** j
        tt = term * num / den
        s += tt
        if n > 5 and abs(tt) < tol * max(1, abs(s)):
            break
        n += 1
        if n > 400:
            break
    return s


def EOC(Q, x):
    r = mp.sqrt(Q)
    Ap = series(Q, r, x, "A+")
    Am = series(Q, r, x, "A-")
    return (Ap + Am) / 2, (Ap - Am) / (2 * r), series(Q, r, x, "C")


def block_ab():
    print("== 13d.5a,b Theorem 126: (e1)-(e3) and D(x) ==")
    Qs = [mp.mpf("0.3"), mp.mpf("-0.6"), mp.mpc(0, 0.5), 0.8 * mp.exp(2j * mp.pi * 0.1)]
    ok = True
    for Q in Qs:
        xs = [Q ** m for m in range(-5, 6)] + [mp.mpc(1.3, -0.7), mp.mpc(-2, 0.4), mp.mpc(0.2, 3)]
        worst = [mp.mpf(0)] * 4
        ctl = mp.mpf(10) ** 10
        for x in xs:
            v = {j: EOC(Q, Q ** j * x) for j in range(-1, 4)}
            E = {j: v[j][0] for j in v}; O = {j: v[j][1] for j in v}; C = {j: v[j][2] for j in v}
            e1 = E[0] - O[1] - (1 + Q * x) * E[2] + O[3]
            e2 = Q * O[0] - E[1] - Q * (1 + Q * x) * O[2] + E[3]
            e3 = C[0] - C[1] - Q * (1 + x) * C[2] + Q * C[3]
            sc = max(abs(E[0]), abs(O[0]), abs(C[0]), abs(E[3]), 1)
            Dm = mp.matrix([[E[0], O[0], C[1]], [Q * O[-1], E[-1], C[0]], [Q * O[1], E[1], Q * C[2]]])
            D = mp.det(Dm)
            worst[0] = max(worst[0], abs(e1) / sc)
            worst[1] = max(worst[1], abs(e2) / sc)
            worst[2] = max(worst[2], abs(e3) / sc)
            worst[3] = max(worst[3], abs(D + 1))
            c1 = E[0] + O[1] - (1 + Q * x) * E[2] + O[3]
            ctl = min(ctl, abs(c1) / sc)
        print(f"  Q = {mp.nstr(Q, 6)}: max |e1|, |e2|, |e3| (rel) = {mp.nstr(worst[0], 3)}, {mp.nstr(worst[1], 3)}, {mp.nstr(worst[2], 3)};"
              f" max |D + 1| = {mp.nstr(worst[3], 3)}; control (sign of O(Qx) flipped) min = {mp.nstr(ctl, 3)}")
        ok &= max(worst) < mp.mpf(10) ** -35 and ctl > mp.mpf(10) ** -10
    # D(0)
    Q = mp.mpf("0.3")
    C0 = 1 / (1 - Q)
    D0 = mp.det(mp.matrix([[1, 0, C0], [0, 1, C0], [0, 1, Q * C0]]))
    print("  D(0) from E=1, O=0, C=1/(1-Q) at Q = 0.3:", D0)
    return ok


def block_c(N=12):
    print("== 13d.5c Step 1 coefficient recurrences, exact ==")
    Q, r = sp.symbols("Q r")
    def poch(a, n):
        return sp.prod([1 - a * Q ** j for j in range(n)])
    def qp(n):
        return sp.prod([1 - Q ** j for j in range(1, n + 1)])
    ok = True
    for m in range(1, N + 1):
        # a-recurrence with denominators cleared ((Q)_{2m} = (Q)_{2m-2}(1-Q^{2m-1})(1-Q^{2m})), Q = r^2
        R = lambda e: r ** (2 * e)
        lhs = (1 - r * R(m - 1)) * (1 - R(2 * m)) * R(m * m) * sp.prod([1 + r * R(j) for j in range(m)])
        rhs = R(2 * m - 1) * R((m - 1) ** 2) * sp.prod([1 + r * R(j) for j in range(m - 1)]) * (1 - R(2 * m - 1)) * (1 - R(2 * m))
        ok &= sp.expand(lhs - rhs) == 0
        # c-recurrence: (Q)_{2m+1} = (Q)_{2m-1}(1-Q^{2m})(1-Q^{2m+1})
        lc = (1 - Q ** m) * (1 - Q ** (2 * m + 1)) * Q ** (m * m) * poch(-Q, m)
        rc = Q ** (2 * m - 1) * Q ** ((m - 1) ** 2) * poch(-Q, m - 1) * (1 - Q ** (2 * m)) * (1 - Q ** (2 * m + 1))
        ok &= sp.expand(lc - rc) == 0
    print(f"  (1 - rQ^(m-1))(1 - Q^(2m)) a_m = Q^(2m-1) a_(m-1) and the c_m recurrence, 1 <= m <= {N}: {ok}")
    return ok


if __name__ == "__main__":
    t0 = time.time()
    r = {"ab": block_ab(), "c": block_c()}
    print("13d.5 results:", r, f"({time.time() - t0:.1f}s)")
