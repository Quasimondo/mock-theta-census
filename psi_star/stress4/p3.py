"""Priority 3: Part 13 (v43-v45), the odd-even partitions.

 (a) Proposition J at u_k = b/2 + k/(2b), k = -1..3: generic x and x = i eps/pi (q = e^{-eps}); the full sum, and the size of
     the first omitted term against the stated order p^{(3-k)/2}, p^{4-k};
 (b) the coefficients alpha_j, beta_j of v45 §0 by an independent method: high-precision values of O(e^{-eps}) and
     G(i; e^{-eps}) divided by the leading term, interpolated by a polynomial of degree D in eps at Chebyshev nodes
     (no Euler-Maclaurin, no saddle); exact identification (rational, resp. rational times sqrt5 or i sqrt3) by
     continued fractions; the field pattern; the divergence rates; the saddle behind the rate of alpha_j;
 (c) OE(n) exactly to n = NMAX, OE - M = (-1)^n W, the remainder, and the contribution of q = e^{+-2 pi i/3},
     computed from the radial expansion of O(zeta_3 e^{-eps}) (constant C3 fitted here);
 (d) radial growth at the roots of unity of order 3..12.
"""
import sys
import time
import math
from fractions import Fraction as Fr
import mpmath as mp

T0 = time.time()
I = mp.mpc(0, 1)
PI = mp.pi
NMAX = 12000


def G(s, q, tol_digits):
    """G(s; q) = sum s^m q^{m(m+1)/2}/(q^2;q^2)_m, summed until the terms are 10^-tol below the largest."""
    tot, t, m, mx = mp.mpf(0), mp.mpf(1), 0, mp.mpf(0)
    q2 = q * q
    qm, q2m = mp.mpf(1), mp.mpf(1)
    while True:
        tot += t
        a = abs(t)
        if a > mx:
            mx = a
        m += 1
        qm *= q
        q2m *= q2
        t = t * s * qm / (1 - q2m)
        if m > 10 and abs(t) < mx * mp.mpf(10) ** (-tol_digits):
            return tot


# ------------------------------------------------------------------ (a)
def part_a():
    import core4 as c
    print("(a) Proposition J: e^{pi i u_k^2/2} I(u_k)/c = sum_n (-1)^n i^n p^{n^2/2+n-kn/2}/(p^2;p^2)_n G((-1)^n i^k; q), q = e^{pi i x}")
    print("    (p^alpha = e^{-pi i alpha/x}; a principal power p**(1/2) gives a wrong sign for even k and odd n, and with it an apparent"
          " failure of 0.2 to 1.0 at x = +-0.7 + 0.3i)")
    pts = [("x = 0.3+0.8i", mp.mpc(0.3, 0.8)), ("x = 0.7+0.3i", mp.mpc(0.7, 0.3)), ("x = -0.7+0.3i", mp.mpc(-0.7, 0.3)),
           ("x = -1.5+0.4i", mp.mpc(-1.5, 0.4))] + [("eps = %s" % e, I * mp.mpf(e) / PI) for e in ("1", "0.5", "0.2", "0.1", "0.05")]
    for tag, x in pts:
        for k in (-1, 0, 1, 2, 3):
            t = time.time()
            # the terms, first at 25 digits, to choose the precision that resolves the n = 1 and n = 2 terms
            def terms_at(dps):
                with mp.workdps(dps + 40):
                    xx = mp.mpc(x)
                    qh = mp.exp(PI * I * xx)
                    out, den = [], mp.mpf(1)
                    Gs = {s_: G(s_, qh, dps + 30) for s_ in (I ** k, -I ** k)}
                    for n in range(400):
                        if n:
                            den *= 1 - mp.exp(-2 * PI * I * n / xx)
                        al = mp.mpf(n * n) / 2 + n - mp.mpf(k * n) / 2
                        out.append((-1) ** n * I ** n * mp.exp(-PI * I * al / xx) / den * Gs[(-1) ** n * I ** k])
                        if n > 3 and abs(out[-1]) < mp.mpf(10) ** (-dps - 10) * abs(out[0]):
                            break
                    return out
            tr = terms_at(25)
            need = -float(mp.log10(abs(tr[2]) / abs(tr[0]) + mp.mpf(10) ** -200))
            dps = int(min(max(25, need + 15), 130)) + (20 if abs(mp.re(x)) > 1 else 0)
            mp.mp.dps = dps
            b = c.sqrtp(x)
            u = b / 2 + mp.mpf(k) / (2 * b)
            try:
                lhs = mp.exp(PI * I * u ** 2 / 2) * c.kfree_integral(u, x) / c.c3.cfac(x)
            except Exception as ex:
                print("   %-14s k = %2d: %s" % (tag, k, ex))
                continue
            tr = terms_at(dps)
            full = sum(tr)
            e_full = abs(lhs - full) / abs(lhs)
            e0 = abs(lhs - tr[0]) / abs(lhs)
            res1 = abs(tr[1]) / abs(lhs) > mp.mpf(10) ** (-dps + 5)
            r1 = abs(lhs - tr[0]) / abs(tr[1])
            r2 = abs(lhs - tr[0] - tr[1]) / abs(tr[2])
            res2 = abs(tr[2]) / abs(lhs) > mp.mpf(10) ** (-dps + 5)
            print("   %-14s k = %2d (%2d digits): full sum %.1e; one-term error |lhs - G(i^k)|/|lhs| = %.2e, /|n=1 term| = %s;"
                  " |lhs - two terms|/|n=2 term| = %s  [%.0f s]" %
                  (tag, k, dps, float(e_full), float(e0), ("%.6f" % float(r1)) if res1 else "n=1 term below precision (%.0e)" % float(abs(tr[1]) / abs(lhs)), ("%.6f" % float(r2)) if res2 else "n=2 term below precision (%.0e)" %
                   float(abs(tr[2]) / abs(lhs)), time.time() - t))
    mp.mp.dps = 25


# ------------------------------------------------------------------ (b)
LEAD_O = lambda e: mp.sqrt(2 / mp.sqrt(5)) * mp.exp(PI ** 2 / (20 * e))
CL2 = None


def lead_G(e):
    return mp.sqrt(2 / mp.sqrt(3)) * mp.exp(I * mp.clsin(2, PI / 3) / (2 * e))


def fit_series(fun, ea, eb, D, dps):
    """values fun(eps) at D+1 Chebyshev nodes in [ea, eb]; returns the monomial coefficients in eps."""
    with mp.workdps(dps):
        nodes = [(ea + eb) / 2 + (eb - ea) / 2 * mp.cos(PI * (2 * j + 1) / (2 * (D + 1))) for j in range(D + 1)]
        s = eb
        A = mp.matrix(D + 1, D + 1)
        rhs = mp.matrix(D + 1, 1)
        for i, e in enumerate(nodes):
            t = e / s
            for j in range(D + 1):
                A[i, j] = t ** j
            rhs[i] = fun(e)
        sol = mp.lu_solve(A, rhs)
        return [sol[j] / s ** j for j in range(D + 1)]


def ident(v, d, digits):
    """v = rational * sqrt(d)^{par} ? returns Fraction and the size of the residual."""
    with mp.workdps(digits + 20):
        fr = Fr(mp.nstr(v, digits)).limit_denominator(10 ** (digits // 2 - 2))
        return fr, abs(v - mp.mpf(fr.numerator) / fr.denominator) / abs(v)


def smooth(nn):
    for pr in (2, 3, 5, 7, 11, 13):
        while nn % pr == 0:
            nn //= pr
    return nn == 1


COEF = {}


def part_b(D=110, J=16):
    print("\n(b) the coefficients of v45 §0 by polynomial interpolation in eps at Chebyshev nodes: O on [1/1000, 1/250], degree %d, 300 digits;"
          " G(i) on [1/2000, 1/500], degree %d, 820 digits (about 430 digits cancel); a second fit on a smaller interval with degree - 10"
          " gives the error" % (D, D + 40))
    t = time.time()
    # O on [1/1000, 1/250] at 300 digits (no cancellation); G(i) on [1/1000, 1/250] at 520 digits (cancels about 214 digits)
    fO = lambda e: G(1, mp.exp(-e), mp.mp.dps + 5) / LEAD_O(e)
    fG = lambda e: G(I, mp.exp(-e), mp.mp.dps + 5) / lead_G(e)
    res = {}
    for name, f, dps, iv1, iv2, DD in (("O", fO, 300, (1000, 250), (900, 300), D),
                                       ("G(i)", fG, 820, (2000, 500), (1800, 560), D + 40)):
        with mp.workdps(dps):
            c1 = fit_series(f, mp.mpf(1) / iv1[0], mp.mpf(1) / iv1[1], DD, dps)
            c2 = fit_series(f, mp.mpf(1) / iv2[0], mp.mpf(1) / iv2[1], DD - 10, dps)   # a second interval and degree, for the error
        res[name] = (c1, c2)
        print("   %s: fitted [%.0f s]" % (name, time.time() - t))
    mp.mp.dps = 15
    mp.mp.dps = 300
    exact_given = {"O": [1, -mp.sqrt(5) / 40, mp.mpf(69) / 3200, -1669 * mp.sqrt(5) / 384000, mp.mpf(155187) / 20480000],
                   "G(i)": [1, -17 * mp.sqrt(3) / 216 * I, -mp.mpf(4321) / 31104, 16874869 * mp.sqrt(3) / 100776960 * I,
                            mp.mpf(25218124997) / 29023764480]}
    with mp.workdps(300):
        for name, d, unit in (("O", 5, mp.sqrt(5)), ("G(i)", 3, I * mp.sqrt(3))):
            c1, c2 = res[name]
            COEF[name] = c1
            print("   %s: coefficient j, agreement of the two fits (digits), the stated value (v45 §0, j <= 4), the identification:" % name)
            for j in range(J + 1):
                agree = -float(mp.log10(abs(c1[j] - c2[j]) / abs(c1[j])))
                dig = int(min(agree, 250)) - 3
                v = c1[j] / unit ** (j % 2)
                wrong_part = abs(mp.im(v)) / abs(v)        # must be real
                fr, rr = ident(mp.re(v), d, dig)
                st = ""
                if j < len(exact_given[name]):
                    st = "stated: %.1e" % float(abs(c1[j] - exact_given[name][j]) / abs(c1[j]))
                den = fr.denominator
                print("     j = %2d: %5.1f digits; %-15s field part off by %.0e; %s%s/%s (denominator %s, %d-digit numerator; residual %.0e)" %
                      (j, agree, st, float(wrong_part), "" if j % 2 == 0 else ("sqrt5 * " if name == "O" else "i sqrt3 * "),
                       fr.numerator if len(str(fr.numerator)) < 30 else "...", den if len(str(den)) < 30 else "...",
                       "smooth (primes <= 13)" if smooth(den) else "NOT smooth", len(str(abs(fr.numerator))), float(rr)))
            ratios = [c1[j + 1] / (j * c1[j]) for j in range(8, J)]
            print("   %s: alpha_{j+1}/(j alpha_j) for j = 8..%d: %s" % (name, J - 1, ", ".join(mp.nstr(r, 5) for r in ratios)))
        # Richardson on the ratios of O: r_j = rho (1 + a/j + ...)
        c1 = res["O"][0]
        rr = [c1[j + 1] / (j * c1[j]) for j in range(1, 60)]
        cg = res["G(i)"][0]
        rg = [cg[j + 1] / (j * cg[j]) for j in range(1, 60)]
        print("   ratios at j = 20, 40, 59 for O: %s; for G(i): %s" % (", ".join(mp.nstr(rr[j - 1], 8) for j in (20, 40, 59)),
                                                                     ", ".join(mp.nstr(rg[j - 1], 8) for j in (20, 40, 59))))
        def rich(seq, j0, order=6):
            # Richardson extrapolation in 1/j
            js = list(range(j0, j0 + order + 1))
            A = mp.matrix([[mp.mpf(1) / mp.mpf(jj) ** k for k in range(order + 1)] for jj in js])
            return mp.lu_solve(A, mp.matrix([seq[jj - 1] for jj in js]))[0]
        lo, lg = rich(rr, 45), rich(rg, 45)
        print("   limits (Richardson in 1/j from j = 45): O: %s; G(i): %s" % (mp.nstr(lo, 12), mp.nstr(lg, 12)))
        print("   candidates: -1/Cl2 i = %s; -2/(4 pi^2/5) = -5/(2 pi^2) = %s; -10/(4 pi^2) = %s" %
              (mp.nstr(-I / mp.clsin(2, PI / 3), 12), mp.nstr(-5 / (2 * PI ** 2), 12), mp.nstr(-10 / (4 * PI ** 2), 12)))
        # Borel singularity S = 1/limit (alpha_j ~ Gamma(j) S^{-j}): for G(i) it should be i Cl2
        So, Sg = 1 / lo, 1 / lg
        print("   Borel singularity S = 1/limit: O: %s; G(i): %s (i Cl2 = %s)" % (mp.nstr(So, 12), mp.nstr(Sg, 12), mp.nstr(I * mp.clsin(2, PI / 3), 12)))
        print("   S(O) against -2 pi^2/5 = %s: %.1e; mp.identify(-S(O), [pi^2, log(phi)^2]) = %s" %
              (mp.nstr(-2 * PI ** 2 / 5, 12), float(abs(So + 2 * PI ** 2 / 5)), mp.identify(-So, ["pi**2", "log((1+sqrt(5))/2)**2"], tol=mp.mpf(10) ** -9)))


# ------------------------------------------------------------------ (c)
def oe_exact(N):
    v = [1] + [0] * (N - 1)          # 1/(q^2;q^2)_m, running
    out = [0] * N
    m = 0
    while True:
        e = m * (m + 1) // 2
        if e >= N:
            break
        for i in range(N - e):
            out[i + e] += v[i]
        m += 1
        st = 2 * m
        for i in range(st, N):
            v[i] += v[i - st]
    return out


def part_c():
    print("\n(c) OE(n) exactly to n = %d; OE - M = (-1)^n W; the remainder; the contributions of q = e^{+-2 pi i/3} and q = +-i" % (NMAX - 1))
    t = time.time()
    OE = oe_exact(NMAX)
    print("   OE(0..19) = %s; OE(%d) has %d digits  [%.0f s]" % (OE[:20], NMAX - 1, len(str(OE[NMAX - 1])), time.time() - t))
    if "O" not in COEF:
        part_b()
    mp.mp.dps = 120
    al, be = COEF["O"][:60], COEF["G(i)"][:60]
    A0 = PI ** 2 / 20
    A = I * mp.clsin(2, PI / 3) / 2
    lam, alp = mp.sqrt(2 / mp.sqrt(5)), mp.sqrt(2 / mp.sqrt(3))

    def bessum(cs, B, n, J):
        s = 0
        z = 2 * mp.sqrt(B * n)
        for j in range(J):
            s += cs[j] * (B / n) ** (mp.mpf(j + 1) / 2) * mp.besseli(j + 1, z)
        return s

    def Mn(n, J=45):
        return lam * bessum(al, A0, n, J)

    def Wn(n, J=45):
        return mp.re((1 + I) * alp * bessum(be, A, n, J))

    # the radial expansion at zeta_3 = e^{2 pi i/3}: O(zeta3 e^{-eps}) = C3 e^{A3/eps} (1 + d1 eps + ...), A3 = pi^2/180
    A3 = PI ** 2 / 180
    z3 = mp.exp(2 * PI * I / 3)
    t = time.time()
    f3 = lambda e: G(1, z3 * mp.exp(-e), mp.mp.dps + 5) * mp.exp(-A3 / e)
    c3a = fit_series(f3, mp.mpf(1) / 800, mp.mpf(1) / 200, 30, 260)
    c3b = fit_series(f3, mp.mpf(1) / 700, mp.mpf(1) / 250, 26, 260)
    C3 = c3a[0]
    d3 = [c3a[j] / C3 for j in range(8)]
    print("   O(zeta3 e^{-eps}) e^{-pi^2/(180 eps)} = C3 (1 + d1 eps + d2 eps^2 + ...): C3 = %s (two fits agree to %.0e), |C3| = %s, arg C3/pi = %s;"
          " d1 = %s, d2 = %s  [%.0f s]" % (mp.nstr(C3, 25), float(abs(c3a[0] - c3b[0])), mp.nstr(abs(C3), 20), mp.nstr(mp.arg(C3) / PI, 20),
                                         mp.nstr(d3[1], 15), mp.nstr(d3[2], 12), time.time() - t))
    with mp.workdps(40):
        cand = ["sqrt(3)", "sqrt(5)", "sqrt(15)"]
        for nm, v in (("Re C3^2", mp.re(C3 ** 2)), ("Im C3^2", mp.im(C3 ** 2)), ("|C3|^2", abs(C3) ** 2), ("Re d1", mp.re(d3[1])),
                      ("Im d1", mp.im(d3[1])), ("Re d2", mp.re(d3[2])), ("Im d2", mp.im(d3[2]))):
            print("   %-8s = %s  identify: %s" % (nm, mp.nstr(v, 25), mp.identify(v, cand, tol=mp.mpf(10) ** -25) or
                                                  (str(Fr(mp.nstr(v, 25)).limit_denominator(10 ** 6)) + " ?")))
    def Z3(n, J=8):
        # contribution of zeta3 and its conjugate: 2 Re[ zeta3^{-n} C3 sum_j d_j (A3/n)^{(j+1)/2} I_{j+1}(2 sqrt(A3 n)) ]
        s = 0
        z = 2 * mp.sqrt(A3 * n)
        for j in range(J):
            s += c3a[j] * (A3 / n) ** (mp.mpf(j + 1) / 2) * mp.besseli(j + 1, z)
        return 2 * mp.re(z3 ** (-n) * s)

    # the fourth roots: in the sector, O(i e^{-w}) = C+ e^{i Cl2/(8w)} (1 + ...) + C- e^{-i Cl2/(8w)} (1 + ...) (measured in (d));
    # C+ from the ray arg w = 1.2 (where the first term dominates), C- from arg w = -1.2
    t = time.time()
    Cl = mp.clsin(2, PI / 3)
    def rayfit(zeta, Phi, th, t1, t2, D, dps):
        f = lambda tt: G(1, zeta * mp.exp(-tt * mp.exp(I * th)), mp.mp.dps + 5) * mp.exp(-Phi / (tt * mp.exp(I * th)))
        cc = fit_series(f, mp.mpf(1) / t1, mp.mpf(1) / t2, D, dps)
        return [cc[jj] / mp.exp(I * th) ** jj for jj in range(D + 1)]
    Pp, Pm = I * Cl / 8, -I * Cl / 8
    cp = rayfit(I, Pp, 1.2, 1600, 400, 30, 420)
    cm = rayfit(I, Pm, -1.2, 1600, 400, 30, 420)
    cp2 = rayfit(I, Pp, 0.9, 1400, 450, 26, 420)
    print("   O(i e^{-w}) = C+ e^{i Cl2/(8w)} (1 + e+_1 w + ...) + C- e^{-i Cl2/(8w)} (1 + e-_1 w + ...):  [%.0f s]" % (time.time() - t))
    print("      C+ = %s, C- = %s (the two rays for C+ agree to %.0e); e+_1 = %s, e-_1 = %s" %
          (mp.nstr(cp[0], 14), mp.nstr(cm[0], 14), float(abs(cp[0] - cp2[0])), mp.nstr(cp[1] / cp[0], 10), mp.nstr(cm[1] / cm[0], 10)))
    print("      C-^2 + |C+|^2 = %s (sqrt2 = %s); C-^2 - |C+|^2 = %s (sqrt(2/3) = %s)" %
          (mp.nstr(cm[0] ** 2 + abs(cp[0]) ** 2, 14), mp.nstr(mp.sqrt(2), 14), mp.nstr(cm[0] ** 2 - abs(cp[0]) ** 2, 14), mp.nstr(mp.sqrt(mp.mpf(2) / 3), 14)))

    def Z4(n, J=10):
        s4 = 0
        for cc, P in ((cp, Pp), (cm, Pm)):
            z = 2 * mp.sqrt(P * n)
            for jj in range(J):
                s4 += cc[jj] * (P / n) ** (mp.mpf(jj + 1) / 2) * mp.besseli(jj + 1, z)
        return 2 * mp.re(I ** (-n) * s4)

    print("   n      OE/M - 1   (OE-M)/((-1)^n W) - 1   R = OE - M - (-1)^n W   log|R|/sqrt(n)   R/(Z4 + Z3) - 1   Z3/Z4      log|R - Z4 - Z3|/sqrt(n)")
    for n in [200, 201, 400, 800, 1600, 1601, 3200, 4000, 6000, 6001, 8000, 10000, 11998, 11999]:
        M, W = Mn(n), Wn(n)
        R = OE[n] - M - (-1) ** n * W
        z3v, z4v = Z3(n), Z4(n)
        print("   %-6d %-10s %-23s %-23s %-16s %-17s %-10s %s" %
              (n, mp.nstr(OE[n] / M - 1, 3), mp.nstr((OE[n] - M) / ((-1) ** n * W) - 1, 3), mp.nstr(R, 6),
               mp.nstr(mp.log(abs(R)) / mp.sqrt(n), 4), mp.nstr(R / (z3v + z4v) - 1, 3), mp.nstr(z3v / z4v, 3),
               mp.nstr(mp.log(abs(R - z3v - z4v)) / mp.sqrt(n), 4)))
    print("   growth rates Re 2 sqrt(Phi): q = +-i: %s; q = e(+-1/3): %s; q = e(+-1/6) (exponent +-i Cl2/18, see (d)): %s; fifth roots: %s" %
          (mp.nstr(mp.re(2 * mp.sqrt(Pp)), 5), mp.nstr(2 * mp.sqrt(A3), 5), mp.nstr(mp.re(2 * mp.sqrt(I * Cl / 18)), 5),
           mp.nstr(2 * mp.sqrt(PI ** 2 / 500), 5)))


# ------------------------------------------------------------------ (d)
def part_d():
    print("\n(d) radial growth: log|O(zeta e^{-eps})| = B/eps + c0 + c1 eps fitted at eps = 1/100, 1/200, 1/400, 1/800 (as far as precision allows)")
    for k in range(2, 13):
        for j in range(1, k):
            if math.gcd(j, k) != 1 or j > k // 2:
                continue
            vals = []
            for N_ in (100, 200, 400, 800):
                e = mp.mpf(1) / N_
                with mp.workdps(int(float(PI ** 2 / (20 * e)) / 2.3) + 40):
                    v = G(1, mp.exp(2 * PI * I * j / k - e), mp.mp.dps)
                    vals.append((e, mp.log(abs(v))))
            Am = mp.matrix([[1 / e, 1, e] for e, _ in vals[1:]])
            sol = mp.lu_solve(Am, mp.matrix([lv for _, lv in vals[1:]]))
            print("   zeta = e(%d/%d): eps log|O| at eps = 1/800: %s; fitted B = %s; k^2 B = %s; pi^2/(20 k^2) = %s" %
                  (j, k, mp.nstr(vals[-1][0] * vals[-1][1], 6), mp.nstr(sol[0], 6), mp.nstr(k * k * sol[0], 6),
                   mp.nstr(PI ** 2 / (20 * k * k), 6)))


def part_e():
    print("\n(e) off the radius: log|O(zeta e^{-w})| = Re(Phi/w) + ... along rays w = t e^{i theta}, t = 1/200, 1/400, 1/800;"
          " fitted max_j Re(Phi_j e^{-i theta}) against a real exponent B cos(theta) or a pair +-iC (C |sin theta|)")
    Cl = mp.clsin(2, PI / 3)
    for zeta, tag, B, C in ((mp.mpf(1), "q = 1", PI ** 2 / 20, None), (mp.mpf(-1), "q = -1", None, Cl / 2), (I, "q = i", None, Cl / 8),
                            (mp.exp(2 * PI * I / 3), "q = e(1/3)", PI ** 2 / 180, None), (mp.exp(PI * I / 3), "q = e(1/6)", None, Cl / 18),
                            (mp.exp(2 * PI * I / 5), "q = e(1/5)", PI ** 2 / 500, None)):
        row = []
        for th in (-1.2, -0.6, 0.6, 1.2):
            vals = []
            for N_ in (200, 400, 800):
                d = mp.mpf(1) / N_
                with mp.workdps(int(float(PI ** 2 / (20 * d)) / 2.3) + 60):
                    v = G(1, zeta * mp.exp(-d * mp.exp(I * th)), mp.mp.dps)
                    vals.append((d, mp.log(abs(v))))
            sol = mp.lu_solve(mp.matrix([[1 / d, 1, d] for d, _ in vals]), mp.matrix([lv for _, lv in vals]))
            ref = B * mp.cos(th) if B is not None else C * abs(mp.sin(th))
            row.append("theta %4.1f: %s (model %s)" % (th, mp.nstr(sol[0], 7), mp.nstr(ref, 7)))
        lab = "real B = %s" % mp.nstr(B, 6) if B is not None else "pair +-i Cl2/%d" % int(mp.nint(Cl / C))
        print("   %-11s %-22s %s" % (tag, lab, "; ".join(row)))


def part_f():
    """only at the end, as the brief allows: compare the fitted coefficients with the exact ones printed by v45's formal.py."""
    import subprocess
    import os
    import re
    print("\n(f) comparison with psi_star/v45/formal.py (run only here, after the independent fit)")
    if "O" not in COEF:
        part_b()
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v45", "formal.py")
    out = subprocess.run([sys.executable, path, "16"], capture_output=True, text=True, timeout=1200).stdout
    block = None
    worst = {}
    with mp.workdps(300):
        for line in out.splitlines():
            if "s = 1" in line:
                block = "O"
            elif "s = i" in line:
                block = "G(i)"
            m = re.search(r"a_(\d+) = .*2\^k a_k = (-?\d+)/(\d+)(\*sqrt\((-?\d+)\))?", line)
            if block and m:
                j = int(m.group(1))
                v = mp.mpf(int(m.group(2))) / int(m.group(3))
                if m.group(5):
                    d = int(m.group(5))
                    v = v * (mp.sqrt(d) if d > 0 else I * mp.sqrt(-d))
                e = abs(COEF[block][j] - v) / abs(v)
                worst[block] = max(worst.get(block, 0), e)
                if j in (5, 10, 14, 16):
                    print("   %s, j = %2d: |fit - formal.py| / |formal.py| = %.1e" % (block, j, float(e)))
    for b_, e in worst.items():
        print("   %s: worst over j = 1..16: %.1e" % (b_, float(e)))


if __name__ == "__main__":
    parts = sys.argv[1] if len(sys.argv) > 1 else "abcdef"
    for p in parts:
        {"a": part_a, "b": part_b, "c": part_c, "d": part_d, "e": part_e, "f": part_f}[p]()
    print("\nrun time %.0f s" % (time.time() - T0))
