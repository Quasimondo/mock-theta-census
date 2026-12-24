# 25c, Priority 1: the Pade constructions and the irrationality exponents of v239, v240 (Theorems 252-257).
import math, sys, time, random
from fractions import Fraction
import mpmath as mp
from flint import fmpz_poly
import pade as P

random.seed(25)
PI2 = math.pi**2
KSTAR = (-1 + math.sqrt((35 * PI2 + 96) / (3 * (PI2 + 8)))) / 2
MU261 = 4 * PI2 / (5 * PI2 + 8 - math.sqrt((PI2 + 8) * (35 * PI2 + 96) / 3))

# ---------------- (1) the Pade identities, exactly at random rational points ----------------
def check_P320(Mmax=20, npts=3):
    worst = 0
    for _ in range(npts):
        a = Fraction(random.randint(-9, 9), random.randint(2, 9)) or Fraction(1, 3)
        Q = Fraction(random.randint(1, 8), random.randint(9, 17))
        def poch(x, n):
            r = Fraction(1)
            for i in range(n): r *= (1 - x * Q**i)
            return r
        def qb(n, j): return poch(Q, n) / (poch(Q, j) * poch(Q, n - j))
        for M in range(1, Mmax + 1):
            e = [(-1)**j * qb(M, j) * Q**(j * (j - 1) // 2) * poch(Q**(M + 2 - j), j) * poch(a, 2 * M - j) for j in range(M + 1)]
            p = [sum((-1)**j * qb(M, j) * Q**(j * (j - 1) // 2) * poch(Q**(M + 2 - j), j) * poch(Q, m - j) * poch(a * Q**(m - j), 2 * M - m) for j in range(m + 1)) for m in range(M + 1)]
            c = [poch(Q, n) / poch(a, n) for n in range(2 * M + 6)]
            for m in range(0, 2 * M + 5):
                lhs = sum(e[j] * c[m - j] for j in range(M + 1) if m - j >= 0) - (p[m] if m <= M else 0)
                if m <= 2 * M: want = Fraction(0)
                else: want = Q**(M * (M + 1) - 1) * (Q - a) * poch(Q, m - M) * poch(Q, m - M - 1) / poch(Q, m - 2 * M - 1) * poch(a, M - 1) / poch(a * Q**M, m - M)
                if lhs != want: worst += 1
    return worst

def check_P323(Mmax=20, npts=3):
    bad = 0
    for _ in range(npts):
        u = Fraction(random.randint(-9, 9), random.randint(2, 9)) or Fraction(2, 7)
        Q = Fraction(random.randint(1, 8), random.randint(9, 17))
        def poch(x, n):
            r = Fraction(1)
            for i in range(n): r *= (1 - x * Q**i)
            return r
        def qb(n, j): return poch(Q, n) / (poch(Q, j) * poch(Q, n - j))
        for M in range(1, Mmax + 1):
            e = [(-1)**j * qb(M, j) * Q**(j * (j - 1) // 2) * poch(u * Q**(M + 1 - j), j) for j in range(M + 1)]
            c = [poch(u, n) for n in range(2 * M + 6)]
            p = [sum(e[j] * c[m - j] for j in range(m + 1)) for m in range(M + 1)]
            for m in range(0, 2 * M + 5):
                lhs = sum(e[j] * c[m - j] for j in range(M + 1) if m - j >= 0) - (p[m] if m <= M else 0)
                want = Fraction(0) if m <= 2 * M else u**M * Q**(M * M) * poch(Q**(m - 2 * M), M) * poch(u, m - M)
                if lhs != want: bad += 1
    return bad

# ---------------- the cases ----------------
def case_list():
    C = {}
    # T252: sigma*(1/b), G_0(q; q^2), delta = 2, k = floor(3M/2)
    def t252(M):
        k = (3 * M) // 2
        A, B, W = P.build_G(M, 2, None, k); g, mult = P.g_P321(M, k, 2, True)
        D = 2 * M * M + 2 * M * k + k * k + 3 * M + 2 * k
        E = 2 * M * (M + 1) + (2 * k + 1) * (2 * M + 1) + 2 * (k * (k + 1) // 2) + k
        return A, B, g, mult, D, E
    C["T252 sigma*(1/b)"] = dict(build=t252, C=9 / 4 - 811 / (50 * PI2), Dc=29 / 4, Ec=41 / 4, mu=1025 * PI2 / (525 * PI2 - 1622),
                                 xi=lambda b, dps: G_value(0, None, b, 2, dps))
    def t253(M):
        k = (3 * M) // 2
        A, B, W = P.build_G(M, 1, None, k); g, mult = P.g_P321(M, k, 1, False)
        D = M * (M + k + 2) + k * (k + 3) // 2
        E = M * (M + 1) + (k + 1) * (2 * M + 1) + (k * (k + 1) // 2) + k
        return A, B, g, mult, D, E
    C["T253 (1/b;1/b)_inf"] = dict(build=t253, C=9 / 8 - 15 / (4 * PI2), Dc=29 / 8, Ec=41 / 8, mu=41 * PI2 / (21 * PI2 - 30),
                                   xi=lambda b, dps: G_value(0, None, b, 1, dps))
    for s in (3, 4):
        def t254(M, s=s, sharp=False):
            A, B, W = P.build_G(M, 2, s, M)
            g0, m0 = P.g0_P322(M, s) if not sharp else g0_sharp(M, s)
            g1, m1 = P.g_P321(M, M, 2, True)
            mult = dict(m0); mult.update(m1)
            return A, B, g0 * g1, mult, 6 * M * M + (s + 2) * M + (s - 3), 6 * M * M + (s + 4) * M + 1
        nm = "W2(1/b)" if s == 3 else "L(1/b)"
        C["T254 %s (s=%d)" % (nm, s)] = dict(build=t254, C=7 / 3 - 134 / (9 * PI2), Dc=6, Ec=6, mu=54 * PI2 / (21 * PI2 - 134),
                                              xi=lambda b, dps, s=s: G_value(s, s, b, 2, dps))
        C["T257 %s (s=%d), sharp window, k = M" % (nm, s)] = dict(build=lambda M, s=s: t254(M, s, True), C=7 / 3 - 14 / PI2, Dc=6, Ec=6,
                                                          mu=18 * PI2 / (7 * (PI2 - 6)), xi=lambda b, dps, s=s: G_value(s, s, b, 2, dps))
        def t261(M, s=s):
            k = max(1, int(math.floor(KSTAR * M)))
            A, B, W = P.build_G(M, 2, s, k)
            g0, m0 = g0_sharp(M, s); g1, m1 = P.g_P321(M, k, 2, True)
            mult = dict(m0); mult.update(m1)
            D = 4 * M * M + 2 * k * k + 2 * (s - 1) * M + (4 - s) * k + (s - 3)
            E = 2 * M * M + 4 * M * k + 4 * M + s * k + 1
            return A, B, g0 * g1, mult, D, E
        C["T261 (e) %s (s=%d), k = floor(kappa* M)" % (nm, s)] = dict(build=t261, C=(4 / 3 - 8 / PI2) + KSTAR**2 + (2 - 8 * KSTAR**2) / PI2,
                                                          Dc=4 + 2 * KSTAR**2, Ec=2 + 4 * KSTAR, mu=MU261, xi=lambda b, dps, s=s: G_value(s, s, b, 2, dps))
    # T255: six values; (u0, z0) = (usg q^upw, zsg q^zpw)
    for name, (us, up, zs, zp), zc in (("psi(1/b)", (-1, 2, 1, 1), "q"), ("psi(-1/b)", (-1, 2, -1, 1), "-q"), ("phi(1/b)", (1, 1, -1, 2), "-q^2"),
                                       ("phi(-1/b)", (-1, 1, -1, 2), "-q^2"), ("nu(1/b)", (1, 1, -1, 1), "-q"), ("nu(-1/b)", (-1, 1, 1, 1), "q")):
        def t255(M, us=us, up=up, zs=zs, zp=zp, zc=zc):
            A, B, W = P.build_H(M, us, up, zs, zp); g, mult = P.g_T255(M, zc)
            return A, B, g, mult, 5 * M * M + (2 * up + 2 * zp - 1) * M, 7 * M * M + (2 * up + 3 * zp + 1) * M + zp
        C["T255 %s" % name] = dict(build=t255, C=1 / 3, Dc=5, Ec=7, mu=3, xi=lambda b, dps, us=us, up=up, zs=zs, zp=zp: H_value(us, up, zs, zp, b, dps))
    def t256(M):
        A, B, W = P.build_H(M, 1, 1, 1, 1); g, mult = P.g_T256(M)
        return A, B, g, mult, 5 * M * M + 3 * M, 7 * M * M + 6 * M + 1
    C["T256 Psi3(1/b)"] = dict(build=t256, C=1, Dc=5, Ec=7, mu=7 / 3, xi=lambda b, dps: H_value(1, 1, 1, 1, b, dps))
    return C

def g0_sharp(M, s):
    g = P.ONE; mult = {}
    rng = [r for r in range(1, M + 1) if r % 2 == 1] if s == 3 else [e for e in range(2, M + 1) if e % 2 == 0]
    for r in rng:
        n0 = max(M // r, (2 * M) // r - 1)
        if n0 > 0: g = g * P.cyclo(2 * r)**n0; mult[2 * r] = n0
    return g, mult

_xi_cache = {}
def G_value(tag, s, b, delta, dps):
    """G_a(1/b; 1/b^delta), a = 0 or -b^{-s}"""
    key = ("G", tag, b, delta)
    if key in _xi_cache and _xi_cache[key][0] >= dps: return _xi_cache[key][1]
    with mp.workdps(dps + 20):
        q = mp.mpf(1) / b; Q = q**delta; a = 0 if s is None else -q**s
        tot = mp.mpf(0); c = mp.mpf(1); n = 0; eps = mp.mpf(10)**(-dps - 15); zn = mp.mpf(1)
        while True:
            term = c * zn
            tot += term
            if abs(term) < eps and n > 5: break
            n += 1
            c = c * (1 - Q**n) / (1 - a * Q**(n - 1)); zn *= q
    _xi_cache[key] = (dps, tot)
    return tot

def H_value(us, up, zs, zp, b, dps):
    key = ("H", us, up, zs, zp, b)
    if key in _xi_cache and _xi_cache[key][0] >= dps: return _xi_cache[key][1]
    with mp.workdps(dps + 20):
        q = mp.mpf(1) / b; Q = q * q; u0 = us * q**up; z0 = zs * q**zp
        tot = mp.mpf(0); c = mp.mpf(1); zn = mp.mpf(1); n = 0; eps = mp.mpf(10)**(-dps - 15); Qn = mp.mpf(1)
        while True:
            term = c * zn
            tot += term
            if abs(term) < eps and n > 5: break
            c = c * (1 - u0 * Qn); Qn *= Q; zn *= z0; n += 1
    _xi_cache[key] = (dps, tot)
    return tot

if __name__ == "__main__":
    t0 = time.time()
    # Theorem 261 (e): recompute kappa* and the bound by minimising mu(kappa) = E/(E - D + C) on (1/2, 1]
    f = lambda k: (2 + 4 * k) / ((2 + 4 * k) - (4 + 2 * k * k) + (4 / 3 - 8 / PI2) + k * k + (2 - 8 * k * k) / PI2)
    ks = [0.5 + 0.5 * i / 200000 for i in range(200001)]
    km = min(ks, key=f)
    print("== Theorem 261 (e): min of mu(kappa) on [1/2, 1] by a grid of 2e5 points: %.10f at kappa = %.6f; the closed forms: %.12f at %.12f ==" % (f(km), km, MU261, KSTAR))
    print("== (1) the Pade identities at 3 random rational points, M <= 20, coefficients z^0 .. z^{2M+4} ==")
    print("  Lemma P320 (b): %d mismatches;  Lemma P323 (a): %d mismatches [%.0f s]" % (check_P320(), check_P323(), time.time() - t0), flush=True)
    Mmax = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    Mnum = int(sys.argv[2]) if len(sys.argv) > 2 else 24
    cases = case_list()
    for name, cs in cases.items():
        print("== %s: claimed mu <= %s ==" % (name, cs["mu"]), flush=True)
        bad_div = []; bad_deg = []; extras = {}; rests = {}; degg = {}
        for M in range(1, Mmax + 1):
            A, B, g, mult, D, E = cs["build"](M)
            divA, divB = (A % g == 0), (B % g == 0)
            if not (divA and divB): bad_div.append(M)
            if max(A.degree(), B.degree()) > D: bad_deg.append((M, A.degree(), B.degree(), D))
            degg[M] = g.degree()
            if M in (10, 20, 30, 40, 50, 60) and divA and divB:
                _, _, extra, rest = P.content_report(A, B, g, mult, M)
                extras[M] = extra; rests[M] = rest
        print("  M = 1..%d: g_M divides A and B for all M: %s%s; deg A, deg B <= D for all M: %s%s"
              % (Mmax, not bad_div, "" if not bad_div else " (fails at M = %s)" % bad_div[:8], not bad_deg, "" if not bad_deg else " (fails: %s)" % bad_deg[:4]))
        if cs["C"] is not None:
            print("  deg g_M / M^2 at M = 20, 40, %d: %s (claimed limit C = %.6f)" % (Mmax, ", ".join("%.4f" % (degg[M] / M**2) for M in (20, 40, Mmax) if M in degg), cs["C"]))
        else:
            print("  deg g_M / M^2 at M = 20, 40, %d: %s" % (Mmax, ", ".join("%.4f" % (degg[M] / M**2) for M in (20, 40, Mmax) if M in degg)))
        for M in sorted(extras):
            ex = extras[M]
            tot = sum(P.cyclo(d).degree() * v for d, v in ex.items())
            print("  M = %d: extra common cyclotomic content beyond g_M: degree %d (%.3f M^2)%s; other common factor (mod p): degree %d"
                  % (M, tot, tot / M**2, (" e.g. " + ", ".join("Phi_%d^%d" % (d, v) for d, v in sorted(ex.items())[:6])) if ex else "", rests[M]))
        # numerics
        for b in (2, 3, 5, 7):
            rows = []
            for M in range(4, Mnum + 1, 4):
                A, B, g, mult, D, E = cs["build"](M)
                gb = int(g(b)) if False else int(sum(int(c) * b**i for i, c in enumerate(g.coeffs())))
                qM = P.reversed_value(B, D, b); pM = P.reversed_value(A, D, b)
                assert qM % gb == 0 and pM % gb == 0
                qM //= gb; pM //= gb
                digits = int((D + E) * math.log10(b)) + 60
                xi = cs["xi"](b, digits)
                with mp.workdps(digits + 20):
                    L = qM * xi - pM
                    ok = L != 0
                    nL = abs(L) * mp.mpf(b)**(E - D) * gb
                    nq = abs(qM) * gb / mp.mpf(b)**D
                    al = mp.log(abs(qM), b) / M**2; be = -mp.log(abs(L), b) / M**2
                rows.append((M, ok, float(nL), float(nq), float(al), float(be), float(1 + al / be)))
            print("  b = %d: M, L_M != 0, |L_M| b^{E-D} g_M(b), |q_M| g_M(b)/b^D, log_b|q_M|/M^2, -log_b|L_M|/M^2, 1 + alpha_M/beta_M:" % b)
            for r in rows:
                print("     %3d  %s  %.3e  %.3e  %.4f  %.4f  %.4f" % r)
        if cs["C"] is not None:
            al, be = cs["Dc"] - cs["C"], cs["Ec"] - cs["Dc"] + cs["C"]
            print("  recomputed from the constants: alpha = %.6f, beta = %.6f, 1 + alpha/beta = %.10f (claimed %s)" % (al, be, 1 + al / be, cs["mu"]))
        print("  [%.0f s]" % (time.time() - t0), flush=True)
