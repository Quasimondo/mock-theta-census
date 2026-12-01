"""Priority 1: the law at the cusp 1 (v72, v73) with my own J, I (Theorem 37 of round 6b, and direct quadrature along b L*
as a second method), my own G (round 6b) and my own N, M of the pair (round 4).
 a: Observation S3 = Theorem 67, Observation E = Theorem 64, kappa- = i Q^{-1/4} kappa+ (with the principal power as a
    control), the second forms of X, Y (v73), Theorem 63 (a); grid Re x in {-2.3, -0.4, 0.3, 1.7}, Im x in {-0.1, -0.5, -2}
 b: Psi(x+1) = Psi(x), Psi(x+2) = Psi(x)
 c: Fourier coefficients of Psi on Im x = -0.15 (64 points) against my exact series of X U+ + Y U- (series8.py) to Q^30
 d: Lemma P41 (i), (ii), (iii) and the route of Proposition U (state integrals resolved in the frame)
 e: Theorem 63 (b) (Mordell integral by own quadrature) and (c) (W + E(Z) s^h: X1 = X + E(Z) sigma^h; Z, sigma^h)
 f: the defect D = M(x+1) - M(x) M(sigma), d = N(x+1) - N(x) - M(x) N(sigma) of v72 §3 Remark 1
 g: Theorem 64 Step 1: Proposition Q (ii), I(a'/b; x) = I(a'/b; 1/x), at a' = -1/2, 1/2, x - 1/2, x + 1/2"""
import sys
import time
from core8 import *
import series8

GRID = [complex(r, i) for i in (-0.1, -0.5, -2.0) for r in (-2.3, -0.4, 0.3, 1.7)]


def rel(a, b):
    if hasattr(a, "rows"):
        return mp.nstr(mnorm(a - b) / max(mnorm(a), mnorm(b)), 3)
    return mp.nstr(abs(a - b) / max(abs(a), abs(b)), 3)


def part_a(points=GRID, method="thm37", title=None, dps=22):
    mp.mp.dps = dps
    print(title or "(a) S3, E and the components, 22 digits; J, I from my Theorem 37")
    for x in points:
        x = mp.mpc(x)
        t0 = time.time()
        Ps, N, M = Psi(x, method)
        Q, R = Qp(x, 1), -Pp(x, 1)
        Up, Um = frame(Q)
        X, Y = XY(Q)
        X2, Y2 = XY2(Q)
        kp, km = kappas(x)
        kmp = I * mp.power(Q, -mp.mpf(1) / 4) * kp
        npl, nmi = resolve(N, Up, Um)
        out = ["S3 %s" % rel(Ps, X * Up + Y * Um), "E+ %s" % rel(M * Vp(R), kp * Up), "E- %s" % rel(M * Vm(R), km * Um)]
        if abs(kmp - km) > 1e-10 * abs(km):
            out.append("E- with principal Q^{-1/4}: %s" % rel(M * Vm(R), kmp * Um))
        out.append("X=X2 %s Y=Y2 %s" % (rel(X, X2), rel(Y, Y2)))
        out.append("63a: X %s Y %s" % (rel(X, npl + kp * Wfun(R) / 2), rel(Y, nmi + km * tR(R) / 2)))
        print("   x = %-13s |Q| = %.3f |P| = %.3f |Psi| = %-8s %s  [%.0f s]" % (mp.nstr(x, 3), float(abs(Q)), float(abs(R)),
              mp.nstr(mnorm(Ps), 3), "  ".join(out), time.time() - t0))
        sys.stdout.flush()


def part_a2():
    part_a([0.3 - 0.6j, -2.3 - 0.5j], method="quad",
           title="\n(a2) the same with J, I by direct quadrature along b L* (second method), 22 digits")


def part_b():
    mp.mp.dps = 22
    print("\n(b) periodicity below the axis (not formal, v72 §3 Remark 1)")
    for x in [0.3 - 0.6j, -2.3 - 0.5j, 1.7 - 0.1j, -0.4 - 2j]:
        x = mp.mpc(x)
        P0_, _, _ = Psi(x)
        P1_, _, _ = Psi(x + 1)
        P2_, _, _ = Psi(x + 2)
        print("   x = %-13s Psi(x+1) - Psi(x): %s   Psi(x+2) - Psi(x): %s" % (mp.nstr(x, 3), rel(P1_, P0_), rel(P2_, P0_)))
        sys.stdout.flush()


def part_c(Npts=64, y0=0.15, L=30):
    mp.mp.dps = 24
    print("\n(c) Fourier coefficients of 2 Psi from %d points on Im x = -%s (|Q| = %.3f), against the exact series to Q^%d" %
          (Npts, y0, float(mp.exp(-2 * PI * y0)), L))
    Xs, Ys, S1, S0 = series8.rhs(L)
    vals = []
    t0 = time.time()
    for k in range(Npts):
        x = mp.mpc(mp.mpf(k) / Npts, -y0)
        Ps, _, _ = Psi(x)
        vals.append((x, Ps))
    print("   (%d evaluations, %.0f s)" % (Npts, time.time() - t0))
    for comp, ex, name in ((0, S1, "2Psi1"), (1, S0, "2Psi0")):
        line = []
        worst = 0
        for n in range(-3, L + 1):
            c = sum(2 * Ps[comp] * mp.exp(2 * PI * I * n * mp.re(x)) for x, Ps in vals) / Npts * mp.exp(2 * PI * n * y0)
            target = 2 * ex[n] if n >= 0 else 0
            err = abs(c - float(target))
            if n in (-3, -1, 0, 1, 13, 16, 17, 20, 24, 28, 30):
                line.append("n=%d: %s (exact %s, diff %.1e)" % (n, mp.nstr(mp.re(c), 10), target, float(err)))
            worst = max(worst, err / max(1, abs(float(target))))
        print("   %s: %s" % (name, "; ".join(line)))
        print("   %s: largest relative difference over n = -3 .. %d: %.1e" % (name, L, float(worst)))
    print("   exact 2Psi1 to Q^30:", [int(2 * v) if (2 * v).denominator == 1 else str(2 * v) for v in S1])
    print("   exact 2Psi0 to Q^30:", [int(2 * v) if (2 * v).denominator == 1 else str(2 * v) for v in S0])
    print("   all coefficients of 2Psi1, 2Psi0, X, 2Y integral to Q^30: %s" %
          all((2 * v).denominator == 1 for v in S1 + S0 + [2 * y for y in Ys]) and all(v.denominator == 1 for v in Xs))


def qside(Q, x):
    """nu_i, Psi_i, Upsilon_i for i = 0, 1 by their series"""
    def Nsum(i, g):
        s, j, den = mp.mpc(0), 0, mp.mpc(1)
        while True:
            t = (-1) ** j * Q ** (j * j + i * j) * g(j + i - 1) / den
            s += t
            if j > 5 and abs(t) < tol():
                return s
            j += 1
            den *= 1 - Q ** j

    def alpha(n, sgn):
        return sum((sgn) ** m * Q ** (-(m * (m + 1) // 2)) for m in range(0, n + 1)) if n >= 0 else 0
    nu = [Nsum(i, lambda n: 1) for i in (0, 1)]
    Ps = [Nsum(i, lambda n: alpha(n, -1)) for i in (0, 1)]
    Up_ = [Nsum(i, lambda n: alpha(n, 1)) for i in (0, 1)]
    return nu, Ps, Up_


def part_d():
    mp.mp.dps = 22
    print("\n(d) Lemma P41 and the route of Proposition U (22 digits). SI = (c_a I(a/b))_a from my Theorem 37, resolved in the")
    print("    frame: SI+ against -kappa+ B1(-P)/2 and SI- against kappa- A1(-P)/2 (Theorem 64, column 2); 'route': SI- against")
    print("    P0 b C'' (v1)- with C'' from my Theorem 37's own P-series and v1 from the Upsilon q-series; 'U': v1 against")
    print("    -i Q^{-1/8} (Q^2;Q^2) U- (the q-series identity, numerically); (i): N against P0 b {A n + r0 v0 + C v1}; (iii): five values")
    import sys as _s
    _s.path.insert(0, os.path.join(HERE, "..", "stress6b"))
    import thm47
    h = mp.mpf(1) / 2
    for x in [0.3 - 0.6j, -2.3 - 0.5j, 1.7 - 0.1j, -0.4 - 2j, 0.3 - 0.1j]:
        x = mp.mpc(x)
        t0 = time.time()
        b = mp.sqrt(x)
        Q, R = Qp(x, 1), -Pp(x, 1)
        P = Pp(x, 1)
        Up, Um = frame(Q)
        kp, km = kappas(x)
        N, M = NcalM(x)
        SI = mp.matrix([ca(x, a) * JI(x, a)[1] for a in (h, h + x)])
        sp, sm = resolve(SI, Up, Um)
        nu, Ps, Ups = qside(Q, x)
        Qm8 = Qp(x, -mp.mpf(1) / 8)
        nvec = mp.matrix([nu[0], -Q * nu[1]])
        v0 = Qm8 * mp.matrix([-Ps[0], Q * Ps[1]])
        v1 = I * Qm8 * mp.matrix([Ups[0], -Q * Ups[1]])
        v1p, v1m = resolve(v1, Up, Um)
        C, E = T.CE(h, x, lambda k: T.rho_k(k, x, 1))
        C2, E2 = T.CE(h, x, lambda k: T.rho2_k(k, x))
        r0 = 1 / qp(P, P * P)
        g0 = T.gam(0, x)
        A = r0 * T.mu(h, x) + g0 * C / 2 + E
        A2 = g0 * C2 / 2 + E2
        p0b = P0(x) * b
        out = ["SI+ %s" % rel(sp, -kp * B1(R) / 2), "SI- %s" % rel(sm, km * A1(R) / 2),
               "route %s" % rel(sm, p0b * C2 * v1m), "(v1)+/(v1)- %s" % mp.nstr(abs(v1p) / abs(v1m), 3),
               "U %s" % rel(v1, -I * Qm8 * qp(Q * Q, Q * Q) * Um),
               "(ii) %s" % rel(SI, p0b * (A2 * nvec + C2 * v1)),
               "(i) %s" % rel(N, p0b * (A * nvec + r0 * v0 + C * v1)),
               "P37 %s" % rel(nvec, qp(Q, Q * Q) * Up)]
        Pi = qp(P, P * P)
        PP = qp(P, P)
        iii = [rel(p0b * r0, Qp(x, mp.mpf(1) / 8) / (2 * qp(-Q, Q))), rel(C, -Pp(x, -mp.mpf(1) / 4) * tR(R) / PP),
               rel(C2, Pp(x, -mp.mpf(1) / 4) * A1(R) / PP),
               rel(g0 * C / 2 + E, mp.power(I * x, -mp.mpf(1) / 2) / 2 * Pp(x, -mp.mpf(1) / 4) * Pi * thm47.Delta(P)),
               rel(A2, mp.power(I * x, -mp.mpf(1) / 2) / 2 * Pp(x, -mp.mpf(1) / 4) * Pi * B1(R))]
        out.append("(iii) %s" % ", ".join(iii))
        print("   x = %-13s %s  [%.0f s]" % (mp.nstr(x, 3), "  ".join(out), time.time() - t0))
        sys.stdout.flush()


def mordell_half(x):
    """int_R e^{pi i y^2/(2x)}/cosh(pi y) dy on the line through 0 where the Gaussian is real (|angle| < pi/4)"""
    th = (PI / 2 + mp.arg(x)) / 2
    d = mp.exp(I * th)
    with mp.workdps(mp.mp.dps + 10):
        f = lambda t: mp.exp(PI * I * (t * d) ** 2 / (2 * x)) / mp.cosh(PI * t * d) * d
        return +mp.quad(f, [-mp.inf, -4, -2, -1, 0, 1, 2, 4, mp.inf])


def sigh(Q):
    sq = mp.sqrt(Q)        # even in Q^{1/2}
    psi = sum(Q ** (n * (n + 1) // 2) for n in range(0, 200) if abs(Q) ** (n * (n + 1) // 2) > tol() * 1e-5)
    return -psi * (qp(-sq, Q) ** 8 + qp(sq, Q) ** 8) / (4 * qp(-Q, Q) ** 4)


def part_e():
    mp.mp.dps = 22
    sys.path.insert(0, os.path.join(HERE, "..", "stress7"))
    import core7
    print("\n(e) Theorem 63 (b): n+ = s - kappa+ s0(-P)/2 - kappa+ P^{1/8} (P;P^2) int e^{pi i y^2/(2x)}/cosh(pi y) dy/4;")
    print("    (c): sigma^h = kappa+ s^h(-P)/2, Z = -2^{-12} Q^{-1} (-Q;Q)^{-24}, and X1 = X + E(Z) sigma^h from the law itself")
    for x in [0.3 - 0.6j, -2.3 - 0.5j, 1.7 - 0.1j, -0.4 - 2j]:
        x = mp.mpc(x)
        Q, R = Qp(x, 1), -Pp(x, 1)
        P = Pp(x, 1)
        Up, Um = frame(Q)
        kp, km = kappas(x)
        N, M = NcalM(x)
        npl, nmi = resolve(N, Up, Um)
        K = 1
        while abs(Q) ** ((K + 1) ** 2) > tol() * 1e-10:
            K += 1
        tt = taus(Q, 2 * K + 3)
        s_ = -sum((-1) ** k * Q ** (-k * (k + 1)) * tt[2 * k] for k in range(K + 1))
        b63 = s_ - kp * s0R(R) / 2 - kp * Pp(x, mp.mpf(1) / 8) * qp(P, P * P) * mordell_half(x) / 4
        u = 1 + 1 / x
        shv, Zv = core7.sh(u), core7.Zf(u)
        out = ["(b) %s" % rel(npl, b63), "sigma^h %s" % rel(kp * shv / 2, sigh(Q)),
               "Z %s" % rel(Zv, -mp.power(2, -12) / Q / qp(-Q, Q) ** 24)]
        X, Y = XY(Q)
        for name, Ef in (("Z^2", lambda z: z ** 2), ("e^Z", mp.exp), ("3", lambda z: 3)):
            G1 = Gvec(R, Ef(Zv) * shv)
            X1, Y1 = resolve(N + M * G1, Up, Um)
            out.append("E=%s: X1 %s Y1 %s" % (name, rel(X1, X + Ef(Zv) * sigh(Q)), rel(Y1, Y)))
        print("   x = %-13s %s" % (mp.nstr(x, 3), "  ".join(out)))
        sys.stdout.flush()
    print("   pole at Q = 0: |Z^d sigma^h| |Q|^d as Im x -> -inf (x = 0.3 - iy)")
    for y in (1, 2, 3, 4):
        x = mp.mpc(0.3, -y)
        Q = Qp(x, 1)
        Zv = core7.Zf(1 + 1 / x)
        print("      y = %d: d=1 %s  d=2 %s  (2^{-12d}/2 = %s, %s); sigma^h(Q) = %s" % (y, mp.nstr(abs(Zv * sigh(Q)) * abs(Q), 8),
              mp.nstr(abs(Zv ** 2 * sigh(Q)) * abs(Q) ** 2, 8), mp.nstr(mp.power(2, -12) / 2, 6), mp.nstr(mp.power(2, -24) / 2, 6),
              mp.nstr(sigh(Q), 8)))


def part_f(nm="quad"):
    mp.mp.dps = 22
    print("\n(f) the defect of v72 §3 Remark 1: D = M(x+1) - M(x) M(sigma), d = N(x+1) - N(x) - M(x) N(sigma), sigma = -1 - 1/x;")
    print("    N(sigma), M(sigma) of the pair from my round-4 quadratures (h_block) and, second, from my Theorems 37, 38 (round 6b)")
    sys.path.insert(0, os.path.join(HERE, "..", "stress6b"))
    import sign
    for x in [0.3 - 0.6j, -0.4 - 0.7j, -2.3 - 0.5j, 1.7 - 0.4j]:
        x = mp.mpc(x)
        sig = -1 - 1 / x
        N0, M0 = NcalM(x)
        N1, M1 = NcalM(x + 1)
        R1 = -Pp(x + 1, 1)
        out = []
        for name, f in (("round 4", NM), ("Thm 37/38", sign.NM37)):
            try:
                Ns, Ms = f(sig)
            except Exception as ex:   # noqa: BLE001
                out.append("%s: %s" % (name, str(ex)[:30]))
                continue
            D = M1 - M0 * Ms
            d = N1 - N0 - M0 * Ns
            out.append("%s: |det D| %s |D V+| %s |D V-| %s |D G + d| %s" % (name, mp.nstr(abs(mp.det(D)), 2),
                       mp.nstr(mnorm(D * Vp(R1)), 2), mp.nstr(mnorm(D * Vm(R1)), 3), mp.nstr(mnorm(D * Gvec(R1) + d), 2)))
        print("   x = %-13s sigma = %-16s %s" % (mp.nstr(x, 3), mp.nstr(sig, 4), "  |  ".join(out)))
        sys.stdout.flush()


def part_g():
    mp.mp.dps = 22
    print("\n(g) Theorem 64 Step 1, Proposition Q (ii): I(a'/b; x) (my Theorem 37, below) = I(a'/b; x* = 1/x) (round-4 quadrature,")
    print("    above the axis; b* = 1/b, a' x*/b* = a'/b)")
    for x in [0.3 - 0.6j, -2.3 - 0.5j, 1.7 - 0.4j]:
        x = mp.mpc(x)
        b = mp.sqrt(x)
        out = []
        for ap in (-mp.mpf(1) / 2, mp.mpf(1) / 2, x - mp.mpf(1) / 2, x + mp.mpf(1) / 2):
            lhs = JI(x, ap)[1]
            rhs = c4.kfree_integral(ap / b, 1 / x)
            out.append("%s: %s" % (mp.nstr(ap, 3), rel(lhs, rhs)))
        print("   x = %-13s %s" % (mp.nstr(x, 3), "  ".join(out)))
        sys.stdout.flush()


if __name__ == "__main__":
    if sys.argv[1] != "a3":
        {"a": part_a, "a2": part_a2, "b": part_b, "c": part_c, "d": part_d, "e": part_e, "f": part_f, "g": part_g}[sys.argv[1]]()


def part_a3():
    """the Im x = -2 row of (a) again at 32 digits (|Psi| ~ 1e-5 there: is the 1e-19 numerical?)"""
    mp.mp.dps = 32
    print("\n(a3) the row Im x = -2 at 32 digits")
    for x in [-2.3 - 2j, -0.4 - 2j]:
        x = mp.mpc(x)
        Ps, N, M = Psi(x)
        Q, R = Qp(x, 1), -Pp(x, 1)
        Up, Um = frame(Q)
        X, Y = XY(Q)
        kp, km = kappas(x)
        print("   x = %-13s S3 %s  E- %s  X=X2 %s" % (mp.nstr(x, 3), rel(Ps, X * Up + Y * Um), rel(M * Vm(R), km * Um), rel(X, XY2(Q)[0])))


if __name__ == "__main__" and sys.argv[1] == "a3":
    part_a3()
