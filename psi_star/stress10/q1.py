"""Priority 1 (a): the complete expansion at q = 1 (v49 sections 2, 4). Own code (round 5's core5 for the direct sums).
 a: S(w) from O(e^{-w}) and S^s(w) from G(-1; e^{-w}) = sum (-1)^m q^{m(m+1)/2}/(q^2;q^2)_m, both fitted on the real axis
    (Chebyshev interpolation, round 5); the constant of the second; S^s(w) against S(-w)
 b: the residual R = O/(c0 e^{E/w}) - S A(P) - kappa e^{-8 pi^2/(5w)} S^s B(P) with the exact q-series A, B, kappa = -i (arg w > 0),
    +i (arg w < 0), on rays |arg w| = 1.45 .. 1.5655: is anything left above the truncation of S?
 c: A and B separately: least squares with a_0 .. a_K and b_0 .. b_K free (kappa not imposed), condition numbers
 d: the extra term at odd N = 3, 5, 7 (all classes): its constant k = lim D e^{-E'/w}, E' = -31 pi^2/(20 N^2), both sides,
    against +-i conj(c0(zeta))"""
import os
import sys
import time
import pickle
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress5"))
from core5 import *          # noqa: F401,F403  (mp, I, PI, e, O_direct, fit_series, rayfit, classes)

T0 = time.time()
CACHE = os.path.join(HERE, "q1_series.pkl")


def el():
    return "[%d s]" % (time.time() - T0)


def G_direct(s, q, digits):
    """sum s^m q^{m(m+1)/2}/(q^2;q^2)_m to `digits` correct digits (loss measured, precision raised until it covers it)"""
    dps = digits + 30
    while True:
        with mp.workdps(dps):
            qq = mp.mpc(q)
            tot, t, m, mx = mp.mpc(1), mp.mpc(1), 0, mp.mpf(1)
            qm, q2m = mp.mpc(1), mp.mpc(1)
            while True:
                m += 1
                qm *= qq
                q2m *= qq * qq
                t = t * s * qm / (1 - q2m)
                tot += t
                mx = max(mx, abs(t))
                if m > 20 and abs(t) < mx * mp.mpf(10) ** (-(dps + 5)):
                    break
            loss = float(mp.log10(mx / abs(tot)))
        if digits + loss + 10 <= dps:
            with mp.workdps(digits + 5):
                return +tot
        dps = int(digits + loss + 25)


def part_a():
    print("(a) S and S^s on the real axis: Chebyshev fits of degree D on w in [1/t1, 1/t2] at high precision (round 5's rayfit)")
    E = lambda: PI ** 2 / 20
    c = rayfit(lambda w: O_direct(mp.exp(-w), mp.mp.dps)[0], E, 0.0, 1000, 250, 110, 300)
    with mp.workdps(300):
        c0 = mp.sqrt(2 / mp.sqrt(5))
        print("   O: c_0 - sqrt(2/sqrt5) = %s; c_1/c_0 + sqrt5/40 = %s; c_2/c_0 - 69/3200 = %s %s" %
              (mp.nstr(c[0] - c0, 3), mp.nstr(c[1] / c[0] + mp.sqrt(5) / 40, 3), mp.nstr(c[2] / c[0] - mp.mpf(69) / 3200, 3), el()))
    # G(-1) ~ c0^s e^{-E/w} S^s(w)
    cs = rayfit(lambda w: G_direct(-1, mp.exp(-w), mp.mp.dps), lambda: -PI ** 2 / 20, 0.0, 700, 200, 100, 300)
    with mp.workdps(300):
        print("   G(-1): its constant c^s_0 = %s; c^s_0 - sqrt(2/sqrt5) = %s %s" % (mp.nstr(cs[0], 30), mp.nstr(cs[0] - c0, 3), el()))
        S = [x / c[0] for x in c]
        Ss = [x / cs[0] for x in cs]
        rows = []
        for j in (1, 2, 3, 5, 10, 20, 30, 40, 50, 60):
            rows.append("j=%d: %s" % (j, mp.nstr(abs(Ss[j] - (-1) ** j * S[j]) / abs(S[j]), 2)))
        print("   S^s_j against (-1)^j S_j (relative): %s" % ", ".join(rows))
        print("   so S^s(w) = S(-w): the odd coefficients are in sqrt5 Q, the even ones in Q, and sigma flips the odd ones")
        pickle.dump({"c": [str(mp.re(x)) for x in c], "cs": [str(mp.re(x)) for x in cs]}, open(CACHE, "wb"))


def load():
    """S and S^s: exact (q1_exact.pkl from sexact.py, my own saddle expansion over Q(sqrt5)) if present; S^s(w) = S(-w) exactly
    (the parity is checked in sexact.py); returned as c0 * coefficients to match the fitted lists"""
    ex = os.path.join(HERE, "q1_exact.pkl")
    if os.path.exists(ex):
        S = pickle.load(open(ex, "rb"))
        with mp.workdps(320):
            r5 = mp.sqrt(5)
            c0 = mp.sqrt(2 / r5)
            c = [c0 * (mp.mpf(a.numerator) / a.denominator + mp.mpf(b.numerator) / b.denominator * r5) for a, b in S]
            cs = [x * (-1) ** j for j, x in enumerate(c)]
        return c, cs
    d = pickle.load(open(CACHE, "rb"))
    with mp.workdps(320):
        return [mp.mpf(x) for x in d["c"]], [mp.mpf(x) for x in d["cs"]]


def AB(P, K=60):
    """exact A(P) = sum (-1)^k P^{k^2}/(P;P)_{2k}, B(P) = sum (-1)^k P^{k(k+2)}/(P;P)_{2k+1}"""
    A = B = mp.mpc(0)
    pp = mp.mpc(1)          # (P;P)_n
    n = 0
    while True:
        if n % 2 == 0:
            k = n // 2
            t = (-1) ** k * P ** (k * k) / pp
            A += t
        else:
            k = (n - 1) // 2
            t = (-1) ** k * P ** (k * (k + 2)) / pp
            B += t
        if n > 6 and abs(t) < mp.mpf(10) ** (-mp.mp.dps - 10):
            return A, B
        n += 1
        pp *= 1 - P ** n


def series_eval(cl, w):
    """sum c_j w^j truncated at its smallest term (from j = 3 on); returns value and the smallest term"""
    terms = [cl[j] * w ** j for j in range(len(cl))]
    js = min(range(3, len(cl)), key=lambda j: abs(terms[j]))
    return sum(terms[:js]), abs(terms[js]), js


def part_b():
    c, cs = load()
    mp.mp.dps = 120
    c0 = c[0]
    S = [x / c0 for x in c]
    Ss = [x / cs[0] for x in cs]
    print("\n(b) R = O/(c0 e^{E/w}) - S A(P) - kappa e^{-8 pi^2/(5w)} S^s B(P), exact A, B, kappa = -i sign(arg w); 120 digits.")
    print("    columns: |w|; |P|; size of the extra term |e^{-8pi^2/(5w)}|; truncation of S (smallest term); |R|")
    for th in (1.45, 1.5, 1.53, 1.55, 1.56, 1.5655, -1.45, -1.5, -1.55, -1.5655):
        out = []
        for k in (40, 60, 80, 100):
            w = mp.exp(I * mp.mpf(th)) / k
            O, loss = O_direct(mp.exp(-w), 100)
            E = PI ** 2 / 20
            P = mp.exp(-2 * PI ** 2 / w)
            A, B = AB(P)
            sv, tr, js = series_eval(S, w)
            svs, trs, _ = series_eval(Ss, w)
            kap = -I if th > 0 else I
            ex = mp.exp(-8 * PI ** 2 / (5 * w))
            R = O / (c0 * mp.exp(E / w)) - sv * A - kap * ex * svs * B
            out.append("1/%d: |P| %.0e, extra %.0e, trunc %.0e, |R| %.1e" % (k, float(abs(P)), float(abs(ex)), float(tr), float(abs(R))))
        print("   arg w = %+.4f: %s %s" % (th, "; ".join(out), el()))
        sys.stdout.flush()


def part_c(design="near"):
    c, cs = load()
    mp.mp.dps = 110
    c0 = c[0]
    S = [x / c0 for x in c]
    Ss = [x / cs[0] for x in cs]
    Aex = [1, -1, -1, -2, -1, -2, -1, -1]
    print("\n(c) A and B separately: O/(c0 e^{E/w}) = S sum_{k<=K} a_k P^k + e^{-8pi^2/(5w)} S^s sum_{k<=K} b_k P^k, all a_k, b_k free")
    # exact coefficients of A, B as power series in P (integers), to compare
    def coeffs(L):
        with mp.workdps(30):
            pass
        from fractions import Fraction
        A = [0] * L
        B = [0] * L
        def inv_poch(n):
            s = [0] * L
            s[0] = 1
            for k in range(1, n + 1):
                for m in range(k, L):
                    s[m] += s[m - k]
            return s
        k = 0
        while k * k < L:
            sh = k * k
            for i, v in enumerate(inv_poch(2 * k)[:L - sh]):
                A[sh + i] += (-1) ** k * v
            k += 1
        k = 0
        while k * (k + 2) < L:
            sh = k * (k + 2)
            for i, v in enumerate(inv_poch(2 * k + 1)[:L - sh]):
                B[sh + i] += (-1) ** k * v
            k += 1
        return A, B
    Aex, Bex = coeffs(40)
    print("    exact A = %s ..., B = %s ..." % (Aex[:12], Bex[:12]))
    data = {}
    if design == "near":
        ths, ks, Ks = (1.45, 1.5, 1.53, 1.55, 1.56, 1.5655), (30, 35, 40, 45, 50, 60, 70, 80, 90, 100), (6, 10, 12)
    else:
        mp.mp.dps = 60
        ths, ks, Ks = (1.5655, 1.566, 1.567, 1.568), tuple(range(30, 82, 2)), (12, 18, 24)
    print("    design: arg w in %s, |w| = 1/k, k in %s" % (ths, ks))
    for side in (1, -1):
        pts = []
        for th in ths:
            for k in ks:
                pts.append(mp.exp(I * mp.mpf(side * th)) / k)
        rows = []
        for w in pts:
            O, _ = O_direct(mp.exp(-w), mp.mp.dps - 10)
            sv, tr, _ = series_eval(S, w)
            svs, _, _ = series_eval(Ss, w)
            rows.append((w, O / (c0 * mp.exp(PI ** 2 / (20 * w))), sv, svs))
        data[side] = rows
    print("    %d points per side %s" % (len(data[1]), el()))
    for K in Ks:
        for side in (1, -1):
            rows = data[side]
            n = 2 * (K + 1)
            M = mp.matrix(len(rows), n)
            y = mp.matrix(len(rows), 1)
            for r, (w, val, sv, svs) in enumerate(rows):
                P = mp.exp(-2 * PI ** 2 / w)
                ex = mp.exp(-8 * PI ** 2 / (5 * w))
                for kk in range(K + 1):
                    M[r, kk] = sv * P ** kk
                    M[r, K + 1 + kk] = ex * svs * P ** kk
                y[r] = val
            # column scaling, then least squares through QR; condition number of the scaled matrix by SVD
            sc = [max(abs(M[r, j]) for r in range(M.rows)) for j in range(n)]
            Ms = mp.matrix(M.rows, n)
            for r in range(M.rows):
                for j in range(n):
                    Ms[r, j] = M[r, j] / sc[j]
            sol, res = mp.qr_solve(Ms, y)
            sv_ = mp.svd_c(Ms, compute_uv=False)
            cond = max(abs(v) for v in sv_) / min(abs(v) for v in sv_)
            a = [sol[j] / sc[j] for j in range(K + 1)]
            b = [sol[K + 1 + j] / sc[K + 1 + j] for j in range(K + 1)]
            kap = -I if side > 0 else I
            ea = ", ".join("%.0e" % float(abs(a[j] - Aex[j])) for j in range(K + 1))
            eb = ", ".join("%.0e" % float(abs(b[j] - kap * Bex[j])) for j in range(K + 1))
            if design != "near":
                ra = [int(mp.nint(mp.re(a[j]))) for j in range(K + 1)]
                rb = [int(mp.nint(mp.re(b[j] / kap))) for j in range(K + 1)]
                print("      rounded a_k: %s (exact %s)\n      rounded b_k/kappa: %s (exact %s)" % (ra, Aex[:K + 1], rb, Bex[:K + 1]))
            print("   K = %2d, arg w %s 0: cond %.1e, residual %.1e\n      |a_k - A_k|, k = 0..K: %s\n      |b_k - kappa B_k|: %s\n"
                  "      b_0 = %s (kappa = %s) %s" % (K, ">" if side > 0 else "<", float(cond), float(res), ea, eb, mp.nstr(b[0], 15),
                                                     mp.nstr(kap, 2), el()))
            sys.stdout.flush()




def part_d():
    """the extra term at odd N: k(w) = D(w) e^{-E'/w}, D = O - (primary, fitted on arg w = 1.2), E' = -31 pi^2/(20 N^2);
    model k(w) = sum_{j<5} k_j w^j + e^{-2 pi^2/(5 N^2 w)} sum_{j<3} m_j w^j (the second part: the P-term of the primary,
    P = e^{-2 pi^2/(N^2 w)}, which at q = 1 is the k = 1 term of A(P)); least squares over rho = 1/(N^2|w|) = 12 .. 40"""
    sys.path.insert(0, os.path.join(HERE, "..", "stress5"))
    import extra
    mp.mp.dps = 60
    print("\n(d) the extra term at zeta = e(p/N), N odd: k0 = lim_{w->0} D(w) e^{31 pi^2/(20 N^2 w)} on arg w = theta; r = k0/(i conj(c0(zeta))),")
    print("    and arg(r)/(2 pi). D = O - e^{E/w} (primary series, fitted on arg w = 1.2, round 5). Fit: k(w) = poly_4(w) + e^{-2pi^2/(5N^2 w)} poly_2(w)")
    rows = []
    Ns = [int(v) for v in sys.argv[2].split(",")] if len(sys.argv) > 2 else (1, 3, 5, 7, 9)
    for N in Ns:
        for p in classes(N):
            t0 = time.time()
            if N == 1:
                c = rayfit(lambda w: O_direct(mp.exp(-w), mp.mp.dps)[0], lambda: PI ** 2 / 20, 1.2, 1000, 300, 40, 120)
            else:
                c = extra.primary(N, p)
            mp.mp.dps = 60
            c0 = c[0]
            Ep = -31 * PI ** 2 / (20 * N * N)
            out = []
            for th in (1.45, 1.47, -1.45, -1.47):
                ws, ks, rel = [], [], []
                for rho in range(12, 42, 2):
                    w = mp.exp(I * mp.mpf(th)) / (N * N * rho)
                    d, tr, ex = extra.D_at(N, p, c, w)
                    ws.append(w)
                    ks.append(d * mp.exp(-Ep / w))
                    rel.append(float(tr / abs(d)))
                M = mp.matrix([[w ** j for j in range(5)] + [mp.exp(-2 * PI ** 2 / (5 * N * N * w)) * w ** j for j in range(3)] for w in ws])
                sol, res = mp.qr_solve(M, mp.matrix(ks))
                k0 = sol[0]
                # stability: the same fit without the first two points
                sol2, _ = mp.qr_solve(mp.matrix([[M[i, j] for j in range(8)] for i in range(2, len(ws))]), mp.matrix(ks[2:]))
                r = k0 / (I * mp.conj(c0))
                out.append("theta %+.2f: r = %s, |r| - 1 = %.0e, arg r/2pi = %s (stability %.0e, m0/k0 = %s)" %
                           (th, mp.nstr(r, 10), float(abs(r) - 1), mp.nstr(mp.arg(r) / (2 * PI), 10), float(abs(sol2[0] - k0) / abs(k0)),
                            mp.nstr(sol[5] / k0, 5)))
                rows.append((N, p, th, r))
            pbar = pow(p, -1, N) if N > 1 else 1
            if pbar % 2 == 0:
                pbar += N          # the odd representative: pbar = inverse of p' mod 2N, p' = p or p + N odd
            pred = mp.mpf((N - 3) * (N + 1) // 4 * pbar % (2 * N)) / (2 * N)
            print("   N = %d, p = %d: c0 = %s; rule e((N-3)(N+1) pbar/(8N)), pbar odd, gives arg r/2pi = %s (mod 1) for arg w > 0 %s [%.0f s]" %
                  (N, p, mp.nstr(c0, 12), mp.nstr(pred, 10), "\n      ".join([""] + out), time.time() - t0))
            sys.stdout.flush()


if __name__ == "__main__":
    {"a": part_a, "b": part_b, "c": part_c, "c2": lambda: part_c("axis"), "d": part_d}[sys.argv[1]]()
