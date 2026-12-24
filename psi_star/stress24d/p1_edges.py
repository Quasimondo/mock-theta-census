"""Round 24d, Priority 1: the paper's theorems at their edges (main.tex as of the branch point).
Blocks: even (Theorem 2.4), volume (Theorem 2.5, Corollary 10.5, Remarks 10.6, 10.7), saddle (Theorem 2.3 at real and
complex x), kernel (Proposition 9.1). Integrals from realx.py (double precision, lines through the critical points)."""
import sys, time, math
import numpy as np
import mpmath as mp
from realx import *

T0 = time.time()
pr = lambda s: print(s, flush=True)
VOL1 = 1.0149416064096536


def fsum(a, X):
    z = np.exp(2j * np.pi * a); q0 = np.exp(2j * np.pi / X)
    s = 0; p = 1
    for n in range(X // 2):
        s += z ** n * q0 ** (n * (n + 1) // 2) * p
        p *= (1 + q0 ** (n + 1))
    return s


def fsum_mp(a, X, dps=40):
    mp.mp.dps = dps
    z = mp.expjpi(2 * mp.mpf(a)); q0 = mp.expjpi(mp.mpf(2) / X)
    s = mp.mpc(0); p = mp.mpc(1)
    for n in range(X // 2):
        s += z ** n * q0 ** (n * (n + 1) // 2) * p
        p *= (1 + q0 ** (n + 1))
    return complex(s)


def vol(W):
    xi = -W
    return abs(float(mp.im(mp.polylog(2, xi))) + np.angle(1 - xi) * np.log(abs(xi)))


def Pi_of(a, X):
    z, W, W1, w0, w1 = shape(a)
    t = -2j * np.pi / X
    V = -w0 ** 2 / 2 - 2j * np.pi * (a - 1) * w0 + complex(mp.polylog(2, -np.exp(w0)))
    return (1 + W) * np.exp(w0 / 2) * np.sqrt(np.pi / (t * (1 + 2 * W))) * np.exp((V + np.pi ** 2 / 12) / t)


def block_even():
    pr("-- Theorem 2.4: finite sum = i P e^{-pi i a}[J(a/b) - I((a-1)/b) + z^X I(a/b)] at real b = X^{-1/2}; relative error --")
    pr("   (J on L at delta = pi/4; in brackets |J(delta = pi/6)/J(delta = pi/4) - 1|; the I lines pass through w0, w1 and are checked against the zeros of Phi_b)")
    A = (0.01, 0.13, 0.5, 0.77, 0.99)
    worst = 0
    for X in range(2, 31, 2):
        row = []
        for a in A:
            x = 1 / X
            r = three_terms(a, x)
            P = P_of(x)
            rhs = 1j * P * np.exp(-1j * np.pi * a) * (r["J"] - r["G"] + r["z"] ** X * r["D"])
            S = fsum_mp(a, X)
            J6 = J_int(a, x, np.pi / 6)[0]
            e = abs(rhs - S) / abs(S)
            worst = max(worst, e)
            row.append("%.1e [%.0e]%s" % (e, abs(J6 / r["J"] - 1), "" if all(r["ok"]) else " (line invalid)"))
        pr("  X = %2d: " % X + "  ".join("a=%s: %s" % (a, s) for a, s in zip(A, row)))
    pr("  largest relative error: %.1e   [%.0f s]" % (worst, time.time() - T0))


def block_volume():
    pr("-- Theorem 2.5 and Corollary 10.5: the three terms separately; rho1 = (-i P e^{-pi i a} I((a-1)/b))/Pi - 1, E_J = i P e^{-pi i a} J,")
    pr("   E_dec = i P e^{-pi i a} z^X I(a/b), rho2 = |E_dec| / ((X/2)^{1/2}(|W|/|1+2W|)^{1/2} e^{-kappa}) - 1 --")
    A = (0.01, 0.05, 0.13, 0.3, 0.5, 0.75, 0.95, 0.99)
    XS = (2, 4, 6, 8, 10, 16, 24, 32, 50, 100, 200)
    summ = {}
    for a in A:
        z, W, W1, w0, w1 = shape(a)
        V = vol(W)
        rows = []
        for X in XS:
            x = 1 / X
            r = three_terms(a, x)
            P = P_of(x); ph = 1j * P * np.exp(-1j * np.pi * a)
            Pi = Pi_of(a, X)
            kap = X * V / (2 * np.pi)
            rho1 = -ph * r["G"] / Pi - 1
            EJ = ph * r["J"]
            Ed = ph * z ** X * r["D"]
            rho2 = abs(Ed) / ((X / 2) ** 0.5 * (abs(W) / abs(1 + 2 * W)) ** 0.5 * np.exp(-kap)) - 1
            F = fsum_mp(a, X)
            idres = abs(ph * (r["J"] - r["G"] + z ** X * r["D"]) - F) / abs(F)   # Theorem 2.4 as a check of the three numbers
            if idres > 1e-6:
                rows.append((X, np.nan, np.nan, np.nan, abs(F / Pi - 1), np.nan, np.log(abs(F)) / X, idres))
                continue
            lhs = abs(F / Pi - 1)
            TJ = np.exp(-kap) / (2 * X ** 0.5 * np.sin(np.pi * a)) * abs((1 + 2 * W) / (1 + W)) ** 0.5
            Td = abs(W) * np.exp(-2 * kap)
            rhs = abs(rho1) + TJ + Td * (1 + abs(rho2))
            EJb = 1 / (2 * np.sqrt(2) * np.sin(np.pi * a))
            rows.append((X, X * abs(rho1), abs(EJ) / EJb, X * rho2, lhs, rhs, np.log(abs(F)) / X, idres))
        summ[a] = rows
        pr("  a = %.2f (Vol = %.5f, Vol/2pi = %.5f):" % (a, V, V / (2 * np.pi)))
        pr("     X:          " + " ".join("%8d" % rw[0] for rw in rows))
        pr("     X|rho1|:    " + " ".join("%8.3f" % rw[1] for rw in rows))
        pr("     |E_J|/bound:" + " ".join("%8.3f" % rw[2] for rw in rows))
        pr("     X rho2:     " + " ".join("%8.3f" % rw[3] for rw in rows))
        pr("     |F/Pi - 1|: " + " ".join("%8.1e" % rw[4] for rw in rows))
        pr("     Cor 10.5 rhs:" + " ".join("%8.1e" % rw[5] for rw in rows) + "   (with the actual |rho1|, |rho2|; holds iff lhs <= rhs)")
        pr("     (1/X)log|F|:" + " ".join("%8.4f" % rw[6] for rw in rows))
        pr("     Thm 2.4 res:" + " ".join("%8.0e" % rw[7] for rw in rows) + "   (nan above where this exceeds 1e-6: the double-precision line through w0 fails)")
    pr("  C(a) needed (max over the computed X of X|rho1|) and C'(a) (max X|rho2|): " + "; ".join(
        "a=%.2f: %.2f, %.2f" % (a, np.nanmax([rw[1] for rw in summ[a]]), np.nanmax([abs(rw[3]) for rw in summ[a]])) for a in A))
    pr("  Corollary 10.5 holds at every computed point (lhs <= rhs): %s   [%.0f s]" % (all(rw[4] <= rw[5] * (1 + 1e-9) for a in A for rw in summ[a] if not np.isnan(rw[5])), time.time() - T0))
    pr("-- Remark 10.7: X|rho1| at a = 1/2, 0.3, 0.75 (text 1.6, 1.45, 1.19), X|rho2| (text 0.2), and X times the complex relative error of I(a/b) (text 0.25 ... 0.53) --")
    for a in (0.5, 0.3, 0.75):
        z, W, W1, w0, w1 = shape(a)
        out = []
        for X in (50, 100, 200, 400):
            x = 1 / X; t = -2j * np.pi * x; b = np.sqrt(x)
            r = three_terms(a, x)
            Pi = Pi_of(a, X); P = P_of(x); ph = 1j * P * np.exp(-1j * np.pi * a)
            rho1 = -ph * r["G"] / Pi - 1
            V0 = -w1 ** 2 / 2 - 2j * np.pi * a * w1 + complex(mp.polylog(2, -np.exp(w1)))
            pred = 1 / (2 * np.pi * b) * np.sqrt(2 * np.pi * t * (1 + W1) / (1 + 2 * W1)) * np.exp(V0 / t)
            kap = X * vol(W) / (2 * np.pi)
            rho2 = abs(ph * r["D"]) / ((X / 2) ** 0.5 * (abs(W) / abs(1 + 2 * W)) ** 0.5 * np.exp(-kap)) - 1
            out.append("X=%d: X|rho1| %.3f, X|rho2| %.3f, X|I/pred - 1| %.3f" % (X, X * abs(rho1), X * abs(rho2), X * abs(r["D"] / pred - 1)))
        pr("  a = %.2f: " % a + "; ".join(out))
    pr("-- Remark 10.6: |F(-1; e^{2 pi i/X})| / ((2/X) <4_1>_{X/2}) and <4_1>_N / (3^{-1/4} N^{3/2} e^{N Vol(4_1)/2pi}) --")
    for X in (10, 40, 100, 400, 1000, 2000):
        mp.mp.dps = 30
        F = abs(fsum_mp(0.5, X, 30))
        N = X // 2
        k = mp.mpf(0); prod = mp.mpf(1)
        for m in range(N):
            k += prod
            prod *= abs(1 - mp.expjpi(2 * mp.mpf(m + 1) / N)) ** 2
        ah = mp.mpf(3) ** (-0.25) * mp.mpf(N) ** 1.5 * mp.exp(N * 2 * VOL1 / (2 * mp.pi))
        pr("  X = %4d: |F(-1)| / ((2/X) <4_1>_{X/2}) = %.6f;  <4_1>_N / AH = %.6f" % (X, float(F / (2 * k / X)), float(k / ah)))
    pr("  [%.0f s]" % (time.time() - T0))


def block_saddle():
    pr("-- Theorem 2.3 at real x in (0, 2/3]: (ratio - 1)/|t| for (i) I(a/b) and (ii) I((a-1)/b) --")
    for a in (0.05, 0.3, 0.5, 0.8, 0.97):
        z, W, W1, w0, w1 = shape(a)
        out = []
        for x in (2 / 3, 0.5, 0.25, 0.1, 0.05, 0.02, 0.01, 0.005):
            t = -2j * np.pi * x; b = np.sqrt(x)
            r = three_terms(a, x)
            V0 = -w1 ** 2 / 2 - 2j * np.pi * a * w1 + complex(mp.polylog(2, -np.exp(w1)))
            Vm = -w0 ** 2 / 2 - 2j * np.pi * (a - 1) * w0 + complex(mp.polylog(2, -np.exp(w0)))
            pi_ = 1 / (2 * np.pi * b) * np.sqrt(2 * np.pi * t * (1 + W1) / (1 + 2 * W1)) * np.exp(V0 / t)
            s2 = np.sqrt(2 * np.pi * t * (1 + W) / (1 + 2 * W))
            if (1j * s2).real < 0:
                s2 = -s2
            pii = 1 / (2 * np.pi * b) * s2 * np.exp(Vm / t)
            out.append("x=%.3f: %.3f, %.3f" % (x, abs(r["D"] / pi_ - 1) / abs(t), abs(r["G"] / pii - 1) / abs(t)))
        pr("  a = %.2f: " % a + "; ".join(out))
    pr("-- Theorem 2.3 at complex x: arg x = pi/6, pi/3 (the edge), |x| up to the edge Re(1/x) = 3/2; (ratio - 1)/|t| --")
    pr("   (lines through w1, w0 in the steepest direction for that t, checked against the zeros; a second direction (+-10 deg) as control)")
    for a in (0.3, 0.5, 0.8):
        z, W, W1, w0, w1 = shape(a)
        for phi_deg in (30, 60):
            phi = np.radians(phi_deg)
            redge = 2 * np.cos(phi) / 3          # Re(1/x) = cos(phi)/|x| = 3/2
            out = []
            for rr in (redge, redge / 2, 0.1, 0.05, 0.02):
                x = rr * np.exp(1j * phi); t = -2j * np.pi * x; b = np.sqrt(x)
                V0 = -w1 ** 2 / 2 - 2j * np.pi * a * w1 + complex(mp.polylog(2, -np.exp(w1)))
                Vm = -w0 ** 2 / 2 - 2j * np.pi * (a - 1) * w0 + complex(mp.polylog(2, -np.exp(w0)))
                d1 = steep(w1, W1, x); d0 = steep(w0, W, x)
                D1 = I_int(a, x, w1, d1)[0]; D1b = I_int(a, x, w1, d1 * np.exp(-1j * np.radians(10)))[0]
                G1 = I_int(a - 1, x, w0, d0)[0]; G1b = I_int(a - 1, x, w0, d0 * np.exp(1j * np.radians(10)))[0]
                pi_ = 1 / (2 * np.pi * b) * np.sqrt(2 * np.pi * t * (1 + W1) / (1 + 2 * W1)) * np.exp(V0 / t)
                s2 = np.sqrt(2 * np.pi * t * (1 + W) / (1 + 2 * W))
                if (1j * s2).real < 0:
                    s2 = -s2
                pii = 1 / (2 * np.pi * b) * s2 * np.exp(Vm / t)
                okv = valid(w1, d1, x) and valid(w0, d0, x)
                out.append("|x|=%.3f: (i) %.3f (ii) %.3f [ctrl %.0e, %.0e]%s" % (
                    rr, abs(D1 / pi_ - 1) / abs(t), abs(G1 / pii - 1) / abs(t), abs(D1b / D1 - 1), abs(G1b / G1 - 1), "" if okv else " INVALID"))
            pr("  a = %.1f arg x = %d deg: " % (a, phi_deg) + "; ".join(out))
    pr("  [%.0f s]" % (time.time() - T0))


def block_kernel():
    pr("-- Proposition 9.1: max over real x in (0, 2/3] of |P J(a/b)| 2 sqrt2 sin(pi a) (must be <= 1; text: largest 0.966) --")
    A = (0.001, 0.005, 0.02, 0.1, 0.3, 0.5, 0.7, 0.9, 0.98, 0.995, 0.999)
    xs = [2 / 3, 0.6, 0.5, 0.4, 0.3, 0.25, 0.2, 0.15, 0.1, 0.07, 0.05, 0.03, 0.02, 0.01, 0.005]
    best = (0, None)
    for a in A:
        vals = []
        for x in xs:
            J = J_int(a, x, np.pi / 4)[0]
            v = abs(P_of(x) * J) * 2 * np.sqrt(2) * np.sin(np.pi * a)
            vals.append(v)
            if v > best[0]:
                best = (v, (a, x))
        pr("  a = %.3f: max %.4f at x = %.3f; at x = 2/3: %.4f; at x = 0.005: %.4f" % (a, max(vals), xs[int(np.argmax(vals))], vals[0], vals[-1]))
    pr("  overall max %.4f at (a, x) = %s   [%.0f s]" % (best[0], best[1], time.time() - T0))


if __name__ == "__main__":
    for blk in sys.argv[1:] or ["even", "volume", "saddle", "kernel"]:
        dict(even=block_even, volume=block_volume, saddle=block_saddle, kernel=block_kernel)[blk]()
