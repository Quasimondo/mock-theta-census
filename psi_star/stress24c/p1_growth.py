"""Round 24c, Priority 1: v231 Corollary 96 and Theorem 241, v236 Theorem 247 (a), (b), v231 Theorem 242.
F(z; zeta e^{-t}) summed directly (mpmath, digits chosen from the growth); the leading term L of Theorem 241 (a) and the
O(1) term F_[m](z; zeta)/(1 - 2 z^m) of Theorem 247 (a) from my zlib.py. T = m^2 t."""
import sys, time
import mpmath as mp
from zfam import *

T0 = time.time()
pr = lambda s: print(s, flush=True)
mp.mp.dps = 40
a0 = mp.findroot(lambda x: kappa1(x), 0.107)
pr("== 24c.1 the growth statements ==")
pr("  a0 (zero of kappa1) = %s (text 0.1073658418); kappa1(0) = %s, pi^2/(240 pi^2) = 1/240 = %s" % (mp.nstr(a0, 12), mp.nstr(kappa1(0), 10), mp.nstr(mp.mpf(1) / 240, 10)))

CASES = [(1, 0, a) for a in ("0", "0.05", "0.1", "0.106", "0.109", "0.2", "0.5", "-0.07")] + \
        [(3, 1, "0.01"), (3, 2, "0.36"), (3, 1, "0.2"), (5, 1, "0.003"), (5, 2, "0.01"), (5, 2, "0.25"), (7, 3, "0.29"), (7, 1, "0.1"),
         (15, 2, "0.002"), (15, 4, "0.069"), (15, 7, "0.03"), (25, 1, "0.001"), (25, 2, "0.002"), (25, 7, "0.0412"), (25, 3, "0.02")]


def one(m, h, a, Ts):
    zeta = e(mp.mpf(h) / m)
    z = e(a)
    al = alpha_of(m, a)
    k1 = kappa1(al)
    rows = []
    for Tv in Ts:
        T = mp.mpf(Tv); t = T / m ** 2
        grow = float(max(mp.pi ** 2 / 60, mp.re(saddle(al)[2])) / T)   # the terms reach e^{U(log phi)/T}
        mp.mp.dps = int(30 + grow / 2.3 * 1.3)
        q = zeta * mp.exp(-t)
        zz = e(a)
        F, nterms = Fser(zz, q, mp.mp.dps - 10)
        O1 = Fm(zz, zeta, m) / (1 - 2 * zz ** m)
        info = lead(h, m, a, t)
        L = info["L"]
        scale = abs((2 * mp.pi / (m ** 2 * t * info["beta"])) ** 0.5 * mp.exp(info["Vs"] / T))
        if al == mp.mpf(1) / 2:
            E247 = abs(F - Fm(zz, zeta, m) / 3) / t            # Theorem 247 (a) at alpha = 1/2
        else:
            E247 = abs(F - L - O1) / (t * max(scale, 1))          # O(t |prefactor e^{V/T}|) + O(t)
        if k1 > 0:
            D96 = mp.log(abs(F)) - 4 * mp.pi ** 2 * k1 / T - mp.log(1 / t) / 2
            rows.append((Tv, nterms, float(E247), float(D96), float(abs(F / L - 1)) if abs(L) > 0 else -1))
        else:
            f1, _ = f1ser(zz, q, mp.mp.dps - 10)
            Bv = F + f1 / (2 * zz)
            rows.append((Tv, nterms, float(E247), float(abs(F - O1) / t), float(abs(F)), float(abs(Bv))))
        mp.mp.dps = 40
    return al, k1, info, rows


def block_odd():
    pr("-- odd m, every alpha: E = |F - L - O1| / (t max(1, |(2pi/(m^2 t beta))^{1/2} e^{V/T}|)) [Thm 247 (a): bounded; at alpha = 1/2: |F - F_[m]/3|/t];")
    pr("   kappa1 > 0: D = log|F| - 4 pi^2 kappa1/T - (1/2) log(1/t) [Cor 96: bounded], |F/L - 1|;")
    pr("   kappa1 < 0: |F - O1|/t [Thm 247 (b): bounded], |F| [Cor 96: O(1)], |B| = |F + f1/(2z)| [Thm 247 (b): -> 0] --")
    for m, h, a in CASES:
        Ts = ("0.04", "0.02", "0.01", "0.005") + (("0.0025", "0.00125") if (m, a) in ((1, "0.109"), (1, "0.106")) else ())
        al, k1, info, rows = one(m, h, a, Ts)
        head = "  m = %2d h = %2d a = %-6s alpha = %+.4f kappa1 = %+.5f |A| = %.3e:" % (m, h, a, float(al), float(k1), float(abs(info["A"])))
        if k1 > 0:
            pr(head + "  " + "  ".join("T=%s: E %.3f D %.4f |F/L-1| %.1e" % (r[0], r[2], r[3], r[4]) for r in rows) + "   [%.0f s]" % (time.time() - T0))
        else:
            pr(head + "  " + "  ".join("T=%s: E %.3f, |F-O1|/t %.3f |F| %.4f |B| %.1e" % (r[0], r[2], r[3], r[4], r[5]) for r in rows) + "   [%.0f s]" % (time.time() - T0))
    pr("  (D tends to log|(2 pi/(m^2 beta))^{1/2} g A| when A != 0; at A = 0 (5 | m, h = +-2 mod 5, z^m = 1) Cor 96 does not apply)")


def block_even():
    pr("-- Theorem 242 (even m): |F(z; zeta e^{-t}) - sum_{n<m/2} z^n zeta^{n(n+1)/2}(-zeta; zeta)_n| / t --")
    for m, h, a in ((2, 1, "0"), (2, 1, "0.3"), (4, 1, "0.05"), (4, 3, "0.4"), (6, 1, "0"), (6, 5, "0.17"), (10, 3, "0.02"), (12, 5, "0.0")):
        zeta = e(mp.mpf(h) / m); z = e(a)
        S = mp.mpc(0); p = mp.mpc(1); qn = mp.mpc(1)
        for n in range(m // 2):
            S += z ** n * zeta ** (n * (n + 1) // 2) * p
            qn *= zeta; p *= (1 + qn)
        out = []
        for Tv in ("0.04", "0.02", "0.01", "0.005"):
            t = mp.mpf(Tv) / m ** 2
            F, _ = Fser(z, zeta * mp.exp(-t), 30)
            out.append(float(abs(F - S) / t))
        pr("  m = %2d h = %d a = %-4s: " % (m, h, a) + "  ".join("%.4f" % x for x in out))


if __name__ == "__main__":
    for b in sys.argv[1:] or ["odd", "even"]:
        dict(odd=block_odd, even=block_even)[b]()
    pr("  [%.0f s]" % (time.time() - T0))
