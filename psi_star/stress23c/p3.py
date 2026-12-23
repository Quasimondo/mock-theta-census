"""Round 23c, Priority 3 (part): v222 Theorem 235 (a), the factorial bound for beta_j; v230 Corollary 95 / v232 Corollary 97 (c),
the convergent series M and its cut. Own coefficients as in p1.py (beta: parity-corrected fit, accurate to 1e-12 at j = 90)."""
import math, time
import mpmath as mp
import p1

T0 = time.time()


def pr(s):
    print(s, flush=True)


def main():
    beta = p1.load_beta(); alpha = p1.load_alpha()
    mp.mp.dps = 60
    pr("-- Theorem 235 (a) (v222): |beta_j| 0.48^j / j!  (must stay bounded); and |beta_j/beta_{j-1}|/j (text: rises to 0.969 at j = 60, 1/V = 0.985) --")
    row = []
    for j in list(range(0, 61, 5)) + [70, 80, 90, 95]:
        b = abs(beta[j]); r = b * mp.mpf(0.48) ** j / mp.factorial(j)
        q = abs(beta[j] / beta[j - 1]) / j if j else mp.mpf(0)
        row.append("j=%d: %.2e (%.4f)" % (j, float(r), float(q)))
    pr("  " + "; ".join(row))
    mx = max((abs(beta[j]) * mp.mpf(0.48) ** j / mp.factorial(j), j) for j in range(96))
    pr("  max over j <= 95: %.3e at j = %d" % (float(mx[0]), mx[1]))
    pr("-- the same with the rate 1.015 of the numerics (|beta_j| j!^{-1} 1.015^j): --")
    pr("  " + "; ".join("j=%d: %.3f" % (j, float(abs(beta[j]) * mp.mpf(1.015) ** j / mp.factorial(j))) for j in (20, 40, 60, 80, 90)))
    pr("-- Corollary 95 (v230) / Corollary 97 (c) (v232): M_J(n) against the longest cut M_80 (a stand-in for the convergent M): |M_80 - M_J| e^{-0.3 sqrt n} --")
    mp.mp.dps = 200
    for n in (400, 900, 1600, 2500, 3600, 4900, 6400, 8100, 10000):
        J = int(math.isqrt(n) // 2)
        M80 = p1.M_J(n, 80, alpha); MJ = p1.M_J(n, J, alpha); M70 = p1.M_J(n, 70, alpha)
        pr("  n = %5d J = %2d: |M_80 - M_J| e^{-0.3 sqrt n} = %.3e;  |M_80 - M_70| / |M_80 - M_J| = %.1e;  terms j = 79: %.1e e^{0.3 sqrt n}" % (
            n, J, float(abs(M80 - MJ) * mp.exp(-0.3 * mp.sqrt(n))), float(abs(M80 - M70) / abs(M80 - MJ)),
            float(abs(alpha[79] * p1.B(mp.pi ** 2 / 20, n, 79)) * mp.exp(-0.3 * mp.sqrt(n)))))
    pr("   [%.0f s]" % (time.time() - T0))


if __name__ == "__main__":
    main()
