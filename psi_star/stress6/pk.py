"""Priority 1 (v49): Proposition K' with the state integrals J_0, J_2 by quadrature (round-4 own code, stress4/core4.py),
at the edges; the P^{3/4} pitfall; J_0, J_2 against the two saddles c0 e^{+-pi^2/(20w)} S(+-w).
q = e^{pi i x} = e^{-w}, p = e^{-pi i/x}, P = p^2; fractional powers of p always as exponentials e^{-pi i a/x}."""
import os
import sys
import time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "stress4"))
import mpmath as mp
import core4 as c4

I = mp.mpc(0, 1)
PI = mp.pi


def G(s, q, digits):
    tot, t, m, mx = mp.mpf(1), mp.mpf(1), 0, mp.mpf(1)
    while True:
        m += 1
        t = t * s * q ** m / (1 - q ** (2 * m))
        tot += t
        mx = max(mx, abs(t))
        if m > 10 and abs(t) < mx * mp.mpf(10) ** (-digits - 5):
            return tot
        if m > 200000:
            raise RuntimeError("G: no convergence")


def J(k, x):
    b = c4.sqrtp(x)
    u = b / 2 + mp.mpf(k) / (2 * b)
    return mp.exp(PI * I * u ** 2 / 2) * c4.kfree_integral(u, x) / c4.c3.cfac(x)


def pser(x, off, parity, digits):
    """sum_{n = parity mod 2} i^n p^{n(n + 2 off)/2}/(p^2;p^2)_n, p-powers as exponentials"""
    tot, den, n = mp.mpc(0), mp.mpc(1), 0
    p2 = mp.exp(-2 * PI * I / x)
    while True:
        if n % 2 == parity:
            t = I ** n * mp.exp(-PI * I * n * (n + 2 * off) / (2 * x)) / den
            tot += t
            if n > 10 and abs(t) < mp.mpf(10) ** (-digits - 5):
                return tot
        n += 1
        den *= 1 - p2 ** n
        if n > 100000:
            raise RuntimeError("p-series: no convergence")


def AB(P, digits):
    a = b = mp.mpc(0)
    k = 0
    while True:
        da = mp.qp(P, P, 2 * k)
        db = mp.qp(P, P, 2 * k + 1)
        ta = (-1) ** k * P ** (k * k) / da
        tb = (-1) ** k * P ** (k * (k + 2)) / db
        a += ta
        b += tb
        if k > 5 and abs(ta) + abs(tb) < mp.mpf(10) ** (-digits - 5):
            return a, b
        k += 1


def part_a(pts=None, title=None):
    mp.mp.dps = 30
    print(title or "(a) Proposition K': O(q) = E2 J0 + O0 J2 and G(-1;q) = O2 J0 + E0 J2; J by quadrature (30 digits)")
    print("    also: E2 = A(P), O0 = i e^{-3 pi i/(2x)} B(P); and with the principal power P^{3/4} instead")
    pts = pts or [mp.mpc(0.3, 0.8), mp.mpc(1, 1), mp.mpc(3, 0.5), mp.mpc(4, 1.5), mp.mpc(-2, 0.4), mp.mpc(-0.7, 0.3), mp.mpc(0.7, 0.12),
           mp.mpc(-1.3, 0.15), mp.mpc(0, 2.5), mp.mpc(0.05, 0.08), mp.mpc(-3.5, 0.9), mp.mpc(2, 0.06), mp.mpc(-2, 0.06),
           mp.mpc(10, 5), mp.mpc(-1, 0.03), mp.mpc(0.02, 0.3)]
    for x in pts:
        t = time.time()
        q = mp.exp(PI * I * x)
        p = mp.exp(-PI * I / x)
        try:
            E2, O2 = pser(x, 0, 0, 30), pser(x, 0, 1, 30)
            E0, O0 = pser(x, 1, 0, 30), pser(x, 1, 1, 30)
            O1, Om = G(1, q, 30), G(-1, q, 30)
        except Exception as ex:  # noqa: BLE001
            print("   x = %-14s series: %s" % (mp.nstr(x, 4), ex))
            continue
        det = E0 * E2 - O0 * O2
        P = p ** 2
        A, B = AB(P, 30)
        ea = abs(E2 - A)
        eb = abs(O0 - I * mp.exp(-3 * PI * I / (2 * x)) * B)
        eprin = abs(O0 - I * mp.power(P, mp.mpf(3) / 4) * B)
        try:
            j0, j2 = J(0, x), J(2, x)
        except Exception as ex:  # noqa: BLE001
            print("   x = %-14s |p| = %.3f: quadrature failed (%s)" % (mp.nstr(x, 4), float(abs(p)), str(ex)[:50]))
            continue
        r1 = abs(O1 - (E2 * j0 + O0 * j2)) / abs(O1)
        r2 = abs(Om - (O2 * j0 + E0 * j2)) / max(abs(Om), abs(O2 * j0), abs(E0 * j2))
        rp = abs(O1 - (A * j0 + I * mp.power(P, mp.mpf(3) / 4) * B * j2)) / abs(O1)
        print("   x = %-14s |q| = %.3f |p| = %.3f: det-1 %.0e  K'(1) %.1e  K'(2) %.1e  A %.0e B %.0e | principal P^(3/4): B %.0e, K'(1) %.1e  [%.0f s]" %
              (mp.nstr(x, 4), float(abs(q)), float(abs(p)), float(abs(det - 1)), float(r1), float(r2), float(ea), float(eb),
               float(eprin), float(rp), time.time() - t))
        sys.stdout.flush()


def part_b():
    mp.mp.dps = 30
    print("\n(b) J0/(c0 e^{E/w}) - S5(w) and J2/(c0 e^{-E/w}) - S5(-w), divided by w^5 (S5: the five coefficients of v49/v45,")
    print("    confirmed in round 4); E = pi^2/20, c0 = sqrt(2/sqrt5). If J2 ~ S(-w), the two ratios are c5 and -c5.")
    r5 = mp.sqrt(5)
    S = [1, -r5 / 40, mp.mpf(69) / 3200, -1669 * r5 / 384000, mp.mpf(155187) / 20480000]
    E = PI ** 2 / 20
    c0 = mp.sqrt(2 / r5)
    for w in [mp.mpf(0.2), 0.2 * mp.exp(0.5j), 0.2 * mp.exp(-0.5j), 0.12 * mp.exp(1j), mp.mpf(0.1), 0.1 * mp.exp(-1.2j),
              0.08 * mp.exp(0.3j), mp.mpf(0.06)]:
        t = time.time()
        x = I * w / PI
        try:
            j0, j2 = J(0, x), J(2, x)
        except Exception as ex:  # noqa: BLE001
            print("   w = %-14s quadrature failed (%s)" % (mp.nstr(w, 3), str(ex)[:50]))
            continue
        s5p = sum(S[k] * w ** k for k in range(5))
        s5m = sum(S[k] * (-w) ** k for k in range(5))
        a = (j0 / (c0 * mp.exp(E / w)) - s5p) / w ** 5
        b = (j2 / (c0 * mp.exp(-E / w)) - s5m) / w ** 5
        print("   w = %-22s (J0 ratio - S5)/w^5 = %-24s (J2 ratio - S5(-w))/w^5 = %-24s  sum = %s  [%.0f s]" %
              (mp.nstr(w, 3), mp.nstr(a, 6), mp.nstr(b, 6), mp.nstr(a + b, 3), time.time() - t))
        sys.stdout.flush()


def part_c():
    part_a([mp.mpc(1, 0.05), mp.mpc(1, 0.02), mp.mpc(0.5, 0.05), mp.mpc(-0.5, 0.05), mp.mpc(2.0 / 3, 0.04), mp.mpc(0.4, 0.04),
            mp.mpc(-1, 0.05)],
           "\n(c) Proposition K' with q near roots of unity other than 1 (q = e^{pi i x}: x near 1 -> q near -1, x near 1/2 -> q near i,\n"
           "    x near 2/3 -> e(1/3), x near 0.4 -> e(1/5))")


if __name__ == "__main__":
    {"a": part_a, "b": part_b, "c": part_c}[sys.argv[1]]()
