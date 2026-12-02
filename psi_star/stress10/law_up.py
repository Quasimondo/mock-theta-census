"""Priority 2 (v86 §2): the law of the member y = q above the axis, as the c0-derivative of Theorem Y (v34) at c0 = 1/2.
Own code: round 4's kernel integral J(v; w) (core4.kernel_integral, kernel 1/(1 + e^{2 pi s/b}/w), poles i(kappa + n x)/b,
kappa = c0 + x/2) and state integral I (core4.kfree_integral). Conventions of v34: q = e^{2 pi i x}, p = e^{-pi i/x}, z = e^{2 pi i a},
T = e^{pi i (2a - 1)/x}, w~ = e^{2 pi i c0/x}, y = -q e^{2 pi i c0}.
 a: Theorem Y itself at c0 = 0.3, 0.45 (a check of the conventions)
 b: B0(1/2) = 0, and the law with B0'(1/2) by a 6-point central difference (step 1e-5) at 34 digits"""
import os
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress4"))
import mpmath as mp          # noqa: E402
import core4 as c4           # noqa: E402

I = mp.mpc(0, 1)
PI = mp.pi


def poch(a, q):
    s, k = mp.mpc(1), 0
    while True:
        t = a * q ** k
        if k > 3 and abs(t) < mp.mpf(10) ** (-mp.mp.dps - 5):
            return s
        s *= 1 - t
        k += 1


def frakF(z, y, q):
    s, t, n = mp.mpc(1), mp.mpc(1), 0
    while True:
        n += 1
        t *= z * q ** n * (1 - y * q ** (n - 1))
        s += t
        if n > 5 and abs(t) < mp.mpf(10) ** (-mp.mp.dps - 5):
            return s


def J(v, c0, x):
    wt = mp.exp(2 * PI * I * c0 / x)
    return c4.kernel_integral(v, wt, c0 + x / 2, x, 0)


def Ifree(v, x):
    return c4.kfree_integral(v, x)


def thmY(x, a, c0):
    b = mp.sqrt(x)
    q, p = mp.exp(2 * PI * I * x), mp.exp(-PI * I / x)
    z = mp.exp(2 * PI * I * a)
    y = -q * mp.exp(2 * PI * I * c0)
    wt = mp.exp(2 * PI * I * c0 / x)
    Tv = mp.exp(PI * I * (2 * a - 1) / x)
    a1 = a - c0
    Phi = poch(y, q) / poch(p * wt, p * p)
    nu = I * Phi * mp.exp(-PI * I * a) * mp.exp(PI * I * c0 ** 2 / x - 2 * PI * I * a * c0 / x) / (b * mp.exp(2 * PI * I * x / 8))
    rhs = nu * (J(a1 / b, c0, x) - wt * Ifree((a1 - 1) / b, x) * frakF(-Tv, wt * p, p * p) + wt * p * Tv * Ifree(a1 / b, x) * frakF(-p * p * Tv, wt * p, p * p))
    return frakF(z, y, q), rhs


def B0(x, a, c0):
    b = mp.sqrt(x)
    p = mp.exp(-PI * I / x)
    wt = mp.exp(2 * PI * I * c0 / x)
    Tv = mp.exp(PI * I * (2 * a - 1) / x)
    a1 = a - c0
    return J(a1 / b, c0, x) - wt * Ifree((a1 - 1) / b, x) + wt * p * Tv * Ifree(a1 / b, x)


def member(z, q):
    return frakF(z, q, q)


def main(which):
    pts = [(mp.mpc(0.25, 0.9), mp.mpc(0.37, 0.1)), (mp.mpc(-0.2, 1.1), mp.mpc(0.6, -0.05)), (mp.mpc(0.3, 0.45), mp.mpc(0.45, 0.15)),
           (mp.mpc(0.3, 0.8), mp.mpc(0.21, 0.3)), (mp.mpc(-0.4, 0.6), mp.mpc(0.37, 0.1)), (mp.mpc(0.7, 0.25), mp.mpc(0.6, -0.05)),
           (mp.mpc(-0.8, 0.2), mp.mpc(0.45, 0.15))]
    if which == "a":
        mp.mp.dps = 20
        print("(a) Theorem Y (v34) with round 4's J, I: |F - nu[...]|/|F| at c0 = 0.3 and 0.45 (20 digits)")
        for x, a in pts[:4]:
            out = []
            for c0 in (mp.mpf(0.3), mp.mpf(0.45)):
                try:
                    L, R = thmY(x, a, c0)
                    out.append("c0 = %s: %s" % (mp.nstr(c0, 3), mp.nstr(abs(L - R) / abs(L), 3)))
                except Exception as ex:         # noqa: BLE001
                    out.append("c0 = %s: %s" % (mp.nstr(c0, 3), str(ex)[:50]))
            print("   x = %s, a = %s: %s" % (mp.nstr(x, 3), mp.nstr(a, 3), "; ".join(out)))
            sys.stdout.flush()
        return
    mp.mp.dps = 34
    print("(b) the law of the member above the axis (v86 §2): B0(1/2) and |G(z;q) - nu0 {B0'(1/2) + (2 pi i/x)[...]}|/|G| (34 digits;")
    print("    B0' by a 6-point central difference with step 1e-5, error of order 1e-30)")
    h = mp.mpf("1e-5")
    w6 = [(1, mp.mpf(3) / 4), (2, -mp.mpf(3) / 20), (3, mp.mpf(1) / 60)]
    for x, a in pts:
        t0 = time.time()
        try:
            b = mp.sqrt(x)
            q, p = mp.exp(2 * PI * I * x), mp.exp(-PI * I / x)
            z = mp.exp(2 * PI * I * a)
            Tv = mp.exp(PI * I * (2 * a - 1) / x)
            a1 = a - mp.mpf(1) / 2
            b0 = B0(x, a, mp.mpf(1) / 2)
            dB = sum(wk * (B0(x, a, mp.mpf(1) / 2 + k * h) - B0(x, a, mp.mpf(1) / 2 - k * h)) for k, wk in w6) / h
            nu0 = -(b / (2 * PI)) * poch(q, q) * mp.exp(-PI * I * a + PI * I / (4 * x) - PI * I * a / x) / (mp.exp(2 * PI * I * x / 8) * poch(p * p, p * p))
            R = nu0 * (dB + (2 * PI * I / x) * (-p * Tv * Ifree((a1 - 1) / b, x) * member(-p * p * Tv, p * p)
                                               + p ** 4 * Tv ** 2 * Ifree(a1 / b, x) * member(-p ** 4 * Tv, p * p)))
            L = member(z, q)
            print("   x = %-12s a = %-12s |B0(1/2)| %s; law %s (|G| %s) [%.0f s]" % (mp.nstr(x, 3), mp.nstr(a, 3), mp.nstr(abs(b0), 2),
                  mp.nstr(abs(L - R) / abs(L), 3), mp.nstr(abs(L), 3), time.time() - t0))
        except Exception as ex:                 # noqa: BLE001
            print("   x = %s a = %s: %s" % (mp.nstr(x, 3), mp.nstr(a, 3), str(ex)[:80]))
        sys.stdout.flush()


if __name__ == "__main__":
    main(sys.argv[1])
