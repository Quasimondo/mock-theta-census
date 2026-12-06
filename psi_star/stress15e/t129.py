"""Round 15e, block 1: Lemma P105 and Proposition Q (iv) (v129).

Own code (mpmath, 30 digits; seed 1503).
 a  the product formula of Phi_b on both sides of the real axis against Faddeev's integral
      log Phi_b(z) = int_{R + i delta} e^{-2izw}/(4 sinh(wb) sinh(w/b)) dw/w   (|Im z| < Re(b + 1/b)/2),
    at random x (three above, three below the axis) and random z
 b  the functional equation Phi_b(y - ib/2) = (1 + e^{2 pi b y}) Phi_b(y + ib/2) at the six x of c
 c  the residues of f(y) = e^{-pi i y^2 + 2 pi u y}/(Phi_b(y)(1 + e^{2 pi y/b})) at y_k = ib(k + 1/2), k = -4..4, by a small
    circle and by the formula of Lemma P105, at six x: two near the axis from above, two from below, two with |x| > 3
 d  Proposition Q (iv): |(-q;q)_k|/|q|^{k(k+1)/2} -> |lambda| for |q| > 1 (the growth of both families of residues)
"""
import random
import mpmath as mp
from mpmath import mpf, mpc

mp.mp.dps = 30
I = mpc(0, 1); PI = mp.pi
rnd = random.Random(1503)


def e(z):
    return mp.exp(2 * PI * I * z)


def qpoch(a, q):
    return mp.qp(a, q)


def phib(y, x):
    x = mpc(x)
    b = mp.sqrt(x)
    if mp.im(x) > 0:
        q = e(x); qt = e(-1 / x)
        return qpoch(-e(x / 2) * mp.exp(2 * PI * b * y), q) / qpoch(-e(-1 / (2 * x)) * mp.exp(2 * PI * y / b), qt)
    # Im x < 0: the formula at 1/b (v129 §1): (-e^{pi i/x} e^{2 pi y/b}; e^{2 pi i/x}) / (-q^{-1/2} e^{2 pi b y}; q^{-1})
    q = e(x)
    return qpoch(-mp.exp(PI * I / x) * mp.exp(2 * PI * y / b), mp.exp(2 * PI * I / x)) / qpoch(-e(-x / 2) * mp.exp(2 * PI * b * y), 1 / q)


def faddeev(z, x):
    b = mp.sqrt(mpc(x))
    d = mpf("0.3") * min(PI * abs(mp.re(b)), PI * abs(mp.re(1 / b)))
    f = lambda t: mp.exp(-2 * I * z * (t + I * d)) / (4 * mp.sinh((t + I * d) * b) * mp.sinh((t + I * d) / b) * (t + I * d))
    val = mp.quad(f, [-mp.inf, -20, -5, -1, 0, 1, 5, 20, mp.inf])
    return mp.exp(val)


def block_a():
    print("== 15e.1a Phi_b: product formula against Faddeev's integral, both sides of the axis ==")
    worst = mpf(0)
    for sgn in (1, -1):
        for _ in range(3):
            x = mpc(rnd.uniform(0.3, 1.8), sgn * rnd.uniform(0.15, 0.9))
            b = mp.sqrt(x)
            lim = mp.re(b + 1 / b) / 2
            z = mpc(rnd.uniform(-0.5, 0.5), rnd.uniform(-0.6, 0.6) * lim)
            pf = phib(z, x); fd = faddeev(z, x)
            r = abs(pf / fd - 1)
            worst = max(worst, r)
            print(f"  x = {mp.nstr(x, 4)}, z = {mp.nstr(z, 3)}: |product/integral - 1| = {mp.nstr(r, 3)}")
    return worst < mpf(10) ** -20


XS = [mpc("0.7", "0.02"), mpc("-1.3", "0.03"), mpc("0.6", "-0.02"), mpc("-0.9", "-0.04"), mpc("3.5", "1.2"), mpc("-3.2", "-0.8")]


def block_b():
    print("== 15e.1b functional equation Phi_b(y - ib/2) = (1 + e^{2 pi b y}) Phi_b(y + ib/2) ==")
    worst = mpf(0)
    for x in XS:
        b = mp.sqrt(x)
        for y in (mpc("0.13", "0.07"), mpc("-0.4", "0.2")):
            l = phib(y - I * b / 2, x); r = (1 + mp.exp(2 * PI * b * y)) * phib(y + I * b / 2, x)
            worst = max(worst, abs(l / r - 1))
    print("  12 cases: max rel. diff", mp.nstr(worst, 3))
    return worst < mpf(10) ** -25


def block_c():
    print("== 15e.1c residues at y_k = ib(k + 1/2), k = -4..4: circle vs Lemma P105 (60 digits: at |x| > 3 the residues")
    print("   reach 1e-40, below 30-digit resolution relative to f on the circle) ==")
    mp.mp.dps = 60
    a = mpc("0.17", "0.05")
    ok = True
    for x in XS:
        b = mp.sqrt(x); q = e(x); z = e(a); u = a / b
        f = lambda y: mp.exp(-PI * I * y * y + 2 * PI * u * y) / (phib(y, x) * (1 + mp.exp(2 * PI * y / b)))
        C = -(b / (2 * PI)) * mp.exp(PI * I * x / 4) * mp.sqrt(z) / phib(I * b / 2, x)
        worst = mpf(0)
        mind = mpf(10)
        for k in range(-4, 5):
            yk = I * b * (k + mpf(1) / 2)
            # distance to the nearest pole/zero of Phi_b (c_b + i(mb + n/b) and its negative)
            cb = I * (b + 1 / b) / 2
            for m in range(0, 12):
                for n in range(0, 12):
                    for s in (1, -1):
                        mind = min(mind, abs(yk - s * (cb + I * (m * b + n / b))))
            rad = min(abs(b) / 4, mind / 3) if mind > 0 else abs(b) / 4
            res = mp.quad(lambda th: f(yk + rad * mp.exp(I * th)) * rad * mp.exp(I * th), [0, PI / 2, PI, 3 * PI / 2, 2 * PI]) / (2 * PI)
            if k >= 0:
                form = C * z ** k * q ** (k * (k + 1) // 2) * mp.qp(-q, q, k)
            else:
                m_ = -k - 1
                form = C * z ** (-m_ - 1) * q ** (m_ * m_ + m_) / (2 * mp.qp(-q, q, m_))
            worst = max(worst, abs(res - form) / abs(form))
        print(f"  x = {mp.nstr(x, 3)} (|q| = {mp.nstr(abs(q), 4)}): max rel. diff over k = -4..4: {mp.nstr(worst, 3)};"
              f" nearest pole/zero of Phi_b to a y_k: {mp.nstr(mind, 3)}")
        ok &= worst < mpf(10) ** -25
    mp.mp.dps = 30
    return ok


def block_d():
    print("== 15e.1d Proposition Q (iv): growth for |q| > 1 ==")
    for x in (mpc("0.5", "-0.15"), mpc("-1.1", "-0.05")):
        q = e(x)
        lam = mp.nprod(lambda j: 1 + q ** (-j), [1, mp.inf])
        vals = [abs(mp.qp(-q, q, k)) / abs(q) ** (k * (k + 1) / 2) for k in (5, 10, 20, 40)]
        print(f"  x = {mp.nstr(x, 3)}: |(-q;q)_k|/|q|^(k(k+1)/2), k = 5, 10, 20, 40: " + ", ".join(mp.nstr(v, 10) for v in vals)
              + f"; |lambda| = {mp.nstr(abs(lam), 12)}")
    return True


if __name__ == "__main__":
    r = {"a": block_a(), "b": block_b(), "c": block_c(), "d": block_d()}
    print("15e.1 results:", r)
