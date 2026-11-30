"""Priority 7 (v55, v56), partial: (1) the line b L* of v55 §1 against round 4's line for the state integral I(a/b) below
the axis ('turning the line'); (2) the Mordell-integral rules (M1), (M2) of v55 §1 by own quadrature, including near the
real axis of x; (3) the identity (star) of v55 §0 item 6 as power series (own integer arithmetic)."""
import os
import sys
import time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "stress4"))
import mpmath as mp
import core4 as c4

I = mp.mpc(0, 1)
PI = mp.pi


def I_Lstar(u, x):
    b = c4.sqrtp(x)
    sig = -I / (2 * x)
    f = lambda t: mp.exp(-PI * I * (b * sig * t) ** 2 + 2 * PI * u * b * sig * t) / c4.phib(b * sig * t, x) * b * sig
    dec = PI * abs(mp.re(I / (4 * x)))            # |e^{-pi i y^2}| = e^{-dec t^2} on L*
    T = mp.sqrt((mp.mp.dps + 15) * mp.log(10) / dec)
    return mp.quad(f, mp.linspace(-T, T, 25))


def mu(c, x):
    """along the line L* = sigma R, sigma = -i/(2x) (Gaussian without oscillation; same value as over R, v55 §1; checked
    against the real line at the first point)"""
    sg = -I / (2 * x)
    d = sg / abs(sg)
    f = lambda t: mp.exp(-PI * I * x * (t * d) ** 2 + 2 * PI * c * t * d) / (1 + mp.exp(2 * PI * t * d)) * d
    with mp.workdps(mp.mp.dps + 40):     # the factor e^{2 pi c s} can be large where the Gaussian is: cancellation
        w = 1 / mp.sqrt(abs(mp.re(PI * I * x * d * d)))
        cen = mp.re(2 * PI * c * d) / (2 * abs(mp.re(PI * I * x * d * d)))
        pts = sorted(set([k * w for k in range(-8, 9)] + [cen + k * w for k in range(-8, 9)]))
        return +mp.quad(f, [-mp.inf] + pts + [mp.inf])


def mu_real(c, x):
    f = lambda s: mp.exp(-PI * I * x * s * s + 2 * PI * c * s) / (1 + mp.exp(2 * PI * s))
    return mp.quad(f, [-mp.inf, -3, -1, 0, 1, 3, mp.inf])


def part1():
    mp.mp.dps = 25
    print("(1) I(a/b) below the axis: along b L* (v55 §1) vs round 4's line through 0 (kfree_integral); 25 digits")
    for x, a in [(mp.mpc(0.3, -0.8), mp.mpf(0.37)), (mp.mpc(-0.5, -0.6), mp.mpc(0.2, 0.1)), (mp.mpc(0.8, -0.5), mp.mpf(1)),
                 (mp.mpc(2, -0.3), mp.mpf(0.5)), (mp.mpc(-2, -0.3), mp.mpf(0.25)), (mp.mpc(0.05, -0.1), mp.mpf(0.7)),
                 (mp.mpc(0.3, -0.8), mp.mpc(0.3, 0.6)), (mp.mpc(4, -3), mp.mpf(0.1))]:
        t = time.time()
        b = c4.sqrtp(x)
        try:
            v1 = I_Lstar(a / b, x)
            v2 = c4.kfree_integral(a / b, x)
            print("   x = %-12s a = %-10s |I| = %-10s rel. diff %s  [%.0f s]" % (mp.nstr(x, 3), mp.nstr(a, 3), mp.nstr(abs(v2), 4),
                  mp.nstr(abs(v1 - v2) / abs(v2), 3), time.time() - t))
        except Exception as ex:  # noqa: BLE001
            print("   x = %-12s a = %-10s %s" % (mp.nstr(x, 3), mp.nstr(a, 3), str(ex)[:60]))
        sys.stdout.flush()


def part2():
    mp.mp.dps = 25
    print("\n(2) Mordell integral mu(c) = int_R e^{-pi i x s^2 + 2 pi c s}/(1 + e^{2 pi s}) ds (own quadrature), Im x < 0:")
    print("    mu on L* vs over R at x = 0.3 - 0.8i, c = 0.2: %s" % mp.nstr(abs(mu(0.2, mp.mpc(0.3, -0.8)) - mu_real(0.2, mp.mpc(0.3, -0.8))), 3))
    print("    (M1) mu(c) + mu(c+1) = (ix)^{-1/2} e^{-pi i c^2/x};  (M2) mu(c+x) = Q^{1/2} e^{-2 pi i c} mu(c) + i Q^{3/8} e^{-pi i c}")
    for x, c in [(mp.mpc(0.3, -0.8), mp.mpf(0.2)), (mp.mpc(-1.5, -0.2), mp.mpc(0.1, 0.05)), (mp.mpc(2, -0.15), mp.mpf(-0.3)),
                 (mp.mpc(0.1, -0.05), mp.mpf(0.45)), (mp.mpc(-0.4, -1.5), mp.mpc(-0.5, 0.2))]:
        Qh = lambda e: mp.exp(-2 * PI * I * x * e)
        m1 = mu(c, x) + mu(c + 1, x) - mp.power(I * x, -mp.mpf(1) / 2) * mp.exp(-PI * I * c * c / x)
        m2 = mu(c + x, x) - Qh(mp.mpf(1) / 2) * mp.exp(-2 * PI * I * c) * mu(c, x) - I * Qh(mp.mpf(3) / 8) * mp.exp(-PI * I * c)
        print("   x = %-12s c = %-12s (M1) %s  (M2) %s   |mu(c)| = %s" % (mp.nstr(x, 3), mp.nstr(c, 3), mp.nstr(abs(m1), 3),
              mp.nstr(abs(m2), 3), mp.nstr(abs(mu(c, x)), 4)))
        sys.stdout.flush()


def part3(N=1500):
    print("\n(3) (star): sum_k q^{2k^2+2k}/((q^2;q^2)_k (1 - q^{2k+1})) = 1/2 [H(q^2) A(q) + G(q^2) B(q)], integer series to q^%d" % N)

    def mul(a, b):
        out = [0] * (N + 1)
        for i, ai in enumerate(a):
            if ai:
                for j in range(0, N + 1 - i):
                    if b[j]:
                        out[i + j] += ai * b[j]
        return out

    def inv_one_minus(e):     # 1/(1 - q^e) as series
        out = [0] * (N + 1)
        for k in range(0, N + 1, e):
            out[k] = 1
        return out
    lhs = [0] * (N + 1)
    k = 0
    while 2 * k * k + 2 * k <= N:
        s = [0] * (N + 1)
        s[2 * k * k + 2 * k] = 1
        for j in range(1, k + 1):
            s = mul(s, inv_one_minus(2 * j))
        s = mul(s, inv_one_minus(2 * k + 1))
        lhs = [u + v for u, v in zip(lhs, s)]
        k += 1

    def rr(shift):       # G (shift 0) / H (shift 1) at q^2: sum q^{2(n^2 + shift n)}/(q^2;q^2)_n
        out = [0] * (N + 1)
        n = 0
        while 2 * (n * n + shift * n) <= N:
            s = [0] * (N + 1)
            s[2 * (n * n + shift * n)] = 1
            for j in range(1, n + 1):
                s = mul(s, inv_one_minus(2 * j))
            out = [u + v for u, v in zip(out, s)]
            n += 1
        return out

    def false(chi, sh):
        out = [0] * (N + 1)
        n = 1
        while (n * n - sh) // 120 <= N:
            m = n % 60
            if m in chi and (n * n - sh) % 120 == 0:
                out[(n * n - sh) // 120] += chi[m]
            n += 1
        return out
    chiA = {1: 1, 11: 1, 19: 1, 29: 1, 31: -1, 41: -1, 49: -1, 59: -1}
    chiB = {7: 1, 13: 1, 17: 1, 23: 1, 37: -1, 43: -1, 47: -1, 53: -1}
    rhs2 = [u + v for u, v in zip(mul(rr(1), false(chiA, 1)), mul(rr(0), false(chiB, 49)))]
    bad = [i for i in range(N + 1) if 2 * lhs[i] != rhs2[i]]
    print("   coefficients differing: %d (first: %s)" % (len(bad), bad[:5]))


if __name__ == "__main__":
    {"1": part1, "2": part2, "3": part3}[sys.argv[1]]()
