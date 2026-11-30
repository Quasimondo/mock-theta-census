"""Priority 2: Proposition K (v48 §7), O(-q) = 1/2 (1+i) J_1 A_3(p) + 1/2 (1-i) J_{-1} B_1(p), B_1(p) = O(-p).

 J_k = e^{pi i u_k^2/2} I(u_k)/c with I the state integral, computed by quadrature on a line through 0 (round 4's own code,
 psi_star/stress4/core4.py: kfree_integral, cfac), q = e^{pi i x}, p = e^{-pi i/x}. Edges: |p| near 1 (x near the real axis
 with |x| not small, or |x| large), Re x < 0, |q| near 1. Also: the determinant e1 e2 - o1 o2 = 1 (Theorem 31 in this form),
 B_1(p) = O(-p) exactly as series, and the real-q form O(-q) = Re[(1+i) J_1]/A_1(p) on x = i y.
"""
import os
import sys
import time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "stress4"))
import mpmath as mp
import core4 as c4

I = mp.mpc(0, 1)
PI = mp.pi
T0 = time.time()


def G(s, q, digits):
    tot, t, m, mx = mp.mpf(1), mp.mpf(1), 0, mp.mpf(1)
    while True:
        m += 1
        t = t * s * q ** m / (1 - q ** (2 * m))
        tot += t
        mx = max(mx, abs(t))
        if m > 10 and abs(t) < mx * mp.mpf(10) ** (-digits - 5):
            return tot


def nahm_sign(p, signs, off, digits):
    """sum signs[n mod 4] p^{n(n+1)/2 + off n}/(p^2;p^2)_n"""
    tot, den, n = mp.mpf(0), mp.mpf(1), 0
    while True:
        t = signs[n % 4] * p ** (n * (n + 1) // 2 + off * n) / den
        tot += t
        if n > 10 and abs(t) < mp.mpf(10) ** (-digits - 5):
            return tot
        n += 1
        den *= 1 - p ** (2 * n)


def pieces(x, digits):
    q = mp.exp(PI * I * x)
    p = mp.exp(-PI * I / x)
    Gip, Gmip = G(I, p, digits), G(-I, p, digits)
    Gipp, Gmipp = G(I * p, p, digits), G(-I * p, p, digits)
    e1, o1 = (Gip + Gmip) / 2, (Gip - Gmip) / 2
    e2, o2 = (Gipp + Gmipp) / 2, (Gipp - Gmipp) / 2
    return q, p, e1, o1, e2, o2


def J(k, x):
    b = c4.sqrtp(x)
    u = b / 2 + mp.mpf(k) / (2 * b)
    return mp.exp(PI * I * u ** 2 / 2) * c4.kfree_integral(u, x) / c4.c3.cfac(x)


def main():
    mp.mp.dps = 30
    print("(a) Proposition K with J_{+-1} by quadrature (30 digits)")
    pts = [mp.mpc(0.3, 0.8), mp.mpc(1, 1), mp.mpc(3, 0.5), mp.mpc(4, 1.5), mp.mpc(-2, 0.4), mp.mpc(-0.7, 0.3), mp.mpc(0.7, 0.12),
           mp.mpc(-1.3, 0.15), mp.mpc(0, 2.5), mp.mpc(0.05, 0.08), mp.mpc(-3.5, 0.9)]
    for x in pts:
        t = time.time()
        q, p, e1, o1, e2, o2 = pieces(x, 30)
        det = e1 * e2 - o1 * o2
        A3 = nahm_sign(p, (1, 1, -1, -1), 1, 30)
        B1 = nahm_sign(p, (1, -1, -1, 1), 0, 30)
        lhs = G(1, -q, 30)
        try:
            j1, jm1 = J(1, x), J(-1, x)
        except Exception as ex:
            print("   x = %-14s |p| = %.3f: quadrature failed (%s)" % (mp.nstr(x, 4), float(abs(p)), str(ex)[:60]))
            continue
        rhs = (1 + I) / 2 * j1 * A3 + (1 - I) / 2 * jm1 * B1
        rhs0 = (1 + I) / 2 * j1 + (1 - I) / 2 * jm1
        print("   x = %-14s |q| = %.3f |p| = %.3f: det - 1 = %.1e; Prop. K: %.1e; with A3 = B1 = 1: %.1e  [%.0f s]" %
              (mp.nstr(x, 4), float(abs(q)), float(abs(p)), float(abs(det - 1)), float(abs(lhs - rhs) / abs(lhs)),
               float(abs(lhs - rhs0) / abs(lhs)), time.time() - t))
        sys.stdout.flush()
    print("\n(b) the determinant e1 e2 - o1 o2 = 1 (series only, 40 digits) at |p| close to 1")
    mp.mp.dps = 40
    for p in [mp.mpf(0.9), mp.mpf(0.97), 0.95 * mp.exp(I * 2.0), 0.9 * mp.exp(-I * 0.7), mp.mpf(-0.95)]:
        Gip, Gmip = G(I, p, 40), G(-I, p, 40)
        Gipp, Gmipp = G(I * p, p, 40), G(-I * p, p, 40)
        print("   p = %-24s: |(G(i)G(-ip) + G(ip)G(-i))/2 - 1| = %.1e" % (mp.nstr(p, 6), float(abs((Gip * Gmipp + Gipp * Gmip) / 2 - 1))))
    print("\n(c) B1(p) = O(-p) exactly as series (sign pattern (+,-,-,+) against (-1)^{n(n+1)/2}): trivially the same sum; checked to p^400:",
          all(((1, -1, -1, 1)[n % 4]) == (-1) ** (n * (n + 1) // 2) for n in range(400)))
    print("\n(d) real q: O(-q) = Re[(1+i) J_1]/A_1(p), A_1 = e1 - i o1, on x = i y")
    mp.mp.dps = 30
    for y in (0.15, 0.4, 1, 2.5, 6):
        t = time.time()
        x = I * mp.mpf(y)
        q, p, e1, o1, e2, o2 = pieces(x, 30)
        A1 = e1 - I * o1
        j1 = J(1, x)
        lhs = G(1, -q, 30)
        print("   y = %-5s q = %.4f p = %.2e: |O(-q) - Re[(1+i)J1]/A1(p)| / |O(-q)| = %.1e; A1(p) - 1 - p = %.2e  [%.0f s]" %
              (y, float(mp.re(q)), float(mp.re(p)), float(abs(lhs - mp.re((1 + I) * j1) / A1) / abs(lhs)), float(mp.re(A1 - 1 - p)), time.time() - t))
    print("\nrun time %.0f s" % (time.time() - T0))


if __name__ == "__main__":
    main()
