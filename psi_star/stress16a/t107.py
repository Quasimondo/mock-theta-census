"""Round 16a, block 5: Theorem 107 (v98). Lattice values u_k = G^(-Q^k) from the double sums of Theorem 94 (b) (v92),
at Q = zeta e^{-s} on the radius, against the formal power series of G(-q^{-k}; q) at q = 1/Q = zeta^{-1} e^{s},
G(z; q) = sum_n z^n q^{n(n+1)/2} (q;q)_n.

Own code. The formal series: every factor 1 - zeta'^j e^{js} as a truncated power series in s (mpmath coefficients);
the terms with n >= m * ord(zeta) are O(s^m). The lattice values: the double sums summed until the terms fall below
10^-(dps-8) of the largest term, at dps = 45 + (size of the largest term in digits).
Test: E_K(s) = u_k - sum_{j<=K} a_j s^j; E_K(s)/s^{K+1} -> a_{K+1} as s -> 0 (K = 0..5): the table gives the ratio
[E_K(s)/s^{K+1}]/a_{K+1} at s = 0.08, 0.04, 0.02; it must tend to 1 linearly in s.
Control: the formal series of G(-q^{+k}; q) (the other sign of k) for k = 1, 2.
ζ = 1, -1, i; k = -1, 0, 1, 2.
"""
import sys, time
import mpmath as mp
from mpmath import mpf, mpc

T0 = time.time()
KMAX = 12


class PS:
    """truncated power series in s"""
    def __init__(self, c):
        self.c = (list(c) + [mpc(0)] * KMAX)[:KMAX]

    def __mul__(self, o):
        r = [mpc(0)] * KMAX
        for i, a in enumerate(self.c):
            if a == 0:
                continue
            for j in range(KMAX - i):
                r[i + j] += a * o.c[j]
        return PS(r)

    def __add__(self, o):
        return PS([a + b for a, b in zip(self.c, o.c)])


def expser(m, zeta_pow):
    """zeta_pow * e^{m s}"""
    return PS([zeta_pow * mpf(m) ** i / mp.factorial(i) for i in range(KMAX)])


def formal(zeta, k, sign=1):
    """G(-q^{-sign k}; q) at q = zeta^{-1} e^{s}, to s^{KMAX-1}"""
    zp = 1 / zeta
    order = None
    for d in range(1, 50):
        if abs(zp ** d - 1) < mpf(10) ** -30:
            order = d; break
    tot = PS([0])
    poch = PS([1])
    n = 0
    while n <= (KMAX + 1) * order:
        if n:
            f = expser(n, zp ** n)
            poch = poch * PS([1 - f.c[0]] + [-c for c in f.c[1:]])
        ex = n * (n + 1) // 2 - sign * n * k     # q^{ex}
        term = expser(ex, zp ** ex) * poch
        if n % 2:
            term = PS([-c for c in term.c])
        tot = tot + term
        n += 1
    return tot.c


def lattice(Q, k, dps):
    with mp.workdps(dps):
        Q = mpc(Q)
        ip = [mpc(1)]
        def IP(n):
            if n < 0:
                return mpc(0)
            while len(ip) <= n:
                ip.append(ip[-1] / (1 - Q ** len(ip)))
            return ip[n]
        Qinf = mp.qp(Q, Q)
        gmax = mpf(0)
        tol = mpf(10) ** (-(dps - 8))
        tot = mpc(0)

        def row(a, b0, weight):
            nonlocal gmax
            s = mpc(0); prev = None; b = b0; rmax = mpf(0)
            while True:
                n = a + b - 1
                if n >= 0:
                    t = weight(b) * Q ** (k * (a - 1) + a * b) * IP(n)
                    at = abs(t)
                    rmax = max(rmax, at); gmax = max(gmax, at)
                    s += t
                    if b > a + 3 and at < tol * gmax and prev is not None and at < prev:
                        break
                    prev = at
                b += 1
            return s, rmax

        if k >= 0:
            a = 1
            while True:
                b0 = min(a, a + 1 - 2 * k)
                s, rm = row(a, b0, lambda b: (1 if b >= a else 0) + (1 if b >= a + 1 - 2 * k else 0))
                tot += s
                if a > 3 and rm < tol * gmax:
                    break
                a += 1
            val = Qinf * tot / 2
        else:
            a = 1
            while True:
                s, rm = row(a, a, lambda b: 1)
                tot += s
                if a > 3 and rm < tol * gmax:
                    break
                a += 1
            for a in range(k + 1 - 5, 400):
                part = mpc(0)
                for b in range(a, a - 2 * k + 1):
                    if a + b - 1 >= 0:
                        part += Q ** (k * (a - 1) + a * b) * IP(a + b - 1)
                tot -= part / 2
                if a > 5 and abs(part) < tol * gmax:
                    break
            val = Qinf * tot
        return val, gmax


def order_of(zeta):
    for d in range(1, 50):
        if abs(zeta ** d - 1) < mpf(10) ** -30:
            return d


def main(zetas):
    print("== 16a.5 Theorem 107 (v98): lattice values at roots of unity ==")
    SIG = [mpf("0.04"), mpf("0.02"), mpf("0.01"), mpf("0.005")]
    for zeta in zetas:
        Nz = order_of(zeta)
        SS = [sg / Nz ** 2 for sg in SIG]          # heights scaled like 1/N^2 (pitfall of round 14b)
        for k in (-1, 0, 1, 2):
            mp.mp.dps = 50
            a = formal(zeta, k)
            ac = formal(zeta, k, sign=-1)
            print("zeta = %s (order %d), k = %d: a_0..a_3 = %s" % (mp.nstr(zeta, 3), Nz, k, ", ".join(mp.nstr(c, 8) for c in a[:4])))
            dev = []
            for s in SS:
                Q = zeta * mp.exp(-s)
                dig = int(float(mp.pi ** 2 / (6 * Nz ** 2 * s) / mp.log(10))) + 1
                val, gm = lattice(Q, k, 60 + dig)
                mp.mp.dps = 50
                rr = []
                for K in range(0, 8):
                    EK = val - sum(a[j] * s ** j for j in range(K + 1))
                    rr.append(abs(EK / (a[K + 1] * s ** (K + 1)) - 1))
                cc = abs((val - sum(ac[j] * s ** j for j in range(4))) / (a[4] * s ** 4) - 1)
                dev.append(rr)
                print("   s = %.2e: |E_K/(a_(K+1) s^(K+1)) - 1|, K=0..7: %s   [ctrl k->-k, K=3: %.2e]  [%.0f s]" % (
                    float(s), "  ".join("%.1e" % float(r) for r in rr), float(cc), time.time() - T0))
            # the deviation must fall like s: ratio of consecutive deviations ~ 2
            last = ["%.2f" % float(dev[-2][K] / dev[-1][K]) for K in range(8)]
            print("   deviation(s)/deviation(s/2) at the two smallest s, K=0..7: %s" % "  ".join(last))
            sys.stdout.flush()


if __name__ == "__main__":
    Z = {'1': mpc(1), '-1': mpc(-1), 'i': mpc(0, 1)}
    main([Z[a] for a in (sys.argv[1:] or ['1', '-1', 'i'])])
