"""Lattice values u_k = G^(-Q^k) from the double sums of Theorem 94 (b) (v92); copied from my round 16a t107.py."""
import mpmath as mp
from mpmath import mpf, mpc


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
