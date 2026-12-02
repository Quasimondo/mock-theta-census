"""Round 12b, item 1: v86 Observation M6 at Q -> -1 and Q -> i (and Q -> 1 as reference), own code.
The three solutions Ghat^(1), Ghat^(2), Ghat^(3) of v86 (my round 10 code, stress10/v86.py, class Mem) at Q = zeta e^{-eps}, against
the member G(z; q) at q = 1/zeta (a finite sum). Change against round 10: j(d; B) = (d;B)(B/d;B)(B;B) by the triple product series
sum (-1)^n B^{n(n-1)/2} d^n instead of three products (each product needs ~dps/eps factors near a root of unity; the series ~sqrt).
Extrapolation to eps = 0: polynomial fits on [eps_max/2, eps_max] through 5 and through 9 equispaced nodes (the 5 are among the 9);
eps_max = 2 pi * 0.004/N^2 (the brief's t_max = 0.004/k^2 with Q = zeta e^{-2 pi t}). Working precision 60 + 0.54/eps digits.
Each value is appended to logs/m6_values.txt as it is computed; a restart skips the values already there.
usage: m6.py run N h [z-index ...]   |   m6.py fit"""
import os
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress10"))
sys.path.insert(0, os.path.join(HERE, "..", "stress6b"))
import mpmath as mp            # noqa: E402
import v86                     # noqa: E402
from m3 import member_at_root  # noqa: E402

I = mp.mpc(0, 1)
PI = mp.pi
T0 = time.time()
ZS = (mp.mpc(0.7, -0.4), mp.exp(mp.mpf(0.6) * I), mp.mpc(-0.5, 0.3), mp.mpc(2, 0.5))
VAL = os.path.join(HERE, "logs", "m6_values.txt")


def jB_fast(d, B):
    """stops when the largest single term of three consecutive n is negligible (the pair m = n, -n can cancel exactly, e.g. at
    d^2 = -B, so the sum of a pair is not a stopping criterion)"""
    s, n, small = mp.mpc(0), 0, 0
    tol = mp.mpf(10) ** (-mp.mp.dps - 5)
    while True:
        big = mp.mpf(0)
        for m in ((0,) if n == 0 else (n, -n)):
            t = (-1) ** (m % 2) * B ** (m * (m - 1) // 2) * d ** m
            s += t
            big = max(big, abs(t))
        if n > 5 and big < tol * max(1, abs(s)):
            small += 1
            if small >= 3:
                return s
        else:
            small = 0
        n += 1


v86.jB = jB_fast


def nodes(N, n):
    emax = 2 * PI * mp.mpf("0.004") / N ** 2
    return [emax / 2 + (emax / 2) * j / (n - 1) for j in range(n)]


def done():
    out = {}
    if os.path.exists(VAL):
        for line in open(VAL):
            p = line.split()
            out[(int(p[0]), int(p[1]), int(p[2]), int(p[3]), int(p[4]))] = mp.mpc(p[5], p[6])
    return out


def run(N, h, zidx):
    have = done()
    zeta = mp.exp(2 * PI * I * h / N)
    for iz in zidx:
        z = ZS[iz]
        for j, eps in reversed(list(enumerate(nodes(N, 9)))):
            if N >= 4 and j % 2:
                continue                  # N = 4: only the 5 even nodes (cost: 150 s at eps_max, ~10 min at eps_max/2)
            if all((N, h, iz, j, k) in have for k in (1, 2, 3)):
                continue
            mp.mp.dps = int(60 + mp.mpf("0.54") / eps)
            t = time.time()
            S = v86.Mem(2 * PI * I * h / N - eps)
            vals = [S.G_set(z, k) for k in (1, 2, 3)]
            mp.mp.dps = 40
            with open(VAL, "a") as fh:
                for k, v in zip((1, 2, 3), vals):
                    fh.write("%d %d %d %d %d %s %s\n" % (N, h, iz, j, k, mp.nstr(mp.re(v), 35), mp.nstr(mp.im(v), 35)))
            print("N = %d, z %d, node %d (eps = %s): %s [%d s]" % (N, iz, j, mp.nstr(eps, 4), ", ".join(mp.nstr(v, 8) for v in vals), time.time() - t))
            sys.stdout.flush()


def fit():
    mp.mp.dps = 40
    have = done()
    print("M6: radial limits at Q = zeta e^{-eps}, extrapolated from eps in [eps_max/2, eps_max] (5 and 9 nodes); target: the member at q = 1/zeta")
    for N, h in ((1, 0), (2, 1), (4, 1)):
        zeta = mp.exp(2 * PI * I * h / N)
        for iz, z in enumerate(ZS):
            full = all((N, h, iz, j, k) in have for j in range(9) for k in (1, 2, 3))
            even = all((N, h, iz, j, k) in have for j in range(0, 9, 2) for k in (1, 2, 3))
            if not (full or even):
                continue
            tgt = member_at_root(z, 1 / zeta)
            e9 = nodes(N, 9)
            sets = (list(range(0, 9, 2)), list(range(9))) if full else (list(range(2, 9, 2)), list(range(0, 9, 2)))
            labs = ("5 vs 9 nodes", "") if full else ("4 vs 5 nodes", "")
            out = []
            for k in (1, 2, 3):
                v9 = {j: have[(N, h, iz, j, k)] for j in sets[1]}
                lim = [lagr([e9[j] for j in idx], [v9[j] for j in idx]) for idx in sets]
                out.append("G%d: lim %s (|lim - target| %s, %s %s; |G| at eps_max/2 %s)" % (k, mp.nstr(lim[1], 8),
                           mp.nstr(abs(lim[1] - tgt), 2), labs[0], mp.nstr(abs(lim[1] - lim[0]), 2), mp.nstr(abs(v9[0]), 3)))
            print("   zeta = e(%d/%d), z = %-14s target %-24s %s" % (h, N, mp.nstr(z, 3), mp.nstr(tgt, 8), "; ".join(out)))


def lagr(xs, ys):
    s = mp.mpc(0)
    for i, (xi, yi) in enumerate(zip(xs, ys)):
        w = mp.mpf(1)
        for j, xj in enumerate(xs):
            if j != i:
                w *= (0 - xj) / (xi - xj)
        s += w * yi
    return s


if __name__ == "__main__":
    if sys.argv[1] == "run":
        run(int(sys.argv[2]), int(sys.argv[3]), [int(a) for a in sys.argv[4:]] or range(4))
    else:
        fit()
