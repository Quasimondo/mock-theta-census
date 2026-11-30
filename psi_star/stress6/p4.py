"""Priority 4 (v49 §6): convergence of the Bessel series sum_j c_j (E/n)^{(j+1)/2} I_{j+1}(2 sqrt(E n)) of the primary terms,
with my own coefficients (round 5, psi_star/stress5/own_layers.pkl: N = 1: 80, N = 2: 58, N = 3, 4: 45, N = 5..12: 22
coefficients; fitted from direct sums, no roots.py). (a) ratio of consecutive terms up to the last coefficient at several n
(q = 1, -1, i, e(1/3)); (b) how much of each Z_N lies beyond the number of coefficients v48's layers carry
(N = 1: 79, 2: 93, 3, 4: 41, 5-8: 27, 9-12: 15), at round 5's 31 rounding failures: tail = own sum with all coefficients
minus own sum with that many, plus a geometric estimate of what lies beyond the own coefficients."""
import os
import sys
import pickle
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "stress5"))
from core5 import *     # noqa: E402,F401
import count            # noqa: E402

mp.mp.dps = 60
lays = count.load_dict(pickle.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "stress5", "own_layers.pkl"), "rb")))
V48LEN = {1: 79, 2: 93, 3: 41, 4: 41, 5: 27, 6: 27, 7: 27, 8: 27, 9: 15, 10: 15, 11: 15, 12: 15}


def terms(E, c, n):
    x = 2 * mp.sqrt(E * n)
    r = mp.sqrt(E / n)
    return [c[j] * r ** (j + 1) * mp.besseli(j + 1, x) for j in range(len(c))]


def part_a():
    print("(a) ratio t_{j+1}/t_j of consecutive Bessel terms (primary term, own coefficients); prediction for j >> 2 sqrt(En):")
    print("    E/S with S the Borel singularity: -1/8 (N odd), modulus 1/2 (N even)")
    for key, name in [((1, 0, 1), "q = 1"), ((2, 1, 1), "q = -1 (+)"), ((4, 1, 1), "q = i (+)"), ((3, 1, 1), "q = e(1/3)")]:
        N = key[0]
        c = lays[key]
        E = count.exponent(N, key[2])
        for n in (10, 500, 2000, 5986):
            t = terms(E, c, n)
            J = len(c) - 1
            rs = [t[j + 1] / t[j] for j in (J - 20, J - 10, J - 1)]
            print("   %-11s n = %-5d ratios at j = %d, %d, %d: %s   |t_last| = %.1e" % (name, n, J - 20, J - 10, J - 1,
                  ", ".join(mp.nstr(r, 4) for r in rs), float(abs(t[-1]))))
    print("   large-order check of the coefficients themselves: c_{j+1}/(j c_j) -> 1/S")
    for key in [(1, 0, 1), (2, 1, 1), (4, 1, 1), (3, 1, 1)]:
        c = lays[key]
        J = len(c) - 2
        E = count.exponent(key[0], key[2])
        print("   %s: j = %d: c_{j+1}/(j c_j) = %s; E/(that) = %s" % (key, J, mp.nstr(c[J + 1] / (J * c[J]), 5), mp.nstr(E * c[J + 1] / (J * c[J]), 5)))


def part_b():
    fails = [24, 1785, 2253, 2254, 2433, 2457, 2478, 2931, 2980, 3321, 3400, 3801, 3824, 3881, 3934, 3963, 4380, 4541, 4749,
             4875, 5092, 5112, 5119, 5449, 5505, 5563, 5667, 5807, 5986, 5993, 5500]
    print("\n(b) at round 5's 31 rounding failures: the part of the primary terms Z_1 ... Z_12 beyond v48's number of coefficients")
    print("    (own coefficients; for N >= 5 only 22 are own, so for N = 5-8 the part beyond 27 is a geometric estimate)")
    worst = 0
    for n in fails:
        tot = mp.mpf(0)
        for N in range(1, 13):
            for p in classes(N):
                zeta = e(mp.mpf(p) / N) if N > 1 else mp.mpf(1)
                for sg in ((1,) if N % 2 else (1, -1)):
                    c = lays[(N, p, sg)]
                    t = terms(count.exponent(N, sg), c, n)
                    L = V48LEN[N]
                    if L < len(t):
                        tail = sum(t[L:])
                    else:
                        r = t[-1] / t[-2]
                        tail = t[-1] * r ** (L - len(t) + 1) / (1 - r)   # geometric estimate beyond own coefficients
                    s = tail * zeta ** (-n)
                    tot += mp.re(s) if N <= 2 else 2 * mp.re(s)
        worst = max(worst, abs(tot))
        print("   n = %-5d change of the sum: %.1e" % (n, float(tot)))
    print("   largest change: %.1e (round 5's failures exceed 1/2 by 0.00 to 0.30)" % float(worst))


if __name__ == "__main__":
    part_a()
    part_b()
