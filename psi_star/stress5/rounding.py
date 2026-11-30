"""Priority 3: v48's strongest numerical claim, |OE(n) - sum of its 34 terms| < 1/2, at other n.

 This block uses v48's expansions (psi_star/v48/layers.pkl, written by `n1_counts.py 6001 30`) because my own fits do not
 reach N = 30 at the needed precision; the brief allows it here. The evaluation (Bessel sums, truncation at the smallest
 term, the list of terms) is my own code (count.py). Before using them, the layers are compared coefficient by coefficient
 with my own fits (own_layers.pkl, N <= 12): that comparison is itself a test of roots.py.
 n: all n from 1000 to 1100, 300 random n <= 6000 (seed 5), and 2000 ... 6001 in steps of 250.
"""
import os
import sys
import time
import pickle
import random
from core5 import *
import count

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
mp.mp.dps = 120


def load_v48():
    lays = pickle.load(open(os.path.join(HERE, "..", "v48", "layers.pkl"), "rb"))
    out = {}
    for N, lst in lays.items():
        for p, ex in lst:
            for E, c in ex:
                sg = 1 if N % 2 else (1 if mp.im(E) > 0 else -1)
                out[(N, p, sg)] = (mp.mpc(E), [mp.mpc(x) for x in c])
    return out


def compare(own, v48):
    print("(a) v48's layers (roots.py) against my own fits: max_j |c_j - c_j(own)| / |c_j(own)| for j < J")
    worst = 0
    for key in sorted(own):
        N, p, sg = key
        if key not in v48:
            print("   %s missing in layers.pkl" % (key,))
            continue
        E, c = v48[key]
        co = own[key]
        J = min(len(c), len(co), 40 if N <= 2 else 30 if N <= 4 else 12)
        d = max(abs(c[j] - co[j]) / abs(co[j]) for j in range(J) if abs(co[j]) > mp.mpf(10) ** -40 * max(abs(co[0]), abs(co[1])))
        dE = abs(E - count.exponent(N, sg))
        worst = max(worst, d)
        print("   e(%d/%d)%s: exponent %.0e; coefficients j < %d: %.1e" % (p, N, "" if N % 2 else "(+)" if sg > 0 else "(-)", float(dE), J, float(d)))
    print("   worst: %.1e" % float(worst))


def Zv(v48, N, n, shift=0, coef=None):
    tot = mp.mpf(0)
    for p in classes(N):
        zeta = e(mp.mpf(p) / N) if N > 1 else mp.mpf(1)
        s = 0
        for sg in ((1,) if N % 2 else (1, -1)):
            E, c = v48[(N, p, sg)]
            k = coef(zeta) if coef else 1
            s += k * count.bes(E - shift, c, n)
        s *= zeta ** (-n)
        tot += mp.re(s) if N <= 2 else 2 * mp.re(s)
    return tot


def main():
    own = count.load_dict(pickle.load(open(os.path.join(HERE, "own_layers.pkl"), "rb")))
    v48 = load_v48()
    compare(own, v48)
    OE = count.OE_exact(6002)
    Cl = mp.clsin(2, PI / 3)
    cut = count.rate(30)
    terms = [(count.rate(N), (lambda n, N=N: Zv(v48, N, n))) for N in range(1, 31)]
    T = 1
    while float(Cl / (2 * PI * mp.sqrt(T))) >= cut:
        if OE[T]:
            terms.append((float(Cl / (2 * PI * mp.sqrt(T))), (lambda n, T=T: Zv(v48, 2, n, shift=T * PI ** 2, coef=lambda z, T=T: (-1) ** T * OE[T]))))
        T += 1
    terms.append((float(Cl / (4 * PI)), (lambda n: Zv(v48, 4, n, shift=PI ** 2 / 4, coef=lambda z: mp.conj(z)))))
    print("\n(b) %d terms (all Z_N, N <= 30; D2_T for the T with rate >= %.4f; D4_1)" % (len(terms), cut))
    print("   my evaluation of the same layers at v48's own n (v48: 0.0026, -0.0707, 0.0935, -0.0211, 0.2138, -0.3733, 0.0543, -0.0580, 0.1786):")
    print("      " + ", ".join("%d: %s" % (n, mp.nstr(OE[n] - sum(f(n) for r, f in terms), 4)) for n in (200, 201, 500, 501, 1000, 1001, 2000, 2001, 6000)))
    random.seed(5)
    ns = list(range(1000, 1101)) + sorted(random.sample(range(10, 6001), 300)) + list(range(2000, 6002, 250))
    fails, worst, rows = [], (0, None), []
    t = time.time()
    for n in ns:
        val = sum(f(n) for r, f in terms)
        d = OE[n] - val
        rows.append((n, d))
        if abs(d) >= 0.5:
            fails.append((n, float(d)))
        if abs(d) > worst[0]:
            worst = (abs(d), n)
    print("   %d values of n: rounding fails at %d of them; worst |OE - sum| = %.3f at n = %d  [%.0f s]" %
          (len(ns), len(fails), float(worst[0]), worst[1], time.time() - t))
    print("   failures: %s" % (", ".join("%d (%.2f)" % f for f in fails[:40]) or "none"))
    for lo, hi in ((10, 500), (500, 1000), (1000, 1101), (1101, 2000), (2000, 3000), (3000, 4000), (4000, 5000), (5000, 6002)):
        sel = [abs(d) for n, d in rows if lo <= n < hi]
        if sel:
            print("   n in [%d, %d): %d values, max |OE - sum| = %.3f, rms %.3f" % (lo, hi, len(sel), float(max(sel)),
                                                                                 float(mp.sqrt(sum(x * x for x in sel) / len(sel)))))
    # (c) n = 40000, 40001: the remainder after all 34 terms against the size of the first omitted terms
    print("\n(c) n = 40000, 40001 with the same %d terms; the first omitted terms, by their size e^{rate sqrt n} n^{-3/4}"
          " (constants set to 1, number of classes counted): an order-of-magnitude comparison only" % len(terms))
    mp.mp.dps = 160
    OE4 = count.OE_exact(40002)
    for n in (40000, 40001):
        t = time.time()
        val = sum(f(n) for r, f in terms)
        rem = OE4[n] - val
        print("   n = %d: OE has %d digits; OE - sum = %s  [%.0f s]" % (n, len(str(OE4[n])), mp.nstr(rem, 5), time.time() - t))
    n = 40000
    import math
    omitted = []
    for N in range(31, 40):
        k = len(classes(N)) * (1 if N % 2 else 2)
        omitted.append(("Z_%d" % N, count.rate(N), k))
    for T in (6, 7):
        omitted.append(("D2_%d" % T, float(Cl / (2 * PI * mp.sqrt(T))), 2))
    omitted.append(("D4_3", float(Cl / (4 * PI * mp.sqrt(3))), 2))
    omitted.sort(key=lambda x: -x[1])
    for nm, r, k in omitted[:6]:
        print("      %-6s rate %.4f: size about %d x e^{rate sqrt n} n^{-3/4} = %.1e" % (nm, r, k, k * math.exp(r * math.sqrt(n)) * n ** -0.75))
    print("\nrun time %.0f s" % (time.time() - T0))


if __name__ == "__main__":
    main()
