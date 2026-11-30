"""Priority 1 (v48 §2, §3): which exponentials are present, by a method that does not assume the rule.

 (a) growth scan with free exponent: for every class of roots zeta = e(p/N), N <= 12 and N = 14, 16, 18, 20, and every ray
     arg w in {+-1.5, +-1.4, +-1.3, +-1.2, +-0.6, 0}, fit log|O(zeta e^{-w})| = B/t + a log t + c + d t (w = t e^{i theta},
     five t). Any exponential present in that direction with larger Re(E e^{-i theta}) than the claimed ones would show as a
     larger B. Compared with the claimed max Re(E e^{-i theta}): N odd pi^2 cos(theta)/(20 N^2), N even 2 Cl2 |sin theta|/N^2.
 (b) 4 | N: the partial sums over m = r mod N/2, both sides of the real axis: a single exponential E_r gives
     B(theta) = Re(E_r e^{-i theta}) on both sides (growth on one side, decay on the other).
 (c) N odd, the candidate E = 0.4935 - 0.168i at N = 3 (v48, |x0| > 1): it would dominate on arg w < 0; (a) shows B there.
"""
import sys
import time
from core5 import *

T0 = time.time()
Cl = mp.clsin(2, PI / 3)
THS = [-1.5, -1.4, -1.3, -1.2, -0.6, 0.0, 0.6, 1.2, 1.3, 1.4, 1.5]


def ts_for(N):
    base = 200 if N <= 6 else 400 if N <= 12 else 800
    return [mp.mpf(1) / (base * 2 ** k) for k in range(5)]


def B_pred(N, th):
    if N % 2:
        return PI ** 2 * mp.cos(th) / (20 * N * N)
    return 2 * Cl * abs(mp.sin(th)) / (N * N)


def part_a(Ns):
    print("(a) growth scan: B fitted / B claimed - 1 (and the power a of t) per ray; worst over rays at the end of each line")
    worst_all = 0
    for N in Ns:
        for p in classes(N):
            zeta = e(mp.mpf(p) / N)
            t = time.time()
            F = lambda w: O_direct(zeta * mp.exp(-w), 30)[0]
            res = growth(F, THS, ts_for(N))
            cells, worst = [], 0
            for th, B, a in res:
                if N % 2 == 0 and th == 0:
                    cells.append("0: B=%.1e" % float(B))
                    continue
                r = B / B_pred(N, th) - 1
                worst = max(worst, abs(r))
                cells.append("%+.1f: %+.0e (a %+.2f)" % (th, float(r), float(a)))
            worst_all = max(worst_all, worst)
            print("   e(%d/%d): %s | worst %.1e [%.0f s]" % (p, N, "; ".join(cells), worst, time.time() - t))
            sys.stdout.flush()
    print("   worst over all classes and rays: %.1e" % worst_all)


def part_b():
    print("\n(b) 4 | N: partial sums over m = r (mod L), L = N/2: fitted B on both sides against +-2 Cl2 sin(theta)/N^2")
    for N in (4, 8, 12, 16):
        L = N // 2
        for p in classes(N):
            zeta = e(mp.mpf(p) / N)
            for r in range(L):
                t = time.time()
                F = lambda w: O_direct(zeta * mp.exp(-w), 30, modulus=L, residue=r)[0]
                res = growth(F, [-1.2, -0.6, 0.6, 1.2], ts_for(N))
                sgn = []
                for th, B, a in res:
                    ref = 2 * Cl * mp.sin(th) / (N * N)
                    sgn.append("%+.1f: B/(2Cl2 sin/N^2) = %+.6f (a %+.2f)" % (th, float(B / ref), float(a)))
                print("   e(%d/%d), r = %d: %s  [%.0f s]" % (p, N, r, "; ".join(sgn), time.time() - t))
                sys.stdout.flush()


def part_c():
    print("\n(c) the same expansion on every ray: coefficients c_0..c_5 of the dominant exponential fitted on each ray (degree 30,"
          " 100 digits, window scaled with N), against the fit on arg w = 1.2 (sign of the exponent's side for even N)")
    import closed
    for N, p in [(3, 1), (4, 1), (5, 1), (5, 2), (6, 1), (7, 1), (7, 3), (8, 1), (8, 3), (9, 2), (10, 3), (12, 5), (16, 1)]:
        t = time.time()
        sgs = (1,) if N % 2 else (1, -1)
        for sg in sgs:
            s_ = N * N / 4 if N % 2 == 0 else N / 2
            F = lambda w: O_direct(e(mp.mpf(p) / N) * mp.exp(-w), mp.mp.dps)[0]
            if N % 2:
                Phi = lambda: PI ** 2 / (20 * N * N)
                rays = [0.0, 0.6, -0.6, 1.2, -1.2, 1.45, -1.45]
                ref_th = 1.2
            else:
                Phi = lambda: sg * 2 * I * mp.clsin(2, PI / 3) / (N * N)
                rays = [sg * x for x in (0.6, 1.2, 1.35, 1.45)]
                ref_th = 1.2 * sg
            lo, hi = (1000, 300) if N % 2 == 0 else (2000, 600)
            ref = rayfit(F, Phi, ref_th, int(lo * s_), int(hi * s_), 30, 100)
            k0 = 0 if abs(ref[0]) > 1e-30 else 1
            cells = []
            for th in rays:
                if th == ref_th:
                    continue
                c = rayfit(F, Phi, th, int(lo * s_), int(hi * s_), 30, 100)
                d = max(abs(c[j] - ref[j]) / abs(ref[k0]) for j in range(k0, k0 + 6))
                cells.append("%+.2f: %.0e" % (th, float(d)))
            print("   e(%d/%d)%s: c_%d = %s; max_j |c_j(ray) - c_j(1.2)|/|c_%d|: %s  [%.0f s]" %
                  (p, N, "" if N % 2 else (" (+)" if sg > 0 else " (-)"), k0, mp.nstr(ref[k0], 12), k0, "; ".join(cells), time.time() - t))
            sys.stdout.flush()


def part_d():
    print("\n(d) the small-B cases of (a) again with |w| 16 times smaller: N odd on arg w = +-1.5, and e(1/16)")
    for N, p in [(9, 1), (11, 1), (11, 4), (16, 1)]:
        zeta = e(mp.mpf(p) / N)
        base = 6400 if N % 2 else 12800
        ts = [mp.mpf(1) / (base * 2 ** k) for k in range(5)]
        F = lambda w: O_direct(zeta * mp.exp(-w), 30)[0]
        res = growth(F, [-1.5, 1.5] if N % 2 else [0.6, 1.2, 1.5], ts)
        print("   e(%d/%d): %s" % (p, N, "; ".join("%+.1f: B/B_claimed - 1 = %+.1e (a %+.3f)" % (th, float(B / B_pred(N, th) - 1), float(a)) for th, B, a in res)))
        sys.stdout.flush()


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "ab"
    if "a" in which:
        part_a([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 20])
    if "b" in which:
        part_b()
    if "c" in which:
        part_c()
    if "d" in which:
        part_d()
    print("\nrun time %.0f s" % (time.time() - T0))
