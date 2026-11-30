"""Priority 3 (v48 §6, §8): the counts with own layers.

 Own expansions (interpolation at Chebyshev nodes of direct sums; no roots.py, no layers.pkl):
   N = 1: degree 110 on eps in [1/1000, 1/250], 300 digits;  N = 2: dual.primary_fit (degree 80, 250 digits), both exponentials;
   N = 3, 4: degree 60, 200 digits;  N = 5 ... 12: degree 30, 100 digits (closed.fit_class), every class, both exponentials.
 Dual terms (from dual.py, measured in the w-plane): at q = -1 the factor O(-p), p = e^{-pi^2/w}, terms T = 1, 3, 5;
   at q = +-i the factor O(-+i p'), p' = e^{-pi^2/(4w)}, first term.
 Transfer: (1/2 pi i) int w^j e^{E/w + n w} dw = (E/n)^{(j+1)/2} I_{j+1}(2 sqrt(E n)); every Bessel series truncated at its
 smallest term. Exact OE(n) by integer arithmetic.
 Output: remainder before each layer / layer - 1, in the order of the rates, at n = 2000 ... 12001 (the first omitted layer
 is Z_14, rate 0.1439); the order of the rates.
"""
import os
import sys
import time
import pickle
from core5 import *
import closed
import dual

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
CACHE = os.path.join(HERE, "own_layers.pkl")
NMAX = 12002


def fit_N1():
    F = lambda w: O_direct(mp.exp(-w), mp.mp.dps)[0]
    return rayfit(F, lambda: PI ** 2 / 20, 0.0, 1000, 250, 110, 300)


def build():
    lays = pickle.load(open(CACHE, "rb")) if os.path.exists(CACHE) else {}
    def put(key, val):
        lays[key] = [(mp.nstr(mp.re(x), 120), mp.nstr(mp.im(x), 120)) for x in val]
        pickle.dump(lays, open(CACHE, "wb"))
    t = time.time()
    if (1, 0, 1) not in lays:
        put((1, 0, 1), fit_N1()[:80])
        print("   N = 1 fitted [%.0f s]" % (time.time() - t)); sys.stdout.flush()
    for sg in (1, -1):
        if (2, 1, sg) not in lays:
            c1, _ = dual.primary_fit(2, 1, sg)
            put((2, 1, sg), c1[:58])
            print("   N = 2 (%+d) fitted [%.0f s]" % (sg, time.time() - t)); sys.stdout.flush()
    for N in range(3, 13):
        for p in classes(N):
            for sg in ((1,) if N % 2 else (1, -1)):
                if (N, p, sg) in lays:
                    continue
                if N <= 4:
                    c = closed.fit_class(N, p, sg, D=60, dps=200)[:45]
                else:
                    c = closed.fit_class(N, p, sg)[:22]
                put((N, p, sg), c)
                print("   e(%d/%d) (%+d) fitted [%.0f s]" % (p, N, sg, time.time() - t)); sys.stdout.flush()
    return load_dict(lays)


def parse(x):
    if isinstance(x, tuple):
        return mp.mpc(mp.mpf(x[0]), mp.mpf(x[1]))
    s = x.strip("()").replace("j", "")
    k = max(s.rfind(" + "), s.rfind(" - "))
    re_, im_ = s[:k], s[k + 1:].replace(" ", "")
    return mp.mpc(mp.mpf(re_), mp.mpf(im_))


def load_dict(lays):
    with mp.workdps(130):
        return {k: [parse(x) for x in v] for k, v in lays.items()}


def exponent(N, sg):
    if N % 2:
        return PI ** 2 / (20 * N * N)
    return sg * 2 * I * mp.clsin(2, PI / 3) / (N * N)


def bes(E, c, n):
    x = 2 * mp.sqrt(E * n)
    r = mp.sqrt(E / n)
    pw, tot, best = r, mp.mpc(0), None
    for j, cj in enumerate(c):
        term = cj * pw * mp.besseli(j + 1, x)
        pw *= r
        if best is not None and j > 3 and abs(term) > best:
            break
        best = abs(term)
        tot += term
    return tot


def Z(lays, N, n, shift=0, coef=None):
    tot = mp.mpf(0)
    for p in classes(N):
        zeta = e(mp.mpf(p) / N) if N > 1 else mp.mpf(1)
        s = 0
        for sg in ((1,) if N % 2 else (1, -1)):
            c = lays[(N, p, sg)]
            k = coef(zeta) if coef else 1
            s += k * bes(exponent(N, sg) - shift, c, n)
        s *= zeta ** (-n)
        tot += mp.re(s) if N <= 2 else 2 * mp.re(s)
    return tot


def OE_exact(N):
    v = [1] + [0] * (N - 1)
    out = [0] * N
    m = 0
    while m * (m + 1) // 2 < N:
        e_ = m * (m + 1) // 2
        for i in range(N - e_):
            out[i + e_] += v[i]
        m += 1
        st = 2 * m
        for i in range(st, N):
            v[i] += v[i - st]
    return out


def rate(N):
    return float(PI / mp.sqrt(5) / N) if N % 2 else float(2 * mp.sqrt(mp.clsin(2, PI / 3)) / N)


def terms_list(lays, OE):
    Cl = mp.clsin(2, PI / 3)
    out = [(rate(N), "Z_%d" % N, (lambda n, N=N: Z(lays, N, n))) for N in range(1, 13)]
    for T in (1, 3, 5):
        out.append((float(Cl / (2 * PI * mp.sqrt(T))), "D2_%d" % T,
                    (lambda n, T=T: Z(lays, 2, n, shift=T * PI ** 2, coef=lambda z, T=T: OE[T] * (-1) ** T))))
    out.append((float(Cl / (4 * PI)), "D4_1", (lambda n: Z(lays, 4, n, shift=PI ** 2 / 4, coef=lambda z: OE[1] * mp.conj(z)))))
    out.sort(key=lambda t: -t[0])
    return out


if __name__ == "__main__":
    print("own layers:")
    lays = build()
    mp.mp.dps = 130
    OE = OE_exact(NMAX)
    terms = terms_list(lays, OE)
    print("order of the rates: " + ", ".join("%s %.4f" % (nm, r) for r, nm, f in terms))
    print("   (the first omitted term is Z_14 with rate %.4f; Z_13: %.4f)" % (rate(14), rate(13)))
    for n in (2000, 2001, 4000, 4001, 8000, 8001, 12000, 12001):
        t = time.time()
        rem = mp.mpf(OE[n])
        cells = []
        for r, nm, f in terms:
            v = f(n)
            cells.append("%s %s" % (nm, mp.nstr(rem / v - 1, 2)))
            rem -= v
        print("   n = %5d: log10 OE = %.1f; remainder/term - 1 in order: %s; after all: %s (log10 %.2f)  [%.0f s]" %
              (n, float(mp.log10(OE[n])), "; ".join(cells), mp.nstr(rem, 4), float(mp.log10(abs(rem))), time.time() - t))
        sys.stdout.flush()
    print("\nrun time %.0f s" % (time.time() - T0))
