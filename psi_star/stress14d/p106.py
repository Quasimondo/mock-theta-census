"""Round 14d, block 1: Lemma P106 (v130), the Euler-Maclaurin expansion of log(-P e^u; P^2)_inf,
P = e^{-eps}, with a remainder bound uniform in u.

Own code. beta_n = B_n(1/2) 2^{n-1}/n! (from the proof: Euler-Maclaurin with offset 1/2, h = 2 eps).
 a  M_N = int |(d/dv)^N log(1 + e^v)| dv for N = 2, 4, 6 (v130: 1, 0.3849, 0.5870)
 b  max over a grid u in [-80, 80] (step 0.05, plus the points 0, +-1e-3, +-200) of |r_N(u, eps)| / bound,
    eps = 0.5, 0.1, 0.02, N = 2, 4, 6; the bound must not be exceeded anywhere; where the maximum sits
"""
import time
import mpmath as mp

mp.mp.dps = 40
T0 = time.time()


def logprod(u, eps):
    """log prod_{k>=0} (1 + e^{u - (2k+1) eps}) summed directly."""
    s = mp.mpf(0)
    k = 0
    while True:
        a = u - (2 * k + 1) * eps
        t = mp.log1p(mp.exp(a)) if a < 30 else a + mp.log1p(mp.exp(-a))
        s += t
        if a < -100:
            break
        k += 1
    return s


def beta(n):
    return mp.bernpoly(n, mp.mpf(1) / 2) * mp.mpf(2) ** (n - 1) / mp.factorial(n)


def expansion(u, eps, N):
    z = -mp.exp(u)
    v = -mp.polylog(2, z) / (2 * eps)
    for n in range(2, N + 1, 2):
        v -= beta(n) * eps ** (n - 1) * mp.polylog(2 - n, z)
    return v


def MN(N):
    f = lambda v: abs(mp.diff(lambda w: mp.log1p(mp.exp(w)), v, N))
    return mp.quad(f, [-60, -10, -3, 0, 3, 10, 60])


def main():
    print("== 14d.1a M_N ==")
    M = {N: MN(N) for N in (2, 4, 6)}
    print("  M_2, M_4, M_6 =", ", ".join(mp.nstr(M[N], 6) for N in (2, 4, 6)), "(v130: 1, 0.3849, 0.5870)")
    print("== 14d.1b remainder against the bound on a grid over the real line ==")
    ok = True
    us = [mp.mpf(k) / 20 for k in range(-1600, 1601, 7)] + [mp.mpf(0), mp.mpf("1e-3"), mp.mpf("-1e-3"), mp.mpf(200), mp.mpf(-200)]
    mp.mp.dps = 30
    for eps in (mp.mpf("0.5"), mp.mpf("0.1"), mp.mpf("0.02")):
        LP = {u: logprod(u, eps) for u in us}
        for N in (2, 4, 6):
            bound = (2 * eps) ** (N - 1) / mp.factorial(N) * abs(mp.bernoulli(N)) * M[N]
            worst = mp.mpf(0); uw = None
            for u in us:
                r = LP[u] - expansion(u, eps, N)
                q = abs(r) / bound
                if q > worst:
                    worst, uw = q, u
            ok &= worst <= 1
            print(f"  eps={mp.nstr(eps, 2)} N={N}: bound {mp.nstr(bound, 3)}, max |r_N|/bound = {mp.nstr(worst, 3)} at u = {mp.nstr(uw, 4)}  [{time.time() - T0:.0f}s]")
    print("14d.1 results:", ok)


if __name__ == "__main__":
    main()
