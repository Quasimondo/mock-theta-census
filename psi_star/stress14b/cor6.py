"""Round 14b, block 1: the two halves at roots of unity (v97-v99).

Own code. The lattice sums come from my round 13c (`stress13c/vec13.py`, terms()); F_1, F_3 from (1.1), (1.4)
of BLR as quoted in v101 (H_n with chi_i = [l > i]), with my Gaussian binomials of round 13d (`stress13d/lp.py`).

 a  (P) of v99 exactly: the positive cone sums against q^{Q(a)} F_1(k, l; q) and -q^{Q(a)} F_3(k, l; q),
    k = 1, 2, 3, all l, to q^N (validates F_1, F_3 and the chi convention)
 b  Corollary 6 (k = 2, 3; k = 1 is Theorem 104): Q^{Q(a)} N_a^-(Q) as Q -> zeta, radially and along
    arg(-log(Q/zeta)) = 0.6 (non-tangential), Richardson in s with orders 3, 4, 5, against
    -F_1(k, l; 1/zeta) and +F_3(k, l; 1/zeta); zeta = -1, i, e(1/3), e(1/5), e(2/7)
 c  Theorem 104 (k = 1) at x0 = 0, 1/2, 1/3, 2/5, -3/7, 5/8 from below (N^-) and from above (N^+)
 d  Lemma P76: radial limits of G(-q^j; q), j = 0, 1, at ten roots of unity against the finite sums
"""
import sys, os, time
from fractions import Fraction as Fr
import numpy as np
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress13c"))
sys.path.insert(0, os.path.join(HERE, "..", "stress13d"))
from vec13 import terms          # noqa: E402  (own code, round 13c)
from lp import L, gb, poch, ONE, ZERO   # noqa: E402  (own code, round 13d)

T0 = time.time()


def chis(k, l):
    return [1 if l > i else 0 for i in range(1, k)]


def H(k, l, b, n):
    """H_n(k, l; b; q) as a Laurent polynomial (BLR (1.1) as quoted in v101)."""
    chi = chis(k, l)
    tot = ZERO

    def rec(i, prev, ns):
        nonlocal tot
        if i == k - 1:
            chain = ns + [n]
            term = ONE
            csum = 0
            for j in range(1, k):
                nj = chain[j - 1]
                csum += 2 * nj + chi[j - 1]
                ci = csum - b * j
                d = chain[j] - nj
                g = gb(d + ci, d) if d + ci >= 0 and d >= 0 else (ONE if d == 0 else ZERO)
                term = term * g.shift(nj * nj + (1 - b) * nj)
            tot = tot + term
            return
        for v in range(prev, n + 1):
            rec(i + 1, v, ns + [v])

    rec(0, 0, [])
    return tot


def F_series(j, k, l, N):
    """F_1 (j = 1) or F_3 (j = 3) as a dict power -> int, to q^N."""
    out = {}
    n = 0 if j == 1 else 1
    while True:
        lead = n * (n + 1) // 2
        if lead > N + 5:
            break
        if j == 1:
            t = (poch(n) * H(k, l, 0, n)).shift(lead)
        else:
            t = (poch(n - 1) * H(k, l, 1, n)).shift(lead)
        if n % 2:
            t = -t
        e, c = t.coeffs()
        for kk, a in enumerate(c):
            if e + kk <= N and a:
                out[e + kk] = out.get(e + kk, 0) + a
        n += 1
    return {kk: v for kk, v in out.items() if v}


def F_at(j, k, l, z):
    """F_1 or F_3 at a root of unity z (finite sum), mpmath complex."""
    order = None
    for m in range(1, 200):
        if abs(z ** m - 1) < 1e-20:
            order = m
            break
    tot = mp.mpc(0)
    nmax = order if j == 1 else order + 1
    for n in range(0, nmax + 1):
        if j == 3 and n == 0:
            continue
        pz = mp.mpf(1)
        for i in range(1, (n if j == 1 else n - 1) + 1):
            pz *= 1 - z ** i
        h = H(k, l, 0 if j == 1 else 1, n)
        e, c = h.coeffs()
        hv = sum(a * z ** (e + kk) for kk, a in enumerate(c))
        tot += (-1) ** n * z ** (n * (n + 1) // 2) * pz * hv
    return tot


def comp_of(j, k, l):
    return (2 * k + 1, 2 * k - 2 * l + 1) if j == 1 else (1, 2 * k - 2 * l + 1)


def Qa(k, al, be):
    return Fr(al * al, 8 * (2 * k + 3)) - Fr(be * be, 8 * (2 * k + 1))


def block_a(N=120):
    print(f"== 14b.1a (P) of v99 exactly to q^{N} ==")
    ok = True
    for k in (1, 2, 3):
        for l in range(1, k + 1):
            for j in (1, 3):
                al, be = comp_of(j, k, l)
                qa = Qa(k, al, be)
                T = terms(k, al, be, N + 2)
                pos = {}
                for Q, c in T:
                    if Q > 0:
                        e = Q - qa
                        assert e.denominator == 1
                        pos[int(e)] = pos.get(int(e), 0) + c
                F = F_series(j, k, l, N)
                sgn = 1 if j == 1 else -1
                diff = [kk for kk in range(0, N + 1) if pos.get(kk, 0) != sgn * F.get(kk, 0)]
                ok &= not diff
                print(f"  k={k} l={l} F_{j}: (alpha,beta)=({al},{be}) Q(a)={qa}: agree to q^{N}: {not diff}"
                      f"  F starts {[F.get(i, 0) for i in range(8)]}")
    return ok


def lattice_np(k, al, be, qmax, sign):
    """fast own enumeration (numpy, exact int64): exponents |Q(r)| - (-Q(a)) ... returns (ex, co) for the
    lattice points with sign(Q) = sign and |Q| <= qmax, ex = Q(a) - Q (sign -1) or Q - Q(a) (sign +1)."""
    p, pp = 2 * k + 3, 2 * k + 1
    D = 8 * p * pp
    Xmax = int(2 * p * qmax ** 0.5) + 2 * p
    Ymax = int(2 * (p * pp * qmax) ** 0.5) + 2 * pp + 2 * int(p * qmax ** 0.5)
    nus = np.arange(-(Ymax // (2 * pp)) - 2, Ymax // (2 * pp) + 3, dtype=np.int64)
    Y = 2 * pp * nus + be
    qa8 = pp * al * al - p * be * be          # D * Q(a)
    acc = {}
    for n in range(-(Xmax // (2 * p)) - 2, Xmax // (2 * p) + 3):
        X = 2 * p * n + al
        Q8 = pp * X * X - p * Y * Y            # D * Q
        sgnn = np.where((n + nus) % 2 == 0, 1.0, -1.0)
        w = np.where(pp * abs(X) > p * np.abs(Y), 1.0, np.where(abs(X) < np.abs(Y), 1.0, np.where(abs(X) == np.abs(Y), 0.5, 0.0)))
        m = (w != 0) & (Q8 != 0) & (np.abs(Q8) <= qmax * D) & (np.sign(Q8) == sign)
        if not m.any():
            continue
        e = (sign * (Q8[m] - qa8)) // D
        assert np.all((sign * (Q8[m] - qa8)) % D == 0)
        for ee, cc in zip(e.tolist(), (w[m] * sgnn[m]).tolist()):
            acc[ee] = acc.get(ee, 0.0) + cc
    ks = np.array(sorted(acc), dtype=float)
    return ks, np.array([acc[int(x)] for x in ks])


def lattice_minus(k, al, be, qmax):
    qa = Qa(k, al, be)
    ex, co = [], []
    for Q, c in terms(k, al, be, qmax):
        if Q < 0:
            e = qa - Q
            assert e.denominator == 1
            ex.append(int(e)); co.append(float(c))
    return np.array(ex, dtype=float), np.array(co)


def lattice_plus(k, al, be, qmax):
    qa = Qa(k, al, be)
    ex, co = [], []
    for Q, c in terms(k, al, be, qmax):
        if Q > 0:
            ex.append(int(Q - qa)); co.append(float(c))
    return np.array(ex, dtype=float), np.array(co)


def richardson(vals, ss):
    """returns the extrapolations to s = 0 of orders 5, 6, 7 (Neville through the last o+1 points)."""
    res = []
    for o in (5, 6, 7):
        xs = np.array(ss[-(o + 1):]); ys = np.array(vals[-(o + 1):])
        # Neville at s = 0
        P = list(ys)
        X = list(xs)
        n = len(P)
        for m in range(1, n):
            for i in range(n - m):
                P[i] = (X[i + m] * P[i] - X[i] * P[i + 1]) / (X[i + m] - X[i])
        res.append(P[0])
    return res


S0, RAT, NJ = 0.002, 1.3, 8
SMIN = S0 / RAT ** (NJ - 1)
QMAX = 45 / (SMIN * np.cos(0.6)) + 50
QMAX7 = 45 / (0.03 / 49 / RAT ** (NJ - 1) * np.cos(0.6)) + 50
QMAX8 = 45 / (0.03 / 64 / RAT ** (NJ - 1) * np.cos(0.6)) + 50   # enough for denominators <= 8


def s0_for(x0):
    N = Fr(x0).limit_denominator(1000).denominator
    return min(S0, 0.03 / N ** 2)


def limit(ex, co, x0, phi, s0=None, J=NJ, sign=-1):
    """lim of sum co * z^ex as z -> e(sign * x0) along z = e(sign*x0) exp(-s e^{i phi}), s = s0/1.3^j."""
    if s0 is None:
        s0 = s0_for(x0)
    ss, vals = [], []
    for jj in range(J):
        s = s0 / RAT ** jj
        lz = sign * 2j * np.pi * x0 - s * np.exp(1j * phi)
        vals.append(np.sum(co * np.exp(ex * lz)))
        ss.append(s)
    r = richardson(vals, ss)
    return r[-1], max(abs(r[0] - r[2]), abs(r[1] - r[2]))


ROOTS = [(Fr(1, 2), "-1"), (Fr(1, 4), "i"), (Fr(1, 3), "e(1/3)"), (Fr(1, 5), "e(1/5)"), (Fr(2, 7), "e(2/7)")]


def block_b():
    print("== 14b.1b Corollary 6: Q^{Q(a)} N_a^-(Q) -> -F_1(1/zeta), +F_3(1/zeta); k = 2, 3 (k = 1 in c) ==")
    print("   s = s0/1.3^j, j = 0..7, s0 = 0.03/(N^2 (2k+1)) for a root of order N; Richardson orders 5-7")
    ok = True
    worst = {0.0: 0, 0.6: 0}
    for k in (2, 3):
        qmax = 45 / (0.03 / (49 * (2 * k + 1)) / RAT ** (NJ - 1) * np.cos(0.6)) + 50
        for l in range(1, k + 1):
            for j in (1, 3):
                al, be = comp_of(j, k, l)
                ex, co = lattice_np(k, al, be, qmax, -1)
                line = []
                for x0, name in ROOTS:
                    N = x0.denominator
                    zinv = mp.exp(-2j * mp.pi * mp.mpf(x0.numerator) / x0.denominator)
                    target = complex((-1 if j == 1 else 1) * F_at(j, k, l, zinv))
                    errs = []
                    for phi in (0.0, 0.6):
                        v, spread = limit(ex, co, float(x0), phi, s0=0.03 / (N * N * (2 * k + 1)), sign=+1)
                        err = abs(v - target)
                        worst[phi] = max(worst[phi], err / max(abs(target), 1))
                        ok &= err < 1e-6 * max(abs(target), 1)
                        errs.append((err, spread))
                    line.append(f"{name}: |F|={abs(target):.3g} err {errs[0][0]:.0e}/{errs[1][0]:.0e}")
                print(f"  k={k} l={l} F_{j} ({al},{be}): " + "; ".join(line) + f" [{time.time() - T0:.0f}s]")
    print(f"  max relative error: radial {worst[0.0]:.1e}, non-tangential (phi = 0.6) {worst[0.6]:.1e}")
    return ok


def block_c():
    print("== 14b.1c Theorem 104 (k = 1): limits from below (N^-) and from above (N^+) ==")
    ok = True
    qmax = QMAX
    k, l = 1, 1
    for j in (1, 3):
        al, be = comp_of(j, k, l)
        exm, com = lattice_np(k, al, be, QMAX8, -1)
        exp_, cop = lattice_np(k, al, be, QMAX8, +1)
        qa = Qa(k, al, be)
        rows = []
        for x0 in (Fr(0), Fr(1, 2), Fr(1, 3), Fr(2, 5), Fr(-3, 7), Fr(5, 8)):
            # from below: Q = e(x0) e^{-s}, limit -F_j(1/zeta) (sign as in Cor. 6)
            zinv = mp.exp(-2j * mp.pi * mp.mpf(x0.numerator) / x0.denominator)
            tm = complex((-1 if j == 1 else 1) * F_at(j, k, l, zinv))
            LM = [limit(exm, com, float(x0), phi, sign=+1) for phi in (0.0, 0.6)]
            vm = max(abs(v - tm) for v, _ in LM)
            sm = max(sp for _, sp in LM)
            # from above: q = e(-x0)... the positive half q^{-Q(a)} N^+(q) = +-F_j(q) -> +-F_j(zeta') at zeta' = 1/zeta
            tp = complex((1 if j == 1 else -1) * F_at(j, k, l, zinv))
            LP = [limit(exp_, cop, float(x0), phi, sign=-1) for phi in (0.0, 0.6)]
            vp = max(abs(v - tp) for v, _ in LP)
            sp_ = max(sp for _, sp in LP)
            rows.append(f"x0={x0}: below {vm:.0e} (spr {sm:.0e}), above {vp:.0e} (spr {sp_:.0e})")
            ok &= vm < max(10 * sm, 1e-9) and vp < max(10 * sp_, 1e-9)
        print(f"  F_{j}: " + "; ".join(rows))
    return ok


def block_d():
    print("== 14b.1d Lemma P76: radial limits of G(-q^j; q) at ten roots of unity ==")
    ok = True
    worst = 0
    rows = []
    for x0 in (Fr(0), Fr(1, 2), Fr(1, 3), Fr(2, 3), Fr(1, 4), Fr(1, 5), Fr(3, 5), Fr(1, 6), Fr(2, 7), Fr(3, 8)):
        xi = np.exp(2j * np.pi * float(x0))
        for jj in (0, 1):
            # finite sum G(-xi^j; xi) = sum_{n < order} (-xi^j)^n xi^{n(n+1)/2} (xi; xi)_n
            order = x0.denominator
            fin = 0
            pz = 1
            for n in range(order):
                if n:
                    pz *= 1 - xi ** n
                fin += (-xi ** jj) ** n * xi ** (n * (n + 1) // 2) * pz
            ss, vals = [], []
            for J in range(NJ):
                s = S0 / RAT ** J
                q = xi * np.exp(-s)
                tot = 0; pz = 1; n = 0
                while True:
                    if n:
                        pz *= 1 - q ** n
                    term = (-q ** jj) ** n * q ** (n * (n + 1) // 2) * pz
                    tot += term
                    if n > 20 and abs(q) ** (n * (n + 1) / 2) < 1e-20:
                        break
                    n += 1
                vals.append(tot); ss.append(s)
            r = richardson(vals, ss)
            err = abs(r[-1] - fin)
            spread = max(abs(r[0] - r[2]), abs(r[1] - r[2]))
            worst = max(worst, err)
            rows.append(f"{x0}/j={jj}: {err:.0e} (spread {spread:.0e})")
            ok &= err < max(10 * spread, 1e-9)
    print("  |limit - finite sum| (Richardson orders 5-7; spread over the orders): " + "; ".join(rows))
    print(f"  max error {worst:.1e}; every error within 10 x its spread: {ok}")
    return ok


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "abcd"
    r = {}
    mp.mp.dps = 30
    if "a" in which: r["a"] = block_a()
    if "d" in which: r["d"] = block_d()
    if "c" in which: r["c"] = block_c()
    if "b" in which: r["b"] = block_b()
    print("14b.1 results:", r, f"({time.time() - T0:.0f}s)")
