"""Round 24c, Priority 2: the zeros of the amplitude and the numerical observations.
- v234 Observation M97 (a): unit-circle roots of T_m(x; zeta)/x for odd m <= 45 (mpmath polyroots at 50 and 90 digits),
  and A(h/m; 1/x) there (|w| < 1); every zero must be z = 1 (5 | m, h = +-2) or z = zeta (5 | m, h = +-1) (v246 Thms 267, 268).
- v231 Observation M96 (a): |A(h/m; 1)| for odd m <= 45; (b): c1(alpha) at m = 1.
- v237 Observation M99 (a): S'_{m-1}(1; zeta) != 0 for odd 5 | m <= 85, h = +-1 mod 5; the 5-adic valuation of its norm."""
import time, math
import mpmath as mp
from zfam import *

T0 = time.time()
pr = lambda s: print(s, flush=True)


def Tpoly(m, zeta):
    """coefficients (low to high) of T_m(x; zeta) from P_k = P_{k-1} + x zeta^{k-1} P_{k-2}, (T_{-1}, T_0) = (1, 0)"""
    Tm1, T = [mp.mpc(1)], [mp.mpc(0)]
    for k in range(1, m + 1):
        c = zeta ** (k - 1)
        new = T + [mp.mpc(0)] * (len(Tm1) + 1 - len(T))
        for i, v in enumerate(Tm1):
            new[i + 1] += c * v
        T, Tm1 = new, T
    while abs(T[-1]) == 0:
        T.pop()
    return T


def amp_at(h, m, z):
    al = alpha_of(m, mp.log(z).imag / (2 * mp.pi))
    w, X, _ = saddle(al)
    y = mp.exp(-X / m)
    return amp(h, m, z, y), abs(w)


pr("== 24c.2 the zeros of A on |z| = 1 (Observation M97 (a)), odd m <= 45 ==")
found = []; nroots = 0; ncirc = 0
for m in range(3, 46, 2):
    for h in range(1, m):
        if math.gcd(h, m) != 1:
            continue
        circ = []
        for dps in (50, 90):
            mp.mp.dps = dps
            zeta = e(mp.mpf(h) / m)
            T = Tpoly(m, zeta)
            P = T[1:]                       # T_m(x)/x, low to high
            roots = mp.polyroots(P[::-1], maxsteps=500, extraprec=2 * dps)
            circ.append(sorted([r for r in roots if abs(abs(r) - 1) < mp.mpf(10) ** (-dps // 2)], key=lambda r: float(mp.arg(r))))
            if dps == 50:
                nroots += len(roots)
        if len(circ[0]) != len(circ[1]):
            pr("  m = %d h = %d: the unit-circle roots differ between 50 and 90 digits" % (m, h))
        mp.mp.dps = 50
        for x in circ[1]:
            ncirc += 1
            z = 1 / mp.mpc(x)
            A, aw = amp_at(h, m, z)
            if abs(A) < mp.mpf(10) ** (-20) and aw < 1 - mp.mpf(10) ** (-20):
                zeta = e(mp.mpf(h) / m)
                kind = "z = 1" if abs(z - 1) < 1e-30 else ("z = zeta" if abs(z - zeta) < 1e-30 else "OTHER")
                found.append((m, h, kind))
            elif aw >= 1 - mp.mpf(10) ** (-20):
                found.append((m, h, "|w| = 1 (z^m = %s)" % mp.nstr(z ** m, 5)))
exp_set = set()
for m in range(5, 46, 10 if False else 2):
    if m % 5:
        continue
    for h in range(1, m):
        if math.gcd(h, m) == 1:
            exp_set.add((m, h, "z = 1" if h % 5 in (2, 3) else "z = zeta"))
got = set(f for f in found if f[2] in ("z = 1", "z = zeta"))
others = [f for f in found if f[2] not in ("z = 1", "z = zeta")]
pr("  roots of T_m/x: %d; on the unit circle (agreeing at 50 and 90 digits): %d" % (nroots, ncirc))
pr("  zeros of A with |w| < 1 found: %d; expected (z = 1 for 5 | m, h = +-2; z = zeta for h = +-1): %d; equal sets: %s; others: %s" % (
    len(got), len(exp_set), got == exp_set, others))

pr("-- Observation M96 (a): |A(h/m; 1)| (y = phi^{-1/m}) for odd m <= 45 --")
mp.mp.dps = 50
phi = (1 + mp.sqrt(5)) / 2
zero = []; mn = (9, None)
for m in range(1, 46, 2):
    y = phi ** (-mp.mpf(1) / m)
    for h in range(0 if m == 1 else 1, m if m > 1 else 1):
        if math.gcd(h, m) != 1:
            continue
        A = abs(amp(h, m, mp.mpc(1), y))
        if A < mp.mpf(10) ** (-30):
            zero.append((m, h))
        elif A < mn[0]:
            mn = (A, (m, h))
fam = [(m, h) for m in range(5, 46, 2) if m % 5 == 0 for h in range(1, m) if math.gcd(h, m) == 1 and h % 5 in (2, 3)]
pr("  |A(h/m; 1)| < 1e-30 at %d fractions; = the family 5 | m, h = +-2 (%d fractions): %s; smallest other |A| = %s at %s (text: 0.852 at 1/3)" % (
    len(zero), len(fam), sorted(zero) == sorted(fam), mp.nstr(mn[0], 6), mn[1]))
mp.mp.dps = 90
pr("  the same at 90 digits: max |A| over the family = %.1e" % max(abs(amp(h, m, mp.mpc(1), phi ** (-mp.mpf(1) / m))) for m, h in fam))

pr("-- Observation M96 (b): c1(alpha) = lim ((F - O1)/L - 1)/t at m = 1, Richardson in t --")
mp.mp.dps = 40
for a in ("0", "0.05", "0.09", "0.1"):
    vals = []
    ts = [mp.mpf("0.004") / 2 ** k for k in range(4)]
    for t in ts:
        mp.mp.dps = int(30 + (mp.pi ** 2 / 60 / t) / 2.3 * 1.3)
        z = e(a); q = mp.exp(-t)
        F, _ = Fser(z, q, mp.mp.dps - 10)
        info = lead(0, 1, a, t)
        O1 = Fm(z, mp.mpc(1), 1) / (1 - 2 * z)
        vals.append(((F - O1) / info["L"] - 1) / t)
        mp.mp.dps = 40
    r1 = [2 * vals[i + 1] - vals[i] for i in range(3)]
    r2 = [(4 * r1[i + 1] - r1[i]) / 3 for i in range(2)]
    pr("  alpha = %-4s: ((F - O1)/L - 1)/t at t = 0.004/2^k: %s; Richardson: %s, %s (text c1 = 0.1834, 0.1835, 0.1838, 0.1839)" % (
        a, ", ".join(mp.nstr(v, 7) for v in vals), mp.nstr(r2[0], 8), mp.nstr(r2[1], 8)))
pr("  11/60 = %s" % mp.nstr(mp.mpf(11) / 60, 8))

pr("-- Observation M99 (a): S'_{m-1}(1; zeta) for odd 5 | m <= 85, h = +-1 mod 5 --")
mp.mp.dps = 60
cnt = 0; mnS = (9, None); vals_norm = {}
for m in range(5, 86, 10):
    for h in range(1, m):
        if math.gcd(h, m) != 1 or h % 5 not in (1, 4):
            continue
        zeta = e(mp.mpf(h) / m)
        # (S, S') at x = 1: S_k = S_{k-1} + x zeta^{k-1} S_{k-2}
        Sm1, S, dSm1, dS = mp.mpc(0), mp.mpc(1), mp.mpc(0), mp.mpc(0)
        for k in range(1, m):
            c = zeta ** (k - 1)
            S, Sm1, dS, dSm1 = S + c * Sm1, S, dS + c * Sm1 + c * dSm1, dS
        cnt += 1
        if abs(dS) < mnS[0]:
            mnS = (abs(dS), (m, h))
        if abs(S) > 1e-30:
            pr("  m = %d h = %d: S_{m-1}(1; zeta) = %s is not 0" % (m, h, mp.nstr(S, 5)))
pr("  %d fractions; all S' != 0; smallest |S'| = %s at %s (text: 136 fractions, 2 sin(pi/5) = 1.175570505 at 1/5, 4/5)" % (cnt, mp.nstr(mnS[0], 10), mnS[1]))
# norm over all primitive zeta (the element S'_{m-1}(1; zeta) of Z[zeta]); its 5-adic valuation against phi(r) v
mp.mp.dps = 400
for m in (5, 15, 25, 35, 45, 55, 75):
    prod = mp.mpc(1)
    for h in range(1, m):
        if math.gcd(h, m) != 1:
            continue
        zeta = e(mp.mpf(h) / m)
        Sm1, S, dSm1, dS = mp.mpc(0), mp.mpc(1), mp.mpc(0), mp.mpc(0)
        for k in range(1, m):
            c = zeta ** (k - 1)
            S, Sm1, dS, dSm1 = S + c * Sm1, S, dS + c * Sm1 + c * dSm1, dS
        prod *= dS
    N = int(mp.nint(mp.re(prod)))
    err = abs(prod - N)
    v = 0; NN = abs(N)
    while NN and NN % 5 == 0:
        NN //= 5; v += 1
    r = m
    while r % 5 == 0:
        r //= 5
    phir = sum(1 for k in range(1, r + 1) if math.gcd(k, r) == 1)
    pr("  m = %d: norm of S'_{m-1}(1; zeta) = %s (rounding error %.1e), v_5 = %d; phi(r) = %d, so v_5/phi(r) = %s (text: 1 for 5 || m, 9 for 25 || m)" % (
        m, mp.nstr(mp.mpf(N), 12), float(err), v, phir, mp.nstr(mp.mpf(v) / phir, 4)))
pr("  [%.0f s]" % (time.time() - T0))
