"""Priority 3: addenda v27-v29.

 (a) v27: the elementary facts behind Theorem 15' (|Pi| in closed form, |W||1+W| = 1, the ranges of |W| and
     |(1+2W)/(1+W)|^{1/2}, X T_dec and X T_J at a = 0.001, X = 800);
 (b) v28 Proposition N (N1)-(N5) as exact (Laurent) power series to q^400;
 (c) v28 Theorem 19: the growth exponent of psi1*, psi0*, f1*, f0* on rays arg x = eps, from the series at
     |x| down to 0.004, against lambda_1(eps), lambda_2(eps), also beyond the proved ranges (eps <= 10, 2.5 deg);
 (d) v29: the two Casoratian identities and Rogers' false theta identity as exact series (q^400); the
     reduction f1 psi0 - f0 psi1 = (f1 B0 - f0 B1)/2 and the product form of B_j (exponents of the product);
     the dual Casoratian: W equation, K(a) + K(a+1) = -I(a/b), K = sum_j (-1)^j I((a-j)/b),
     J(a/b) + J((a+1)/b) = I(a/b), Theorem Z F = i P e^{-pi i a} (J + K), numerically.
Run:  python3 p3.py [parts]
"""
import os
import sys
import time
from fractions import Fraction as Fr
import mpmath as mp
import core3 as c

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "stress2"))
T0 = time.time()
I = mp.mpc(0, 1)


def sg(n):
    """(-1)^n as an int (also for negative n)"""
    return -1 if n % 2 else 1


def part_a():
    import numpy as np
    import common2 as c2
    print("(a) v27, Theorem 15': elementary facts")
    from math import pi
    w = 0
    rngW = [10, 0]
    rngR = [10, 0]
    for a in np.linspace(0.0005, 0.9995, 2000):
        W = c2.W_grow(a)
        w = max(w, abs(abs(W) * abs(1 + W) - 1))
        rngW = [min(rngW[0], abs(W)), max(rngW[1], abs(W))]
        r = abs((1 + 2 * W) / (1 + W)) ** 0.5
        rngR = [min(rngR[0], r), max(rngR[1], r)]
    print("   2000 a in (0, 1): max ||W||1+W| - 1| = %.1e; |W| in [%.4f, %.4f] (claim [0.618, 1.618]);"
          " |(1+2W)/(1+W)|^{1/2} in [%.4f, %.4f] (claim [1.17, 1.91])" % (w, rngW[0], rngW[1], rngR[0], rngR[1]))
    mp.mp.dps = 30
    worst = 0
    for a in (0.001, 0.1, 0.3, 0.5, 0.8, 0.999):
        for X in (10, 100, 800, 6400):
            W = mp.mpc(c2.W_grow(a))
            W = mp.findroot(lambda u: u * u + u - mp.exp(-2 * mp.pi * I * a), W)
            w0 = mp.log(W)
            t = -2 * mp.pi * I / X
            li = mp.polylog(2, -mp.exp(w0))
            Vw = -w0 ** 2 / 2 - 2 * mp.pi * I * (a - 1) * w0 + li
            Pi = (1 + W) * mp.sqrt(W) * mp.sqrt(mp.pi / (t * (1 + 2 * W))) * mp.exp((Vw + mp.pi ** 2 / 12) / t)
            Vol = -mp.im(Vw)
            kap = X * Vol / (2 * mp.pi)
            cf = mp.sqrt(mp.mpf(X) / 2) * mp.sqrt(abs((1 + W) / (1 + 2 * W))) * mp.exp(kap)
            worst = max(worst, abs(abs(Pi) / cf - 1))
    print("   |Pi| against (X/2)^{1/2} |(1+W)/(1+2W)|^{1/2} e^kappa, 24 pairs (a, X), kappa = X Vol/2 pi with Vol = -Im V(w0): %.1e"
          % float(worst))
    a, X = 0.001, 800
    W = mp.findroot(lambda u: u * u + u - mp.exp(-2 * mp.pi * I * a), mp.mpc(c2.W_grow(a)))
    kap = X * c2.vol(a) / (2 * pi)
    Tdec = abs(W) * mp.exp(-2 * kap)
    TJ = mp.exp(-kap) * mp.sqrt(abs((1 + 2 * W) / (1 + W))) / (2 * mp.sqrt(X) * mp.sin(mp.pi * a))
    print("   a = 0.001, X = 800: kappa = %.3f (claim 0.385), X T_dec = %.1f (599.4), X T_J = %.0f (5827)" %
          (kap, float(X * Tdec), float(X * TJ)))


# ------------------------------------------------------------------ exact Laurent series helpers
class LS:
    """Laurent series sum_{e >= lo} c_e q^e truncated at q^N (dict)."""
    N = 400

    def __init__(self, d=None):
        self.d = {k: v for k, v in (d or {}).items() if v != 0 and k < LS.N}

    @staticmethod
    def mono(e, cf=1):
        return LS({e: cf})

    def __add__(self, o):
        d = dict(self.d)
        for k, v in o.d.items():
            d[k] = d.get(k, 0) + v
        return LS(d)

    def __sub__(self, o):
        return self + o * (-1)

    def __mul__(self, o):
        if not isinstance(o, LS):
            return LS({k: v * o for k, v in self.d.items()})
        if not self.d or not o.d:
            return LS()
        lo = min(o.d)
        d = {}
        for k, v in self.d.items():
            if k + lo >= LS.N:
                continue
            for k2, v2 in o.d.items():
                e = k + k2
                if e < LS.N:
                    d[e] = d.get(e, 0) + v * v2
        return LS(d)

    __rmul__ = __mul__

    def inv(self):
        lo = min(self.d)
        a0 = self.d[lo]
        # 1/(q^lo (a0 + ...)) = q^-lo * series
        b = {}
        Nn = LS.N - min(0, -lo) + abs(lo) + 2
        sh = {k - lo: v for k, v in self.d.items()}
        b[0] = Fr(1) / a0 if not isinstance(a0, int) or a0 not in (1, -1) else a0
        for n in range(1, Nn):
            s = 0
            for k, v in sh.items():
                if 0 < k <= n and (n - k) in b:
                    s += v * b[n - k]
            if s:
                b[n] = -s * b[0]
        return LS({k - lo: v for k, v in b.items()})

    def eq(self, o, upto=None):
        upto = upto or LS.N - 1
        keys = set(self.d) | set(o.d)
        return all(self.d.get(k, 0) == o.d.get(k, 0) for k in keys if k < upto)


def divfac(A, e, sign):
    """A / (1 + sign q^e) for e >= 1 (strided recurrence)."""
    if not A.d:
        return A
    lo = min(A.d)
    v = {}
    for k in range(lo, LS.N):
        val = A.d.get(k, 0) - sign * v.get(k - e, 0)
        if val:
            v[k] = val
    return LS(v)


def ipoch_list(e0, step, nmax, sign):
    """[1/prod_{j<n}(1 + sign q^{e0 + step j}) for n = 0..nmax]"""
    out = [LS.mono(0)]
    for n in range(1, nmax + 1):
        e = e0 + step * (n - 1)
        out.append(divfac(out[-1], e, sign) if e < LS.N else out[-1])
    return out


def poch(e0, step, n, sign):
    """prod_{j<n} (1 + sign q^{e0 + step j}); n may be infinite (None)."""
    out = LS.mono(0)
    j = 0
    while n is None or j < n:
        e = e0 + step * j
        if e >= LS.N:
            break
        out = out * LS({0: 1, e: sign})
        j += 1
    return out


def part_b():
    print("\n(b) v28 Proposition N, exact to q^%d" % (LS.N - 1))
    t = time.time()
    M = poch(1, 1, None, 1)
    th4 = poch(1, 1, None, -1) * ipoch_list(1, 1, 400, 1)[-1]
    qq = ipoch_list(1, 1, 120, -1)                                 # 1/(q;q)_k
    mq = [poch(1, 1, k, 1) for k in range(0, 40)]                 # (-q;q)_k
    imq = ipoch_list(1, 1, 40, 1)
    S = lambda f, rng: sum((f(n) for n in rng), LS())
    f1s = S(lambda n: LS.mono(n * n + n, sg(n)) * imq[n], range(0, 20))
    f0s = S(lambda n: LS.mono(n * n, sg(n)) * imq[n], range(0, 21))
    psi1s = S(lambda n: LS.mono(n * (n + 1) // 2, sg(n)) * mq[n], range(0, 29))
    psi0s = S(lambda n: LS.mono((n + 1) * (n + 2) // 2, sg(n)) * mq[n], range(0, 28))
    R1 = S(lambda n: LS.mono(n * n + n, sg(n)) * qq[n], range(0, 20))
    R0 = S(lambda n: LS.mono(n * n, sg(n)) * qq[n], range(0, 21))
    Q1 = lambda n, k: n * n + n + n * k + k * (k + 1) // 2
    Q0 = lambda n, k: n * n + n * k + k * (k + 1) // 2

    def dsum(Q, sgn, kpar=None, nrange=range(0, 25), krange=range(0, 60)):
        out = LS()
        for n in nrange:
            for k in krange:
                if kpar is not None and k % 2 != kpar:
                    continue
                e = Q(n, k)
                if e >= LS.N:
                    continue
                out = out + LS.mono(e, sgn(n, k)) * qq[k]
        return out
    N1a = (M * f1s).eq(dsum(Q1, lambda n, k: sg(n)))
    N1b = (M * f0s).eq(dsum(Q0, lambda n, k: sg(n)))
    N2a = (M * th4 * R1).eq(dsum(Q1, lambda n, k: sg(n + k)))
    N2b = (M * th4 * R0).eq(dsum(Q0, lambda n, k: sg(n + k)))
    N3a = (M * psi1s).eq(dsum(Q1, lambda n, k: sg(n), kpar=0))
    N3b = (M * psi0s).eq(dsum(Q0, lambda n, k: sg(n), kpar=1))
    N3b_neg = (M * psi0s).eq(dsum(Q0, lambda n, k: -sg(n), kpar=1))
    # (N4): n over Z
    Zs1 = dsum(Q1, lambda n, k: sg(n), nrange=range(-60, 25), krange=range(0, 120))
    Zs0 = dsum(Q0, lambda n, k: sg(n), nrange=range(-60, 25), krange=range(0, 120))
    r1 = S(lambda m: LS.mono(m * m + m, sg(m)) * qq[2 * m + 1], range(0, 19)) * th4 * (-1)
    r0 = S(lambda m: LS.mono(m * m + m, sg(m)) * qq[2 * m], range(0, 20)) * th4
    N4a, N4b = Zs1.eq(r1), Zs0.eq(r0)
    # (N5)
    q2 = poch(2, 2, None, -1)
    iq2 = ipoch_list(2, 2, 201, -1)
    n5 = LS()
    for n in range(0, 30):
        for j in range(0, 200):
            e = n * (n + 1) // 2 + 2 * n * j + 2 * j
            if e >= LS.N:
                break
            n5 = n5 + LS.mono(e, sg(n)) * (qq[n] * iq2[j])
    N5 = psi1s.eq(q2 * n5)
    print("   (N1) %s / %s, (N2) %s / %s, (N3) %s / %s, (N4) %s / %s, (N5) %s  [%.0f s]" %
          (N1a, N1b, N2a, N2b, N3a, N3b, N4a, N4b, N5, time.time() - t))
    if not N3b:
        print("   (N3) for psi0*: with the sign as printed it fails; with the opposite sign: %s" % N3b_neg)
    print("   min exponent in the n-over-Z sums: %d, %d" % (min(Zs1.d), min(Zs0.d)))
    return dict(f1s=f1s, f0s=f0s, psi1s=psi1s, psi0s=psi0s, M=M)


def part_c():
    print("\n(c) v28 Theorem 19: slope of log|f| + (1/2) log|t| against 1/|t| on rays arg x = eps")
    from math import pi, cos, sin, radians
    Cl2 = float(mp.clsin(2, mp.pi / 3))
    lam1 = lambda e: Cl2 * cos(radians(e)) - (pi ** 2 / 3) * sin(radians(e))
    lam2 = lambda e: Cl2 * cos(radians(e)) - (7 * pi ** 2 / 3) * sin(radians(e))

    def psi1s(q):
        s, t, mx = mp.mpf(0), mp.mpf(1), mp.mpf(0)
        n = 0
        poch = mp.mpf(1)
        while True:
            t = (-1) ** n * q ** (n * (n + 1) // 2) * poch
            s += t
            mx = max(mx, abs(t))
            if n > 50 and abs(t) < mx * mp.mpf(10) ** (-mp.mp.dps + 5):
                return s
            n += 1
            poch *= 1 + q ** n

    def f1s(q):
        s, mx = mp.mpf(0), mp.mpf(0)
        n = 0
        ipoch = mp.mpf(1)
        while True:
            t = (-1) ** n * q ** (n * n + n) * ipoch
            s += t
            mx = max(mx, abs(t))
            if n > 50 and abs(t) < mx * mp.mpf(10) ** (-mp.mp.dps + 5):
                return s
            n += 1
            ipoch /= 1 + q ** n

    for name, fn, lam, eps_list in [("psi1*", psi1s, lam1, (2, 5, 10, 13, 16, 20, 25)), ("f1*", f1s, lam2, (0.5, 1, 2, 2.5, 3, 5))]:
        for eps in eps_list:
            rs = (0.016, 0.008, 0.004)
            L = []
            for r in rs:
                x = r * mp.exp(I * mp.radians(eps))
                q = mp.exp(2 * mp.pi * I * x)
                with mp.workdps(int(40 + 0.3 / max(mp.im(x), 1e-6) / 2.3 + 20)):
                    v = fn(q)
                tt = 2 * pi * r
                L.append((1 / tt, float(mp.log(abs(v))) + 0.5 * mp.log(tt)))
            s1 = (L[1][1] - L[0][1]) / (L[1][0] - L[0][0])
            s2 = (L[2][1] - L[1][1]) / (L[2][0] - L[1][0])
            print("   %-5s eps = %4.1f deg: slopes %.4f (|x| .016-.008), %.4f (.008-.004); lambda = %.4f" %
                  (name, eps, s1, s2, lam(eps)))


def part_d(Sb=None):
    print("\n(d) v29")
    t = time.time()
    mq = [poch(1, 1, k, 1) for k in range(0, 60)]
    imq = ipoch_list(1, 1, 60, 1)
    S = lambda f, rng: sum((f(n) for n in rng), LS())
    f1s = S(lambda n: LS.mono(n * n + n, sg(n)) * imq[n], range(0, 20))
    f0s = S(lambda n: LS.mono(n * n, sg(n)) * imq[n], range(0, 21))
    psi1s = S(lambda n: LS.mono(n * (n + 1) // 2, sg(n)) * mq[n], range(0, 29))
    psi0s = S(lambda n: LS.mono((n + 1) * (n + 2) // 2, sg(n)) * mq[n], range(0, 28))
    f1 = S(lambda n: LS.mono(n * n + n) * imq[n], range(0, 20))
    f0 = S(lambda n: LS.mono(n * n) * imq[n], range(0, 21))
    psi1 = S(lambda n: LS.mono(n * (n + 1) // 2) * mq[n], range(0, 29))
    psi0 = S(lambda n: LS.mono((n + 1) * (n + 2) // 2) * mq[n], range(0, 28))
    # (-q;q)_j for j in Z: j = -m <= -1: q^{m(m-1)/2} / (2 (-q;q)_{m-1})
    def mpoch(j):
        if j >= 0:
            return mq[j]
        m = -j
        return LS.mono(m * (m - 1) // 2, Fr(1, 2)) * imq[m - 1]
    sigma = S(lambda k: LS.mono(k * (k + 1) // 2, sg(k)) * imq[k], range(0, 29))
    rogers = S(lambda n: LS.mono(n * (3 * n + 1) // 2) - LS.mono(n * (3 * n + 1) // 2 + 2 * n + 1), range(0, 17))
    print("   Rogers: sum (-1)^k q^{k(k+1)/2}/(-q;q)_k == sum q^{n(3n+1)/2}(1 - q^{2n+1}):", sigma.eq(rogers))
    sm1 = sigma * Fr(-1, 2)
    # s_{-m} for m >= 1: sum_{j <= -m} (-1)^j (-q;q)_j
    s = {}
    acc = LS()
    for m in range(40, 0, -1):
        acc = acc + mpoch(-m) * (sg(m))
        s[-m] = acc
    print("   s_{-1} == -sigma_-/2 (with the truncation of the tail at m = 40):", s[-1].eq(sm1, upto=300))
    acc = s[-1]
    for n in range(0, 40):
        acc = acc + mq[n] * (sg(n))
        s[n] = acc
    rhs_star = LS()
    rhs = LS()
    for n in range(-39, 40):
        e = n * (n + 3) // 2
        if e >= LS.N:
            continue
        rhs_star = rhs_star + LS.mono(e) * s[n]
        rhs = rhs + LS.mono(e, sg(n)) * s[n]
    rhs_star = rhs_star * LS.mono(1, -2)
    rhs = rhs * LS.mono(1, -2)
    up = 300
    id1 = (f0s * psi1s - f1s * psi0s).eq(rhs_star, upto=up)
    id2 = (f1 * psi0 - f0 * psi1).eq(rhs, upto=up)
    print("   f0* psi1* - f1* psi0* == -2q sum q^{n(n+3)/2} s_n: %s;  f1 psi0 - f0 psi1 == -2q sum (-1)^n q^{n(n+3)/2} s_n: %s"
          "  (exact to q^%d)  [%.0f s]" % (id1, id2, up - 1, time.time() - t))
    B0 = f0 + psi0 * 2
    B1 = f1 + psi1 * 2
    red = (f1 * psi0 - f0 * psi1).eq((f1 * B0 - f0 * B1) * Fr(1, 2)) and (f1 * psi0 - f0 * psi1).eq(B1 * psi0 - B0 * psi1)
    print("   reduction f1 psi0 - f0 psi1 = (f1 B0 - f0 B1)/2 = B1 psi0 - B0 psi1:", red)
    # B_j as theta functions: from the chains of v30 §1, B0 = 2 th4(-q) G(-q) - th4(q) G(q), B1 = 2 th4(-q) H(-q) + th4(q) H(q)
    th4 = poch(1, 1, None, -1) * ipoch_list(1, 1, LS.N, 1)[-1]
    G = LS.mono(0)
    H = LS.mono(0)
    for n in range(1, LS.N):
        if n % 5 in (1, 4):
            G = divfac(G, n, -1)
        if n % 5 in (2, 3):
            H = divfac(H, n, -1)
    neg = lambda A: LS({k: v * sg(k) for k, v in A.d.items()})
    g1 = th4 * G
    h1 = th4 * H
    print("   B0 == 2 th4(-q)G(-q) - th4(q)G(q): %s;  B1 == 2 th4(-q)H(-q) + th4(q)H(q): %s  (exact to q^%d)" %
          (B0.eq(neg(g1) * 2 - g1), B1.eq(neg(h1) * 2 + h1), LS.N - 1))
    with mp.workdps(30):
        cf0 = [B0.d.get(k, 0) for k in range(LS.N)]
        fB0 = lambda qq: mp.fsum(mp.mpf(cf0[k]) * qq ** k for k in range(LS.N))
        zr = mp.findroot(fB0, -0.3)
        print("   B0 has a real zero at q = %s inside the unit disc (so it is not a product of factors (1 - w q^n), |w| = 1)" % mp.nstr(zr, 8))
    # product exponents of B_j / B_j(0): B = prod (1 - q^n)^{-a_n}
    for name, B in (("B0", B0), ("B1", B1)):
        b0 = B.d[0]
        cf = [Fr(B.d.get(k, 0), 1) / b0 for k in range(0, 300)]
        # log-derivative: q B'/B = sum_m c_m q^m, c_m = sum_{d | m} d a_d
        qd = [k * cf[k] for k in range(300)]
        cm = [Fr(0)] * 300
        for n in range(1, 300):
            cm[n] = qd[n] - sum(cf[k] * cm[n - k] for k in range(1, n))
        a = [0] * 300
        for n in range(1, 300):
            a[n] = (cm[n] - sum(d * a[d] for d in range(1, n) if n % d == 0)) / n
        ints = all(v.denominator == 1 for v in a[1:])
        per = None
        for P in range(1, 61):
            if all(a[n] == a[n + P] for n in range(1, 300 - P)):
                per = P
                break
        print("   %s = %s * prod (1 - q^n)^{-a_n}: a_n integers: %s; period of a_n: %s; a_1..a_20 = %s" %
              (name, b0, ints, per, [int(v) for v in a[1:21]]))
    # the dual side, numerically
    mp.mp.dps = 25
    wst = {}
    for a, x in [(0.3, 0.3 + 0.2j), (0.2 + 0.15j, -0.4 + 0.3j), (0.7, 0.8 + 0.05j), (-1.3 + 0.2j, 0.5 + 0.5j)]:
        a, x = mp.mpc(a), mp.mpc(x)
        b = c.sqrtp(x)
        p = c.ppow(x, 1)
        Tf = lambda aa: mp.exp(mp.pi * I * (2 * aa - 1) / x)
        Iu = lambda aa: c.I_series(aa, x)
        def Kf(aa):
            T = Tf(aa)
            return -Iu(aa - 1) * c.Wser(T, p) + p * T * Iu(aa) * c.Wser(p * p * T, p)
        T = Tf(a)
        e = abs(c.Wser(T, p) + T * p ** 2 * c.Wser(p ** 2 * T, p) - T * p ** 3 * c.Wser(p ** 4 * T, p) - 1)
        wst["W equation"] = max(wst.get("W equation", 0), e)
        e = abs(Kf(a) + Kf(a + 1) + Iu(a)) / abs(Iu(a))
        wst["K(a) + K(a+1) = -I(a/b)"] = max(wst.get("K(a) + K(a+1) = -I(a/b)", 0), e)
        ssum = mp.mpf(0)
        j = 1
        while True:
            term = (-1) ** j * Iu(a - j)
            ssum += term
            if abs(term) < mp.mpf(10) ** (-30) * abs(ssum) and j > 5:
                break
            j += 1
            if j > 400:
                break
        e = abs(Kf(a) - ssum) / abs(Kf(a))
        wst["K = sum_j (-1)^j I((a-j)/b)"] = max(wst.get("K = sum_j (-1)^j I((a-j)/b)", 0), e)
        ln = c.Line(x, umax=c.umax_for(a + 1, x) + 1)
        e = abs(ln.J(a / b) + ln.J((a + 1) / b) - ln.I(a / b)) / abs(ln.I(a / b))
        wst["J(a/b) + J((a+1)/b) = I(a/b)"] = max(wst.get("J(a/b) + J((a+1)/b) = I(a/b)", 0), e)
        Fz = c.Fser(mp.exp(2 * mp.pi * I * a), c.qpow(x, 1))
        e = abs(Fz - I * c.Pfac(x) * mp.exp(-mp.pi * I * a) * (ln.J(a / b) + Kf(a))) / abs(Fz)
        wst["Theorem Z: F = iP e^{-pi i a}(J + K)"] = max(wst.get("Theorem Z: F = iP e^{-pi i a}(J + K)", 0), e)
    for k, v in wst.items():
        print("   %-40s max relative %.1e  (four points, one with Re a = -1.3)" % (k, float(v)))


if __name__ == "__main__":
    parts = sys.argv[1] if len(sys.argv) > 1 else "abcd"
    for p in parts:
        {"a": part_a, "b": part_b, "c": part_c, "d": part_d}[p]()
    print("\nrun time %.0f s" % (time.time() - T0))
