"""Priority 2: v42 Theorem 32 and the classical points, v35 §2, v40 (the series sigma).

 (a) Theorem 32 (a)-(d) exactly as identities of formal series in Q = q^{1/4} with Laurent-polynomial coefficients in
     zeta and y (so for every y, including |y| > 1), to Q^NQ;
 (b) (R), (T), (B) of v42 §2 numerically at 30 digits, four points (|b| > 1 and < 1, complex a);
 (c) the classical points of §3 and Rogers' products, the Casoratian G(t)H(-t) + G(-t)H(t) = 2(-t^2;t^2)^2, exactly to t^NT;
 (d) v35 §2: U(1/r; r) = phi0(r), r U(r; r) = phi1(r), exactly;
 (e) v40: sigma = [A3 u - r B1 v]/(r^2;r^2) exactly to r^NS; the sign pattern; the Euler-product exponents (not an eta
     quotient); the growth constant of the coefficients; products with eta quotients of level 4, 8 searched for sparsity.
"""
import sys
import time
import itertools
from fractions import Fraction as Fr
import mpmath as mp

T0 = time.time()
I = mp.mpc(0, 1)
PI = mp.pi
NQ = 96
NT = 600
NS = 4000


# ------------------------------------------------------------------ sparse series in (Q, zeta, y)
def smul(A, B):
    out = {}
    for (e1, z1, y1), c1 in A.items():
        for (e2, z2, y2), c2 in B.items():
            e = e1 + e2
            if e > NQ:
                continue
            k = (e, z1 + z2, y1 + y2)
            out[k] = out.get(k, 0) + c1 * c2
    return {k: v for k, v in out.items() if v}


def sadd(*As):
    out = {}
    for A in As:
        for k, v in A.items():
            out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v}


def ssc(c_, A):
    return {k: c_ * v for k, v in A.items()}


def inv_qpoch4(m):
    """1/(Q^4; Q^4)_m as a series in Q."""
    v = {0: 1}
    for j in range(1, m + 1):
        e = 4 * j
        w = dict(v)
        for k in sorted(w):
            pass
        arr = [0] * (NQ + 1)
        for k, c_ in v.items():
            arr[k] += c_
        for i in range(e, NQ + 1):
            arr[i] += arr[i - e]
        v = {i: c_ for i, c_ in enumerate(arr) if c_}
    return v


def Hs(zsign, zshift):
    """H(zeta') with zeta' = zsign * zeta * Q^{zshift}: sum zeta'^m Q^{m^2}/(Q^4;Q^4)_m."""
    out = {}
    m = 0
    while m * m + zshift * m <= NQ + 8:
        ip = inv_qpoch4(m)
        for e, c_ in ip.items():
            E = m * m + zshift * m + e
            if E <= NQ:
                k = (E, m, 0)
                out[k] = out.get(k, 0) + c_ * zsign ** m
        m += 1
    return out


def Ts(zsign, zshift):
    """calT_y(zeta') = sum (zeta' y)^n Q^{n(n-2)} T_n(y), T_n = sum_{m<=n} Q^{4m} y^{-m}/(Q^4;Q^4)_m."""
    out = {}
    n = 0
    while n * n - 2 * n + zshift * n <= NQ:
        for m in range(n + 1):
            ip = inv_qpoch4(m)
            for e, c_ in ip.items():
                E = n * n - 2 * n + zshift * n + 4 * m + e
                if E <= NQ:
                    k = (E, n, n - m)
                    out[k] = out.get(k, 0) + c_ * zsign ** n
        n += 1
    return out


def Fs(zshift):
    """frak F(z, y; q) at z = -zeta'^2 y/q, zeta' = zeta Q^{zshift}: sum (-1)^n zeta'^{2n} y^n Q^{2n^2-2n} (y;Q^4)_n."""
    out = {}
    n = 0
    while 2 * n * n - 2 * n + 2 * zshift * n <= NQ:
        # (y; Q^4)_n as dict {(e, ypow): c}
        poly = {(0, 0): 1}
        for j in range(n):
            new = {}
            for (e, yy), c_ in poly.items():
                new[(e, yy)] = new.get((e, yy), 0) + c_
                if e + 4 * j <= NQ:
                    new[(e + 4 * j, yy + 1)] = new.get((e + 4 * j, yy + 1), 0) - c_
            poly = new
        for (e, yy), c_ in poly.items():
            E = 2 * n * n - 2 * n + 2 * zshift * n + e
            if E <= NQ:
                k = (E, 2 * n, n + yy)
                out[k] = out.get(k, 0) + c_ * (-1) ** n
        n += 1
    return out


def part_a():
    print("(a) Theorem 32 exactly, formal in zeta and y, to Q^%d (q = Q^4)" % NQ)
    t = time.time()
    Hp, Hm = Hs(1, 0), Hs(-1, 0)
    Hpp, Hmp = Hs(1, 2), Hs(-1, 2)          # H(zeta Q^2) = H(zeta'), H(-zeta')
    Tp, Tm = Ts(1, 0), Ts(-1, 0)
    Tpp = Ts(1, 2)
    F0, F1 = Fs(0), Fs(2)                   # F(z), F(zq) (zeta -> zeta Q^2 multiplies z by q)
    rhs = ssc(Fr(1, 2), sadd(smul(Hm, Tp), smul(Hp, Tm)))
    lowT = lambda D: {k: v for k, v in D.items() if k[0] <= NQ - 2}
    a_ok = lowT(sadd(F0, ssc(-1, rhs))) == {}
    # (b) H(zeta') F(z) + c H(zeta) F(zq) = calT(zeta), c = zeta y Q^{-1}
    cmono = {(-1, 1, 1): 1}
    b_lhs = sadd(smul(Hpp, F0), smul(smul(cmono, Hp), F1))
    b_ok = {k: v for k, v in sadd(b_lhs, ssc(-1, Tp)).items() if k[0] <= NQ - 2} == {}
    c_ok = {k: v for k, v in sadd(smul(Hp, Hmp), smul(Hpp, Hm), {(0, 0, 0): -2}).items() if k[0] <= NQ} == {}
    d_lhs = sadd(Tp, ssc(-1, smul(cmono, Tpp)))
    d_ok = {k: v for k, v in sadd(d_lhs, ssc(-1, Hpp)).items() if k[0] <= NQ - 2} == {}
    nterms = len(F0)
    # negative control: (b) with c -> -c must fail
    bad = sadd(smul(Hpp, F0), ssc(-1, smul(smul(cmono, Hp), F1)), ssc(-1, Tp))
    print("   negative control, (b) with -c: %s nonzero coefficients (expected > 0)" % len(lowT(bad)))
    print("   (a) %s, (b) %s, (c) %s, (d) %s   (frak F has %d monomials to this order)  [%.0f s]" % (a_ok, b_ok, c_ok, d_ok, nterms, time.time() - t))


def part_b():
    print("\n(b) (R), (T), (B) of v42 §2 at 30 digits")
    mp.mp.dps = 30

    def Hq(v, q, q14):
        s, den, m = mp.mpf(0), mp.mpf(1), 0
        while True:
            t = v ** m * q14 ** (m * m) / den
            s += t
            if m > 5 and abs(t) < mp.mpf(10) ** (-40):
                return s
            m += 1
            den *= 1 - q ** m

    for (x, a, b) in [(mp.mpc(0.2, 0.3), mp.mpc(0.7, 0.2), mp.mpc(0.4, -0.3)), (mp.mpc(-0.3, 0.4), mp.mpc(1.3, -0.4), mp.mpc(2.5, 0.7)),
                      (mp.mpc(0.1, 0.25), mp.mpc(-0.6, 0.5), mp.mpc(-1.7, 0.2)), (mp.mpc(0.35, 0.5), mp.mpc(1, 0), mp.mpc(-1, 0))]:
        q = mp.exp(2 * PI * I * x)
        q14 = mp.exp(PI * I * x / 2)
        q12 = q14 ** 2
        def Aser(a_, shift):
            s, den, m = mp.mpf(0), mp.mpf(1), 0
            while True:
                t = a_ ** (-2 * m) * q ** (m * m + shift * m) / den
                s += t
                if m > 5 and abs(t) < mp.mpf(10) ** (-40):
                    return s
                m += 1
                den *= 1 - b * q ** m
        def F(z, y):
            s, t, n = mp.mpf(1), mp.mpf(1), 0
            while True:
                n += 1
                t = t * z * q ** n * (1 - y * q ** (n - 1))
                s += t
                if n > 5 and abs(t) < mp.mpf(10) ** (-40):
                    return s
        def Theta(a_):
            s = mp.mpf(0)
            for n in range(-60, 61):
                s += a_ ** n * q14 ** (n * n)
            return s
        def Rsum(a_):
            s, Rn, fac = mp.mpf(0), mp.mpf(0), mp.mpf(1)
            for n in range(1, 60):
                Rn += b ** (n - 1) / fac
                fac *= 1 - q ** n
                s += a_ ** n * q14 ** (n * n) * Rn
            return s
        bq = c_qp(b * q, q)
        A, A1 = Aser(a, 0), Aser(a, 1)
        R_l = A * Hq(a * b, q, q14) + (q14 / a) * A1 * Hq(a * b * q12, q, q14)
        R_r = Theta(a) / bq - (1 - b) * Rsum(a)
        z = -b * a * a
        T_l = Hq(a * b * q, q, q14) * F(z, 1 / b) + a * q14 * Hq(a * b * q12, q, q14) * F(z * q, 1 / b)
        T_r = Hq(a * b, q, q14) + (1 - b) * Rsum(a)
        Bil = lambda a_: Aser(a_, 0) + F(-b * a_ * a_, 1 / b) - 1
        B_l = Hq(a * b, q, q14) * Bil(a) + (q14 / a) * Hq(a * b * q12, q, q14) * Bil(a / q12)
        B_r = Theta(a) / bq
        print("   x = %-12s a = %-12s b = %-12s: (R) %.1e, (T) %.1e, (B) %.1e" %
              (mp.nstr(x, 3), mp.nstr(a, 3), mp.nstr(b, 3), float(abs(R_l - R_r) / abs(R_r)), float(abs(T_l - T_r) / abs(T_r)),
               float(abs(B_l - B_r) / abs(B_r))))


def c_qp(a, q):
    pr, t = mp.mpf(1), a
    while abs(t) > mp.mpf(10) ** (-45):
        pr *= 1 - t
        t *= q
    return pr


# ------------------------------------------------------------------ integer series in t
def iser_mul(a, b, N):
    out = [0] * N
    for i, x in enumerate(a):
        if x:
            for j in range(N - i):
                if b[j]:
                    out[i + j] += x * b[j]
    return out


def div_fac(v, e, sg, N):
    """v / (1 + sg t^e)"""
    w = list(v)
    for i in range(e, N):
        w[i] -= sg * w[i - e]
    return w


def mul_fac(v, e, sg, N):
    w = list(v)
    for i in range(N - 1, e - 1, -1):
        w[i] += sg * w[i - e]
    return w


def part_c():
    print("\n(c) the classical points of v42 §3, exactly to t^%d" % NT)
    N = NT
    t0 = time.time()
    def inv4(m):
        v = [1] + [0] * (N - 1)
        for j in range(1, m + 1):
            v = div_fac(v, 4 * j, -1, N)
        return v
    LM = int(N ** 0.5) + 3
    inv = [inv4(m) for m in range(0, LM)]
    sh = lambda v, e: ([0] * e + v[:N - e]) if e < N else [0] * N
    add = lambda *xs: [sum(z) for z in zip(*xs)]
    sc = lambda k, v: [k * z for z in v]
    P0 = add(*[sh(inv[m], m * m) for m in range(0, LM)])
    P1 = add(*[sh(inv[m], m * m + 2 * m) for m in range(0, LM)])
    Tn = []
    acc = [0] * N
    for m in range(0, LM):
        acc = add(acc, sc((-1) ** m, sh(inv[m], 2 * m)))
        Tn.append(acc)
    Tpn = []
    acc = [0] * N
    for m in range(0, LM):
        acc = add(acc, sc((-1) ** m, inv[m]))
        Tpn.append(acc)
    Ev = lambda v: [z if i % 2 == 0 else 0 for i, z in enumerate(v)]
    S1 = add(*[sh(Tn[n], n * n) for n in range(0, LM)])
    S2 = add(*[sh(Tn[n], n * n + 2 * n) for n in range(0, LM)])
    S3 = add(*[sh(Tpn[n], n * n + 2 * n) for n in range(0, LM)])
    S4 = add(*[sh(Tpn[n], n * n + 4 * n) for n in range(0, LM)])
    # the four functions in t
    def phi0_t2():
        out = [0] * N
        for n in range(0, LM):
            v = [0] * N
            if 2 * n * n < N:
                v[2 * n * n] = 1
            for j in range(n):
                v = mul_fac(v, 2 * (2 * j + 1), 1, N)
            out = add(out, v)
        return out
    def phi1_t2():
        out = [0] * N
        for n in range(0, LM):
            v = [0] * N
            if 2 * (n + 1) ** 2 < N:
                v[2 * (n + 1) ** 2] = 1
            for j in range(n):
                v = mul_fac(v, 2 * (2 * j + 1), 1, N)
            out = add(out, v)
        return out
    def psi_t4(which):
        out = [0] * N
        for n in range(0, LM):
            e = 4 * (n * (n + 1) // 2) if which == 1 else 4 * ((n + 1) * (n + 2) // 2)
            if e >= N:
                break
            v = [0] * N
            v[e] = 1
            for j in range(1, n + 1):
                v = mul_fac(v, 4 * j, 1, N)
            out = add(out, v)
        return out
    M = N - 4
    eq = lambda a, b: a[:M] == b[:M]
    r1 = eq(phi0_t2(), Ev(iser_mul(P0, S1, N)))
    r2 = eq(phi1_t2(), sh(Ev(iser_mul(P1, S2, N)), 2))
    r3 = eq(psi_t4(1), Ev(iser_mul(P0, S3, N)))
    r4 = eq(psi_t4(0), sh(Ev(iser_mul(P1, S4, N)), 4))
    # Rogers' products: P0 = (t^2;t^4) G(t), P1 = (t^2;t^4) H(t)
    def prod_rr(res):
        v = [1] + [0] * (N - 1)
        for k in range(1, N):
            if k % 5 in res:
                v = div_fac(v, k, -1, N)
        return v
    G, Hh = prod_rr((1, 4)), prod_rr((2, 3))
    pt = [1] + [0] * (N - 1)
    for j in range(0, N):
        e = 4 * j + 2
        if e >= N:
            break
        pt = mul_fac(pt, e, -1, N)
    rp = eq(P0, iser_mul(pt, G, N)) and eq(P1, iser_mul(pt, Hh, N))
    neg = lambda v: [z * (-1) ** i for i, z in enumerate(v)]
    cas = add(iser_mul(G, neg(Hh), N), iser_mul(neg(G), Hh, N))
    sq = [1] + [0] * (N - 1)
    for j in range(1, N):
        if 2 * j >= N:
            break
        sq = mul_fac(sq, 2 * j, 1, N)
    sq2 = iser_mul(sq, sq, N)
    rc = eq(cas, sc(2, sq2))
    # half identities: P1 phi0(t^2) - P0 phi1(t^2)/t = sum (-1)^n t^{n^2} T_n, P1 psi1(t^4) - P0 psi0(t^4)/t = sum (-1)^n t^{n^2+2n} T'_n
    dn = lambda v: v[1:] + [0]
    alt1 = add(*[sc((-1) ** n, sh(Tn[n], n * n)) for n in range(0, LM)])
    alt2 = add(*[sc((-1) ** n, sh(Tpn[n], n * n + 2 * n)) for n in range(0, LM)])
    h1 = eq(add(iser_mul(P1, phi0_t2(), N), sc(-1, iser_mul(P0, dn(phi1_t2()), N))), alt1)
    h2 = eq(add(iser_mul(P1, psi_t4(1), N), sc(-1, iser_mul(P0, dn(psi_t4(0)), N))), alt2)
    print("   phi0(t^2) %s, phi1(t^2) %s, psi1(t^4) %s, psi0(t^4) %s; Rogers' products %s; Casoratian %s; half identities %s, %s  [%.0f s]" %
          (r1, r2, r3, r4, rp, rc, h1, h2, time.time() - t0))


def part_d():
    print("\n(d) v35 §2: U(1/r; r) = phi0(r), r U(r; r) = phi1(r), exactly to r^%d" % NT)
    N = NT
    # U(z; r) = sum z^n r^{n(n+1)} (-r; r^2)_n; at z = 1/r: sum r^{n^2} (-r;r^2)_n = phi0(r) by definition after z^n = r^{-n}
    def U(shift):
        out = [0] * N
        for n in range(0, 40):
            e = n * (n + 1) + shift * n
            if e >= N:
                break
            v = [0] * N
            v[e] = 1
            for j in range(n):
                v = mul_fac(v, 2 * j + 1, 1, N)
            out = [a + b for a, b in zip(out, v)]
        return out
    phi0 = [0] * N
    phi1 = [0] * N
    for n in range(0, 40):
        for which, arr in ((0, phi0), (1, phi1)):
            e = n * n if which == 0 else (n + 1) ** 2
            if e >= N:
                continue
            v = [0] * N
            v[e] = 1
            for j in range(n):
                v = mul_fac(v, 2 * j + 1, 1, N)
            for i in range(N):
                arr[i] += v[i]
    u0 = U(-1)
    u1 = U(1)
    print("   U(1/r; r) = phi0(r): %s;  r U(r; r) = phi1(r): %s;  first coefficients of phi0: %s" %
          (u0[:N - 2] == phi0[:N - 2], ([0] + u1[:N - 1])[:N - 2] == phi1[:N - 2], phi0[:16]))


def part_e():
    print("\n(e) v40: the series sigma exactly to r^%d" % NS)
    N = NS
    t0 = time.time()
    eps_ = [1, 1, -1, -1]
    epsp = [1, -1, -1, 1]
    def nahm(sig, off):
        out = [0] * N
        v = [1] + [0] * (N - 1)
        m = 0
        while True:
            e = m * (m + 1) // 2 + off * m
            if e >= N:
                break
            for i in range(N - e):
                out[i + e] += sig[m % 4] * v[i]
            m += 1
            v = div_fac(v, 2 * m, -1, N)
        return out
    def uvser(shift):
        out = [0] * N
        v = [1] + [0] * (N - 1)
        n = 0
        while True:
            e = n * n + n + shift * n
            if e >= N:
                break
            for i in range(N - e):
                out[i + e] += (-1) ** n * v[i]
            v = mul_fac(v, 2 * n + 1, 1, N)
            n += 1
        return out
    A3, B1 = nahm(eps_, 1), nahm(epsp, 0)
    u, v = uvser(0), uvser(2)
    mu = [a - b for a, b in zip(iser_mul(A3, u, N), [0] + iser_mul(B1, v, N)[:N - 1])]
    sig = list(mu)
    for j in range(1, N):
        if 2 * j >= N:
            break
        sig = div_fac(sig, 2 * j, -1, N)
    print("   sigma = %s ...  [%.0f s]" % (sig[:16], time.time() - t0))
    signs = all((s > 0) == (k % 2 == 0) for k, s in enumerate(sig[:N - 2]) if s != 0)
    zeros = [k for k, s in enumerate(sig[:N - 2]) if s == 0]
    print("   sign (-1)^k for all k < %d: %s (zero coefficients at %s)" % (N - 2, signs, zeros[:10]))
    # Euler-product exponents sigma = prod (1 - r^k)^{-c_k}
    M = 400
    cf = [Fr(x) for x in sig[:M]]
    qd = [k * cf[k] for k in range(M)]
    cm = [Fr(0)] * M
    for n in range(1, M):
        cm[n] = qd[n] - sum(cf[k] * cm[n - k] for k in range(1, n))
    ce = [0] * M
    for n in range(1, M):
        ce[n] = (cm[n] - sum(d * ce[d] for d in range(1, n) if n % d == 0)) / n
    print("   Euler exponents c_1..c_20 = %s; max |c_k| for k < 400: %s (an eta quotient has periodic, bounded exponents)" %
          ([int(x) for x in ce[1:21]], max(abs(x) for x in ce[1:M])))
    # growth: fit log|c_k| = C sqrt(k) + D log k + E + F/sqrt(k) on k = 800..NS (even k; the odd k give the same fit)
    import math
    import numpy as np
    def fit(seq, par):
        ks = list(range(800 + par, N - 2, 20))
        A = np.vstack([np.sqrt(ks), np.log(ks), np.ones(len(ks)), 1 / np.sqrt(ks)]).T
        return np.linalg.lstsq(A, np.array([math.log(abs(seq[k])) for k in ks]), rcond=None)[0]
    for name, seq, cand, cname in (("sigma", sig, math.pi * math.sqrt(8 / 15), "pi sqrt(8/15)"), ("mu", mu, math.pi / math.sqrt(5), "pi/sqrt(5)")):
        f0, f1 = fit(seq, 0), fit(seq, 1)
        print("   log|%s_k| ~ C sqrt(k) + D log k + ...: even k C = %.6f, D = %.4f; odd k C = %.6f, D = %.4f; %s = %.6f" %
              (name, f0[0], f0[1], f1[0], f1[1], cname, cand))

    # sparsity search: sigma times prod_{d | 8} (r^d; r^d)^{e_d}, |e_d| <= 3, in floating point (only magnitudes matter)
    Ns = 300
    base = np.array([float(z) for z in sig[:Ns]])
    def eta(d):
        v = np.zeros(Ns); v[0] = 1.0
        for k in range(1, Ns):
            if d * k >= Ns:
                break
            w = v.copy(); w[d * k:] -= v[:Ns - d * k]; v = w
        return v
    def inv_eta(d):
        v = np.zeros(Ns); v[0] = 1.0
        for k in range(1, Ns):
            if d * k >= Ns:
                break
            for i in range(d * k, Ns):
                v[i] += v[i - d * k]
        return v
    pw = {}
    for d in (1, 2, 4, 8):
        e1, ei = eta(d), inv_eta(d)
        pw[(d, 0)] = None
        acc_p, acc_m = np.zeros(Ns), np.zeros(Ns)
        acc_p[0] = acc_m[0] = 1.0
        for e in range(1, 4):
            acc_p = np.convolve(acc_p, e1)[:Ns]; acc_m = np.convolve(acc_m, ei)[:Ns]
            pw[(d, e)], pw[(d, -e)] = acc_p.copy(), acc_m.copy()
    best = []
    for es in itertools.product(range(-3, 4), repeat=4):
        v = base
        for d, e in zip((1, 2, 4, 8), es):
            if e:
                v = np.convolve(v, pw[(d, e)])[:Ns]
        best.append((float(np.max(np.abs(v))), es))
    best.sort()
    print("   sigma times eta quotients prod_{d|8} (r^d;r^d)^{e_d}, |e_d| <= 3 (2401 products): the three smallest max |coefficient| to r^300:"
          " %s" % ", ".join("%.3g at %s" % b_ for b_ in best[:3]))
    for mx, es in best[:3]:
        v = sig[:1500]
        for d, e in zip((1, 2, 4, 8), es):
            for k in range(1, 1500):
                if d * k >= 1500:
                    break
                for _ in range(abs(e)):
                    v = mul_fac(v, d * k, -1, 1500) if e > 0 else div_fac(v, d * k, -1, 1500)
        print("   exponents %s: max |coefficient| below r^100, 300, 600, 1000, 1500 (exact): %s" % (es, [max(abs(z) for z in v[:M]) for M in (100, 300, 600, 1000, 1500)]))
    print("   for comparison sigma itself: %.3g; a product with bounded coefficients would show max |coeff| = O(1)" % float(np.max(np.abs(base))))


def part_f():
    print("\n(f) v35 §2, the fixed point kappa = 0 (y = -q^{1/2}), 20 digits")
    import core4 as c
    mp.mp.dps = 20
    def phi01(rr):
        s0 = s1 = mp.mpf(0); pr = mp.mpf(1); n = 0
        while True:
            t0 = rr ** (n * n) * pr
            s0 += t0; s1 += rr ** ((n + 1) ** 2) * pr
            if n > 3 and abs(t0) < mp.mpf(10) ** (-30):
                return s0, s1
            pr *= 1 + rr ** (2 * n + 1); n += 1
    worst = 0
    for a0, x in [(mp.mpc(0.3, 0.1), mp.mpc(0.4, 0.6)), (mp.mpc(-0.7, 0.2), mp.mpc(-1.3, 0.3)), (mp.mpc(0.2, -0.1), mp.mpc(0.05, 0.06)),
                  (mp.mpc(0.1, 0), mp.mpc(3, 4)), (mp.mpc(0.45, 0.05), mp.mpc(0.9, 0.08)), (mp.mpc(1.6, 0), mp.mpc(0.3, 0.5))]:
        P = c.Pt.from_a0k(a0, 0, x)
        t = time.time()
        try:
            W = c.Rmat(P) * c.Sy(P, k=0)
            lhs = c.Kmat(P) * c.frame(P.S()) * W
            rhs = c.Dy(P) * c.frame(P)
            e = c.mnorm(lhs - rhs) / c.mnorm(rhs)
            P2 = c.Pt.from_a0k(a0, 0, x + 2)
            e2 = c.mnorm(c.frame(P2) - c.frame(P)) / c.mnorm(c.frame(P))
            worst = max(worst, e)
            print("   a0 = %-14s x = %-12s: S-law at kappa = 0 with k = 0: %.1e; U(a0; x+2) = U(a0; x): %.1e  [%.0f s]" %
                  (mp.nstr(a0, 3), mp.nstr(x, 3), float(e), float(e2), time.time() - t))
        except Exception as ex:
            print("   a0 = %s x = %s: %s" % (a0, x, ex))
    print("   the pair (phi0, phi1): (1, phi0(r~), phi1(r~)/r~) = (1, phi0(r), phi1(r)/r) W(P0)^-1 at P0 = (1 - x/2, -x/2, x), 40 digits"
          " (at x = 0.02 + 0.1i about |1/r~| = 1e13 cancels in the third entry: 8e-14 at 20 digits, 1e-23 at 30)")
    mp.mp.dps = 40
    for x in [mp.mpc(0.3, 0.7), mp.mpc(-0.8, 0.4), mp.mpc(1.1, 0.25), mp.mpc(0.02, 0.1)]:
        t = time.time()
        P = c.Pt(1 - x / 2, -x / 2, x)
        r = mp.exp(PI * I * x); rt = mp.exp(-PI * I / x)
        f0, f1 = phi01(r); g0, g1 = phi01(rt)
        row = c.frame(P)
        e_row = max(abs(row[0, 1] - f0), abs(row[0, 2] - f1 / r))
        W = c.Rmat(P) * c.Sy(P, k=0)
        Wi = W ** -1
        v = mp.matrix([[1, f0, f1 / r]]) * Wi
        e = max(abs(v[0, 1] - g0) / abs(g0), abs(v[0, 2] - g1 / rt) / abs(g1 / rt), abs(v[0, 0] - 1))
        print("   x = %-12s: first row of the frame = (1, phi0, phi1/r): %.1e; the law: %.1e  (|W| %.1e)  [%.0f s]" %
              (mp.nstr(x, 3), float(e_row), float(e), float(c.mnorm(W)), time.time() - t))
    mp.mp.dps = 20
    print("   W across the positive real axis (holomorphic on C minus (-inf, 0]): W(x0 + i e) - W(x0 - i e) at x0 = 0.7, a0 = 0.2")
    for eps in (0.2, 0.1, 0.05, 0.025):
        try:
            Wu = c.Rmat(c.Pt.from_a0k(mp.mpf(0.2), 0, mp.mpc(0.7, eps))) * c.Sy(c.Pt.from_a0k(mp.mpf(0.2), 0, mp.mpc(0.7, eps)), k=0)
            Wd = c.Rmat(c.Pt.from_a0k(mp.mpf(0.2), 0, mp.mpc(0.7, -eps))) * c.Sy(c.Pt.from_a0k(mp.mpf(0.2), 0, mp.mpc(0.7, -eps)), k=0)
            print("      e = %.3f: |W(+) - W(-)| / |W| = %.3e  (proportional to e for a function continuous across the axis)" % (eps, float(c.mnorm(Wu - Wd) / c.mnorm(Wu))))
        except Exception as ex:
            print("      e = %.2f: %s" % (eps, ex))



def part_g():
    N = 2000
    print("\n(g) v42 §8: Andrews' identity G(1) (-q;-q)_inf = sum q^{2n^2+n}/(-q^2;q^2)_n + 2 sum_{n>=1} q^{n^2} (-q^2;q^2)_{n-1}, exactly to q^%d;"
          " the right side as one bilateral sum" % N)
    # G(1) = sum q^{m(m+1)/2}/(q^2;q^2)_m
    g1 = [0] * N
    v = [1] + [0] * (N - 1)
    m = 0
    while m * (m + 1) // 2 < N:
        e = m * (m + 1) // 2
        for k in range(N - e):
            g1[k + e] += v[k]
        m += 1
        v = div_fac(v, 2 * m, -1, N)
    # (-q;-q)_inf = prod_{k>=1} (1 - (-q)^k)
    pr = [1] + [0] * (N - 1)
    for k in range(1, N):
        pr = mul_fac(pr, k, -(-1) ** k, N)
    lhs = iser_mul(g1, pr, N)
    rhs = [0] * N
    v = [1] + [0] * (N - 1)          # 1/(-q^2;q^2)_n
    n = 0
    while 2 * n * n + n < N:
        e = 2 * n * n + n
        for k in range(N - e):
            rhs[k + e] += v[k]
        n += 1
        v = div_fac(v, 2 * n, 1, N)
    w = [1] + [0] * (N - 1)          # (-q^2;q^2)_{n-1}
    n = 1
    while n * n < N:
        for k in range(N - n * n):
            rhs[k + n * n] += 2 * w[k]
        w = mul_fac(w, 2 * n, 1, N)
        n += 1
    # bilateral: the term of index -m of sum_n q^{2n^2+n}/(-q^2;q^2)_n is 2 q^{m^2} (-q^2;q^2)_{m-1}: 1/(-q^2;q^2)_{-m} = prod_{j=0}^{m-1} (1 + q^{-2j})
    ok_bil = True
    for mm in range(1, 12):
        # q^{2m^2 - m} prod_{j<m} (1 + q^{-2j}) = 2 q^{2m^2-m} prod_{1<=j<m} q^{-2j}(1 + q^{2j}) = 2 q^{m^2} (-q^2;q^2)_{m-1}
        e1 = 2 * mm * mm - mm - sum(2 * j for j in range(1, mm))
        ok_bil &= (e1 == mm * mm)
    print("   identity exact to q^%d: %s; index -m term = 2 q^{m^2}(-q^2;q^2)_{m-1} (exponent bookkeeping, m < 12): %s" %
          (N - 1, lhs == rhs, ok_bil))



def part_h():
    print("\n(h) Dixit-Kumar, arXiv:2411.06412: eq. (1.1) is (R) of v42 term by term (P2.2); their Theorem 1.1 for s = 1..5 at 30 digits;"
          " the corollaries (1.4) and (1.7) exactly")
    mp.mp.dps = 30
    def qp(a, q, n):
        p_ = mp.mpf(1)
        for j in range(n):
            p_ *= 1 - a * q ** j
        return p_
    def thm(s_, a, b, x):
        E = lambda al: mp.exp(2 * PI * I * x * al)
        q = E(1)
        L = 0
        for k in range(s_):
            j = 0 if k == 0 else 1
            A = sum(a ** (-s_ * m - k) * E(mp.mpf((s_ * m + k) ** 2) / (2 * s_)) / qp(b * q, q, m) for m in range(60))
            B = sum((a * b) ** n * E(mp.mpf(n * (n + 2 * j * s_ - 2 * k)) / (2 * s_)) / qp(q, q, n) for n in range(80))
            L += A * B
        R = sum(a ** n * E(mp.mpf(n * n) / (2 * s_)) for n in range(-80, 81)) / c_qp(b * q, q)
        S, Rn = 0, 0
        for n in range(1, 120):
            Rn += b ** (n - 1) / qp(q, q, n - 1)
            S += a ** n * E(mp.mpf(n * n) / (2 * s_)) * Rn
        return abs(L - (R - (1 - b) * S)) / abs(R - (1 - b) * S)
    pts = [(mp.mpc(0.7, 0.2), mp.mpc(0.4, -0.3), mp.mpc(0.2, 0.3)), (mp.mpc(1.3, -0.4), mp.mpc(2.5, 0.7), mp.mpc(-0.3, 0.4)),
           (mp.mpc(1), mp.mpc(-1), mp.mpc(0.1, 0.35))]
    for s_ in range(1, 6):
        print("   Theorem 1.1, s = %d: %s" % (s_, ", ".join("%.1e" % float(thm(s_, a, b, x)) for a, b, x in pts)))
    N = 1200
    def G_or_H(sh):
        out = [0] * N
        v = [1] + [0] * (N - 1)
        n = 0
        while n * n + sh * n < N:
            e = n * n + sh * n
            for k in range(N - e):
                out[k + e] += v[k]
            n += 1
            v = div_fac(v, n, -1, N)
        return out
    sub4 = lambda v: [v[k // 4] if k % 4 == 0 else 0 for k in range(N)]
    sh1 = lambda v: [0] + v[:N - 1]
    Gq, Hq = G_or_H(0), G_or_H(1)
    lhs = [a + b for a, b in zip(iser_mul(Gq, sub4(Gq), N), sh1(iser_mul(Hq, sub4(Hq), N)))]
    pr = [1] + [0] * (N - 1)
    for j in range(N):
        if 2 * j + 1 >= N:
            break
        pr = mul_fac(pr, 2 * j + 1, 1, N)
    ok14 = lhs == iser_mul(pr, pr, N)
    def f01(sh):
        out = [0] * N
        v = [1] + [0] * (N - 1)
        n = 0
        while n * n + sh * n < N:
            e = n * n + sh * n
            for k in range(N - e):
                out[k + e] += v[k]
            n += 1
            v = div_fac(v, n, 1, N)
        return out
    l7 = [a - b for a, b in zip(iser_mul(Gq, sub4(f01(0)), N), sh1(iser_mul(Hq, sub4(f01(1)), N)))]
    p1 = [1] + [0] * (N - 1)
    for j in range(N):
        if 4 * j + 2 >= N:
            break
        p1 = mul_fac(p1, 4 * j + 2, 1, N)
    th = [0] * N
    for n in range(-40, 41):
        if n * n < N:
            th[n * n] += (-1) ** abs(n)
    p2_ = [1] + [0] * (N - 1)
    for j in range(1, N):
        if 2 * j >= N:
            break
        p2_ = mul_fac(p2_, 2 * j, 1, N)
    dbl = [0] * N
    for l in range(0, 40):
        inv = [1] + [0] * (N - 1)
        for j in range(1, l + 1):
            inv = div_fac(inv, 4 * j, -1, N)
        for n in range(0, 40):
            e = (n + l + 1) ** 2
            if e >= N:
                break
            for k in range(N - e):
                dbl[k + e] += (-1) ** n * inv[k]
    r7 = [a + 2 * b for a, b in zip(iser_mul(p1, th, N), iser_mul(p2_, dbl, N))]
    print("   (1.4) G(q)G(q^4) + q H(q)H(q^4) = (-q;q^2)^2 exactly to q^%d: %s;  (1.7) (with the paper's corrections) exactly to q^%d: %s" %
          (N - 1, ok14, N - 1, l7 == r7))


if __name__ == "__main__":
    parts = sys.argv[1] if len(sys.argv) > 1 else "abcdefgh"
    for p in parts:
        {"a": part_a, "b": part_b, "c": part_c, "d": part_d, "e": part_e, "f": part_f, "g": part_g, "h": part_h}[p]()
    print("\nrun time %.0f s" % (time.time() - T0))
