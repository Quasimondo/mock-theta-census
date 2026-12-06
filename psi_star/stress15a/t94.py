"""Round 15a, block 1: Theorem 94 (v92), exactly as power series.

Own code (Laurent polynomials of round 13d; series in r = Q^{1/4}, exponents in quarter units).
 a  (a): for every N, the coefficient c_N of zeta^{2N} in C(zeta) = 1/2[Hi(-z)Tt(z) + Hi(z)Tt(-z)], from the
    triple-sum definition (Hi, t_k, Tt of v85), against -(Q)_inf sum_{b >= N+1} Q^{(N+1)b}/(Q)_{N+b}, to Q^600
 b  (b): G^(-Q^k) from its definition (Theorem 86 (c) of v85 with the rule Theta_r(+-1) = -+ 1/2 Q^{1/4} and
    Theta_r(z) - z Q^{-3/4} Theta_r(z Q^{-1/2}) = 1) against the double sums of Theorem 94 (b), k = -4 .. 5, to Q^300;
    (c): C(1) = -1/2(M + D), G^(-1) = 1/2 M; controls: weight 1/2 -> 1 in (b)
 c  Lemma P68 exactly for N <= 8, all N <= L <= N + 6
"""
import sys, os, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress13d"))
import flint
from lp import L, ONE, ZERO, poch, gb   # noqa: E402

P = flint.fmpz_poly
T0 = time.time()


def trunc(x, N):
    if x.iszero():
        return x
    e, c = x.coeffs()
    keep = N - e
    if keep <= 0:
        return ZERO
    return L(e, P(c[:keep]))


def mul(a, b, N):
    if a.iszero() or b.iszero():
        return ZERO
    return trunc(trunc(a, N - b.e) * trunc(b, N - a.e), N)


class S:
    """series in r = Q^{1/4} truncated below r^N (N in quarter units)."""
    def __init__(self, N):
        self.N = N
        self._inv = {}

    def Qpow(self, e4):            # Q^{e4/4}
        return L.mono(e4)

    def poch(self, n):             # (Q;Q)_n in r
        r = ONE
        for j in range(1, n + 1):
            r = trunc(r * (1 - L.mono(4 * j)), self.N + 200)
        return r

    def invpoch(self, n):
        if n in self._inv:
            return self._inv[n]
        if n == 0:
            r = ONE
        else:
            prev = self.invpoch(n - 1)
            geo = L(0, P([1 if (k % (4 * n) == 0) else 0 for k in range(self.N + 400)]))
            r = mul(prev, geo, self.N + 400)
        self._inv[n] = r
        return r

    def qinf(self):
        n = (self.N + 400) // 4 + 2
        return trunc(self.poch(n), self.N + 400)


def t_k(Sr, k):
    """t_k = sum_{j>k} (-1)^j Q^{j(j+1)/2}/(Q)_j, to r^(N + k^2 + 2k + 600) (it is used times Q^{-k(k+2)/4})."""
    prec = Sr.N + k * k + 2 * k + 600
    tot = ZERO
    j = k + 1
    while 2 * j * (j + 1) < prec:
        term = Sr.invpoch(j).shift(2 * j * (j + 1))
        tot = tot + (term if j % 2 == 0 else -term)
        j += 1
    return trunc(tot, prec)


def block_a(NQ=600):
    print(f"== 15a.1a Theorem 94 (a), coefficient of zeta^(2N), to Q^{NQ} ==")
    Sr = S(4 * NQ)
    qi = Sr.qinf()
    ok = True
    tk = {}
    Nmax = 0
    while (Nmax + 1) ** 2 < NQ + 2:
        Nmax += 1
    for N in range(0, Nmax + 1):
        # c_N = sum_{m+k=2N} Q^{(m-N)(N+1)} t_k/(Q)_m  (zeta^{m+k} Q^{(m^2+2m-k^2-2k)/4})
        cN = ZERO
        for m in range(0, 2 * N + 1):
            k = 2 * N - m
            if k not in tk:
                tk[k] = t_k(Sr, k)
            term = mul(Sr.invpoch(m), tk[k], Sr.N + k * k + 2 * k + 600).shift(m * m + 2 * m - k * k - 2 * k)
            cN = cN + term
        cN = trunc(cN, Sr.N)
        a = N + 1
        rhs = ZERO
        b = a
        while 4 * a * b < Sr.N + 4:
            rhs = rhs + Sr.invpoch(a + b - 1).shift(4 * a * b)
            b += 1
        rhs = -mul(qi, rhs, Sr.N)
        good = cN == rhs
        ok &= good
        if N % 4 == 0 or not good:
            print(f"  N={N}: agree to Q^{NQ}: {good}")
    print(f"  all N = 0..{Nmax}: {ok} [{time.time() - T0:.0f}s]")
    return ok


def Hi(Sr, zeta_e4, sign):
    """Hi(sign * Q^{zeta_e4/4}) = sum (-sign)^n Q^{n zeta_e4/4} Q^{(n^2+2n)/4}/(Q)_n."""
    tot = ZERO
    n = 0
    while True:
        ex = n * zeta_e4 + n * n + 2 * n
        if ex > Sr.N + 400 and n > 2:
            break
        term = Sr.invpoch(n).shift(ex)
        tot = tot + (term if (n % 2 == 0 or sign == -1) else -term)
        n += 1
    return trunc(tot, Sr.N + 400)


def Tt(Sr, zeta_e4, sign, tk):
    tot = ZERO
    k = 0
    while True:
        ex = k * zeta_e4 - k * (k + 2)
        lo = ex + 2 * (k + 1) * (k + 2)
        if lo > Sr.N + 400 and k > 2:
            break
        if k not in tk:
            tk[k] = t_k(Sr, k)
        term = tk[k].shift(ex)
        tot = tot + (term if (sign == 1 or k % 2 == 0) else -term)
        k += 1
    return trunc(tot, Sr.N + 400)


def Theta_r(K, eps):
    """Theta_r(eps Q^{K/2}) as a Laurent polynomial in r (exact), from the rule and the recursion."""
    # work with 2*Theta_r to stay in Z
    v2 = L.mono(1) * (-eps)                     # 2*Theta_r(eps)
    if K >= 0:
        for k in range(1, K + 1):
            # Theta_r(z) = 1 + z Q^{-3/4} Theta_r(z Q^{-1/2}), z = eps Q^{k/2}
            v2 = L.c(2) + (L.mono(2 * k - 3) * eps) * v2
        return v2
    for k in range(0, K, -1):
        # Theta_r(z') = (Theta_r(z) - 1)/c, z = eps Q^{k/2}, z' = z Q^{-1/2}, c = z Q^{-3/4}
        v2 = (v2 - L.c(2)) * L.mono(-(2 * k - 3)) * eps
    return v2


def G_def(Sr, K, qi, tk):
    """4*G^(-Q^K) from the definition, zeta = Q^{K/2}: 2G = -2C + (Q)_inf [Hi(-z)Th(z) + Hi(z)Th(-z)];
    Theta_r() returns 2*Theta_r, so 4G = -2(2C) + (Q)_inf [Hi(-z) 2Th(z) + Hi(z) 2Th(-z)]."""
    z = 2 * K
    Hm = Hi(Sr, z, -1); Hp = Hi(Sr, z, 1)
    Tp = Tt(Sr, z, 1, tk); Tm = Tt(Sr, z, -1, tk)
    twoC = mul(Hm, Tp, Sr.N + 200) + mul(Hp, Tm, Sr.N + 200)
    th = mul(Hm, Theta_r(K, 1), Sr.N + 200) + mul(Hp, Theta_r(K, -1), Sr.N + 200)
    return trunc(-2 * twoC + mul(qi, th, Sr.N + 200), Sr.N)


def G_thm(Sr, K, qi, half_weight=True):
    """2*G^(-Q^K) from Theorem 94 (b)."""
    tot = ZERO
    if K >= 0:
        for a in range(1, Sr.N):
            bmin = max(min(a, a + 1 - 2 * K), 1 - a)
            if 4 * (K * (a - 1) + a * bmin) > Sr.N + 200:
                break
            for b in range(bmin, Sr.N):
                ex = K * (a - 1) + a * b
                if 4 * ex > Sr.N + 200 and b > a:
                    break
                if a + b - 1 < 0:
                    continue
                w = (1 if b >= a else 0) + (1 if b >= a + 1 - 2 * K else 0)
                if not half_weight:
                    w = 2 * (1 if b >= a else 0) + 2 * (1 if (b >= a + 1 - 2 * K and b < a) else 0)
                if w:
                    tot = tot + (Sr.invpoch(a + b - 1).shift(4 * ex)) * w
        return trunc(mul(qi, tot, Sr.N + 200), Sr.N)
    # K < 0: 2*[sum_{a>=1,b>=a} - 1/2 sum_{a in Z} sum_{b=a}^{a-2K}]
    for a in range(1, Sr.N):
        if 4 * (K * (a - 1) + a * a) > Sr.N + 200 and a > 4:
            break
        for b in range(a, Sr.N):
            ex = K * (a - 1) + a * b
            if 4 * ex > Sr.N + 200:
                break
            tot = tot + Sr.invpoch(a + b - 1).shift(4 * ex) * 2
    for a in range(-Sr.N, Sr.N):
        for b in range(a, a - 2 * K + 1):
            if a + b - 1 < 0:
                continue
            ex = K * (a - 1) + a * b
            if 4 * ex > Sr.N + 200:
                continue
            tot = tot - Sr.invpoch(a + b - 1).shift(4 * ex)
    return trunc(mul(qi, tot, Sr.N + 200), Sr.N)


def block_b(NQ=300):
    print(f"== 15a.1b Theorem 94 (b), (c): G^(-Q^k) from the definition against the double sums, to Q^{NQ} ==")
    Sr = S(4 * NQ)
    qi = Sr.qinf()
    tk = {}
    ok = True
    for K in range(-4, 6):
        gd = G_def(Sr, K, qi, tk)
        gt = G_thm(Sr, K, qi)
        good = gd == 2 * gt
        ok &= good
        ctl = ""
        if K in (0, 2):
            gc = G_thm(Sr, K, qi, half_weight=False)
            ctl = f"; control (weights 1 instead of 1/2 on the window) differs: {not (2 * gc == gd)}"
        print(f"  k={K}: agree to Q^{NQ}: {good}{ctl}  [{time.time() - T0:.0f}s]")
    # (c)
    M = ZERO; Dd = ZERO
    for a in range(1, NQ + 6):
        for b in range(1, NQ + 6):
            if a * b >= NQ + 5:
                break
            t = Sr.invpoch(a + b - 1).shift(4 * a * b)
            M = M + t
            if a == b:
                Dd = Dd + t
    M = mul(qi, M, Sr.N); Dd = mul(qi, Dd, Sr.N)
    g0 = G_def(Sr, 0, qi, tk)
    okc = g0 == 2 * trunc(M, Sr.N)
    # C(1) = -1/2 (M + D): 2C(1) = Hi(-1)Tt(1) + Hi(1)Tt(-1)
    twoC = mul(Hi(Sr, 0, -1), Tt(Sr, 0, 1, tk), Sr.N + 200) + mul(Hi(Sr, 0, 1), Tt(Sr, 0, -1, tk), Sr.N + 200)
    okc2 = trunc(twoC, Sr.N) == -(trunc(M, Sr.N) + trunc(Dd, Sr.N))
    print("  (c): G^(-1) = M/2:", okc, "; C(1) = -(M + D)/2:", okc2)
    return ok and okc and okc2


def block_c():
    print("== 15a.1c Lemma P68 exactly ==")
    ok = True
    for N in range(0, 9):
        for Lm in range(N, N + 7):
            tot = ZERO
            for m in range(0, Lm + 1):
                for j in range(0, Lm - m + 1):
                    # (-1)^j Q^{m(N+1) + j(j+1)/2}/((Q)_m (Q)_j) = (-1)^j Q^.. [m+j; m]/(Q)_{m+j}; multiply by (Q)_L
                    t = (gb(m + j, m) * poch(Lm).divexact(poch(m + j))).shift(m * (N + 1) + j * (j + 1) // 2)
                    tot = tot + (t if j % 2 == 0 else -t)
            ok &= tot == poch(N) * poch(Lm)
    print("  sum_{m+j<=L} ... = (Q)_N, N <= 8, N <= L <= N+6 (times (Q)_L):", ok)
    return ok


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "cab"
    r = {}
    if "c" in which: r["c"] = block_c()
    if "a" in which: r["a"] = block_a()
    if "b" in which: r["b"] = block_b()
    print("15a.1 results:", r, f"({time.time() - T0:.0f}s)")
