"""Exact saddle series of rank-one Nahm-type sums, own derivation (round 10). Nothing from psi_star/v45, v48, v50.

  F(q) = sum_n s^n q^{A n^2/2 + B n} / (q;q)_n^lam,  q = e^{-h}.

With x = q^n = e^{-v}, v = h n, and log(x q; q)_inf = -sum_{r>=0} B_r h^{r-1}/r! Li_{2-r}(x) (B_1 = -1/2), the summand is
  exp( Phi_0(v)/h + Phi_1(v) + sum_{r>=2} h^{r-1} Phi_r(v) ) / (q;q)_inf^lam,
  Phi_0 = v log s - A v^2/2 - lam Li_2(e^{-v}),  Phi_1 = -B v + (lam/2) Li_1(e^{-v}),  Phi_r = -lam B_r/r! Li_{2-r}(e^{-v}).
The sum over n is (1/h) times the integral over v to all orders (Euler-Maclaurin; the other Poisson terms are other saddles).
Saddle: Phi_0' = 0, i.e. 1 - x = s x^A. Since d/dv Li_m(e^{-v}) = -Li_{m-1}(e^{-v}), every derivative at the saddle is a rational
function of x0: Phi_0^(k) = -lam (-1)^k Li_{2-k}(x0) - A [k = 2] (k >= 2), Phi_1^(k) = -B [k = 1] + (lam/2)(-1)^k Li_{1-k}(x0),
Phi_r^(k) = -lam B_r/r! (-1)^k Li_{2-r-k}(x0).
f(h) = 1 + a_1 h + ... is the Laplace expansion at the saddle divided by its leading constant; it includes the elementary
factors exp(sum_{r>=2} h^{r-1} Phi_r(v0)) and e^{-lam h/24} (from 1/(q;q)_inf), as in v50 ("including the elementary factor").
Exact arithmetic in Q(theta) = Q[X]/(m(X)), x0 a given element."""
from fractions import Fraction as Fr
import math


class NF:
    """the number field Q[X]/(m), m monic with integer (or Fraction) coefficients, given low degree first"""

    def __init__(self, m):
        self.m = [Fr(c) for c in m]
        assert self.m[-1] == 1
        self.d = len(m) - 1

    def el(self, coeffs):
        c = [Fr(v) for v in coeffs] + [Fr(0)] * self.d
        return tuple(c[:self.d])

    def zero(self):
        return tuple([Fr(0)] * self.d)

    def one(self):
        return self.el([1])

    def add(self, a, b):
        return tuple(x + y for x, y in zip(a, b))

    def sub(self, a, b):
        return tuple(x - y for x, y in zip(a, b))

    def scal(self, c, a):
        return tuple(c * x for x in a)

    def mul(self, a, b):
        d = self.d
        prod = [Fr(0)] * (2 * d - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        prod[i + j] += x * y
        for k in range(2 * d - 2, d - 1, -1):
            c = prod[k]
            if c:
                for i in range(d):
                    prod[k - d + i] -= c * self.m[i]
        return tuple(prod[:d])

    def mat(self, a):
        """matrix of multiplication by a (columns = images of 1, X, ..., X^{d-1})"""
        cols = []
        e = self.one()
        X = self.el([0, 1]) if self.d > 1 else self.one()
        for i in range(self.d):
            cols.append(self.mul(a, e))
            e = self.mul(e, X)
        return [[cols[j][i] for j in range(self.d)] for i in range(self.d)]

    def inv(self, a):
        M = self.mat(a)
        d = self.d
        # solve M y = e_0
        A = [row[:] + [Fr(1) if i == 0 else Fr(0)] for i, row in enumerate(M)]
        for c in range(d):
            p = next(r for r in range(c, d) if A[r][c] != 0)
            A[c], A[p] = A[p], A[c]
            pv = A[c][c]
            A[c] = [v / pv for v in A[c]]
            for r in range(d):
                if r != c and A[r][c] != 0:
                    f = A[r][c]
                    A[r] = [vr - f * vc for vr, vc in zip(A[r], A[c])]
        return tuple(A[i][d] for i in range(d))

    def trace(self, a):
        M = self.mat(a)
        return sum(M[i][i] for i in range(self.d))

    def pw(self, a, n):
        r = self.one()
        for _ in range(n):
            r = self.mul(r, a)
        return r


def bernoulli(n):
    B = [Fr(0)] * (n + 1)
    B[0] = Fr(1)
    for m in range(1, n + 1):
        B[m] = -sum(math.comb(m + 1, k) * B[k] for k in range(m)) / (m + 1)
    return B          # B_1 = -1/2


def li_neg_polys(kmax):
    """Li_{-k}(x) = P_k(x)/(1 - x)^{k+1}, P_0 = x, P_{k+1} = x[(1 - x) P_k' + (k + 1) P_k]; integer polynomials"""
    P = [[0, 1]]
    for k in range(kmax):
        p = P[-1]
        dp = [i * p[i] for i in range(1, len(p))] + [0]
        # (1 - x) dp
        t = [0] * (len(dp) + 1)
        for i, c in enumerate(dp):
            t[i] += c
            t[i + 1] -= c
        for i, c in enumerate(p):
            t[i] += (k + 1) * c
        P.append([0] + t)
    return P


def saddle_series(K, nf, x0, A, B, lam=1):
    """[1, a_1, ..., a_K] in nf (A, B rationals, x0 the saddle in nf)."""
    one = nf.one()
    A, B = Fr(A), Fr(B)
    kmax = 3 * (2 * K) + 6
    P = li_neg_polys(kmax)
    omx = nf.sub(one, x0)
    iomx = nf.inv(omx)
    # powers of x0 and of 1/(1-x0)
    xp = [one]
    for _ in range(kmax + 4):
        xp.append(nf.mul(xp[-1], x0))
    ip = [one]
    for _ in range(kmax + 4):
        ip.append(nf.mul(ip[-1], iomx))

    def Li(m):
        """Li_m(x0) for m <= 0"""
        k = -m
        num = nf.zero()
        for i, c in enumerate(P[k]):
            if c:
                num = nf.add(num, nf.scal(Fr(c), xp[i]))
        return nf.mul(num, ip[k + 1])
    Bn = bernoulli(2 * K + 4)
    import math as _m
    # Phi_0^(k) at the saddle, k >= 2
    def phi0(k):
        v = nf.scal(Fr(-lam * (-1) ** k), Li(2 - k))
        if k == 2:
            v = nf.sub(v, nf.scal(A, one))
        return v
    a = nf.scal(Fr(-1), phi0(2))           # exp(-a t^2/(2h))
    ia = nf.inv(a)
    # X = sum_n eps^n X_n(tau); X_n as dict deg -> element
    N = 2 * K
    X = [dict() for _ in range(N + 1)]

    def addX(n, deg, val):
        if n <= N:
            X[n][deg] = nf.add(X[n].get(deg, nf.zero()), val)
    for k in range(3, N + 3):          # c_k eps^{k-2} tau^k
        addX(k - 2, k, nf.scal(Fr(1, _m.factorial(k)), phi0(k)))
    for k in range(1, N + 1):          # Phi_1^(k)/k! eps^k tau^k
        v = nf.scal(Fr(lam, 2) * (-1) ** k, Li(1 - k))
        if k == 1:
            v = nf.sub(v, nf.scal(B, one))
        addX(k, k, nf.scal(Fr(1, _m.factorial(k)), v))
    for r in range(2, K + 2):          # h^{r-1} Phi_r^(k) t^k/k! -> eps^{2r-2+k} tau^k, k >= 0
        if Bn[r] == 0:
            continue
        for k in range(0, N + 1):
            n = 2 * r - 2 + k
            if n > N:
                break
            v = nf.scal(-lam * Bn[r] / _m.factorial(r) * (-1) ** k / _m.factorial(k), Li(2 - r - k))
            addX(n, k, v)
    addX(2, 0, nf.scal(Fr(-lam, 24), one))      # 1/(q;q)_inf^lam: e^{-lam h/24}
    # E = exp(X), E_n = (1/n) sum_{k=1}^n k X_k E_{n-k}
    E = [ {0: one} ]
    for n in range(1, N + 1):
        acc = {}
        for k in range(1, n + 1):
            if not X[k]:
                continue
            Ek = E[n - k]
            for d1, v1 in X[k].items():
                kv1 = nf.scal(Fr(k), v1)
                for d2, v2 in Ek.items():
                    d = d1 + d2
                    acc[d] = nf.add(acc.get(d, nf.zero()), nf.mul(kv1, v2))
        E.append({d: nf.scal(Fr(1, n), v) for d, v in acc.items()})
    # Gaussian moments: <tau^{2m}> = (2m-1)!! a^{-m}
    iap = [one]
    for _ in range(3 * N + 2):
        iap.append(nf.mul(iap[-1], ia))
    out = []
    for j in range(K + 1):
        tot = nf.zero()
        for d, v in E[2 * j].items():
            if d % 2 == 0:
                m = d // 2
                dfac = 1
                for i in range(1, 2 * m, 2):
                    dfac *= i
                tot = nf.add(tot, nf.mul(nf.scal(Fr(dfac), v), iap[m]))
        out.append(tot)
    return out


# ---- series utilities over nf ----

def ser_mul(nf, a, b, L):
    out = [nf.zero() for _ in range(L)]
    for i in range(min(L, len(a))):
        if any(a[i]):
            for j in range(min(L - i, len(b))):
                out[i + j] = nf.add(out[i + j], nf.mul(a[i], b[j]))
    return out


def sym(nf, f):
    """f(h) f(-h)"""
    L = len(f)
    fm = [nf.scal(Fr((-1) ** i), f[i]) for i in range(L)]
    return ser_mul(nf, f, fm, L)


def to_u(nf, g):
    """substitute h = -log(1 + u): returns the coefficients in u (exact to the same order)"""
    L = len(g)
    # hser = -log(1+u) = sum_{k>=1} (-1)^k u^k / k
    hser = [Fr(0)] + [Fr((-1) ** k, k) for k in range(1, L)]
    out = [nf.zero() for _ in range(L)]
    hp = [Fr(1)] + [Fr(0)] * (L - 1)       # h^i as rational series in u
    for i in range(L):
        for k in range(L):
            if hp[k]:
                out[k] = nf.add(out[k], nf.scal(hp[k], g[i]))
        # hp *= hser
        new = [Fr(0)] * L
        for a_ in range(L):
            if hp[a_]:
                for b_ in range(1, L - a_):
                    new[a_ + b_] += hp[a_] * hser[b_]
        hp = new
    return out


def primes_of(n, bound=10 ** 6):
    ps = []
    p = 2
    n = abs(n)
    while p * p <= n and p < bound:
        if n % p == 0:
            ps.append(p)
            while n % p == 0:
                n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        ps.append(n if n < bound else ("rest", n))
    return ps


def den_primes(nf, coeffs, start=0):
    """the primes in the denominators of the coordinates of the coefficients (coordinates in the basis 1, X, ..., X^{d-1})"""
    S = set()
    for c in coeffs[start:]:
        for v in c:
            for p in primes_of(v.denominator):
                S.add(p)
    return sorted(S, key=lambda t: t if isinstance(t, int) else 10 ** 30)
