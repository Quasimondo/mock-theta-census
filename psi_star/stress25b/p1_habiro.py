# 25b, Priority 1: the Habiro congruences of v249 Theorem 273, v250 Theorem 274 (two variables) and
# v251 Theorem 277 (1), exactly, beyond the ranges of the texts. Own code with python-flint fmpz_poly.
# Laurent polynomials are stored as (poly, shift) = q^{-shift} * poly.
import time
from flint import fmpz_poly

q = fmpz_poly([0, 1])
ONE = fmpz_poly([1])

class L:
    """Laurent polynomial q^{-s} P(q)"""
    def __init__(self, P, s=0): self.P, self.s = P, s
    def _al(self, o):
        s = max(self.s, o.s)
        return self.P * q**(s - self.s), o.P * q**(s - o.s), s
    def __add__(self, o): a, b, s = self._al(o); return L(a + b, s)
    def __sub__(self, o): a, b, s = self._al(o); return L(a - b, s)
    def __mul__(self, o):
        if isinstance(o, int): return L(self.P * o, self.s)
        return L(self.P * o.P, self.s + o.s)
    __rmul__ = __mul__
    def divisible_by(self, D):
        return (self.P % D) == 0   # q is a unit modulo (q)_M, so the shift does not matter

def qp(n, base=q):  # (base; base)_n as fmpz_poly in q
    r = ONE
    for i in range(1, n + 1): r = r * (1 - base**i)
    return r

def qpow(e):  # q^e as L
    return L(q**e, 0) if e >= 0 else L(ONE, -e)

def gauss(n, i):
    return qp(n) // (qp(i) * qp(n - i))

def H(m, xpow):
    """H_m(q^xpow) = sum_i [m; i] q^{xpow i} as L"""
    r = L(fmpz_poly([0]), 0)
    for i in range(m + 1): r = r + L(gauss(m, i), 0) * qpow(xpow * i)
    return r

if __name__ == "__main__":
    t0 = time.time()
    # Theorem 273: (a) sum_{n<M} (q)_n (q^{n+1} h_n - q^{-n(n+1)}) = -(q)_M sum_{j<M} q^{-j(j+1)} H_{M-1-j}(q^{-j})
    #              (b) sum_{n=1}^M (q)_{n-1}(q^n h_n - q^{-n^2}) = 1 - (q)_M sum_{j<=M} q^{-j^2} H_{M-j}(q^{-j})
    ok_a = ok_b = True; Mmax = 36
    for M in range(0, Mmax + 1):
        lhs = L(fmpz_poly([0]))
        for n in range(M):
            lhs = lhs + L(qp(n)) * (qpow(n + 1) * H(n, 0) - qpow(-n * (n + 1)))
        rhs = L(fmpz_poly([0]))
        for j in range(M):
            rhs = rhs + qpow(-j * (j + 1)) * H(M - 1 - j, -j)
        rhs = L(fmpz_poly([0])) - L(qp(M)) * rhs
        d = lhs - rhs
        ok_a &= (d.P == 0)
        lhs = L(fmpz_poly([0]))
        for n in range(1, M + 1):
            lhs = lhs + L(qp(n - 1)) * (qpow(n) * H(n, 0) - qpow(-n * n))
        rhs = L(fmpz_poly([0]))
        for j in range(M + 1):
            rhs = rhs + qpow(-j * j) * H(M - j, -j)
        rhs = L(ONE) - L(qp(M)) * rhs
        ok_b &= ((lhs - rhs).P == 0)
    print("v249 Theorem 273 (a), (b) as identities in Z[q, 1/q] for 0 <= M <= %d (text M <= 14, check of v249 M <= 22): %s, %s [%.0f s]" % (Mmax, ok_a, ok_b, time.time() - t0), flush=True)

    # Theorem 274 (1): coefficientwise in x: sum_{n<M} (q)_n q^{n+1} [n; i] = (q)_i q^{-i(i+1)} mod (q)_M, i < M;
    #   and sum_{n=1}^M (q)_{n-1} q^n [n; i] = (q)_{i-1} q^{-i^2} mod (q)_M (1 <= i <= M), x^0: 1 - (q)_M
    ok1 = ok2 = True; Mmax = 28
    for M in range(1, Mmax + 1):
        D = qp(M)
        for i in range(M):
            s = L(fmpz_poly([0]))
            for n in range(i, M): s = s + L(qp(n) * gauss(n, i)) * qpow(n + 1)
            ok1 &= (s - L(qp(i)) * qpow(-i * (i + 1))).divisible_by(D)
        s0 = L(fmpz_poly([0]))
        for n in range(1, M + 1): s0 = s0 + L(qp(n - 1)) * qpow(n)
        ok2 &= ((s0 - L(ONE)).P + D == 0)        # x^0: equals 1 - (q)_M exactly
        for i in range(1, M + 1):
            s = L(fmpz_poly([0]))
            for n in range(i, M + 1): s = s + L(qp(n - 1) * gauss(n, i)) * qpow(n)
            ok2 &= (s - L(qp(i - 1)) * qpow(-i * i)).divisible_by(D)
    print("v250 Theorem 274 (1), both congruences coefficientwise in x, 1 <= M <= %d (text M <= 8): %s, %s [%.0f s]" % (Mmax, ok1, ok2, time.time() - t0), flush=True)

    # Theorem 277 (1): 2 V_{-kappa}^{(M)} = 2 F_{-kappa}^{(M)} mod (q^2; q^2)_M, kappa <= 8, M <= 14
    ok = True; Mmax = 18; kmax = 12
    for M in range(1, Mmax + 1):
        D = qp(M, q**2)
        V = {}
        V[0] = L(fmpz_poly([0]))
        for n in range(M): V[0] = V[0] + 2 * L(q**(2 * n + 2) * qp(n, q**4))
        s = L(fmpz_poly([0]))
        mq = fmpz_poly([0, -1])
        for n in range(2 * M):
            r = ONE
            for i in range(1, n + 1): r = r * (1 - mq**i)
            s = s + L(q**(n + 1) * r)
        V[1] = L(fmpz_poly([0])) - L(q) * (L(ONE) - s)
        for kap in range(0, kmax - 1):
            V[kap + 2] = (L(q**2) + L(q**(kap + 2))) * V[kap] - 2 * L(q**(kap + 2))
        for kap in range(kmax + 1):
            F = L(fmpz_poly([0]))
            for n in range(M): F = F + qpow(-n * (n + 1) - kap * n) * L(qp(n, q**2))
            ok &= (V[kap] - 2 * F).divisible_by(D)
    print("v251 Theorem 277 (1): 2V_{-kappa}^{(M)} = 2F_{-kappa}^{(M)} mod (q^2;q^2)_M for kappa <= %d, M <= %d (check of v251: kappa <= 10, M <= 9): %s [%.0f s]" % (kmax, Mmax, ok, time.time() - t0))
