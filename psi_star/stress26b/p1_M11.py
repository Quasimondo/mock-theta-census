# 26b, Priority 1: Observations M11 (v101; k = 2, 3), M13 (v102; k = 4, 5) and M12 (v101), exactly.
#  Cone side (v99 section 0, Lemma P79): for (alpha, beta) in A_k, X = 2pn + alpha, Y = 2p'nu + beta, p = 2k+3, p' = 2k+1,
#    Q(r) = X^2/(8p) - Y^2/(8p'); N^-(Q) = sum_{|X| <= |Y|} w (-1)^{n+nu} Q^{|Q(r)|}, w = 1 (|X| < |Y|), 1/2 (|X| = |Y|);
#    T_{k,l} = -Q^{Q(a)} N^- for (2k+1, 2k-2l+1);  T3_{k,l} = +Q^{Q(a)} N^- for (1, 2k-2l+1).
#    Enumerated directly; the cone boundary (weight 1/2) is checked against a brute-force count at small exponents.
#  Rule side (v101 section 1): R_{k,l}, R3_{k,l} with the lattice values u_j, j <= 0, where
#    2u_0 = sum_l (Q)_l Q^{l+1} H_l(1;Q), 2u_{-1} = Q sum_l (Q)_l Q^{l+1} H_{l+1}(1;Q) - Q   (v154 Corollary 29),
#    2u_{-k-2} = Q^{k+2}(2u_{-k} - 2) + Q 2u_{-k-1};  u_0 is cross-checked with (1/2)(Q;Q)_inf sum_{a,b>=1} Q^{ab}/(Q;Q)_{a+b-1}.
#  Everything modulo two primes near 2^62 (the coefficients exceed 64 bits), to Q^N.
#  M12: sigma*(q) = -2 (q;q)_inf sum_{c,d>=1} q^{c(2d-1)}/(q;q)_{c+d-1}, sigma*(q) = -2 sum q^{n+1}(q^2;q^2)_n, exactly in Z.
import sys, time, itertools
from fractions import Fraction
from flint import nmod_poly, fmpz_poly

class S:
    """Q^v * P(Q) mod p, truncated at absolute degree N"""
    __slots__ = ("P", "v")
    N = 0; p = 0
    def __init__(self, P, v=0):
        self.P, self.v = P, v
    @classmethod
    def c(cls, coeffs, v=0): return cls(nmod_poly(coeffs, cls.p), v)
    @classmethod
    def zero(cls): return cls(nmod_poly([], cls.p), 0)
    def trunc(self):
        n = S.N - self.v + 1
        if n <= 0: return S.zero()
        return S(self.P.truncate(n) if self.P.degree() >= n else self.P, self.v)
    def __mul__(a, b):
        if isinstance(b, int): return S(a.P * b, a.v)
        v = a.v + b.v; n = S.N - v + 1
        if n <= 0 or a.P.is_zero() or b.P.is_zero(): return S.zero()
        return S(a.P.mul_low(b.P, n), v)
    __rmul__ = __mul__
    def __add__(a, b):
        if a.P.is_zero(): return b
        if b.P.is_zero(): return a
        v = min(a.v, b.v)
        A = a.P if a.v == v else a.P * nmod_poly([0] * (a.v - v) + [1], S.p)
        B = b.P if b.v == v else b.P * nmod_poly([0] * (b.v - v) + [1], S.p)
        return S(A + B, v).trunc()
    def __neg__(a): return S(-a.P, a.v)
    def __sub__(a, b): return a + (-b)
    def coeff_list(self, lo, hi):
        out = []
        cs = self.P.coeffs()
        for e in range(lo, hi + 1):
            i = e - self.v
            out.append(int(cs[i]) if 0 <= i < len(cs) else 0)
        return out
    def minval(self):
        cs = self.P.coeffs()
        for i, c in enumerate(cs):
            if int(c) != 0: return self.v + i
        return None

def mono(e, c=1): return S.c([c], e)

_poch = {}
def poch(n):
    if n not in _poch:
        P = nmod_poly([1], S.p); X = S.N + 1
        for i in range(1, min(n, S.N) + 1):
            P = P.mul_low(nmod_poly([1] + [0] * (i - 1) + [-1], S.p), X)
        _poch[n] = S(P, 0)
    return _poch[n]
_ipoch = {}
def ipoch(n):
    if n not in _ipoch: _ipoch[n] = S(poch(n).P.inverse_series_trunc(S.N + 1), 0)
    return _ipoch[n]
_qb = {}
def qbin(A, B):
    if B < 0 or B > A or A < 0: return S.zero()
    if (A, B) not in _qb: _qb[(A, B)] = poch(A) * ipoch(B) * ipoch(A - B)
    return _qb[(A, B)]

def lattice(Kmax):
    """2u_{-kappa}, kappa = 0..Kmax, and the cross-check of u_0"""
    N = S.N
    # Galois numbers H_n(1;Q): H_{n+1} = 2 H_n + (Q^n - 1) H_{n-1}
    Hs = [mono(0), mono(0, 2)]
    for n in range(1, N + 3):
        Hs.append(Hs[n] * 2 + (mono(n) - mono(0)) * Hs[n - 1])
    u0 = S.zero(); u1 = S.zero()
    for l in range(N + 1):
        t = poch(l) * mono(l + 1)
        u0 = u0 + t * Hs[l]; u1 = u1 + t * Hs[l + 1]
    u1 = u1 * mono(1) - mono(1)
    U = [u0, u1]
    for k in range(0, Kmax - 1):
        U.append(mono(k + 2) * (U[k] - mono(0, 2)) + mono(1) * U[k + 1])
    # cross-check: 2u_0 = (Q;Q)_inf sum_{a,b>=1} Q^{ab}/(Q;Q)_{a+b-1}
    tot = S.zero()
    for a in range(1, N + 1):
        for b in range(1, N // a + 1):
            tot = tot + mono(a * b) * ipoch(a + b - 1)
    ok = ((poch(N + 1) * tot) - u0).minval() is None
    return U, ok

def cone(k, alpha, beta):
    """2 Q^{Q(a)} N^-(Q) as a dict exponent -> integer, exponents <= N (exact integers)"""
    p, pp = 2 * k + 3, 2 * k + 1
    N = S.N; out = {}
    Qa = Fraction(alpha**2, 8 * p) - Fraction(beta**2, 8 * pp)
    Ymax = int((8 * (N + 2) * p * pp / (p - pp))**0.5) + 2 * pp + 5
    for nu in range(-Ymax // (2 * pp) - 2, Ymax // (2 * pp) + 3):
        Y = 2 * pp * nu + beta
        for n in range(-abs(Y) // (2 * p) - 2, abs(Y) // (2 * p) + 3):
            X = 2 * p * n + alpha
            if abs(X) > abs(Y): continue
            e = Qa - (Fraction(X * X, 8 * p) - Fraction(Y * Y, 8 * pp))
            assert e.denominator == 1
            e = int(e)
            if e > N or e < 0: continue
            w = 2 if abs(X) < abs(Y) else 1
            out[e] = out.get(e, 0) + w * (1 if (n + nu) % 2 == 0 else -1)
    return out

def cone_brute(k, alpha, beta, Nb):
    """the same by a plain double loop over a box, exponents <= Nb (to check the enumeration bounds and the boundary)"""
    p, pp = 2 * k + 3, 2 * k + 1; out = {}
    Qa = Fraction(alpha**2, 8 * p) - Fraction(beta**2, 8 * pp)
    for nu in range(-60, 61):
        for n in range(-60, 61):
            X, Y = 2 * p * n + alpha, 2 * pp * nu + beta
            if X * X / p >= Y * Y / pp: continue        # Q(r) >= 0
            w = 2 if abs(X) < abs(Y) else (1 if abs(X) == abs(Y) else 0)
            if w == 0: continue
            e = int(Qa - (Fraction(X * X, 8 * p) - Fraction(Y * Y, 8 * pp)))
            if e <= Nb: out[e] = out.get(e, 0) + w * (1 if (n + nu) % 2 == 0 else -1)
    return out

def tuples_needed(k, l, b, N):
    """the tuples whose terms can reach Q^{<= N}, with the bound e0 + min_j(exponent of the j-sum); and the largest
    negative shift -min_j(...), which fixes the working precision (a factor Q^{-d} times a series known to Q^{N'}
    is known to Q^{N'-d} only; the first version ignored this and failed beyond about 0.6 N)"""
    out = []; m = 0; quiet = 0; dmax = 0
    while quiet < 3:
        anyc = False
        for ns in itertools.combinations_with_replacement(range(m + 1), k - 2):
            ns = list(ns) + [m]
            cs = []; c = 0; okt = True
            for i, nr in enumerate(ns, start=1):
                c += 2 * nr + (1 if i < l else 0) - b
                if c < 0: okt = False; break
                cs.append(c)
            if not okt: continue
            if b == 0:
                e0 = -sum(x * x + x for x in ns) - sum((ns[i + 1] - ns[i]) * cs[i] for i in range(k - 2)) + m * c
                jmin = min(j * (j - 1) // 2 + (1 - m) * j for j in range(c + 1))
            else:
                e0 = -sum(x * x for x in ns) - sum((ns[i + 1] - ns[i]) * cs[i] for i in range(k - 2)) + m * c
                jmin = min(j * (j - 1) // 2 + (1 - m) * j + j - c - 1 for j in range(c + 1))
            if e0 + jmin > N: continue
            anyc = True; out.append((ns, cs, m, c, e0)); dmax = max(dmax, -jmin, -e0)
        quiet = 0 if anyc else quiet + 1
        m += 1
    return out, dmax

def rule(k, l, b, U, N, tup):
    """2R_{k,l} (b = 0) or 2R3_{k,l} (b = 1), correct to Q^N (S.N must be >= N + dmax)"""
    total = S.zero(); mmax = 0
    for ns, cs, m, c, e0 in tup:
        if True:
            mmax = max(mmax, m)
            pre = mono(e0)
            for i in range(k - 2): pre = pre * qbin(ns[i + 1] - ns[i] + cs[i], cs[i])
            inner = S.zero()
            for j in range(c + 1):
                if b == 0: inner = inner + qbin(c, j) * mono(j * (j - 1) // 2 + (1 - m) * j, (-1)**j) * U[c - j]
                else: inner = inner + qbin(c, j) * mono(j * (j - 1) // 2 + (1 - m) * j + j - c - 1, (-1)**j) * U[c - j + 1]
            total = total + pre * ipoch(c) * inner
    return (-total if b == 1 else total), mmax

def run(ks, N, primes):
    res = {}
    tups = {}; dm = 0
    for k in ks:
        for l in range(1, k + 1):
            for b in (0, 1):
                tups[(k, l, b)] = tuples_needed(k, l, b, N); dm = max(dm, tups[(k, l, b)][1])
    for p in primes:
        S.p = p; S.N = N + dm + 2; _poch.clear(); _ipoch.clear(); _qb.clear()
        U, ok0 = lattice(max(c for t in tups.values() for (_, _, _, c, _) in t[0]) + 3)
        res.setdefault("u0", []).append(ok0)
        for k in ks:
            for l in range(1, k + 1):
                for fam, b, alpha in (("F1", 0, 2 * k + 1), ("F3", 1, 1)):
                    beta = 2 * k - 2 * l + 1
                    R, mm = rule(k, l, b, U, N, tups[(k, l, b)][0])
                    Ssave = S.N; S.N = N; T = cone(k, alpha, beta); S.N = Ssave
                    sign = -1 if fam == "F1" else 1
                    Rl = R.coeff_list(0, N)
                    lo = R.minval()
                    good = (lo is None or lo >= 0) and all((Rl[e] - sign * T.get(e, 0)) % p == 0 for e in range(N + 1))
                    res.setdefault((k, l, fam), []).append((good, mm))
    return res

if __name__ == "__main__":
    t0 = time.time()
    from sympy import prevprime
    primes = [prevprime(2**62), prevprime(prevprime(2**62))][:int(sys.argv[3]) if len(sys.argv) > 3 else 2]
    print('primes used:', primes)
    # the cone enumeration against a brute force (exponents <= 60), all (k, alpha, beta) used
    S.N = 60
    okc = all(cone_brute(k, a, b, 60) == {e: v for e, v in cone(k, a, b).items() if v != 0} or
              {e: v for e, v in cone_brute(k, a, b, 60).items() if v != 0} == {e: v for e, v in cone(k, a, b).items() if v != 0}
              for k in (2, 3, 4, 5) for a in (1, 2 * k + 1) for b in range(1, 2 * k, 2))
    print("cone enumeration against a brute-force box count (exponents <= 60), k = 2..5, alpha = 1, 2k+1, all beta:", okc, flush=True)
    for ks, N in (((2, 3), int(sys.argv[1]) if len(sys.argv) > 1 else 1200), ((4, 5), int(sys.argv[2]) if len(sys.argv) > 2 else 600)):
        if N <= 0: continue
        res = run(ks, N, primes)
        print("N = %d, k in %s: u_0 by v154 Corollary 29 = the double sum (to the working precision): %s" % (N, ks, res["u0"]))
        for key, v in res.items():
            if key == "u0": continue
            print("  M11/M13 %s k = %d, l = %d: 2R = 2T mod the primes to Q^%d: %s (tuples up to n_{k-1} = %d) [%.0f s]"
                  % (key[2], key[0], key[1], N, all(g for g, _ in v), v[0][1], time.time() - t0), flush=True)
    # M12 exactly in Z
    if len(sys.argv) > 4 and sys.argv[4] == "noM12": sys.exit(0)
    Nm = 2 * 600
    q = fmpz_poly([0, 1])
    def trunc(P, n): return fmpz_poly(P.coeffs()[:n + 1])
    lhs = fmpz_poly([])
    P2 = fmpz_poly([1])
    for n in range(Nm):
        lhs += trunc(fmpz_poly([0] * (n + 1) + [1]) * P2, Nm)
        P2 = trunc(P2 * fmpz_poly([1] + [0] * (2 * n + 1) + [-1]), Nm)
        if n + 1 > Nm: break
    lhs = -2 * lhs
    inf = fmpz_poly([1])
    for i in range(1, Nm + 1): inf = trunc(inf * fmpz_poly([1] + [0] * (i - 1) + [-1]), Nm)
    # sum_{c,d>=1} q^{c(2d-1)}/(q)_{c+d-1}: 1/(q)_n by the series of partitions into parts <= n
    inv = [fmpz_poly([1])]
    for i in range(1, 2 * Nm + 2):
        inv.append(inv[-1] if i > Nm else trunc(inv[-1] * fmpz_poly([1 if j % i == 0 else 0 for j in range(Nm + 1)]), Nm))
    def ipochZ(n): return inv[n]
    tot = fmpz_poly([])
    for c in range(1, Nm + 1):
        for d in range(1, Nm + 1):
            e = c * (2 * d - 1)
            if e > Nm: break
            tot += fmpz_poly([0] * e + ipochZ(c + d - 1).coeffs()[:Nm - e + 1])
    rhs = trunc(-2 * inf * tot, Nm)
    print("M12: sigma* = -2 (q)_inf sum q^{c(2d-1)}/(q)_{c+d-1} exactly to q^%d: %s [%.0f s]" % (Nm, trunc(lhs, Nm) == rhs, time.time() - t0))
