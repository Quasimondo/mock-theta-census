"""Round 13a, Priority 1: the valence step of v106 (Theorems 116, 117, Lemma P86), own code from the text of v104-v106.
 a: the exponents c of every term as exact fractions (must agree within each identity); the two lattices, their duals, levels,
    discriminants; the index mu of Gamma(N) in PSL2(Z) computed by brute force for small N against the formula, and for N = 840;
    the bound k mu/(12 N); the Jacobi symbols (D/a) for a = 1 mod 840 used in the source check
 b: the twelve identities exactly (python-flint fmpz_poly) to Q^L (L = 18600 by default), from my own theta series; controls:
    f(a) replaced by f(a + 2) in each identity (first exponent where the difference is nonzero)
 c: Theorem 112 and Corollary 8 (with a_k, b_k of v103 section 1): the eight sums (Q)_inf * sum Q^{..} x_k/(Q)_k against the
    characters N(r, s), and (Q)_inf * A*, B* (Theorem 111's right sides with a_k, b_k) against the theta series f, to Q^2000
 d: Schoeneberg (S) numerically: |theta_{L+g}(A tau) - (c tau + d) theta_{L+g}(tau)| for random A in Gamma(840) with c up to
    ~2.5e4, tau chosen with |c tau + d| = 1 (so that tau and A tau lie at height ~1/c), random cosets of both lattices; 40 digits;
    controls: A in Gamma(420) \\ Gamma(840), A in Gamma0(840) \\ Gamma(840)"""
import sys
import time
import random
from fractions import Fraction as Fr
from math import gcd
import flint
import mpmath as mp

T0 = time.time()


def el():
    return "[%d s]" % (time.time() - T0)


# ------------------------------------------------------------------ the unary series (integer exponents, prefactor apart)
def T_ser(a, L):
    """T_a = sum_n (Q^{15n^2+(5-3a)n} - Q^{15n^2+(5+3a)n+a}); prefactor -(5-3a)^2/60"""
    d = {}
    for n in range(-60, 61):
        for e, s in ((15 * n * n + (5 - 3 * a) * n, 1), (15 * n * n + (5 + 3 * a) * n + a, -1)):
            if 0 <= e < L:
                d[e] = d.get(e, 0) + s
            assert e >= 0
    return d, Fr(-(5 - 3 * a) ** 2, 60)


def N_ser(r, s, L):
    """N(r, s) = sum_n (Q^{35n^2+(7r-5s)n} - Q^{35n^2+(7r+5s)n+rs}); prefactor -(7r-5s)^2/140"""
    d = {}
    for n in range(-40, 41):
        for e, sg in ((35 * n * n + (7 * r - 5 * s) * n, 1), (35 * n * n + (7 * r + 5 * s) * n + r * s, -1)):
            assert e >= 0
            if e < L:
                d[e] = d.get(e, 0) + sg
    return d, Fr(-(7 * r - 5 * s) ** 2, 140)


def f_ser(a, L):
    """f(a) = sum_s (-1)^s Q^{(35 s^2 + a s)/2}; prefactor -a^2/280"""
    d = {}
    for s in range(-60, 61):
        num = 35 * s * s + a * s
        assert num % 2 == 0 and num >= 0
        e = num // 2
        if e < L:
            d[e] = d.get(e, 0) + (-1) ** (s % 2)
    return d, Fr(-a * a, 280)


def eta_ser(L):
    """(Q)_inf by Euler's pentagonal theorem; prefactor -1/24 (with the factor Q^{1/24} of eta)"""
    d = {}
    for n in range(-200, 201):
        e = n * (3 * n - 1) // 2
        if e < L:
            d[e] = d.get(e, 0) + (-1) ** (n % 2)
    return d, Fr(-1, 24)


def poly(d, L):
    c = [0] * L
    for e, v in d.items():
        if e < L:
            c[e] += v
    return flint.fmpz_poly(c)


# the identities: LHS terms (sign, shift, a, (r, s)), RHS terms (sign, shift, a) times (Q)_inf
IDS = [
    ("116 F1 l=1 A*", [(1, 0, 2, (1, 1)), (-1, 4, 3, (4, 1))], [(1, 0, 1), (1, 3, 29)]),
    ("116 F1 l=1 B*", [(1, 1, 2, (3, 1)), (-1, 0, 3, (2, 1))], [(-1, 0, 15)]),
    ("116 F1 l=2 A*", [(-1, 1, 4, (1, 1)), (1, 4, 1, (4, 1))], [(-1, 1, 15)]),
    ("116 F1 l=2 B*", [(-1, 2, 4, (3, 1)), (1, 0, 1, (2, 1))], [(1, 0, 13), (-1, 2, 27)]),
    ("116 F3 l=1 A*", [(-1, 0, 2, (1, 3)), (1, 1, 3, (1, 4))], [(-1, 0, 11), (1, 3, 31)]),
    ("116 F3 l=1 B*", [(-1, 0, 2, (2, 4)), (1, 0, 3, (2, 3))], [(1, 2, 25)]),
    ("116 F3 l=2 A*", [(1, 1, 4, (1, 3)), (-1, 1, 1, (1, 4))], [(1, 2, 25)]),
    ("116 F3 l=2 B*", [(1, 1, 4, (2, 4)), (-1, 0, 1, (2, 3))], [(-1, 0, 3), (1, 1, 17)]),
    ("117 l=1 A*", [(1, 0, 3, (1, 2)), (-1, 2, 2, (4, 2))], [(1, 0, 9), (1, 1, 19)]),
    ("117 l=1 B*", [(1, 1, 3, (3, 2)), (-1, 0, 2, (2, 2))], [(-1, 0, 5)]),
    ("117 l=2 A*", [(-1, 0, 1, (1, 2)), (1, 3, 4, (4, 2))], [(-1, 0, 5)]),
    ("117 l=2 B*", [(-1, 0, 1, (3, 2)), (1, 0, 4, (2, 2))], [(1, 1, 23), (1, 3, 33)]),
]
C_V106 = [Fr(-19, 420), Fr(-71, 84), Fr(13, 84), Fr(-271, 420), Fr(-199, 420), Fr(-23, 84), Fr(-23, 84), Fr(-31, 420),
          Fr(-139, 420), Fr(-11, 84), Fr(-11, 84), Fr(-391, 420)]


def index_brute(N):
    """|SL2(Z/N)| by counting (a, b, c, d) mod N with ad - bc = 1, then /2 for PSL (N >= 3)"""
    cnt = 0
    for a in range(N):
        for b in range(N):
            for c in range(N):
                for d in range(N):
                    if (a * d - b * c - 1) % N == 0:
                        cnt += 1
    return cnt


def index_formula(N):
    from sympy import primefactors
    v = Fr(N ** 3)
    for p in primefactors(N):
        v *= Fr(p * p - 1, p * p)
    return int(v)


def jacobi(a, n):
    from sympy import jacobi_symbol
    return jacobi_symbol(a, n)


def part_a():
    print("(a) exponents c (exact fractions): c = shift + prefactors; must agree within each identity; v106's values in brackets")
    _, pe = eta_ser(10)
    for (name, lhs, rhs), cv in zip(IDS, C_V106):
        cs = set()
        for sg, sh, a, (r, s) in lhs:
            cs.add(sh + T_ser(a, 10)[1] + N_ser(r, s, 10)[1])
        for sg, sh, a in rhs:
            cs.add(sh + pe + f_ser(a, 10)[1])
        print("   %-14s c = %s %s [v106: %s]" % (name, ", ".join(str(c) for c in sorted(cs)), "(one value)" if len(cs) == 1 else "DIFFERENT",
              cv))
    print("   lattices: L = Z^2 with Q_L = 15 m^2 + 35 s^2 (Gram diag(30, 70), D = 2100) and 6 m^2 + 70 s^2 (Gram diag(12, 140), D = 1680)")
    for (A, B) in ((15, 35), (6, 70)):
        g1, g2 = 2 * A, 2 * B
        # dual: (1/g1) Z x (1/g2) Z; Q on the dual: A (i/g1)^2 + B (j/g2)^2; level = lcm of the denominators
        dens = set()
        for i in range(g1):
            for j in range(g2):
                v = Fr(A * i * i, g1 * g1) + Fr(B * j * j, g2 * g2)
                dens.add(v.denominator)
        lev = 1
        for dd in dens:
            lev = lev * dd // gcd(lev, dd)
        print("   Q_L = %d m^2 + %d s^2: |L'/L| = %d, level (least N with N Q_L(L') in Z) = %d" % (A, B, g1 * g2, lev))
    print("   the unary series as cosets: T_a: M = 30(m + g1), M^2/60 = 15 (m+g1)^2; N(r,s): S = 70(s + g2), S^2/140 = 35 (s+g2)^2;")
    print("   (Q)_inf: M = 12(m + g1), M^2/24 = 6 (m+g1)^2; f(a): M = 140(s + g2), M^2/280 = 70 (s+g2)^2")
    for N in (3, 4, 5, 6, 7, 8):
        b = index_brute(N)
        print("   N = %d: |SL2(Z/N)| = %d by counting, %d by the formula; mu = [PSL2(Z) : Gamma(N)] = %d" % (N, b, index_formula(N), b // 2))
    mu = index_formula(840) // 2
    print("   N = 840: mu = %d; bound k mu/(12 N) = %s for k = 1 (v106: 185 794 560 and 18 432)" % (mu, Fr(mu, 12 * 840)))
    print("   [PSL2 : Gamma(420)] = %d, bound for N = 420: %s" % (index_formula(420) // 2, Fr(index_formula(420) // 2, 12 * 420)))
    bad = []
    for a in range(1, 840 * 400, 840):
        for D in (21, 105):
            if gcd(a, 2 * D) == 1 and jacobi(D, a) != 1:
                bad.append((a, D))
        if gcd(840 * 400 - a, 1) == 1:
            pass
    for a in range(839, 840 * 400, 840):          # |a| = -1 mod 840 (a negative)
        for D in (21, 105):
            if jacobi(D, a) != 1:
                bad.append((-a, D))
    print("   Jacobi symbols (21/|a|), (105/|a|) for |a| = +-1 mod 840, |a| < 336000: exceptions %s" % bad[:5])
    print("   %s" % el())


def side_polys(lhs, rhs, L, swap=None):
    """the two sides as integer polynomials to Q^L (L-1); swap = (old a, new a) for the control"""
    eta = poly(eta_ser(L)[0], L)
    left = flint.fmpz_poly(0)
    for sg, sh, a, (r, s) in lhs:
        p = poly(T_ser(a, L)[0], L).mul_low(poly(N_ser(r, s, L)[0], L), L) if hasattr(flint.fmpz_poly, "mul_low") else \
            (poly(T_ser(a, L)[0], L) * poly(N_ser(r, s, L)[0], L))
        left += sg * shift(p, sh, L)
    right = flint.fmpz_poly(0)
    for sg, sh, a in rhs:
        aa = swap[1] if swap and a == swap[0] else a
        p = eta * poly(f_ser(aa, L)[0], L)
        right += sg * shift(p, sh, L)
    return trunc(left, L), trunc(right, L)


def shift(p, sh, L):
    c = p.coeffs()
    return flint.fmpz_poly([0] * sh + c[:max(0, L - sh)])


def trunc(p, L):
    return flint.fmpz_poly(p.coeffs()[:L])


def first_nonzero(p):
    for i, c in enumerate(p.coeffs()):
        if c != 0:
            return i
    return None


def part_b(L=18600):
    print("\n(b) the twelve identities exactly to Q^%d (fmpz_poly; every product truncated at Q^%d); controls f(a) -> f(a+2)" % (L - 1, L - 1))
    for name, lhs, rhs in IDS:
        le, ri = side_polys(lhs, rhs, L)
        diff = le - ri
        fn = first_nonzero(diff)
        mx = max(abs(int(c)) for c in le.coeffs()) if le.coeffs() else 0
        a0 = rhs[-1][2]
        le2, ri2 = side_polys(lhs, rhs, L, swap=(a0, a0 + 2))
        fn2 = first_nonzero(le2 - ri2)
        print("   %-14s difference: %s (largest |coefficient| of a side %d); control f(%d) -> f(%d): first nonzero at Q^%s %s" %
              (name, "zero up to Q^%d" % (L - 1) if fn is None else "NONZERO at Q^%d" % fn, mx, a0, a0 + 2, fn2, el()))
        sys.stdout.flush()


def part_c(L=2001):
    print("\n(c) Theorem 112 and Corollary 8 with a_k, b_k (v103 §1: x_{k+2} = Q^{k+2} x_k + Q x_{k+1}), exactly to Q^%d" % (L - 1))
    K = 2 * int((L) ** 0.5) + 10
    a = [flint.fmpz_poly([1]), flint.fmpz_poly([0])]
    b = [flint.fmpz_poly([0]), flint.fmpz_poly([1])]
    for k in range(K):
        for x in (a, b):
            x.append(trunc(shift(x[k], k + 2, L) + shift(x[k + 1], 1, L), L))
    # 1/(Q)_n
    inv = [flint.fmpz_poly([1])]
    geo = flint.fmpz_poly([1])
    for n in range(1, K + 2):
        g = flint.fmpz_poly([1 if i % n == 0 else 0 for i in range(L)])
        geo = trunc(geo * g, L)
        inv.append(geo)
    eta = poly(eta_ser(L)[0], L)

    def S1(x):       # sum_i Q^{i^2-i} x_{2i}/(Q)_{2i}
        return sum((shift(trunc(x[2 * i] * inv[2 * i], L), i * i - i, L) for i in range(K // 2) if i * i - i < L), flint.fmpz_poly(0))

    def S2(x):       # sum_i Q^{i^2} x_{2i+1}/(Q)_{2i+1}
        return sum((shift(trunc(x[2 * i + 1] * inv[2 * i + 1], L), i * i, L) for i in range(K // 2) if i * i < L), flint.fmpz_poly(0))

    def S3(x):       # sum_{i>=1} Q^{(i-1)(i-2)} x_{2i}/(Q)_{2i-1}
        return sum((shift(trunc(x[2 * i] * inv[2 * i - 1], L), (i - 1) * (i - 2), L) for i in range(1, K // 2) if (i - 1) * (i - 2) < L),
                   flint.fmpz_poly(0))

    def S4(x):       # sum_i Q^{(i-1)^2} x_{2i+1}/(Q)_{2i}
        return sum((shift(trunc(x[2 * i + 1] * inv[2 * i], L), (i - 1) ** 2, L) for i in range(K // 2) if (i - 1) ** 2 < L), flint.fmpz_poly(0))
    table = [("S1", S1, (0, (1, 1)), (1, (3, 1))), ("S2", S2, (4, (4, 1)), (0, (2, 1))), ("S3", S3, (2, (1, 3)), (1, (2, 4))),
             ("S4", S4, (3, (1, 4)), (1, (2, 3)))]
    sums = {}
    for nm, fn, ta, tb in table:
        for lab, x, (sh, (r, s)) in (("a", a, ta), ("b", b, tb)):
            val = trunc(fn(x) * eta, L)
            sums[(nm, lab)] = fn(x)
            ref = shift(poly(N_ser(r, s, L)[0], L), sh, L)
            d = first_nonzero(trunc(val - ref, L))
            print("   Theorem 112: (Q)_inf %s[%s] = Q^%d N(%d,%d): %s" % (nm, lab, sh, r, s, "holds to Q^%d" % (L - 1) if d is None else "FAILS at Q^%d" % d))
    # Rogers' series z00, z01, z10, z11 as q-series
    def zser(shf, odd):
        out = flint.fmpz_poly(0)
        for j in range(0, K // 2):
            e = j * j + shf * j
            if e >= L:
                break
            out += shift(inv[2 * j + odd], e, L)
        return trunc(out, L)
    z00, z01, z10, z11 = zser(0, 0), zser(1, 1), zser(1, 0), zser(2, 1)
    up = {lab: sums[("S1", lab)] for lab in "ab"}
    um = {lab: sums[("S2", lab)] for lab in "ab"}
    vp = {lab: sums[("S3", lab)] for lab in "ab"}
    vm = {lab: sums[("S4", lab)] for lab in "ab"}
    # Theorem 111's right sides (with Q^-2 handled by multiplying by Q^2): A*, B* for F1 l=1, l=2; F3 l=1, l=2 (times Q^2)
    comps = [("F1 l=1", lambda X: z00 * up[X] - z01 * um[X], 0, ([(1, 0, 1), (1, 3, 29)], [(-1, 0, 15)])),
             ("F1 l=2", lambda X: z10 * um[X] - shift(z11 * up[X], 1, L), 0, ([(-1, 1, 15)], [(1, 0, 13), (-1, 2, 27)])),
             ("F3 l=1", lambda X: -(z00 * vp[X] - z01 * vm[X]), 2, ([(-1, 0, 11), (1, 3, 31)], [(1, 1, 25)])),
             ("F3 l=2", lambda X: shift(z11 * vp[X], 1, L) - z10 * vm[X], 2, ([(1, 2, 25)], [(-1, -1, 3), (1, 0, 17)]))]
    for nm, F, q2, (ra, rb) in comps:
        for lab, rr in (("A*", ra), ("B*", rb)):
            X = "a" if lab == "A*" else "b"
            lhs = trunc(F(X) * eta, L)            # = Q^{q2} (Q)_inf * (A* or B*)
            rhs = flint.fmpz_poly(0)
            for sg, sh, aa in rr:
                rhs += sg * shift(poly(f_ser(aa, L)[0], L), sh + q2, L)
            d = first_nonzero(trunc(lhs - rhs, L))
            print("   Corollary 8 + M14: (Q)_inf %s for %s from a_k, b_k = theta series of v106: %s" % (lab, nm, "holds to Q^%d" % (L - 1)
                  if d is None else "FAILS at Q^%d" % d))
    print("   %s" % el())


# ------------------------------------------------------------------ (S) numerically
def theta(tau, A, B, g1, g2, R=None):
    """theta_{L+g}(tau) = sum_{m,s} e(tau (A (m+g1)^2 + B (s+g2)^2)), a product of two unary sums"""
    def unary(C, g):
        s, n = mp.mpc(0), 0
        tot = mp.mpc(0)
        while True:
            t = mp.mpc(0)
            for m in ((0,) if n == 0 else (n, -n)):
                t += mp.exp(2j * mp.pi * tau * C * (m + g) ** 2)
            tot += t
            if n > 3 and abs(t) < mp.mpf(10) ** (-mp.mp.dps - 3):
                return tot
            n += 1
    return unary(A, g1) * unary(B, g2)


def rand_matrix(rng, N, mode, cmax=30):
    """mode 'G': A in Gamma(N); 'Gout': A in Gamma(N/2) \\ Gamma(N) (N/2 given as N); 'G0': A in Gamma0(N) \\ Gamma(N)"""
    while True:
        k = rng.randint(1, cmax)
        c = N * k * rng.choice((1, -1))
        if mode == "G0":
            d = rng.randint(2, 10 ** 6)
            if d % N in (1, N - 1):
                continue
        else:
            d = 1 + N * rng.randint(-10 ** 4, 10 ** 4)
        if gcd(c, d) != 1:
            continue
        a0 = pow(d, -1, abs(c))
        # a = a0 + t c, b = (a d - 1)/c; choose t so that b = 0 mod N (possible when d = 1 mod N)
        for t in range(0, N + 1):
            a = a0 + t * c
            if (a * d - 1) % c:
                continue
            b = (a * d - 1) // c
            if mode == "G0" or b % N == 0:
                return a, b, c, d


def part_d(dps=40):
    mp.mp.dps = dps
    rng = random.Random(20261205)
    lat = [(15, 35, 30, 70), (6, 70, 12, 140)]
    print("\n(d) (S): max |theta_{L+g}(A tau) - (c tau + d) theta_{L+g}(tau)| over 6 cosets each, tau with |c tau + d| = 1; %d digits" % dps)
    for mode, N, nA in (("G", 840, 10), ("G", 420, 4), ("G0", 840, 4)):
        lab = {"G": "Gamma(%d)" % N, "G0": "Gamma0(840) minus Gamma(840)"}[mode]
        for _ in range(nA):
            a, b, c, d = rand_matrix(rng, N, mode)
            if mode == "G" and N == 420 and a % 840 == 1 and b % 840 == 0 and c % 840 == 0:
                continue
            ph = mp.mpf(rng.uniform(0.6, 2.5))
            tau = (-d + (1 if c > 0 else -1) * mp.exp(1j * ph)) / c     # Im tau = sin(ph)/abs(c) > 0, abs(c tau + d) = 1
            At = (a * tau + b) / (c * tau + d)
            out = []
            for (A, B, g1, g2) in lat:
                worst, size = mp.mpf(0), mp.mpf(0)
                for _ in range(6):
                    gam = (mp.mpf(rng.randrange(g1)) / g1, mp.mpf(rng.randrange(g2)) / g2)
                    v1 = theta(At, A, B, *gam)
                    v0 = theta(tau, A, B, *gam)
                    worst = max(worst, abs(v1 - (c * tau + d) * v0))
                    size = max(size, abs(v0))
                out.append("%s (values up to %s)" % (mp.nstr(worst, 3), mp.nstr(size, 3)))
            print("   %-28s A = (%d, %d; %d, %d), Im tau = %s: 15m^2+35s^2: %s; 6m^2+70s^2: %s %s" % (lab, a, b, c, d,
                  mp.nstr(mp.im(tau), 3), out[0], out[1], el()))
            sys.stdout.flush()


if __name__ == "__main__":
    {"a": part_a, "b": lambda: part_b(int(sys.argv[2]) if len(sys.argv) > 2 else 18600), "c": part_c, "d": lambda: part_d(int(sys.argv[2]) if len(sys.argv) > 2 else 40)}[sys.argv[1]]()
