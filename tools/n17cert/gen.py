"""Certificates for v261 Corollary 125 (4): for a pair (r, l) (r odd, l prime, l not dividing r) a monic
factor g of Phi_r mod l of degree f = ord_r(l) and U, V in F[t], F = F_l[x]/(g), with
U*A_r + V*B_r = 1.  The checker `chk` below mirrors the Lean checker `n17_chk` operation by operation
(packed integers, Kronecker substitution)."""
import sys, pickle, os
from math import gcd
import flint
from sympy import factorint, n_order

CB = 360


def bitlen(n):
    return n.bit_length()


def rep(D, n):
    return (D**n - 1) // (D - 1)


def mask(K, k, n):
    return (2**k - 1) * rep(2**K, n)


def comb(chunks):
    acc = 0
    for c in chunks:
        acc = acc * 2**CB + c
    return acc


def to_chunks(N):
    out = []
    while N > 0:
        out.append(N % 2**CB)
        N >>= CB
    return out[::-1]


def lg(n):
    # largest j+1 with 2^j < n (0 if none), fuel 16
    for j in range(15, -1, -1):
        if 2**j < n:
            return j + 1
    return 0


def spr_round(w, K, n, b, x):
    nb = (n + 2 * b - 1) // (2 * b)
    Mlo = (2**(b * w) - 1) * rep(2**(2 * b * K), nb)
    return (x & Mlo) + ((x & (Mlo << (b * w))) << (b * (K - w)))


def spread(w, K, n, x):
    j = lg(n)
    while j > 0:
        j -= 1
        x = spr_round(w, K, n, 2**j, x)
    return x


def pack(digs, w):
    return sum(c << (w * i) for i, c in enumerate(digs))


class Ctx:
    pass


def dd(c, N):
    return ((N * c.mu) >> c.s) & c.mq


def bar(c, mHi, mQ, P, W0):
    T1 = ((P >> c.fK) & mHi) * c.Mn
    Q = ((max(T1 - c.l * dd(c, T1), 0)) >> c.f1K) & mQ
    T = P + c.G * Q
    W2 = dd(c, T)
    return Q, W0 + W2, max(T - c.l * W2, 0)


def vmul(c, a, b):
    P = a * b
    Q, W, rem = bar(c, c.mH1, c.mk, P, 0)
    ok = (P + c.G * Q == rem + c.l * W) and (Q & c.mk == Q) and (W & c.mw == W) and (rem & c.mk == rem)
    c.nv += 1
    return rem if ok else None


def seq(c, Y, Y2, n, p, cc):
    out = []
    for _ in range(n):
        m1 = vmul(c, p, Y)
        if m1 is None: return None
        m2 = vmul(c, cc, m1)
        if m2 is None: return None
        c2 = vmul(c, m2, p + (c.l - 1))
        if c2 is None: return None
        p2 = vmul(c, p, Y2)
        if p2 is None: return None
        out.append((p, cc))
        p, cc = p2, c2
    out.append((p, cc))
    return out


def is_pr(q):
    if q < 2: return False
    m = 2
    while m * m <= q:
        if q % m == 0: return False
        m += 1
    return True


def asm(S, L):
    acc = 0
    for a in reversed(L):
        acc = a + S * acc
    return acc


def chk(C, verbose=False):
    r, l, f, K, k, s, mu = C['r'], C['l'], C['f'], C['K'], C['k'], C['s'], C['mu']
    d = (r - 1) // 2
    m = 2 * f
    c = Ctx()
    c.nv = 0
    c.K, c.k, c.f, c.l, c.mu, c.s = K, k, f, l, mu, s
    c.G = spread(k, K, f + 1, comb(C['G']))
    c.Mn = spread(k, K, f, comb(C['M']))
    nt = 2 * d * m + 2 * m + 2
    c.mk = mask(K, k, f)
    c.mw = mask(K, K - k - 1, nt)
    c.mq = mask(K, K - s, nt)
    c.fK = f * K
    c.f1K = (f - 1) * K
    c.mH1 = 2**(f * K) - 1
    S = 2**(K * m)
    cond = (r % 2 == 1 and 3 <= r and 1 <= f and 1 <= k and l <= 2**k and k + 2 <= K and s <= K
            and (4 * d * f + 5 * f + 1) * 4**k < 2**K
            and c.G & mask(K, k, f + 1) == c.G and (c.G >> (f * K)) == 1)
    if not cond:
        if verbose: print("cond fails")
        return False
    Y0 = vmul(c, 1, 2**K)
    if Y0 is None: return False
    Y2 = vmul(c, Y0, Y0)
    if Y2 is None: return False
    LA = seq(c, Y0, Y2, d, Y0, 1)
    if LA is None: return False
    U0 = vmul(c, LA[d - 1][0], Y0)
    if U0 is None: return False
    if vmul(c, U0, Y0) != 1: return False
    U2 = vmul(c, U0, U0)
    if U2 is None: return False
    LB = seq(c, U0, U2, d, U0, 1)
    if LB is None: return False
    # units
    prod = 1
    for q, wc in C['inv']:
        w = spread(k, K, f, comb(wc))
        if not (is_pr(q) and r % q == 0 and w & c.mk == w): return False
        if vmul(c, w, LA[(r // q - 1) // 2][0] + (l - 1)) != 1: return False
        prod *= q
    if prod**r % r != 0: return False
    # Bezout
    Up = spread(f * K, m * K, d, spread(k, K, d * f, comb(C['U'])))
    Vp = spread(f * K, m * K, d, spread(k, K, d * f, comb(C['V'])))
    mU = c.mk * rep(S, d)
    mQ2 = c.mk * rep(S, 2 * d)
    mH2 = (2**(f * K) - 1) * rep(S, 2 * d)
    Ap = asm(S, [x[1] for x in LA])
    Bp = asm(S, [x[1] for x in LB][::-1])
    P = Up * Ap + Vp * Bp
    W0 = dd(c, P)
    Q, W, rem = bar(c, mH2, mQ2, max(P - l * W0, 0), W0)
    ok = (P + c.G * Q == 1 + l * W and Up & mU == Up and Vp & mU == Vp and Q & mQ2 == Q and W & c.mw == W)
    if verbose: print("vmuls", c.nv, "bits", K * f, "big bits", K * m * 2 * d)
    return ok


# ---------------------------------------------------------------------------------------------
# the mathematics: find g, U, V


def cyclo_factors(r, l):
    """monic irreducible factors of Phi_r mod l (as coefficient lists, low first)"""
    P = flint.nmod_poly([1], l)
    x = flint.nmod_poly([0, 1], l)
    # Phi_r = prod_{d | r} (x^d - 1)^{mu(r/d)}
    from sympy import mobius, divisors
    num = flint.nmod_poly([1], l); den = flint.nmod_poly([1], l)
    for dd_ in divisors(r):
        mu_ = mobius(r // dd_)
        if mu_ == 1: num *= x**dd_ - 1
        elif mu_ == -1: den *= x**dd_ - 1
    Phi = num // den
    assert Phi * den == num
    return [[int(cf) for cf in g.coeffs()] for g, e in Phi.factor()[1]]


def find(r, l):
    d = (r - 1) // 2
    f = n_order(l, r)
    mctx = flint.fmpz_mod_poly_ctx(l)
    for g in cyclo_factors(r, l):
        assert len(g) == f + 1 and g[-1] == 1
        F = flint.fq_default_ctx(l, modulus=mctx(g))
        x = F.gen() if f > 1 else F((-g[0]) % l)
        assert sum(F(g[i]) * x**i for i in range(f + 1)) == 0
        u = x**(r - 1)
        PF = flint.fq_default_poly_ctx(F)

        def coefs(y):
            cs = [F(1)]; p = y
            for n in range(d):
                cs.append(cs[-1] * (p * y) * (p - 1))
                p = p * y * y
            return cs
        ca = coefs(x); cbv = coefs(u)
        A = PF(ca); Bq = PF(cbv[::-1])
        gg, U, V = A.xgcd(Bq)
        if gg.degree() != 0:
            continue
        assert gg == PF([F(1)])
        assert U * A + V * Bq == PF([F(1)])

        def lst(e):
            L = [int(t) for t in e.to_list()] if f > 1 else [int(e.to_list()[0])] if hasattr(e, 'to_list') else [int(e)]
            return L + [0] * (f - len(L))
        Ul = [lst(cf) for cf in U.coeffs()]; Vl = [lst(cf) for cf in V.coeffs()]
        assert len(Ul) <= d and len(Vl) <= d
        Ul += [[0] * f] * (d - len(Ul)); Vl += [[0] * f] * (d - len(Vl))
        invs = []
        for q in sorted(factorint(r)):
            e = x**(r // q) - 1
            assert e != 0
            invs.append((q, lst(e.inverse())))
        # Barrett multiplier: -(x^(2f-1) div g) mod l
        X = flint.nmod_poly([0, 1], l)
        Mq = (X**(2 * f - 1)) // flint.nmod_poly(g, l)
        Ml = [(-int(cf)) % l for cf in Mq.coeffs()]
        Ml += [0] * (f - len(Ml))
        return dict(r=r, l=l, f=f, g=g, U=Ul, V=Vl, inv=invs, Mn=Ml)
    return None


def make(r, l):
    D = find(r, l)
    if D is None: return None
    f = D['f']; d = (r - 1) // 2
    k = max(bitlen(l - 1), 1)
    kd = max(bitlen(f * (f + 1) * (l - 1)**3), bitlen(2 * d * f * (l - 1)**2 + 1), k + 2)
    s = kd + bitlen(l)
    mu = 2**s // l + 1
    K = 2 * kd + 2
    C = dict(r=r, l=l, f=f, K=K, k=k, s=s, mu=mu,
             G=to_chunks(pack(D['g'], k)), M=to_chunks(pack(D['Mn'], k)),
             U=to_chunks(pack([x for row in D['U'] for x in row], k)),
             V=to_chunks(pack([x for row in D['V'] for x in row], k)),
             inv=[(q, to_chunks(pack(w, k))) for q, w in D['inv']])
    return C


if __name__ == '__main__':
    import time
    for (r, l) in [(5, 29), (9, 5), (15, 7), (9, 19), (11, 23), (15, 31), (21, 5), (45, 7), (97, 101)]:
        t0 = time.time()
        C = make(r, l)
        t1 = time.time()
        print(r, l, 'f', C['f'], 'K', C['K'], chk(C, True), round(t1 - t0, 2), round(time.time() - t1, 2))
