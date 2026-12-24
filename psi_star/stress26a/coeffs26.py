# 26a: the coefficients a_j, b_j (= alpha_j, beta_j) by the two recipes of v213, exactly, through arithmetic modulo
# primes p with sqrt(5) resp. sqrt(-3) in F_p (both square roots: both embeddings of Q(sqrt5), Q(sqrt-3)).
#  Recipe (R) (v190 section 3): c_j(w0) = [tau^j] < e^{S(X,tau)} >, <X^{2m}> = (2m-1)!! (tau/Phi'')^m, Phi'' = -1 - y0/2,
#     S = (1/tau) sum_{m>=3} Li_{2-m} X^m/(2 m!) + X/2 + sum_{m>=1} Li_{1-m} X^m/(2 m!) + tau/8
#         + sum_{k>=1} B_{2k} (2 tau)^{2k-1}/(2k)! sum_{m>=0} Li_{2-2k-m} X^m/m!,     Li_{-n} = p_n(y0)
#     a_j = c_j at y0 = phi, b_j = c_j at y0 = e^{2 pi i/3}.
#  Recipe (S) (v45, v213 notation): a_j(A,B;y) = [h^j] < e^{S(t,h)} >, <t^{2m}> = (2m-1)!! (h/D)^m, D = A + y,
#     S = (1/h) sum_{m>=3} phi_m t^m/m! + sum_{m>=1} l_m t^m/m! - h/24 - sum_k B_{2k} h^{2k-1}/(2k)! sum_{m>=0} p_{2k+m-2}(y) t^m/m!
#     phi_m = -p_{m-2}(y), l_1 = B + y/2, l_m = p_{m-1}(y)/2;  alpha_j = 2^j a_j(1/2,1/4;(sqrt5-1)/2), beta_j at y = e^{-2 pi i/3}.
# Both: X = s Y (resp. t = s Y), tau = h = s^2, so S = sum_k s^k S_k(Y); e^S by E_k = (1/k) sum_i i S_i E_{k-i}; then the
# Gaussian average of E_{2j} with <Y^{2m}> = (2m-1)!!/v^m.
import sys, time, math, random
from flint import nmod_poly, nmod, fmpq, fmpz

def bern(n):
    return fmpq.bernoulli(n)

def sqrt_mod(a, p):
    a %= p
    if pow(a, (p - 1) // 2, p) != 1: return None
    # Tonelli-Shanks
    q, s = p - 1, 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1: z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1: t2 = t2 * t2 % p; i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r

def pvals(y, p, nmax):
    """p_n(y) mod p for n = 0..nmax, p_0 = y, p_{n+1} = y(1+y) p_n'"""
    P = nmod_poly([0, 1], p); w = nmod_poly([0, 1, 1], p)
    out = []
    for n in range(nmax + 1):
        out.append(int(P(nmod(y, p))))
        P = w * P.derivative()
    return out

def frac(q, p):
    return int(q.p) * pow(int(q.q), -1, p) % p

def average(Sk, v, p, J):
    """[s^{2j}] < exp(sum_k s^k S_k(Y)) >, <Y^{2m}> = (2m-1)!!/v^m, j < J"""
    K = 2 * J - 2
    E = [nmod_poly([1], p)]
    for k in range(1, K + 1):
        acc = nmod_poly([], p)
        for i in range(1, k + 1):
            acc += Sk[i] * E[k - i] * i
        E.append(acc * pow(k, -1, p))
    vinv = pow(v, -1, p)
    maxdeg = max(e.degree() for e in E) + 2
    mom = [1] * (maxdeg // 2 + 2)
    for m in range(1, len(mom)): mom[m] = mom[m - 1] * (2 * m - 1) % p * vinv % p
    out = []
    for j in range(J):
        c = E[2 * j].coeffs()
        out.append(sum(int(c[2 * m]) * mom[m] for m in range(0, (len(c) + 1) // 2)) % p)
    return out

def recipe_R(y0, p, J):
    K = 2 * J - 2
    pv = pvals(y0, p, K + 4)
    Li = lambda n: pv[-n]          # Li_{n}, n <= 0
    fact = [1]
    for i in range(1, 3 * K + 10): fact.append(fact[-1] * i % p)
    inv = lambda a: pow(a, -1, p)
    half = inv(2)
    Sk = [None] + [[0] * (3 * K + 4) for _ in range(K)]
    for m in range(3, K + 3):              # (1/tau) Li_{2-m} X^m/(2 m!): s^{m-2} Y^m
        Sk[m - 2][m] += Li(2 - m) * half % p * inv(fact[m])
    Sk[1][1] += half                       # X/2
    for m in range(1, K + 1):              # Li_{1-m} X^m/(2 m!)
        Sk[m][m] += Li(1 - m) * half % p * inv(fact[m])
    Sk[2][0] += inv(8)                     # tau/8
    k = 1
    while 4 * k - 2 <= K:
        cB = frac(bern(2 * k), p) * pow(2, 2 * k - 1, p) % p * inv(fact[2 * k]) % p
        for m in range(0, K - (4 * k - 2) + 1):
            Sk[4 * k - 2 + m][m] += cB * Li(2 - 2 * k - m) % p * inv(fact[m])
        k += 1
    Sk = [None] + [nmod_poly([c % p for c in row], p) for row in Sk[1:]]
    v = (-1 - y0 * half) % p
    return average(Sk, v, p, J)

def recipe_S(A, B, y, p, J):
    """a_j(A, B; y) mod p, A, B fmpq"""
    K = 2 * J - 2
    pv = pvals(y, p, K + 4)
    fact = [1]
    for i in range(1, 3 * K + 10): fact.append(fact[-1] * i % p)
    inv = lambda a: pow(a, -1, p)
    Am, Bm = frac(A, p), frac(B, p)
    Sk = [None] + [[0] * (3 * K + 4) for _ in range(K)]
    for m in range(3, K + 3):              # (1/h) phi_m t^m/m!: s^{m-2} Y^m, phi_m = -p_{m-2}
        Sk[m - 2][m] += -pv[m - 2] * inv(fact[m])
    Sk[1][1] += (Bm + y * inv(2)) % p      # l_1 t
    for m in range(2, K + 1):
        Sk[m][m] += pv[m - 1] * inv(2) % p * inv(fact[m])
    Sk[2][0] += -inv(24)
    k = 1
    while 4 * k - 2 <= K:
        cB = frac(bern(2 * k), p) * inv(fact[2 * k]) % p
        for m in range(0, K - (4 * k - 2) + 1):
            Sk[4 * k - 2 + m][m] += -cB * pv[2 * k + m - 2] % p * inv(fact[m])
        k += 1
    Sk = [None] + [nmod_poly([c % p for c in row], p) for row in Sk[1:]]
    v = (Am + y) % p
    return average(Sk, v, p, J)

def primes_with(d, count, start, seed=26):
    """primes p > start with d a square mod p"""
    from sympy import nextprime
    out = []; p = start
    while len(out) < count:
        p = nextprime(p)
        if sqrt_mod(d, p) is not None: out.append(p)
    return out

def both(point, p, J):
    """returns (R, S) lists mod p for the two embeddings; point 'a' (sqrt5) or 'b' (sqrt-3)"""
    d = 5 if point == 'a' else p - 3
    r = sqrt_mod(d, p); res = []
    for rr in (r, p - r):
        h = pow(2, -1, p)
        if point == 'a':
            y0 = (1 + rr) * h % p                 # phi
            yS = (rr - 1) * h % p                 # 1/phi
        else:
            y0 = (-1 + rr) * h % p                # e^{2 pi i/3}
            yS = (-1 - rr) * h % p                # e^{-2 pi i/3}
        R = recipe_R(y0, p, J)
        S = recipe_S(fmpq(1, 2), fmpq(1, 4), yS, p, J)
        S = [s * pow(2, j, p) % p for j, s in enumerate(S)]
        res.append((R, S))
    return r, res

def ratrec(a, m):
    """rational reconstruction of a mod m with |num|, den <= sqrt(m/2); None if it fails"""
    a %= m
    B = math.isqrt(m // 2)
    r0, r1, t0, t1 = m, a, 0, 1
    while r1 > B:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    if t1 == 0 or abs(t1) > B: return None
    if math.gcd(r1, abs(t1)) != 1: return None
    return fmpq(r1, t1) if t1 > 0 else fmpq(-r1, -t1)

def exact(point, J, nprimes, bits=62, check=True):
    """alpha_j = r_j + s_j sqrt5 (point 'a') or beta_j = r_j + s_j sqrt(-3) (point 'b'), j < J, from recipe (R);
    recipe (S) is compared with (R) modulo every prime used. Returns lists r, s of fmpq and the number of mismatches."""
    d = 5 if point == 'a' else -3
    ps = primes_with(d, nprimes, 2**bits)
    M = 1; Rr = [0] * J; Rs = [0] * J; mism = 0
    for p in ps:
        r, res = both(point, p, J)
        (R1, S1), (R2, S2) = res
        mism += sum(1 for x, y in zip(R1, S1) if x != y) + sum(1 for x, y in zip(R2, S2) if x != y)
        i2 = pow(2, -1, p); ir = pow(2 * r, -1, p)
        rj = [(x + y) * i2 % p for x, y in zip(R1, R2)]
        sj = [(x - y) * ir % p for x, y in zip(R1, R2)]
        # CRT
        inv = pow(M, -1, p)
        for j in range(J):
            Rr[j] = Rr[j] + M * ((rj[j] - Rr[j]) * inv % p)
            Rs[j] = Rs[j] + M * ((sj[j] - Rs[j]) * inv % p)
        M *= p
    rr = [ratrec(x, M) for x in Rr]; ss = [ratrec(x, M) for x in Rs]
    return rr, ss, mism, M
