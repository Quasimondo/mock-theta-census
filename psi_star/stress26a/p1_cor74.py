# 26a, Priority 1: v213 Theorem 226 as an identity of rational functions, Corollary 74, Lemma P254 / Corollary 76,
# all for j < 160, modulo two 62-bit primes at random points of F_p (a random point is a test of the identity of
# rational functions: a nonzero rational function of bounded degree vanishes at few points).
#   Theorem 226: c_j(y0) = 2^j a_j(1/2, 1/4; 1/y0)
#   Corollary 74: a_j(0, 0; (1-s)/s) = e_j(s), sum e_j h^j = exp(sum_k B_{2k} h^{2k-1} Li_{2-2k}(s)/(2k)!)
#   Lemma P254: a_j(1-A, 1/2-B; -1-y) = (-1)^j a_j(A, B; y);  Corollary 76: c_j(-y0/(1+y0)) = (-1)^j c_j(y0)
import random, time
from flint import nmod_poly, fmpq
from coeffs26 import recipe_R, recipe_S, pvals, frac, primes_with, bern

def e_series(s, p, J):
    """[h^j] exp(sum_k B_{2k} h^{2k-1} Li_{2-2k}(s)/(2k)!), Li_{-n}(s) = p_n(s/(1-s))"""
    y = s * pow(1 - s, -1, p) % p
    pv = pvals(y, p, 2 * J + 2)
    fact = [1]
    for i in range(1, 2 * J + 4): fact.append(fact[-1] * i % p)
    L = [0] * J
    k = 1
    while 2 * k - 1 < J:
        L[2 * k - 1] = frac(bern(2 * k), p) * pv[2 * k - 2] % p * pow(fact[2 * k], -1, p) % p
        k += 1
    # exp of a power series with zero constant term: E' = L' E
    E = [1] + [0] * (J - 1)
    for n in range(1, J):
        E[n] = sum(i * L[i] * E[n - i] for i in range(1, n + 1)) % p * pow(n, -1, p) % p
    return E

if __name__ == "__main__":
    t0 = time.time(); rng = random.Random(2626); J = 160
    for p in primes_with(5, 2, 2**62):
        bad226 = bad74 = bad254 = bad76 = 0; npts = 0
        for trial in range(3):
            y0 = rng.randrange(2, p - 2)
            R = recipe_R(y0, p, J); S = recipe_S(fmpq(1, 2), fmpq(1, 4), pow(y0, -1, p), p, J)
            bad226 += sum(1 for j in range(J) if R[j] != S[j] * pow(2, j, p) % p)
            y1 = (-y0 * pow(1 + y0, -1, p)) % p
            R1 = recipe_R(y1, p, J)
            bad76 += sum(1 for j in range(J) if R1[j] != (R[j] if j % 2 == 0 else (-R[j]) % p))
            s = rng.randrange(2, p - 2)
            A74 = recipe_S(fmpq(0), fmpq(0), (1 - s) * pow(s, -1, p) % p, p, J)
            bad74 += sum(1 for x, y in zip(A74, e_series(s, p, J)) if x != y)
            A, B = fmpq(rng.randrange(-9, 10), rng.randrange(1, 9)), fmpq(rng.randrange(-9, 10), rng.randrange(1, 9))
            y = rng.randrange(2, p - 2)
            X1 = recipe_S(A, B, y, p, J); X2 = recipe_S(1 - A, fmpq(1, 2) - B, (-1 - y) % p, p, J)
            bad254 += sum(1 for j in range(J) if X2[j] != (X1[j] if j % 2 == 0 else (-X1[j]) % p))
            npts += 1
        print("p = %d: %d random points each, j < %d: mismatches Theorem 226: %d, Corollary 74: %d, Lemma P254: %d, Corollary 76: %d [%.0f s]"
              % (p, npts, J, bad226, bad74, bad254, bad76, time.time() - t0), flush=True)
