# 26a: exact coefficients, own code.
#   O(q) = sum_m q^{m(m+1)/2}/(q^2;q^2)_m = sum OE(n) q^n,
#   g_i(tau) = sum_m i^m q^{m(m+1)/2}/(q^2;q^2)_m = sum (R_k + i I_k) q^k   (q = e^{-tau}; v211 notation),
# computed modulo primes p < 2^40 (strided prefix sums in numpy int64) and recombined by CRT (symmetric residues).
# Checks: OE(n) for n <= 2000 by a second, independent method (python-flint fmpz_poly power series, exact);
# and the identity g_1 = O, i.e. R + I-part with all signs +1 equals OE, comes for free from the first part.
import sys, time, pickle, math
import numpy as np
from sympy import prevprime

def series_mod(N, p):
    P = np.zeros(N, dtype=np.int64); P[0] = 1
    O = np.zeros(N, dtype=np.int64); Rr = np.zeros(N, dtype=np.int64); Ii = np.zeros(N, dtype=np.int64)
    m = 0
    while True:
        T = m * (m + 1) // 2
        if T >= N: break
        if m >= 1:
            s = 2 * m
            L = (N + s - 1) // s * s
            Q = np.zeros(L, dtype=np.int64); Q[:N] = P
            Q = np.cumsum(Q.reshape(-1, s), axis=0) % p
            P = Q.reshape(-1)[:N]
        seg = P[:N - T]
        O[T:] = (O[T:] + seg) % p
        sgn = 1 if (m // 2) % 2 == 0 else -1          # i^m = sgn (m even), sgn*i (m odd)
        if m % 2 == 0: Rr[T:] = (Rr[T:] + sgn * seg) % p
        else: Ii[T:] = (Ii[T:] + sgn * seg) % p
        m += 1
    return O, Rr, Ii

def crt(res, ps):
    M = 1; X = [0] * len(res[0])
    for r, p in zip(res, ps):
        inv = pow(M, -1, p); rl = r.tolist()
        X = [x + M * (((ri - x) * inv) % p) for x, ri in zip(X, rl)]
        M *= p
    h = M // 2
    return [x - M if x > h else x for x in X], M

def compute(N, nprimes):
    ps = []; p = 2**40
    while len(ps) < nprimes:
        p = prevprime(p); ps.append(p)
    rO, rR, rI = [], [], []
    for p in ps:
        O, R, I = series_mod(N, p); rO.append(O); rR.append(R); rI.append(I)
    OE, M = crt(rO, ps); R, _ = crt(rR, ps); I, _ = crt(rI, ps)
    return OE, R, I, M

def check_small(OE, n=2000):
    from flint import fmpz_poly
    q = fmpz_poly([0, 1]); tot = fmpz_poly([0]); P = fmpz_poly([1]); m = 0
    while m * (m + 1) // 2 < n:
        if m >= 1:
            inv = fmpz_poly([1] + [0] * (2 * m - 1) + [-1])
            # divide by (1 - q^{2m}) as a power series: multiply by sum q^{2mk}
            geo = fmpz_poly([1 if (k % (2 * m) == 0) else 0 for k in range(n)])
            P = (P * geo)
            P = fmpz_poly(P.coeffs()[:n])
        T = m * (m + 1) // 2
        tot += fmpz_poly([0] * T + P.coeffs()[:n - T])
        m += 1
    c = tot.coeffs()[:n]
    return all(int(c[k]) == OE[k] for k in range(n))

if __name__ == "__main__":
    N = int(sys.argv[1]); npr = int(sys.argv[2])
    t0 = time.time()
    OE, R, I, M = compute(N, npr)
    mx = max(abs(x) for x in OE[-10:])
    print("N = %d, %d primes: modulus %d bits, |OE(N-1)| %d bits (need < modulus - 2)" % (N, npr, M.bit_length(), mx.bit_length()))
    print("check against fmpz_poly for n < 2000:", check_small(OE))
    print("OE(0..12):", OE[:13], "; R_k + i I_k (k < 8):", list(zip(R[:8], I[:8])))
    pickle.dump(dict(OE=OE, R=R, I=I), open("oe_%d.pkl" % N, "wb"))
    print("[%.0f s]" % (time.time() - t0))
