# 26a, Priority 1: v213 Theorem 226 (a_j = alpha_j, b_j = beta_j), Corollaries 74-76, for j < 170:
# recipe (R) of v190 against recipe (S) of v45/v213, both modulo 2 x NP primes (both embeddings), then the exact
# values in Q(sqrt5), Q(sqrt-3) by CRT and rational reconstruction, confirmed by reconstructing twice (from the
# first NP-20 primes and from all). Corollary 76: r_j = 0 for odd j and s_j = 0 for even j. Saved to coeffs_<pt>.pkl.
import sys, time, pickle
from coeffs26 import *

if __name__ == "__main__":
    pt = sys.argv[1]; J = int(sys.argv[2]); NP = int(sys.argv[3])
    t0 = time.time()
    d = 5 if pt == 'a' else -3
    ps = primes_with(d, NP, 2**62)
    M = 1; Rr = [0] * J; Rs = [0] * J; mism = 0; snap = None
    for i, p in enumerate(ps):
        r, res = both(pt, p, J)
        (R1, S1), (R2, S2) = res
        mism += sum(1 for x, y in zip(R1, S1) if x != y) + sum(1 for x, y in zip(R2, S2) if x != y)
        i2 = pow(2, -1, p); ir = pow(2 * r, -1, p)
        rj = [(x + y) * i2 % p for x, y in zip(R1, R2)]
        sj = [(x - y) * ir % p for x, y in zip(R1, R2)]
        inv = pow(M, -1, p)
        for j in range(J):
            Rr[j] += M * ((rj[j] - Rr[j]) * inv % p)
            Rs[j] += M * ((sj[j] - Rs[j]) * inv % p)
        M *= p
        if i == NP - 21: snap = (list(Rr), list(Rs), M)
    print("point %s, j < %d, %d primes of 62 bits, both embeddings: recipe (R) against recipe (S): %d mismatches in %d comparisons [%.0f s]"
          % (pt, J, NP, mism, 4 * NP * J // 2, time.time() - t0))
    rr = [ratrec(x, M) for x in Rr]; ss = [ratrec(x, M) for x in Rs]
    rr2 = [ratrec(x, snap[2]) for x in snap[0]]; ss2 = [ratrec(x, snap[2]) for x in snap[1]]
    ok = [a is not None and a == b for a, b in zip(rr + ss, rr2 + ss2)]
    print("rational reconstruction from %d and from %d primes agrees for %d of %d numbers" % (NP - 20, NP, sum(ok), len(ok)))
    bad = [j for j in range(J) if not (ok[j] and ok[J + j])]
    print("  not reconstructed: j in", bad[:10], "..." if len(bad) > 10 else "")
    par = [j for j in range(J) if ok[j] and ok[J + j] and ((j % 2 == 1 and rr[j] != 0) or (j % 2 == 0 and ss[j] != 0))]
    print("Corollary 76 (rational for even j, rational multiple of the square root for odd j): violated at j =", par)
    sz = [len(str(abs(int((rr[j] if j % 2 == 0 else ss[j]).p)))) + len(str(int((rr[j] if j % 2 == 0 else ss[j]).q))) for j in range(J) if ok[j] and ok[J + j]]
    print("digits of numerator + denominator at j = 10, 40, 80, 120, 160:", [sz[j] for j in (10, 40, 80, 120, 160) if j < len(sz)])
    for j in (0, 1, 2, 3, 4):
        print("  j = %d: r = %s, s = %s" % (j, rr[j], ss[j]))
    pickle.dump(dict(r=rr, s=ss, ok=ok), open("coeffs_%s.pkl" % pt, "wb"))
    print("[%.0f s]" % (time.time() - t0))
