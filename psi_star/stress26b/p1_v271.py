# 26b, Priority 1: v271 Lemma P366 ((1.3) of BLR), Lemma P367 and Corollary 138, exactly, beyond the text's ranges.
#  G_{K,i,i';L}: partitions sum_{j=1}^{L-1} j f_j, f_1 <= i-1, f_{L-1} <= i'-1, f_j + f_{j+1} <= K; counted directly by a
#  transfer over j (state f_j), by size and by number of parts.
#  (1) P366: H_n(k,l;b;1/Q) = Q^{(k-1)bn-(k-1)n(n+1)} G_{k-1,l,k;2n-b+1}(Q)      (text: k <= 4, n <= 3; here k <= 6, n <= 5)
#  (2) P367: the terms of (W5) with N_1+...+N_K = P = the partitions with exactly P parts   (text: K <= 3, L <= 7; here K <= 5, L <= 10)
#  (3) Corollary 138: (Q)_c g_n(P) = Q^{(k-1)n(n+1)} sum_{s+kappa=c} (-1)^s [c;s] Q^{-kappa n} sum_rho Q^{E1} X_s(l,rho) X~_kappa(1,rho)
#      (text: k <= 5, n <= 3 (k >= 4: n <= 2); here k <= 6, n <= 4 (k = 6: n <= 3)), with X^{(k)}_L(r,s) of v143 section 0.
import sys, time
from fractions import Fraction
from flint import fmpz_poly
from laurent import L, poch, qbin
from p1_thm278 import H, ZERO, q

def G_graded(K, i, ip, Lv):
    """dict P -> L (polynomial in q): partitions with parts in 1..Lv-1 under the constraints, exactly P parts"""
    if Lv <= 1: return {0: L(fmpz_poly([1]))}
    parts = Lv - 1
    # state: f_j; value: dict P -> fmpz_poly
    cur = {}
    for f in range(0, min(i - 1, K) + 1):
        if parts == 1 and f > ip - 1: continue
        cur[f] = {f: L.mono(f * 1)}
    for j in range(2, parts + 1):
        nxt = {}
        cap = K if j < parts else min(K, ip - 1)
        for fprev, dP in cur.items():
            for f in range(0, min(cap, K - fprev) + 1):
                d = nxt.setdefault(f, {})
                for P, pol in dP.items():
                    d[P + f] = d.get(P + f, ZERO) + pol * L.mono(j * f)
        cur = nxt
    out = {}
    for dP in cur.values():
        for P, pol in dP.items(): out[P] = out.get(P, ZERO) + pol
    return out

def W5_graded(K, i, ip, Lv):
    """(W5) of Warnaar, terms grouped by N_1+...+N_K"""
    out = {}
    def rec(j, nus):
        if j == K + 1:
            N = [sum(nus[t:]) for t in range(K)]
            term = L.mono(sum(x * x for x in N) + sum(N[i - 1:]))
            for jj in range(1, K + 1):
                mj = jj * (Lv - 2) + min(jj, i - 1) + min(jj, ip - 1) - 2 * sum(N[:jj])
                if mj < 0: return
                term = term * qbin(nus[jj - 1] + mj, nus[jj - 1])
            P = sum(N); out[P] = out.get(P, ZERO) + term
            return
        for nu in range(0, Lv + 1):
            rec(j + 1, nus + [nu])
    rec(1, [])
    return out

def X(k, Lv, r, s, inv=False):
    """X^{(k)}_L(r, s) (v143 section 0); 0 unless L = r - s mod 2; inv: Q -> 1/Q"""
    if (Lv - r + s) % 2: return ZERO
    tot = ZERO
    for j in range(-Lv - 2, Lv + 3):
        B1 = (Lv - r + s) // 2 - (k + 1) * j
        B2 = (Lv - r - s) // 2 - (k + 1) * j
        if 0 <= B1 <= Lv: tot = tot + L.mono(j * (k * (k + 1) * j + (k + 1) * r - k * s)) * qbin(Lv, B1)
        if 0 <= B2 <= Lv: tot = tot - L.mono((k * j + r) * ((k + 1) * j + s)) * qbin(Lv, B2)
    return tot.subs_inv() if inv else tot

def eq(a, b): return (a - b).is_zero()

if __name__ == "__main__":
    t0 = time.time()
    # (1) Lemma P366 / (1.3)
    n1 = bad1 = 0
    for k in range(2, 7):
        for l in range(1, k + 1):
            for b in (0, 1):
                for n in range(0, 6 if k <= 5 else 5):
                    if b == 1 and n == 0: continue
                    lhs = H(n, k, l, b).subs_inv()
                    G = G_graded(k - 1, l, k, 2 * n - b + 1)
                    rhs = L.mono((k - 1) * b * n - (k - 1) * n * (n + 1)) * sum(G.values(), ZERO)
                    n1 += 1; bad1 += 0 if eq(lhs, rhs) else 1
    print("(1) Lemma P366, (1.3) of BLR against a direct count: %d cases (k = 2..6, all l, b, n <= 5, k = 6: n <= 4), failures %d [%.0f s]" % (n1, bad1, time.time() - t0), flush=True)
    # (2) Lemma P367
    n2 = bad2 = 0
    for K in range(1, 6):
        for i in range(1, K + 2):
            for ip in range(1, K + 2):
                for Lv in range(2, 11 if K <= 3 else (9 if K == 4 else 7)):
                    A = W5_graded(K, i, ip, Lv); B = G_graded(K, i, ip, Lv)
                    for P in set(A) | set(B):
                        n2 += 1; bad2 += 0 if eq(A.get(P, ZERO), B.get(P, ZERO)) else 1
    print("(2) Lemma P367, (W5) by N_1+..+N_K against partitions by number of parts: %d (K, i, i', L, P) cases (K <= 5; L <= 10 for K <= 3, 8 for K = 4, 6 for K = 5), failures %d [%.0f s]"
          % (n2, bad2, time.time() - t0), flush=True)
    # (3) Corollary 138
    n3 = nz3 = bad3 = badc = 0
    for k in range(2, 7):
        for l in range(1, k + 1):
            for n in range(0, 5 if k <= 5 else 4):
                G = G_graded(k - 1, l, k, 2 * n + 1)
                for P in range(0, (k - 1) * 2 * n + l + 2):
                    c = 2 * (k - 1) * n + l - 1 - 2 * P
                    g = G.get(P, ZERO)
                    if c < 0:
                        n3 += 1; bad3 += 0 if g.is_zero() else 1; continue
                    rhs = ZERO; ctrl = ZERO
                    for s in range(c + 1):
                        kap = c - s
                        inner = ZERO; innerc = ZERO
                        for rho in range(1, k + 1):
                            Xs = X(k, s, l, rho); Xk = X(k, kap, 1, rho, inv=True)
                            if Xs.is_zero() or Xk.is_zero(): continue
                            E1 = Fraction(s * s + kap * kap - 2 * kap + (l - 1) * (l + 3 - 2 * rho), 4)
                            assert E1.denominator == 1
                            term = L.mono(int(E1)) * Xs * Xk
                            if (rho - kap - 1) % 2 == 0: inner = inner + term
                            else: innerc = innerc + term
                        rhs = rhs + ((-1)**s) * qbin(c, s) * L.mono(-kap * n) * inner
                        ctrl = ctrl + ((-1)**s) * qbin(c, s) * L.mono(-kap * n) * (inner + innerc)
                    rhs = L.mono((k - 1) * n * (n + 1)) * rhs
                    lhs = poch(c) * g
                    n3 += 1; nz3 += 0 if g.is_zero() else 1
                    bad3 += 0 if eq(lhs, rhs) else 1
    print("(3) Corollary 138: %d (k, l, n, P) cases (k = 2..6, n <= 4, k = 6: n <= 3), %d with g_n(P) != 0, failures %d [%.0f s]" % (n3, nz3, bad3, time.time() - t0), flush=True)
    # control: rho of either parity (the parity condition rho = kappa+1 mod 2 dropped) -- only meaningful where X allows both
    print("    (the parity condition on rho is automatic here: X_s(l, rho) X~_kappa(1, rho) vanishes unless s = l - rho, kappa = 1 - rho mod 2, and s + kappa = c = l - 1 mod 2, so rho = kappa + 1 mod 2 follows; no control is possible on it)")
    print("[%.0f s]" % (time.time() - t0))
