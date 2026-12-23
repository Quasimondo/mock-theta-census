"""Reading request L2 (Berkovich-Paule I = arXiv:math/0102073v1, II = arXiv:math/0104053v2,
Warnaar = arXiv:q-alg/9601012v1), against the formulas as read from the PAGE IMAGES (23 Dec 2026).

(a) Warnaar Theorem 5, (1.11) with the (m,n)-system (1.12) solved through (C_k^{-1})_{j,l} = min(j,l),
    against the partitions (1.7), (1.8) counted directly; also graded by the number of parts
    sum_j f_j against N_1+...+N_k (BP II (3.1) in Warnaar's variables; Lemma P367 of v271).
    Cases outside the hypothesis kL >= 2k-i-i'+2 are reported separately.
(b) BP I (3.3)-(3.9) with the q-binomial (1.7) ([n+m;n] = (q^{n+1})_m/(q)_m for m >= 0, which is
    not 0 for negative n): which range of n makes (3.9) true (the page says only "sum over n" and
    "the summands may be non-zero even if n_nu = -1").
(c) The part m_nu = 0 used in Remark 5.7 (b) of the all-k paper / Lemma P368 (s = nu): are there
    non-zero summands with m_nu = 0 and n_nu = -1?
"""
from itertools import product
import sys

def pmul(A, B):
    C = {}
    for e, v in A.items():
        for f, w in B.items():
            C[e + f] = C.get(e + f, 0) + v * w
    return {e: v for e, v in C.items() if v}
def padd(A, B, s=1):
    C = dict(A)
    for e, v in B.items():
        C[e] = C.get(e, 0) + s * v
        if C[e] == 0: del C[e]
    return C

def poch_ratio(n, m):
    """(q^{n+1})_m/(q)_m as a Laurent polynomial dict (exact division), m >= 0."""
    num = {0: 1}
    for i in range(1, m + 1):
        num = pmul(num, {0: 1, n + i: -1} if n + i != 0 else {})
        if not num: return {}
    # divide by (q)_m: repeated division by (1 - q^i)
    for i in range(1, m + 1):
        lo = min(num); hi = max(num)
        out = {}; rem = dict(num)
        for e in range(lo, hi - i + 1):
            c = rem.get(e, 0)
            if c:
                out[e] = c; rem[e] = 0; rem[e + i] = rem.get(e + i, 0) + c
        assert all(v == 0 for v in rem.values()), "not divisible"
        num = out
    return num

def qbin_std(A, B):
    if B < 0 or B > A: return {}
    return poch_ratio(B, A - B)   # [A;B] = (q^{B+1})_{A-B}/(q)_{A-B}

def part_a():
    ok = True; inside = [0, 0]; outside = [0, 0]
    for K in range(1, 4):
        for i in range(1, K + 2):
            for ip in range(1, K + 2):
                for L in range(1, 8 if K < 3 else 7):
                    # direct count: f_1..f_{L-1}, f_1 <= i-1, f_{L-1} <= i'-1, f_j + f_{j+1} <= K
                    direct = {}
                    if L == 1:
                        direct = {(0, 0): 1}
                    else:
                        for f in product(range(K + 1), repeat=L - 1):
                            if f[0] > i - 1 or f[-1] > ip - 1: continue
                            if any(f[j] + f[j + 1] > K for j in range(L - 2)): continue
                            key = (sum((j + 1) * f[j] for j in range(L - 1)), sum(f))
                            direct[key] = direct.get(key, 0) + 1
                    ferm = {}
                    bound = L + 2
                    for n in product(range(bound), repeat=K):
                        N = [sum(n[j:]) for j in range(K)]
                        m = [j1 * (L - 2) + min(j1, i - 1) + min(j1, ip - 1) - 2 * sum(N[:j1]) for j1 in range(1, K + 1)]
                        if any(x < 0 for x in m): continue
                        e0 = sum(x * x for x in N) + sum(N[i - 1:])
                        term = {0: 1}
                        for j in range(K):
                            term = pmul(term, qbin_std(n[j] + m[j], n[j]))
                        P = sum(N)
                        for e, v in term.items():
                            ferm[(e + e0, P)] = ferm.get((e + e0, P), 0) + v
                    ferm = {k: v for k, v in ferm.items() if v}
                    r = ferm == direct
                    hyp = K * L >= 2 * K - i - ip + 2
                    c = inside if hyp else outside
                    c[0] += 1; c[1] += (not r)
                    if hyp: ok &= r
    print(f"{'PASS' if inside[1] == 0 else 'FAIL'}  (a) Warnaar Thm 5 (1.11)-(1.12), graded by size and by parts = N1+...+NK: {inside[0]} cases inside the hypothesis, {inside[1]} fail")
    print(f"INFO  (a') outside the hypothesis kL >= 2k-i-i'+2: {outside[0]} cases, {outside[1]} fail")
    return ok

def bp_summands(nu, s, b, L, nlo, M=0):
    """list of (n, m, polynomial) of (3.14) with n_i >= 0 for i < nu and n_nu >= nlo."""
    out = []
    rng = [range(0, L + 2)] * (nu - 1) + [range(nlo, L + 2)]
    for n in product(*rng):
        N = [sum(n[j:]) for j in range(nu)]
        m = [L - 2 * sum(N[:i]) - (i - s if i > s else 0) - (i - b if i > b else 0) for i in range(1, nu + 1)]
        if any(x < 0 for x in m): continue
        e0 = sum(x * x for x in N) + sum(N[s:]) - M * N[0]
        term = {0: 1}
        for j in range(nu):
            term = pmul(term, poch_ratio(n[j], m[j]))
            if not term: break
        if term:
            out.append((n, m, {e + e0: v for e, v in term.items()}))
    return out

def B(nu, s, b, L):
    P = 2 * nu + 3; out = {}
    for j in range(-L - 2, L + 3):
        A1 = (L + s - b); A2 = (L - s - b)
        if A1 % 2 == 0:
            out = padd(out, {e + 2 * P * j * j + j * (P - 2 * s): v for e, v in qbin_std(L, A1 // 2 - j * P).items()})
        if A2 % 2 == 0:
            out = padd(out, {e + (2 * j + 1) * (P * j + s): v for e, v in qbin_std(L, A2 // 2 - j * P).items()}, -1)
    return out

def part_b():
    ok = True
    res = {}
    for nlo in (0, -1, -2):
        t = f = 0
        for nu in (1, 2, 3):
            for s in range(nu + 1):
                for b in range(nu + 1):
                    for L in range(0, 8 if nu < 3 else 6):
                        F = {}
                        for _, _, p in bp_summands(nu, s, b, L, nlo):
                            F = padd(F, p)
                        rhs = B(nu, s + 1, b + 1, L) if (L - s - b) % 2 == 0 else B(nu, 2 * nu + 3 - (s + 1), b + 1, L)
                        t += 1; f += (F != rhs)
        res[nlo] = (t, f)
        print(f"INFO  (b) (3.9) with n_i >= 0 (i < nu), n_nu >= {nlo}: {t} cases, {f} fail")
    ok &= res[-1][1] == 0
    print(f"{'PASS' if res[-1][1] == 0 else 'FAIL'}  (b) (3.9) holds with the range n_nu >= -1 of the remark on p. 6")
    # (c) m_nu = 0 and n_nu = -1, s = nu (one end on the axis), and in general
    cnt = {True: 0, False: 0}
    for nu in (1, 2, 3, 4):
        for s in range(nu + 1):
            for b in range(nu + 1):
                for L in range(0, 9 if nu < 4 else 7):
                    for M in (0, 1, 2):
                        for n, m, p in bp_summands(nu, s, b, L, -1, M):
                            if n[-1] == -1 and m[-1] == 0:
                                cnt[s == nu] += 1
    print(f"INFO  (c) non-zero summands with n_nu = -1 and m_nu = 0: {cnt[True]} with s = nu, {cnt[False]} with s < nu")
    r = cnt[True] == 0; ok &= r
    print(f"{'PASS' if r else 'FAIL'}  (c) for s = nu (the case of Lemma P368) no summand with m_nu = 0 has n_nu = -1")
    return ok

if __name__ == '__main__':
    parts = sys.argv[1:] or ['a', 'b']
    for p in parts:
        {'a': part_a, 'b': part_b}[p]()
