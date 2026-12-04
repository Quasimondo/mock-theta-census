"""Addendum v125, Observation M26 (d): the collapse persists for k = 4, 5 (numerical ranks).

For 1 <= l <= k let h_kappa(l) be the coefficient of u_{-kappa} in the rule R_{k,l} of v101 for F_1(k, l):
    R_{k,l} = sum_kappa h_kappa(l) u_{-kappa}.
At a numerical value of Q (60 digits) the matrix (h_kappa(l)), l = 1 .. k, kappa in a residue class mod 2, kappa <= 22, has
    rank ceil(k/2) for even kappa and rank floor(k/2) for odd kappa,
for k = 2, 3, 4, 5: the k kernels sum_kappa h_kappa(l) x^kappa span only a space of dimension k/2 (rounded) in each parity.
So R_{k,l} is a combination, with coefficients that do not depend on kappa, of k single sums over the lattice values.
(For k = 2, 3 this is Theorems 111, 125, with explicit sums. For k = 4, 5 the sums are not identified.)
Without the restriction to a parity the rank is k.

python3 rank.py      (about a minute)
"""
from mpmath import mp, mpf, matrix, svd_r
mp.dps = 60
KAP = 22
def run(k, q0, NMAX):
    _p = {0: mpf(1)}
    def poch(n):
        if n not in _p: _p[n] = poch(n - 1)*(1 - q0**n)
        return _p[n]
    def gauss(A, B):
        if B < 0 or B > A: return mpf(0)
        return poch(A)/(poch(B)*poch(A - B))
    def hvec(l, nmax):
        chi = [1 if l > r else 0 for r in range(1, k)]
        h = [mpf(0)]*(KAP + 1)
        def rec(idx, ns, coef, e_acc, c_acc):
            if idx == k - 1:
                m = ns[-1]; c = c_acc
                e0 = e_acc + m*c
                for kap in range(0, KAP + 1):
                    s = c - kap
                    if s < 0: continue
                    t = coef*q0**(e0 + s*(s - 1)//2 + (1 - m)*s)/(poch(s)*poch(kap))
                    h[kap] += t if s % 2 == 0 else -t
                return
            start = ns[-1] if ns else 0
            for n in range(start, nmax + 1):
                co = coef; e_new = e_acc - (n*n + n)
                if ns:
                    co = coef*gauss(n - ns[-1] + c_acc, c_acc); e_new -= (n - ns[-1])*c_acc
                rec(idx + 1, ns + [n], co, e_new, c_acc + 2*n + chi[idx])
        rec(0, [], mpf(1), 0, 0)
        return h
    H = [hvec(l, NMAX) for l in range(1, k + 1)]
    H2 = [hvec(l, NMAX + 3) for l in range(1, k + 1)]
    err = max(abs(H[l][kap] - H2[l][kap]) for l in range(k) for kap in range(KAP + 1))
    print("k = %d, Q = %s: truncation error of the h_kappa at most %s" % (k, mp.nstr(q0, 8), mp.nstr(err, 2)))
    good = True
    for name, kaps in (("all kappa", list(range(0, KAP + 1))), ("even kappa", list(range(0, KAP + 1, 2))), ("odd kappa", list(range(1, KAP + 1, 2)))):
        A = matrix(len(kaps), k)
        for i, kap in enumerate(kaps):
            col = [H2[l][kap] for l in range(k)]; nrm = max(abs(x) for x in col)
            for j in range(k): A[i, j] = col[j]/nrm
        sv = svd_r(A, compute_uv=False)
        rank = sum(1 for i in range(len(sv)) if sv[i] > mpf(10)**(-25))
        exp = k if name == "all kappa" else ((k + 1)//2 if name == "even kappa" else k//2)
        good = good and rank == exp
        print("   %-10s: singular values %s;  rank %d (expected %d)" % (name, ", ".join(mp.nstr(sv[i], 2) for i in range(len(sv))), rank, exp))
    return good
ok = True
for k, nmax in ((2, 16), (3, 14), (4, 12), (5, 10)):
    for q0 in (mpf(1)/7, mpf(-3)/11):
        ok = run(k, q0, nmax) and ok
print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
