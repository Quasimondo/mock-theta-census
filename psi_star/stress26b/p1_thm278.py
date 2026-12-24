# 26b, Priority 1: v251 Theorem 278 (and on the way Theorem 276 (1), Theorem 277 (1)) exactly, k <= 4, all l, the four
# families F1, F3 (first BLR family, lattice values u) and F2, F4 (second family, lattice values V), M = 1 .. MMAX.
# Everything from the definitions in v251 sections 1, 3, 4 and v101 section 1 (H_n of (1.1) of BLR, the rule, e0, e0').
#  2u^{(L)}_{-kappa} = v^{(L)}_kappa(1; q) - pi_kappa(q)   (v154 Corollary 29 truncated, v251 section 1)
#  2V^{(L)}_{-kappa}: 2V_0 = 2 sum_{n<L} q^{2n+2}(q^4;q^4)_n, 2V_{-1} = -q(1 - sum_{n<2L} q^{n+1}(-q;-q)_n), recurrence
# Tests: (a) the inner j-sum numerator divisible by (q)_c (exact division); (b) the congruences; (c) controls that must fail.
import sys, time, itertools
from functools import lru_cache
from flint import fmpz_poly
from laurent import L, poch, qbin

ZERO = L(fmpz_poly([]))
def q(e): return L.mono(e)

def Hx1(n):
    """H_n(1; q) = sum_i [n; i]"""
    s = ZERO
    for i in range(n + 1): s = s + qbin(n, i)
    return s
def Hxq(n):
    """H_n(q; q) = sum_i [n; i] q^i"""
    s = ZERO
    for i in range(n + 1): s = s + qbin(n, i) * q(i)
    return s

@lru_cache(None)
def pi(kap):
    if kap == 0: return ZERO
    if kap == 1: return q(1)
    k = kap - 2
    return q(k + 2) * pi(k) + q(1) * pi(k + 1) + q(k + 2) * (L(fmpz_poly([1])) + Hxq(k))

@lru_cache(None)
def two_u(kap, Lv):
    """2 u^{(L)}_{-kappa}(q)"""
    s = ZERO
    for l in range(Lv):
        s = s + poch(l) * q(l + 1) * Hx1(kap + l)
    return q(kap) * s - pi(kap)

def G_trunc(kap, M):
    s = ZERO
    for n in range(M): s = s + poch(n) * q(-n * (n + 1) - kap * n)
    return s

def pochm(n):
    """(-q; -q)_n"""
    P = fmpz_poly([1])
    for i in range(1, n + 1): P *= fmpz_poly([1] + [0] * (i - 1) + [-((-1)**i)])
    return L(P)

@lru_cache(None)
def two_V(kap, Lv):
    if kap == 0:
        s = ZERO
        for n in range(Lv): s = s + q(2 * n + 2) * poch(n, 4)
        return s * 2
    if kap == 1:
        s = ZERO
        for n in range(2 * Lv): s = s + q(n + 1) * pochm(n)
        return -1 * (q(1) * (L(fmpz_poly([1])) - s))
    k = kap - 2
    return (q(2) + q(k + 2)) * two_V(k, Lv) - 2 * q(k + 2)

def F_trunc(kap, M):
    s = ZERO
    for n in range(M): s = s + q(-n * (n + 1) - kap * n) * poch(n, 2)
    return s

def tuples(k, l, b, top):
    """valid tuples 0 <= n_1 <= ... <= n_{k-1} <= top with all c_i >= 0; yields (ns, cs)"""
    for ns in itertools.combinations_with_replacement(range(top + 1), k - 1):
        cs = []; c = 0; ok = True
        for i, nr in enumerate(ns, start=1):
            c += 2 * nr + (1 if i < l else 0) - b
            if c < 0: ok = False; break
            cs.append(c)
        if ok: yield ns, cs

def H(n, k, l, b):
    """H_n(k, l; b; q) of (1.1) of BLR: sum over n = n_k >= n_{k-1} >= ... >= n_1 >= 0"""
    s = ZERO
    if k == 1: return L(fmpz_poly([1]))
    for ns, cs in tuples(k, l, b, n):
        full = list(ns) + [n]
        term = L(fmpz_poly([1]))
        for i in range(1, k):
            ni, nn, ci = full[i - 1], full[i], cs[i - 1]
            term = term * q(ni * ni + (1 - b) * ni) * qbin(nn - ni + ci, nn - ni)
        s = s + term
    return s

def F_side(fam, k, l, M):
    if fam in (1, 2):
        s = ZERO
        for n in range(M):
            s = s + (poch(n) if fam == 1 else poch(n, 2)) * q(-n * (n + 1)) * H(n, k, l, 0).subs_inv()
        return s
    s = ZERO
    for n in range(1, M + 1):
        s = s + (poch(n - 1) if fam == 3 else poch(n - 1, 2)) * q(-n * n) * H(n, k, l, 1).subs_inv()
    return -1 * s if fam == 3 else -2 * s

def rule(fam, k, l, M, factor_ctrl=1):
    """2R^{(M)} (fam 1), 2R^{(3),(M)} (fam 3), 2 rule(F2) (fam 2), rule(F4) (fam 4); returns (value, all_divisible)"""
    b = 0 if fam in (1, 2) else 1
    top = M - 1 if b == 0 else M
    total = ZERO; alldiv = True
    lat = (lambda kap, Lv: two_u(kap, Lv)) if fam in (1, 3) else (lambda kap, Lv: two_V(kap, Lv))
    for ns, cs in (tuples(k, l, b, top) if k > 1 else [((), [])]):
        m = ns[-1] if ns else 0; c = cs[-1] if cs else 0
        if b == 0:
            e0 = -sum(n * n + n for n in ns) - sum((ns[i + 1] - ns[i]) * cs[i] for i in range(k - 2)) + m * c
        else:
            e0 = -sum(n * n for n in ns) - sum((ns[i + 1] - ns[i]) * cs[i] for i in range(k - 2)) + m * c
        pre = q(e0)
        for i in range(k - 2): pre = pre * qbin(ns[i + 1] - ns[i] + cs[i], cs[i])
        inner = ZERO
        for j in range(c + 1):
            if b == 0:
                inner = inner + ((-1)**j) * qbin(c, j) * q(j * (j - 1) // 2 + (1 - m) * j) * lat(c - j, M + c)
            else:
                inner = inner + ((-1)**j) * qbin(c, j) * q(j * (j - 1) // 2 + (1 - m) * j + j - c - 1) * lat(c - j + 1, M + c)
        d = inner.divexact(poch(c))
        if d is None: alldiv = False; continue
        total = total + pre * d
    if b == 1: total = -1 * total
    return total * factor_ctrl, alldiv

if __name__ == "__main__":
    t0 = time.time()
    KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 4; MMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    # Theorem 276 (1) and 277 (1) on the way
    bad = [(kap, M) for kap in range(0, 12) for M in range(1, 8) if not (two_u(kap, M) - G_trunc(kap, M)).mod_divisible(poch(M))]
    print("Theorem 276 (1): 2u^{(M)}_{-kappa} = G^{(M)}_kappa mod (q)_M, kappa < 12, M < 8: failures", bad)
    bad = [(kap, M) for kap in range(0, 12) for M in range(1, 8) if not (two_V(kap, M) - 2 * F_trunc(kap, M)).mod_divisible(poch(M, 2))]
    print("Theorem 277 (1): 2V^{(M)}_{-kappa} = 2F^{(M)}_{-kappa} mod (q^2;q^2)_M, kappa < 12, M < 8: failures", bad, flush=True)
    ncase = 0; fails = []
    for fam in (1, 3, 2, 4):
        mod = (lambda M: poch(M)) if fam in (1, 3) else (lambda M: poch(M, 2))
        for k in range(1, KMAX + 1):
            for l in range(1, k + 1):
                for M in range(1, MMAX + 1):
                    val, div = rule(fam, k, l, M)
                    F = F_side(fam, k, l, M)
                    target = 2 * F if fam == 2 else F
                    ok = div and (val - target).mod_divisible(mod(M))
                    ncase += 1
                    if not ok: fails.append((fam, k, l, M, div))
        print("  family F%d done (k <= %d, M <= %d) [%.0f s]" % (fam, KMAX, MMAX, time.time() - t0), flush=True)
    print("Theorem 278: %d cases (4 families x (k, l) x M), failures: %s" % (ncase, fails))
    # controls: R in place of 2R (F1), 2 rule(F4) in place of rule(F4), and u in place of V (F2); they must fail
    ctrl = []
    for (fam, f) in ((1, 1), (4, 2)):
        nf = 0; nt = 0
        for k in range(1, 4):
            for l in range(1, k + 1):
                for M in (3, 4):
                    val, div = rule(fam, k, l, M)
                    F = F_side(fam, k, l, M)
                    mod = poch(M) if fam == 1 else poch(M, 2)
                    target = F * 2 if fam == 1 else F * 1
                    # control: compare val with 2F (fam 1) resp. 2 * val with F (fam 4): wrong factor
                    test = (val - target) if fam == 1 else (val * 2 - F)
                    nt += 1; nf += 0 if test.mod_divisible(mod) else 1
        ctrl.append((fam, nf, nt))
    print("controls with the wrong factor 2 (must fail): F1: %d of %d fail, F4: %d of %d fail" % (ctrl[0][1], ctrl[0][2], ctrl[1][1], ctrl[1][2]))
    print("[%.0f s]" % (time.time() - t0))
