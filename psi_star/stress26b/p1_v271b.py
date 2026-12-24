# 26b, Priority 1: v271 Observations M112, M113 and Lemma P368, exactly, to twice the text's ranges.
#  F~_{s,b}(L; q) (Berkovich-Paule (3.3)-(3.7) as quoted in v271): sum over N_1 >= ... >= N_nu >= -1 (n_i = N_i - N_{i+1} >= 0,
#  i < nu; n_nu >= -1) of q^{sum N_i^2 + N_{s+1}+...+N_nu} prod [n_i + m_i; n_i], m_i = L - 2(N_1+..+N_i) - (i-s)_+ - (i-b)_+,
#  [n + m; n] = (q^{n+1})_m/(q)_m for m >= 0, else 0;  F_{s,b}(L, M; q): the same with -M N_1 in the exponent.
#  Bressoud paths: steps NE, SE (from height > 0), horizontal (on the axis only); peaks after NE before SE; weight = sum of
#  the x-coordinates of the peaks; heights <= nu. Counted by a transfer over x.
#  M112 (a): the summands with m_nu = h = the paths from (0, nu-s) to (L, nu-b) with h horizontal steps (text: nu <= 3, L <= 7)
#       (b): for s = nu or b = nu, the summands with m_nu = h and N_1 = t = those paths with h horizontal steps and t peaks.
#  M113 (a): D_{0,L}(h, a; 1/Q) = Q^{-(L^2-(a-h)^2)/4} X_L(a+1, h+1)   (paths in the strip [0, nu], no horizontal steps)
#       (b): (-1)^s (Q)_s (Q)_kappa T_l[s, kappa] = Q^{s(s+1)/2-(c-l+1)/2} sum_h D_{0,kappa}(h, 0; Q) D_{0,s}(h, l-1; 1/Q)
#  P368: (-1)^s (Q)_s (Q)_kappa T_l[s, kappa] = Q^{s(s+1)/2-(c-l+1)/2} * (summands of F_{nu,k-l}(c, kappa; 1/Q) with n_nu >= 0, m_nu = 0)
import sys, time, itertools
from fractions import Fraction
from flint import fmpz_poly
from laurent import L, poch, qbin
from p1_v271 import X, eq
ZERO = L(fmpz_poly([])); ONE = L(fmpz_poly([1]))

def bnm(n, m):
    """[n + m; n] = (q^{n+1})_m/(q)_m, m >= 0 (n >= -1)"""
    if m < 0: return ZERO
    if n == -1: return ONE if m == 0 else ZERO
    return qbin(n + m, n)

def Fsummands(nu, s, b, Lv, M=0):
    """yields (term as L, m_nu, N_1, n_nu)"""
    for Ns in itertools.product(range(-1, Lv // 2 + 2), repeat=nu):
        if any(Ns[i] < Ns[i + 1] for i in range(nu - 1)): continue
        if nu > 1 and Ns[nu - 2] - Ns[nu - 1] < 0: continue
        ns = [Ns[i] - (Ns[i + 1] if i + 1 < nu else 0) for i in range(nu)]
        if any(x < 0 for x in ns[:-1]) or ns[-1] < -1: continue
        term = L.mono(sum(x * x for x in Ns) + sum(Ns[s:]) - M * Ns[0])
        ms = []
        for i in range(1, nu + 1):
            mi = Lv - 2 * sum(Ns[:i]) - max(0, i - s) - max(0, i - b)
            ms.append(mi)
            term = term * bnm(ns[i - 1], mi)
            if term.is_zero(): break
        if term.is_zero(): continue
        yield term, ms[-1], Ns[0], ns[-1]

def paths(nu, start, end, Lv, horizontal=True):
    """dict (number of horizontal steps, number of peaks) -> generating polynomial by peak weight"""
    cur = {(start, False): {(0, 0): ONE}}
    for x in range(Lv):
        nxt = {}
        for (h, up), d in cur.items():
            moves = []
            if h + 1 <= nu: moves.append((h + 1, True, 0))
            if h > 0: moves.append((h - 1, False, 0))
            if h == 0 and horizontal: moves.append((0, False, 1))
            for (h2, up2, hor) in moves:
                peak = up and (h2 == h - 1)
                dd = nxt.setdefault((h2, up2), {})
                for (nh, npk), pol in d.items():
                    key = (nh + hor, npk + (1 if peak else 0))
                    dd[key] = dd.get(key, ZERO) + (pol * L.mono(x) if peak else pol)
        cur = nxt
    out = {}
    for (h, up), d in cur.items():
        if h != end: continue
        for key, pol in d.items(): out[key] = out.get(key, ZERO) + pol
    return out

def D(nu, a, b, Lv, inv=False):
    d = paths(nu, a, b, Lv, horizontal=False)
    tot = sum(d.values(), ZERO)
    return tot.subs_inv() if inv else tot

def Tnum(k, l, s, kap):
    """(-1)^s (Q)_s (Q)_kappa T_l[s, kappa] (v143 section 0)"""
    c = s + kap; tot = ZERO
    for m in range(0, c + 1):
        for ns in itertools.combinations_with_replacement(range(m + 1), k - 2):
            ns = list(ns) + [m]
            cs = []; cc = 0
            for i, nr in enumerate(ns, start=1):
                cc += 2 * nr + (1 if i < l else 0); cs.append(cc)
            if cs[-1] != c: continue
            e0 = -sum(x * x + x for x in ns) - sum((ns[i + 1] - ns[i]) * cs[i] for i in range(k - 2)) + m * c
            term = L.mono(e0 + s * (s - 1) // 2 + (1 - m) * s)
            for i in range(k - 2): term = term * qbin(ns[i + 1] - ns[i] + cs[i], cs[i])
            tot = tot + term
    return tot

if __name__ == "__main__":
    t0 = time.time()
    # M112
    na = bada = nb = badb = 0; ctl = {}
    for nu in range(1, 5):
        for s in range(0, nu + 1):
            for b in range(0, nu + 1):
                for Lv in range(0, 15 if nu <= 2 else (13 if nu == 3 else 11)):
                    P = paths(nu, nu - s, nu - b, Lv)
                    byh = {}; byht = {}
                    for term, mnu, N1, nnu in Fsummands(nu, s, b, Lv):
                        byh[mnu] = byh.get(mnu, ZERO) + term
                        byht[(mnu, N1)] = byht.get((mnu, N1), ZERO) + term
                    ph = {}
                    for (nh, npk), pol in P.items(): ph[nh] = ph.get(nh, ZERO) + pol
                    for h in set(byh) | set(ph):
                        na += 1; bada += 0 if eq(byh.get(h, ZERO), ph.get(h, ZERO)) else 1
                    if s == nu or b == nu:
                        for key in set(byht) | set(P):
                            nb += 1; badb += 0 if eq(byht.get(key, ZERO), P.get(key, ZERO)) else 1
                    else:
                        fl = any(not eq(byht.get(key, ZERO), P.get(key, ZERO)) for key in set(byht) | set(P))
                        neg = any(nnu == -1 for _, _, _, nnu in Fsummands(nu, s, b, Lv))
                        ctl[(fl, neg)] = ctl.get((fl, neg), 0) + 1
    print("M112 (a): %d (nu, s, b, L, h) cases (nu <= 4; L <= 14, 12, 10 for nu <= 2, 3, 4), failures %d" % (na, bada))
    print("M112 (b): %d (nu, s, b, L, h, t) cases with one end on the axis, failures %d [%.0f s]" % (nb, badb, time.time() - t0), flush=True)
    print("   both ends above the axis ((nu, s, b, L) counted by (fails?, has a summand with n_nu = -1?)): %s  (the text: (b) fails where n_nu = -1 occurs)" % ctl)
    # M113 (a)
    n = bad = 0
    for k in range(2, 7):
        nu = k - 1
        for Lv in range(0, 15):
            for h in range(0, nu + 1):
                for a in range(0, nu + 1):
                    lhs = D(nu, h, a, Lv, inv=True)
                    e = Fraction(Lv * Lv - (a - h)**2, 4)
                    rhs = X(k, Lv, a + 1, h + 1)
                    if (Lv - a + h) % 2: ok = lhs.is_zero()
                    else:
                        assert e.denominator == 1
                        ok = eq(lhs, L.mono(-int(e)) * rhs)
                    n += 1; bad += 0 if ok else 1
    print("M113 (a): %d (k, L, h, a) cases (k = 2..6, L <= 14), failures %d [%.0f s]" % (n, bad, time.time() - t0), flush=True)
    # M113 (b) and Lemma P368
    n = nz = bad = badP = 0
    for k in range(2, 6):
        nu = k - 1
        for l in range(1, k + 1):
            smax = 12 if k <= 3 else (9 if k == 4 else 7)
            for s in range(0, smax + 1):
                for kap in range(0, smax + 1):
                    c = s + kap
                    lhs = Tnum(k, l, s, kap)
                    if (c - l + 1) % 2:
                        n += 1; bad += 0 if lhs.is_zero() else 1; continue
                    pre = L.mono(s * (s + 1) // 2 - (c - l + 1) // 2)
                    rhs = ZERO
                    for h in range(0, nu + 1):
                        rhs = rhs + D(nu, h, 0, kap) * D(nu, h, l - 1, s, inv=True)
                    n += 1; nz += 0 if lhs.is_zero() else 1
                    bad += 0 if eq(lhs, pre * rhs) else 1
                    sig = ZERO
                    for term, mnu, N1, nnu in Fsummands(nu, nu, k - l, c, M=kap):
                        if nnu >= 0 and mnu == 0: sig = sig + term
                    badP += 0 if eq(lhs, pre * sig.subs_inv()) else 1
    print("M113 (b) and Lemma P368: %d (k, l, s, kappa) cases (k = 2..5; s, kappa <= 12, 12, 9, 7), %d non-zero; failures M113 (b) %d, P368 %d [%.0f s]"
          % (n, nz, bad, badP, time.time() - t0))
