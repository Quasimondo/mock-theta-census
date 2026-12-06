"""v146 against the papers it rediscovers (Claude Opus, 6 Dec 2026; the papers read in full, uploaded by Mario Klingemann).
Definitions taken as printed in O. Foda, T. A. Welsh, Melzer's identities revisited, arXiv:math/9811156:
striking sequence with (e, f) (§2.5), m^{(e,f)} = L - l + 2, the weight wt^{(e,f)} of Definition 2.6, the ABF weight
(c^III = 1/2 at straight vertices, (1) of §2.2) and the normalisation (3) with the bosonic sum (4).
Checks:
  1. Phi(m, N) of Theorem 143 (a), F1 (paths l -> 1, v146's weight and prefactor) = FW's restricted generating function
     chi^{1,k+1}_{l,1,0,1}(N, N - 2m + 1).
  2. The same for F3 (paths l -> k): found by search over (e, f) and the offset; it is chi^{1,k+1}_{l,k,0,1}(N, N - 2m + 1).
  3. Lemma P120 (sign as in v146), and FW (3) with the sign as printed (fails: the printed sign of q^{(a-b)(a-c)/4} is
     the opposite of the one that holds; X^(k)_L(r, rho) of v143 is FW's (4) term by term with p' = k + 1, a = rho, b = r).
"""
import sys
import importlib.util, io, contextlib
import os; HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, 'check_v146.py')).read().split('# ---------------------------------------------------------------- 1.')[0]
exec(src)                     # padd, pmul, sh, inv, qb, X (v143's X^(k)), paths, end, turning, nruns
from fractions import Fraction as Fr
def striking(h, e, f):        # FW §2.5: runs, with pre-segment SE (e=0)/NE (e=1), post-segment NE (f=0)/SE (f=1)
    steps = [h[i+1]-h[i] for i in range(len(h)-1)]
    runs = []
    first_dir = -1 if e == 0 else 1          # w1 counts segments in the direction of the pre-segment
    cur = first_dir; cnt = 0
    for s in steps:
        if s == cur: cnt += 1
        else: runs.append(cnt); cur = s; cnt = 1
    runs.append(cnt)
    last_dir = 1 if f == 0 else -1           # wl counts segments in the direction of the post-segment
    if cur != last_dir: runs.append(0)
    return runs
def wt_ef(h, e, f):           # Definition 2.6
    w = striking(h, e, f); l = len(w)
    return sum(sum(w[j] for j in range(i-2, -1, -2)) for i in range(2, l))   # i is 1-based: w_{i-1}+w_{i-3}+...
def m_ef(h, e, f): return len(h)-1 - len(striking(h, e, f)) + 2
def heights(a, g):
    h = [a]
    for s in g: h.append(h[-1]+s)
    return h
ok1 = ok2 = ok3 = True; n1 = n2 = n3 = 0
for k in range(2, 7):
    for l in range(1, k+1):
        for N in range(0, 13):
            P = paths(k, l, N)
            # F1: paths l -> 1, Phi(m,N) = Q^{-(N-l+1)/4} sum Q^{W/2} (v146) ; FW: e=0, f=1, m^{(0,1)} = N - 2n + 1
            for b, (e, f), pre in ((1, (0, 1), -(N - l + 1)), (k, (0, 0), (N - k + l))):
                byn = {}; fw = {}
                for g in P:
                    if end(l, g) != b: continue
                    h = heights(l, g); n = nruns(g)
                    byn[n] = padd(byn.get(n, {}), {pre + 2*sum(turning(g)): 1})          # quarters
                    mm = m_ef(h, e, f)
                    fw[mm] = padd(fw.get(mm, {}), {4*wt_ef(h, e, f): 1})
                for n, ser in byn.items():
                    mm = N - 2*n + (1 if b == 1 else 2)
                    if b == 1: ok1 &= fw.get(mm, {}) == ser; n1 += 1
                    else:      ok2 &= fw.get(mm, {}) == ser; n2 += 1
# Lemma P120 against FW (3): X^ABF_L(a,b,c) = q^{-(a-b)(a-c)/4} chi^{p'-1,p'}_{a,b,c}(L), chi from (4) = v143's X^(k)_L(b, a) for c = b+1
for k in range(2, 7):
    for L in range(0, 11):
        for rho in range(1, k+1):
            for r in range(1, k+1):
                if (L - r + rho) % 2: continue
                Y = {}
                for g in paths(k, rho, L):
                    if end(rho, g) != r: continue
                    gg = g + (1,)
                    S = sum(u for u in range(1, L+1) if gg[u-1] == gg[u])
                    Y = padd(Y, {2*S: 1})
                fw3 = sh(X(k, L, r, rho), -(rho - r)*(rho - r - 1))
                v146 = sh(X(k, L, r, rho), (r - rho)*(r - rho + 1))
                if Y: ok3 &= (Y == v146); n3 += 1
                if Y and Y != fw3 and (rho - r)*(rho - r - 1) != 0: pass
print('Theorem 143 (a), F1 = FW restricted parafermion function chi^{1,k+1}_{l,1,0,1}(N, N-2m+1):', ok1, n1)
print('F3, first guess (e, f) = (0, 0), m = N - 2n + 2 (expected to fail; the right choice is found below):', ok2, n2)
print('Lemma P120 as in v146 (sign +):', ok3, n3)
# FW (3) with the printed sign: test once
bad = 0; tot = 0
for k in range(2, 6):
    for L in range(1, 9):
        for rho in range(1, k+1):
            for r in range(1, k+1):
                if (L - r + rho) % 2 or (rho - r)*(rho - r - 1) == 0: continue
                Y = {}
                for g in paths(k, rho, L):
                    if end(rho, g) != r: continue
                    gg = g + (1,); S = sum(u for u in range(1, L+1) if gg[u-1] == gg[u]); Y = padd(Y, {2*S: 1})
                if not Y: continue
                tot += 1; bad += Y != sh(X(k, L, r, rho), -(rho - r)*(rho - r - 1))
print(f'FW (3) with the sign as printed, cases with (a-b)(a-c) != 0: {tot - bad} of {tot} agree')
bad = 0; tot = 0
for k in range(2, 7):
    for L in range(1, 10):
        for rho in range(1, k+1):
            for r in range(1, k):                    # c = r + 1 <= p' - 1 = k, as FW require
                if (L - r + rho) % 2 or (rho - r)*(rho - r - 1) == 0: continue
                Y = {}
                for g in paths(k, rho, L):
                    if end(rho, g) != r: continue
                    gg = g + (1,); S = sum(u for u in range(1, L+1) if gg[u-1] == gg[u]); Y = padd(Y, {2*S: 1})
                if not Y: continue
                tot += 1; bad += Y != sh(X(k, L, r, rho), -(rho - r)*(rho - r - 1))
print(f'FW (3) as printed, c inside the strip: {tot - bad} of {tot} agree')
# F3: search (e, f) and the offset m^{(e,f)} = N - 2n + d, and the prefactor sign
for (e, f) in ((0, 0), (0, 1), (1, 0), (1, 1)):
    for d in range(-1, 4):
        for sgn in (1, -1):
            ok = True; cnt = 0
            for k in range(2, 6):
                for l in range(1, k+1):
                    for N in range(0, 11):
                        byn = {}; fw = {}
                        for g in paths(k, l, N):
                            if end(l, g) != k: continue
                            h = heights(l, g); n = nruns(g)
                            byn[n] = padd(byn.get(n, {}), {sgn*(N - k + l) + 2*sum(turning(g)): 1})
                            mm = m_ef(h, e, f); fw[mm] = padd(fw.get(mm, {}), {4*wt_ef(h, e, f): 1})
                        for n, ser in byn.items():
                            ok &= fw.get(N - 2*n + d, {}) == ser; cnt += 1
            if ok: print('F3 matches with (e, f) =', (e, f), 'm = N - 2n +', d, 'prefactor sign', sgn, cnt, 'cases')
