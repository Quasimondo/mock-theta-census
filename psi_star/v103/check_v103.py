"""Independent check of addendum v103 itself, Claude Opus 5.5, 5 Dec 2026 (the earlier check_v98_103.py covered v98-v102).
Own code from the text of v101 §1, v92 (Theorem 94 (b)) and v103; nothing from split.py, appell.py, tilt_positive.py.
Exact Laurent series in Q (python-flint), stored times Q^OFF.

  0. The rule of v101 §1 for k = 2, 3 (F_1 and F_3) as sum_kappa h_kappa u_{-kappa}, with formal u.
     Control of the implementation: the M14 table (v103 §0 item 2) from it.
  1. The three-term relation u_k = 1 - Q^{k-1} u_{k-1} + Q^{k-2} u_{k-2} on the lattice values u_j from Theorem 94 (b),
     j = -12 .. 3; and the split R = A* u_0 + B* u_{-1} + C* with these values (k = 2, F_1, l = 1, 2).
  2. §2: c_kappa = -sum_{i>=2} Q^i G_{kappa,i}; C* = -sum_i Q^i G*(i); the counts and sizes of the coefficients of
     (Q)oo G*(i), i = 2..6, and of (Q)oo C* (k = 2, F_1), below Q^300.
  3. §0 item 5 (k = 3): (Q)oo A* has large coefficients; (Q)oo^2 A*, (Q)oo^2 B* have |coefficient| <= 3 with about
     half of them zero, in all twelve cases (F_1, F_3, l = 1, 2, 3), below Q^120.
"""
import sys
from flint import fmpz_poly

N = 300; OFF = 30; M = N + OFF
ONE = fmpz_poly([1])
def tr(p, m=M): return fmpz_poly(p.coeffs()[:m + 1]) if p.degree() > m else p
def mono(e, c=1): assert e >= 0, e; return fmpz_poly([0] * e + [c])
def inv(a, m=M):
    c = a.coeffs(); assert abs(c[0]) == 1
    out = [0] * (m + 1); out[0] = c[0]
    for n in range(1, m + 1):
        s = 0
        for k in range(1, min(n, len(c) - 1) + 1):
            if c[k]: s += c[k] * out[n - k]
        out[n] = -s * c[0]
    return fmpz_poly(out)
QP = {0: ONE}
def qp(n):
    if n not in QP: QP[n] = tr(qp(n - 1) * (ONE - mono(n)))
    return QP[n]
IQP = {}
def iqp(n):
    if n not in IQP: IQP[n] = inv(qp(n))
    return IQP[n]
QB = {}
def qb(n, k):
    if k < 0 or n < 0 or k > n: return fmpz_poly([])
    if k == 0 or k == n: return ONE
    if (n, k) not in QB: QB[(n, k)] = qb(n - 1, k - 1) + mono(k) * qb(n - 1, k)
    return QB[(n, k)]
def sh(e, p):                                     # Q^e * p (p a power series), stored times Q^OFF
    if e + OFF > M: return fmpz_poly([])
    c = p.coeffs()
    if e + OFF < 0:
        low = next((k for k, x in enumerate(c) if x), None)
        if low is None: return fmpz_poly([])
        assert e + OFF + low >= 0, (e, low)
        return tr(fmpz_poly(c[-(e + OFF):]))
    return tr(fmpz_poly([0] * (e + OFF) + c))
def mulsh(a, b): return tr(fmpz_poly((a * b).coeffs()[OFF:]))   # product of two stored series
def coeffs(p, upto):                              # coefficients of Q^e, e = -OFF .. upto-1
    c = p.coeffs(); L = upto + OFF; return c[:L] + [0] * (L - len(c))
Qinf = tr(qp(M)); Qinf_sh = sh(0, Qinf)
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= ok; print(('ok   ' if ok else 'FAIL ') + name, flush=True)

# ---------------------------------------------------------------- 0. the rule: h_kappa as stored series
def rule_h(k, l, b, KM=90):
    """{kappa: h_kappa}, R = sum h_kappa u_{-kappa}; b = 0 for F_1, b = 1 for F_3 (v101 §1)."""
    chi = [1 if l > r else 0 for r in range(1, k)]          # chi_1 .. chi_{k-1}
    H = {}
    def tuples(depth, lo):
        if depth == 0: yield []; return
        for n in range(lo, 40):
            for rest in tuples(depth - 1, n): yield [n] + rest
    import itertools
    count_far = 0
    for ns in (list(t) for t in itertools.product(range(26), repeat=k - 1) if list(t) == sorted(t)):
        cs = []; acc = 0
        for i, n in enumerate(ns, 1): acc += 2 * n + chi[i - 1]; cs.append(acc - b * i)
        if any(x < 0 for x in cs): continue
        m, c = ns[-1], cs[-1]
        e0 = (-sum(n * n + n for n in ns) if b == 0 else -sum(n * n for n in ns)) \
             - sum((ns[i + 1] - ns[i]) * cs[i] for i in range(k - 2)) + m * c
        pref = ONE
        for i in range(k - 2): pref = pref * qb(ns[i + 1] - ns[i] + cs[i], cs[i])
        for j in range(c + 1):
            if b == 0: ex = e0 + j * (j - 1) // 2 + (1 - m) * j; kap = c - j; sg = 1
            else: ex = e0 + j * (j - 1) // 2 + (1 - m) * j + j - c - 1; kap = c + 1 - j; sg = -1
            if ex > N + 40: continue
            term = sh(ex, tr(pref * qb(c, j) * iqp(c), M + 60))
            if kap > KM: continue
            H[kap] = H.get(kap, fmpz_poly([])) + sg * (-1) ** j * term
    return H
# a, b, c, G_{., i}: x_{k+2} = Q^{k+2} x_k + Q x_{k+1};  c_{k+2} = Q^{k+2}(c_k - 1) + Q c_{k+1}
KM = 90
def seq(x0, x1, inhom=False):
    xs = [x0, x1]
    for k in range(KM):
        nxt = tr(mono(k + 2) * xs[k] + mono(1) * xs[k + 1])
        if inhom: nxt = tr(nxt - mono(k + 2))
        xs.append(nxt)
    return xs
A_ = seq(ONE, fmpz_poly([])); B_ = seq(fmpz_poly([]), ONE); C_ = seq(fmpz_poly([]), fmpz_poly([]), True)
def Gseq(i):                                      # G_{kappa,i}: homogeneous, G = 0 for kappa < i, G_{i,i} = 1
    xs = [fmpz_poly([])] * (i + 1); xs[i] = ONE
    for k in range(i - 1, KM):                    # x_{k+2} from x_k, x_{k+1} for k + 2 > i
        if k + 2 <= i: continue
        xs.append(tr(mono(k + 2) * xs[k] + mono(1) * xs[k + 1]))
    return xs
def star(H, xs): return tr(sum((mulsh(h, sh(0, xs[kap])) for kap, h in H.items() if kap < len(xs)), fmpz_poly([])))

def f35(a):
    p = fmpz_poly([])
    for s in range(-12, 13):
        e2 = 35 * s * s + a * s
        if e2 % 2 == 0 and 0 <= e2 // 2 <= M: p += mono(e2 // 2, 1 if s % 2 == 0 else -1)
    return p
def fs(e, a): return sh(e, f35(a))
TAB = {(0, 1): (fs(0, 1) + fs(3, 29), -fs(0, 15)), (0, 2): (-fs(1, 15), fs(0, 13) - fs(2, 27)),
       (1, 1): (-fs(0, 11) + fs(3, 31), fs(1, 25)), (1, 2): (fs(2, 25), -fs(-1, 3) + fs(0, 17))}
H2 = {(b, l): rule_h(2, l, b) for b in (0, 1) for l in (1, 2)}
ok = True
for (b, l), (ta, tb) in TAB.items():
    Ast, Bst = star(H2[(b, l)], A_), star(H2[(b, l)], B_)
    ok &= coeffs(mulsh(Qinf_sh, Ast), N - 5) == coeffs(ta, N - 5) and coeffs(mulsh(Qinf_sh, Bst), N - 5) == coeffs(tb, N - 5)
report(f'0. control of the rule: the M14 table of §0 item 2 from the rule with a_k, b_k, all eight entries, below Q^{N - 5}', ok)

# ---------------------------------------------------------------- 1. lattice values (Theorem 94 (b)) and the split
NU = 150
def u_val(k):                                     # 2 G^(-Q^k) as a stored series, from Theorem 94 (b) of v92 (2 G^ = (Q)oo * S)
    S = fmpz_poly([])
    if k >= 0:
        for a in range(1, 200):
            if k * (a - 1) + a * max(1 - a, min(a, a + 1 - 2 * k)) > NU + 40: break
            for bb in range(max(1 - a, min(a, a + 1 - 2 * k)), 400):
                ex = k * (a - 1) + a * bb
                if ex > NU + 40: break
                w = (bb >= a) + (bb >= a + 1 - 2 * k)
                if w and a + bb - 1 >= 0: S += w * sh(ex, iqp(a + bb - 1))
    else:
        for a in range(1, 200):
            if k * (a - 1) + a * a > NU + 40: break
            for bb in range(a, 400):
                ex = k * (a - 1) + a * bb
                if ex > NU + 40: break
                S += 2 * sh(ex, iqp(a + bb - 1))
        for a in range(k, 200):
            for bb in range(a, a - 2 * k + 1):
                if a + bb - 1 < 0: continue
                ex = k * (a - 1) + a * bb
                if ex <= NU + 40: S += -1 * sh(ex, iqp(a + bb - 1))
    return fmpz_poly(mulsh(S, Qinf_sh).coeffs()[:NU + 40 + OFF])   # 2*u_k (the cone sums have weights 1/2), valid below Q^(NU+40)
UMIN = -40
U = {j: u_val(j) for j in range(-12, 4)}              # directly from Theorem 94 (b)
def times(e, stored):                                 # Q^e * (stored series)
    c = stored.coeffs()
    if e >= 0: return tr(fmpz_poly([0] * e + c))
    assert all(x == 0 for x in c[:-e]), 'too negative'; return fmpz_poly(c[-e:])
for j in range(-13, UMIN - 1, -1):                    # below -12 by the relation (2u): 2u_{j} = Q^{-j}(2u_{j+2} - 2) + Q 2u_{j+1}
    U[j] = tr(times(-j, U[j + 2] - sh(0, 2 * ONE)) + times(1, U[j + 1]))
ok = True
for kk in range(-10, 4):                          # u_k = 1 - Q^{k-1} u_{k-1} + Q^{k-2} u_{k-2}
    lhs = U[kk]
    rhs = tr(sh(0, 2 * ONE) - times(kk - 1, U[kk - 1]) + times(kk - 2, U[kk - 2]))     # with 2u
    ok &= coeffs(lhs, NU - 20) == coeffs(rhs, NU - 20)
report(f'1. the three-term relation of k = 1 on the lattice values of Theorem 94 (b), k = -10 .. 3, below Q^{NU - 20}', ok)
ok = True
for l in (1, 2):
    H = H2[(0, l)]
    R = tr(sum((mulsh(h, U[-kap]) for kap, h in H.items() if -kap >= UMIN), fmpz_poly([])))
    # the terms with kappa > 12 are above the range: check
    big = min((next((e for e, x in enumerate(h.coeffs()) if x), 10**9) - OFF for kap, h in H.items() if kap > -UMIN), default=10**9)
    split = tr(mulsh(star(H, A_), U[0]) + mulsh(star(H, B_), U[-1]) + 2 * star(H, C_))   # all times 2
    ok &= big > NU - 20 and coeffs(R, NU - 20) == coeffs(split, NU - 20)
report(f'1. the split R = A* u_0 + B* u_-1 + C* (k = 2, F_1, l = 1, 2), with u_j from Theorem 94 (b) for j >= -12 and from the relation below, below Q^{NU - 20}', ok)

# ---------------------------------------------------------------- 2. the remainder
ok = True
for kap in range(2, 40):                          # c_kappa = -sum_{i=2}^{kappa} Q^i G_{kappa,i}
    s = fmpz_poly([])
    for i in range(2, kap + 1): s += mono(i) * Gseq(i)[kap]
    ok &= coeffs(sh(0, C_[kap]), N) == coeffs(sh(0, tr(-s)), N)
report('2. c_kappa = -sum_{i=2}^{kappa} Q^i G_{kappa,i}, kappa < 40', ok)
for l in (1, 2):
    H = H2[(0, l)]
    Cst = star(H, C_)
    parts = {i: star(H, Gseq(i)) for i in range(2, KM + 1)}
    recon = tr(-sum((tr(fmpz_poly([0] * i + parts[i].coeffs())) for i in parts), fmpz_poly([])))
    report(f'2. C* = -sum_i Q^i G*(i), l = {l}, below Q^{N - 5}', coeffs(Cst, N - 5) == coeffs(recon, N - 5))
    out = []
    for i in range(2, 7):
        cc = coeffs(mulsh(Qinf_sh, parts[i]), N)
        nz = [x for x in cc if x]; out.append(f'G*({i}): {len(nz)} nonzero, max |c| {max(map(abs, nz)) if nz else 0}')
    cc = coeffs(mulsh(Qinf_sh, Cst), N); nz = [x for x in cc if x]
    print(f'     l = {l}, (Q)oo times, below Q^{N}: ' + '; '.join(out) + f'; C*: {len(nz)} of {N} nonzero ({len(nz)/N:.2f}), max |c| {max(map(abs, nz))}')
for b in (0, 1):
    for l in (1, 2):
        cc = coeffs(mulsh(Qinf_sh, star(H2[(b, l)], C_)), N + 1); nz = [x for x in cc if x]
        print(f'     F_{1 + 2 * b}, l = {l}: (Q)oo C* up to and including Q^{N}: {len(nz)} nonzero, largest {max(map(abs, nz))}')
print('     v103 §2: G*(2) 31 (l = 1), 24 (l = 2), all +-1; G*(3) 204, 131, at most 2; i = 4, 5, 6: max 12, 68, 395 (l = 1); C*: about 5/6 nonzero, max 10')

# ---------------------------------------------------------------- 3. k = 3
N3 = 120
Q2 = mulsh(Qinf_sh, Qinf_sh)
for b in (0, 1):
    for l in (1, 2, 3):
        H = rule_h(3, l, b, KM=70)
        for name, xs in (('A*', A_), ('B*', B_)):
            S = star(H, xs)
            c1 = coeffs(mulsh(Qinf_sh, S), N3); c2 = coeffs(mulsh(Q2, S), N3)
            nz2 = [x for x in c2 if x]
            print(f'     k = 3, F_{1 + 2 * b}, l = {l}, {name}: (Q)oo: max |c| {max(map(abs, c1))}; (Q)oo^2: max |c| {max(map(abs, nz2))}, zero {1 - len(nz2)/len(c2):.2f}')
print('     v103 §0 item 5: (Q)oo A* in the thousands; (Q)oo^2 A*, B*: |c| <= 3, about half zero, all twelve cases')
print('\nALL OK' if ok_all else '\nSOME CHECKS FAILED')
