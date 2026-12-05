"""Independent check of addendum v141 (k = 4: Theorem 136, Observation M28), Claude Opus 5.5, 5 Dec 2026.
Own code, written from the text of v101, v136-v138, v141; nothing from psi_star/v136 ... v141 (not even my check_v136.py).

End to end, without the coefficients a_m, b_m, g_m, G_n, ... of Theorems 131-134:
  1. h_kappa(l) = sum_s T_l[s, kappa], with T_l[s, kappa] summed from the triple sum of the rule (the notation line
     of v136), as exact power series in Q.
  2. The right side of Theorem 136 (c) with K(i,0) = P_{i,2i}, J(i,0) (v137), U_i = P_{i+1,2i+1}, V_i = P_{i+2,2i+1}
     (v138) from their defining sums, and Lambda_{l,j} replaced by the characters of the table of Observation M28 (a):
     eps Q^c N(rho, 2l)/(Q)oo,  N(r, s) = sum_n Q^{45n^2+(9r-5s)n} - Q^{45n^2+(9r+5s)n+rs}.
     So this tests Theorem 136 (c) and M28 (a) together against the rule.
  3. M28 (b): det (Lambda) = 1/Q, from the table; Theorem 136 (d): the two minors mod Q.
  4. Theorem 136 (a): the exponent of every term of the rule equals E, and E >= 0.
"""
import sys
from flint import fmpz_poly

N = int(sys.argv[1]) if len(sys.argv) > 1 else 300      # compare below Q^N
OFF = 4                                                  # Laurent shift: everything is stored times Q^OFF
M = N + OFF
X = fmpz_poly([0, 1])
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
def qp(n):                                               # (Q;Q)_n, truncated
    if n not in QP: QP[n] = tr(qp(n - 1) * (ONE - mono(n)))
    return QP[n]
IQP = {}
def iqp(n):
    if n not in IQP: IQP[n] = inv(qp(n))
    return IQP[n]
QB = {}
def qb(n, k):                                            # [n; k]_Q as an exact polynomial
    if k < 0 or n < 0 or k > n: return fmpz_poly([])
    if k == 0 or k == n: return ONE
    if (n, k) not in QB: QB[(n, k)] = qb(n - 1, k - 1) + mono(k) * qb(n - 1, k)
    return QB[(n, k)]
def shift(e, p): return tr(mono(e + OFF) * p) if e + OFF <= M else fmpz_poly([])   # Q^(e+OFF) * p
def chis(l): return [1 if l > i else 0 for i in (1, 2, 3)]
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= ok; print(('ok   ' if ok else 'FAIL ') + name, flush=True)
def eq(a, b, upto=N):
    ca, cb = a.coeffs(), b.coeffs(); L = upto + OFF
    ca += [0] * (L - len(ca)); cb += [0] * (L - len(cb)); return ca[:L] == cb[:L]

# ---------------------------------------------------------------- 4. Theorem 136 (a): the exponent E
ok = True
for l in range(1, 5):
    x1, x2, x3 = chis(l); chi = x1 + x2 + x3
    for n2 in range(9):
        for n1 in range(n2 + 1):
            for m in range(n2, 12):
                c1 = 2 * n1 + x1; c2 = 2 * (n1 + n2) + x1 + x2; c = 2 * (n1 + n2 + m) + chi
                e0 = -(n1*n1 + n1 + n2*n2 + n2 + m*m + m) - (n2 - n1) * c1 - (m - n2) * c2 + m * c
                for j in range(c + 1):
                    ex = e0 + j * (j - 1) // 2 + (1 - m) * j
                    E2 = 2*(n1*n1 - n1) + 2*(n2*n2 - n2) + (m*m - 2*m) + (j - m)**2 + j + 2*(x1*n1 + x2*n2 + x3*m)
                    ok &= 2 * ex == E2 and E2 >= 0
report('Theorem 136 (a): the exponent of each term of the rule is E, and E >= 0 (n2 <= 8, m <= 11, all j, all l)', ok)

# ---------------------------------------------------------------- 1. h_kappa(l) from the rule
KMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 20                                                # kappa <= KMAX
def h_rule(l, kap):
    x1, x2, x3 = chis(l); chi = x1 + x2 + x3
    tot = fmpz_poly([]); s = 0; quiet = 0
    while True:
        if (s + kap - chi) % 2 == 0 and s + kap - chi >= 0:
            Mt = (s + kap - chi) // 2; part = fmpz_poly([]); lowest = None
            for m in range(Mt + 1):
                for n2 in range(m + 1):
                    n1 = Mt - m - n2
                    if not (0 <= n1 <= n2): continue
                    c1 = 2 * n1 + x1; c2 = 2 * (n1 + n2) + x1 + x2; c = s + kap; j = s
                    ex = (-(n1*n1 + n1 + n2*n2 + n2 + m*m + m) - (n2 - n1) * c1 - (m - n2) * c2 + m * c
                          + j * (j - 1) // 2 + (1 - m) * j)
                    lowest = ex if lowest is None else min(lowest, ex)
                    if ex > N: continue
                    poly = qb(n2 - n1 + c1, c1) * qb(m - n2 + c2, c2) * qb(c, j)
                    part += (-1) ** j * shift(ex, tr(poly * iqp(c)))
            tot += part
            quiet = quiet + 1 if (lowest is None or lowest > N) else 0
        elif s > kap + 4:
            quiet += 1
        if quiet >= 6: return tr(tot)                      # six consecutive s with every term above Q^N
        s += 1

# ---------------------------------------------------------------- 2. the right side
def P1(Mm, kap):                                          # P_{M,kappa} for l = 1 (v136 §1 (a))
    tot = fmpz_poly([]); off = 0; terms = []
    for n2 in range(Mm + 1):
        for n1 in range(n2 + 1):
            if n1 + 2 * n2 > Mm: continue
            H = 2*n1*n1 + 2*n1*n2 + 2*n2*n2 - kap * n1 - kap * n2
            terms.append((H, qb(n1 + n2, n2 - n1) * qb(Mm + n1, Mm - n1 - 2 * n2)))
    return terms                                          # list of (exponent, polynomial): a Laurent polynomial
def J0(i):                                                # J(i, 0) = -sum_{a,d} Q^{2(a^2-ad+d^2)-2id+d+1-2a} [d; 2a-1][i+a; 2d]
    terms = []
    for d in range(0, i + 2):
        for a in range(1, d + 2):
            p = qb(d, 2 * a - 1) * qb(i + a, 2 * d)
            if p.degree() < 0: continue
            terms.append((2*(a*a - a*d + d*d) - 2*i*d + d + 1 - 2*a, -p))
    return terms
def lp(terms, extra):                                     # sum of Q^(e + extra) * poly, shifted (Laurent: the
    out = fmpz_poly([])                                   # polynomial's lowest power is moved into the exponent)
    for e, p in terms:
        c = p.coeffs(); low = next(k for k, x in enumerate(c) if x)
        ee = e + extra + low
        assert ee + OFF >= 0, ee
        if ee + OFF <= M: out += tr(fmpz_poly([0] * (ee + OFF) + c[low:]))
    return tr(out)
def Nch(r, s_):
    p = fmpz_poly([])
    for n in range(-6, 7):
        for e, c in ((45*n*n + (9*r - 5*s_)*n, 1), (45*n*n + (9*r + 5*s_)*n + r*s_, -1)):
            if 0 <= e <= M: p += mono(e, c)
    return p
IQinf = inv(tr(qp(M)))
TAB = {1: [(1, 0, 1), (-1, 1, 3), (-1, 0, 2), (-1, 2, 4)],
       2: [(-1, 1, 1), (1, 0, 3), (1, 0, 2), (1, 0, 4)],
       3: [(1, 3, 1), (-1, 0, 3), (-1, 1, 2), (-1, -1, 4)],
       4: [(-1, 6, 1), (1, 1, 3), (1, 3, 2), (1, -1, 4)]}     # (eps, c, rho): Lambda_{l,j} = eps Q^c N(rho, 2l)/(Q)oo
def Lam(l, j):                                            # shifted by Q^OFF
    eps, c, rho = TAB[l][j - 1]
    return shift(c, tr(eps * Nch(rho, 2 * l) * IQinf))
def mulsh(a, b): return tr(fmpz_poly((a * b).coeffs()[OFF:]))    # product of two shifted series, shifted once
def h_formula(l, kap):
    if kap % 2 == 0:
        i = kap // 2; ex = i * i - i
        A = mulsh(Lam(l, 1), lp(P1(i, 2 * i), ex)) + mulsh(Lam(l, 2), lp(J0(i), ex))
        return tr(A * iqp(2 * i))
    i = (kap - 1) // 2; ex = i * i
    U = lp(P1(i + 1, 2 * i + 1), ex); V = lp(P1(i + 2, 2 * i + 1), ex)
    A = mulsh(Lam(l, 3), U) + mulsh(Lam(l, 4), tr(V - (ONE + X) * U))
    return tr(A * iqp(2 * i + 1))
for l in range(1, 5):
    ok = True; bad = []
    for kap in range(KMAX + 1):
        a, b = h_rule(l, kap), h_formula(l, kap)
        if not eq(a, b, N - 2): ok = False; bad.append(kap)
    report(f'Theorem 136 (c) with M28 (a): h_kappa({l}) from the rule = the formula with the characters, kappa <= {KMAX}, below Q^{N - 2}' + (f'  (fails at kappa {bad})' if bad else ''), ok)

# controls
l = 2
wrong = dict(TAB); TAB[2] = [(-1, 1, 1), (1, 0, 3), (1, 0, 2), (1, 0, 3)]           # N(4,4) replaced by N(3,4)
report('control: one character of the table replaced (Lambda_{2,4}: N(4,4) -> N(3,4)) must fail',
       not all(eq(h_rule(2, k), h_formula(2, k), N - 2) for k in (1, 3, 5)))
TAB[2] = wrong[2] = [(-1, 1, 1), (1, 0, 3), (1, 0, 2), (1, 0, 4)]

# ---------------------------------------------------------------- 3. the determinant and the minors
L = [[Lam(l, j) for j in range(1, 5)] for l in range(1, 5)]
def det(Mx):
    if len(Mx) == 1: return Mx[0][0]
    tot = fmpz_poly([])
    for c in range(len(Mx)):
        minor = [row[:c] + row[c + 1:] for row in Mx[1:]]
        tot += (-1) ** c * mulsh(Mx[0][c], det(minor))
    return tr(tot)
D = det(L)
report(f'M28 (b): det (Lambda_l,j) = 1/Q below Q^{N - 2}', eq(D, shift(-1, ONE), N - 2))
m1 = mulsh(L[0][0], L[1][1]) - mulsh(L[0][1], L[1][0]); m2 = mulsh(L[0][2], L[1][3]) - mulsh(L[0][3], L[1][2])
c1_, c2_ = m1.coeffs(), m2.coeffs()
low1 = [x for x in c1_[:OFF]]; low2 = [x for x in c2_[:OFF]]
report('Theorem 136 (d): Lambda_11 Lambda_22 - Lambda_12 Lambda_21 = 1 + O(Q), Lambda_13 Lambda_24 - Lambda_14 Lambda_23 = -1 + O(Q)',
       all(x == 0 for x in low1) and c1_[OFF] == 1 and all(x == 0 for x in low2) and c2_[OFF] == -1)
print('\nALL OK' if ok_all else '\nSOME CHECKS FAILED')
