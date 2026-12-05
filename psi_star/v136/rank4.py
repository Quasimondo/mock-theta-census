"""Checks for docs/addendum-v136.md (Observation M27: for k = 4 the collapse holds term by term, with explicit weights).

The rule of v101 for F_1(4, l), l = 1..4, chi_i = [l > i], chi = chi_1 + chi_2 + chi_3:
   R_{4,l} = sum over 0 <= n1 <= n2 <= m and 0 <= j <= c of
             Q^{e0} [n2-n1+c1; c1] [m-n2+c2; c2] / (Q)_c * (-1)^j [c; j] Q^{j(j-1)/2 + (1-m) j} u_{j-c},
   c1 = 2 n1 + chi_1, c2 = 2 (n1+n2) + chi_1 + chi_2, c = 2 (n1+n2+m) + chi,
   e0 = -sum (n_i^2 + n_i) - (n2-n1) c1 - (m-n2) c2 + m c.
With s = j, kappa = c - s:  T_l[s, kappa] = the sum of all terms with these s, kappa (a finite sum; M = n1+n2+m = (s+kappa-chi)/2).

 1. T from the rule against the form (-1)^s Q^{F} P_{M,kappa} / ((Q)_kappa (Q)_s) of the addendum, exactly at Q = 1/7;
 2. the rank of the rows T_l[s, .], all l, all admissible s <= SMAX, columns kappa of one parity, exactly, at two rational Q;
 3. the rows (l, s) = (1, 0), (1, 2) (even kappa) and (1, 1), (1, 3) (odd kappa) span everything;
 4. sum_s T_l[s, kappa] against the coefficient h_kappa(l) of v125 (rank.py), numerically;
 5. symbolic in Q (sympy): the polynomials p_i, p'_i, the first Casoratians, and some coefficients A, B.
Run time: about two minutes.  python3 rank4.py > run_log.txt
"""
from fractions import Fraction as Fr
import sympy as sp
SMAX = 20; KMAX = 25
class Ctx:
    def __init__(s, q):
        s.q = q; s._p = {0: q**0}
    def poch(s, n):
        if n not in s._p: s._p[n] = s.poch(n - 1) * (1 - s.q**n)
        return s._p[n]
    def gauss(s, A, B):
        if B < 0 or B > A: return 0
        return s.poch(A) / (s.poch(B) * s.poch(A - B))
def chis(l): return [1 if l > r else 0 for r in (1, 2, 3)]
def T_rule(cx, l, s, kap):
    c1x, c2x, c3x = chis(l); chi = c1x + c2x + c3x
    if (s + kap - chi) % 2 or s + kap - chi < 0: return None
    M = (s + kap - chi) // 2; q = cx.q; tot = 0
    for n1 in range(0, M // 3 + 1):
        for n2 in range(n1, (M - n1) // 2 + 1):
            m = M - n1 - n2
            c1 = 2*n1 + c1x; c2 = 2*(n1 + n2) + c1x + c2x; c = 2*M + chi
            e0 = -(n1*n1 + n1 + n2*n2 + n2 + m*m + m) - (n2 - n1)*c1 - (m - n2)*c2 + m*c
            tot += q**(e0 + s*(s - 1)//2 + (1 - m)*s) * cx.gauss(n2 - n1 + c1, c1) * cx.gauss(m - n2 + c2, c2)
    return (-1)**s * tot / (cx.poch(s) * cx.poch(kap))
def P_form(cx, l, M, kap):                          # the double sum P of the addendum
    c1x, c2x, c3x = chis(l); q = cx.q; tot = 0
    for n1 in range(0, M // 3 + 1):
        for n2 in range(n1, (M - n1) // 2 + 1):
            H = 2*n1*n1 + 2*n1*n2 + 2*n2*n2 + (2*c1x + c2x - kap)*n1 + (c1x + 2*c2x - kap)*n2
            tot += q**H * cx.gauss(n1 + n2 + c1x, n2 - n1) * cx.gauss(M + n1 + c1x + c2x, M - n1 - 2*n2)
    return tot
def F_form(l, M, kap):
    c1x, c2x, c3x = chis(l); chi = c1x + c2x + c3x
    return M*M + M*(c1x + c2x + 2*c3x - kap) + chi + c1x*c2x + c1x*c3x + c2x*c3x - kap*chi + kap*(kap - 1)//2
ok = True
def rep(name, val):
    global ok; ok = ok and bool(val); print("%-96s %s" % (name, "true" if val else "FALSE"))
def rank(rows):
    rows = [r[:] for r in rows]; rk = 0; ncol = len(rows[0])
    for col in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] != 0), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        pv = rows[rk][col]
        for i in range(rk + 1, len(rows)):
            if rows[i][col] != 0:
                f = rows[i][col] / pv
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk
print("1. The two forms of T (exact, Q = 1/7; l = 1..4, s <= 8, kappa <= 12)")
cx = Ctx(Fr(1, 7)); good = True
for l in range(1, 5):
    chi = sum(chis(l))
    for kap in range(0, 13):
        for s in range(0, 9):
            t = T_rule(cx, l, s, kap)
            if t is None: continue
            M = (s + kap - chi) // 2
            good = good and t == (-1)**s * cx.q**F_form(l, M, kap) * P_form(cx, l, M, kap) / (cx.poch(kap) * cx.poch(s))
rep("T from the rule = (-1)^s Q^F P / ((Q)_kappa (Q)_s)", good)
print("\n2., 3. Ranks (exact rational arithmetic)")
for q in (Fr(1, 7), Fr(-3, 11)):
    cx = Ctx(q)
    for par, name in ((0, "even"), (1, "odd")):
        kaps = list(range(par, KMAX + 1, 2))
        rows = []; lab = []
        for l in range(1, 5):
            for s in range(0, SMAX + 1):
                r = [T_rule(cx, l, s, k) for k in kaps]
                if r[0] is None and all(x is None for x in r): continue
                rows.append([0 if x is None else x for x in r]); lab.append((l, s))
        rk = rank(rows)
        b = [rows[lab.index((1, par))], rows[lab.index((1, par + 2))]]
        span = all(rank(b + [r]) == 2 for r in rows)
        rep("Q = %s, %s kappa: %d rows x %d columns, rank %d; rows (1,%d), (1,%d) span all" % (q, name, len(rows), len(kaps), rk, par, par + 2), rk == 2 and span)
print("\n4. Sum over s against h_kappa(l) of v125 (Q = 1/7, kappa <= 12, s <= 60)")
from mpmath import mp, mpf
mp.dps = 40
import importlib.util, os, io, contextlib
qf = Fr(1, 7); cx = Ctx(qf)
def h_direct(l, kap, nmax=9):                       # the coefficient of u_{-kappa}, summed as in v125/rank.py (floats)
    q0 = mpf(1) / 7; c1x, c2x, c3x = chis(l); tot = mpf(0)
    pc = {0: mpf(1)}
    def po(n):
        if n not in pc: pc[n] = po(n - 1) * (1 - q0**n)
        return pc[n]
    def ga(A, B): return mpf(0) if B < 0 or B > A else po(A) / (po(B) * po(A - B))
    for n1 in range(nmax + 1):
        for n2 in range(n1, nmax + 1):
            for m in range(n2, nmax + 1):
                c1 = 2*n1 + c1x; c2 = 2*(n1 + n2) + c1x + c2x; c = 2*(n1 + n2 + m) + c1x + c2x + c3x
                s = c - kap
                if s < 0: continue
                e0 = -(n1*n1 + n1 + n2*n2 + n2 + m*m + m) - (n2 - n1)*c1 - (m - n2)*c2 + m*c
                tot += (-1)**s * q0**(e0 + s*(s - 1)//2 + (1 - m)*s) * ga(n2 - n1 + c1, c1) * ga(m - n2 + c2, c2) / (po(s) * po(kap))
    return tot
worst = mpf(0)
for l in range(1, 5):
    for kap in range(0, 13):
        tsum = sum((mpf(t.numerator) / mpf(t.denominator) for t in (T_rule(cx, l, s, kap) for s in range(0, 61)) if t is not None), mpf(0))
        worst = max(worst, abs(tsum - h_direct(l, kap)))
print("   largest difference: %s" % mp.nstr(worst, 3)); rep("sum_s T_l[s, kappa] = h_kappa(l)", worst < mpf(10)**(-25))
print("\n5. Symbolic in Q")
Q = sp.symbols('Q'); cs = Ctx(Q)
def Psym(l, M, kap): return sp.cancel(P_form(cs, l, M, kap))
x = sp.symbols('x')
for i in range(0, 7):
    p = sp.expand(Psym(1, i, 2*i).subs(Q, 1/x)); pp = sp.expand(Psym(1, i + 1, 2*i).subs(Q, 1/x))
    print("   i = %d: p_i = %s" % (i, sp.Poly(p, x).as_expr()))
    print("          p'_i = %s" % sp.Poly(pp, x).as_expr())
def w(i):  return Q**(i*i - i) * Psym(1, i, 2*i) / cs.poch(2*i)
def w2(i): return Q**(i*i - i + 1) * Psym(1, i + 1, 2*i) / (cs.poch(2*i) * cs.poch(2))
for i in range(0, 3):
    print("   Casoratian C_%d = %s" % (i, sp.factor(sp.cancel(w(i) * w2(i + 1) - w(i + 1) * w2(i)))))
def Tsym(l, s, kap): return sp.cancel(T_rule(cs, l, s, kap))
def AB(l, s, par):
    if par == 0: b = lambda i: (w(i), w2(i)); kp = lambda i: 2*i
    else:
        b = lambda i: (Tsym(1, 1, 2*i + 1), Tsym(1, 3, 2*i + 1)); kp = lambda i: 2*i + 1
    (a0, b0), (a1, b1) = b(0), b(1)
    t0, t1 = Tsym(l, s, kp(0)), Tsym(l, s, kp(1))
    det = sp.cancel(a0*b1 - a1*b0)
    A = sp.factor(sp.cancel((t0*b1 - t1*b0) / det)); B = sp.factor(sp.cancel((a0*t1 - a1*t0) / det))
    chk = all(sp.cancel(Tsym(l, s, kp(i)) - A*b(i)[0] - B*b(i)[1]) == 0 for i in (2, 3, 4))
    return A, B, chk
for (l, s, par) in ((1, 4, 0), (3, 4, 0), (2, 3, 0), (4, 5, 0), (2, 2, 1), (1, 5, 1), (3, 3, 1), (4, 4, 1)):
    A, B, chk = AB(l, s, par)
    print("   l = %d, s = %d, %s kappa:  A = %s ;  B = %s" % (l, s, "even" if par == 0 else "odd", A, B))
    rep("      holds for the next three kappa", chk)
print("\nALL CHECKS PASS" if ok else "\nSOME CHECK FAILED")
