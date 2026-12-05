"""Checks for docs/addendum-v134.md (Theorem 129: Rogers' identities of modulus 14 for zeta_1, zeta_2, zeta_3).  Exact arithmetic.

eta_0 = 1, eta_{2j} = (-1)^j Q^{j(3j-1)} (1 + Q^{2j}), eta_{2j+1} = 0;  B_n(g) = sum_{j<=n} g_j [2n; n-j]_Q;  L the map of Lemma P107.
 1. L eta = eta', L^2 eta = eta'' in closed form, and the partial sums T'_n, n <= 40;
 2. (E_n): (Q^n + Q^-n - 1) eta_n = (1 + 1/Q) eta'_n - (1/Q) eta''_n, n = 1..2000;
 3. the pairs: B_n(eta) = (-Q;Q)_n, B_n(eta') = Q^n (-Q;Q)_n, B_n(eta'') = Q^2n (-Q;Q)_n, n <= 30;
 4. the theta sums  sum Q^{n^2} eta^(c)_n = Theta_1, Theta_1 - Q Theta_5, (1+Q)(Theta_1 - Q Theta_5) - Q Theta_3, to Q^599;
 5. the series: (Q)_inf zeta_l against Theta_3, Theta_1, Q Theta_5; zeta_3 = G_0 - G_1; zeta_1 = (1 + 1/Q) G_1 - G_2 / Q, to Q^119.
Run time: a few seconds.  python3 rogers14.py > run_log.txt
"""
from collections import Counter
from flint import fmpz_poly, fmpq_series, ctx
ok = True
def rep(name, val):
    global ok; ok = ok and bool(val); print("%-98s %s" % (name, "true" if val else "FALSE"))
# sparse Laurent polynomials in Q
def P(*terms):
    c = Counter()
    for co, e in terms: c[e] += co
    return {e: v for e, v in c.items() if v}
def mul(p, terms): return P(*[(v * co, e + d) for e, v in p.items() for co, d in terms])
def add(*ps): return P(*[(v, e) for p in ps for e, v in p.items()])
sg = lambda j: 1 if j % 2 == 0 else -1
def eta(n):
    if n == 0: return P((1, 0))
    if n % 2: return {}
    j = n // 2; return P((sg(j), 3*j*j - j), (sg(j), 3*j*j + j))
def eta1(n):
    if n == 0: return P((1, 0))
    j = n // 2
    if n % 2 == 0: return P((sg(j), 3*j*j + j), (sg(j), 3*j*j - j))
    return P((sg(j), 3*j*j + 5*j + 2), (-sg(j), 3*j*j + j))
def eta2(n):
    if n == 0: return P((1, 0))
    if n % 2: return mul(eta1(n), [(1, 0), (1, 1)])
    return mul(eta(n), [(1, 0), (2, 1), (-1, n + 1), (-1, 1 - n)])
def Lmap(seq, N):                                  # the sequence L(seq) for indices 0..N, from the definition
    out = [seq(0)]; T = [mul(seq(0), [(1, 0)])]
    for n in range(1, N + 1):
        T.append(add(T[-1], mul(seq(n), [(1, -n*n)])))
        out.append(add(mul(T[n], [(1, n*n + n)]), mul(T[n - 1], [(-1, n*n - n)])))
    return out, T
N1 = 40
L1, T0 = Lmap(eta, N1); L2, T1 = Lmap(eta1, N1)
print("1. The lemma applied twice")
rep("T_2j = T_(2j+1) = (-1)^j Q^(-j(j+1)), n <= %d" % N1, all(T0[n] == P((sg(n//2), -(n//2)*(n//2 + 1))) for n in range(N1 + 1)))
rep("L eta = eta' (closed form), n <= %d" % N1, all(L1[n] == eta1(n) for n in range(N1 + 1)))
def T1closed(n):
    j = n // 2
    if n % 2 == 0: return P((sg(j), -j*(j + 1)), (sg(j), 1 - j*(j + 1)), (-sg(j), 1 - j*(j - 1)))
    return P((-sg(j), -j*j - 3*j - 1), (sg(j), -j*(j + 1)), (sg(j), 1 - j*(j + 1)))
rep("T'_n in closed form, n <= %d" % N1, all(T1[n] == T1closed(n) for n in range(N1 + 1)))
rep("L eta' = eta'' (closed form), n <= %d" % N1, all(L2[n] == eta2(n) for n in range(N1 + 1)))
print("\n2. The identity (E_n)")
rep("(Q^n + Q^-n - 1) eta_n = (1 + 1/Q) eta'_n - (1/Q) eta''_n, n = 0..2000", all(mul(eta(n), [(1, n), (1, -n), (-1, 0)]) == add(mul(eta1(n), [(1, 0), (1, -1)]), mul(eta2(n), [(-1, -1)])) for n in range(2001)))
print("\n3. The Bailey pairs")
q = fmpz_poly([0, 1])
def qp(a, n, step=1):
    p = fmpz_poly([1])
    for i in range(n): p = p * (1 - a * q**(step * i))
    return p
def binom(n, j):
    d, rem = divmod(qp(q, 2 * n), qp(q, n - j) * qp(q, n + j)); assert rem == 0; return d
def dense(p):
    if not p: return fmpz_poly([0])
    c = [0] * (max(p) + 1)
    for e, v in p.items(): c[e] = v
    return fmpz_poly(c)
Bn = lambda seq, n: sum((dense(seq(j)) * binom(n, j) for j in range(n + 1)), fmpz_poly([0]))
for c, seq, nm in ((0, eta, "eta"), (1, eta1, "eta'"), (2, eta2, "eta''")):
    rep("B_n(%s) = Q^(%dn) (-Q;Q)_n, n = 0..30" % (nm, c), all(Bn(seq, n) == q**(c * n) * qp(-q, n) for n in range(31)))
print("\n4. The theta sums (to Q^599)")
NQ = 600
def th(a):
    c = [0] * NQ
    for j in range(-12, 13):
        e = 7*j*j + a*j
        if 0 <= e < NQ: c[e] += sg(j)
    return fmpz_poly(c)
tr = lambda p: fmpz_poly(p.coeffs()[:NQ])
def bs(seq): return tr(sum((tr(dense(seq(n)) * q**(n*n)) for n in range(25)), fmpz_poly([0])))
Th1, Th3, Th5 = th(1), th(3), th(5)
rep("sum Q^(n^2) eta_n   = Theta_1", bs(eta) == Th1)
rep("sum Q^(n^2) eta'_n  = Theta_1 - Q Theta_5", bs(eta1) == tr(Th1 - q * Th5))
rep("sum Q^(n^2) eta''_n = (1 + Q)(Theta_1 - Q Theta_5) - Q Theta_3", bs(eta2) == tr((1 + q) * (Th1 - q * Th5) - q * Th3))
print("\n5. The series (to Q^119)")
CAP = 120; ctx.cap = CAP + 2
X = fmpq_series([0, 1]); one = fmpq_series([1]); zero = fmpq_series([0])
def qs(a, n, step=1):
    p = one
    for i in range(n): p = p * (1 - a * X**(step * i))
    return p
NN = 12
z1 = sum((X**(n*n + n) * qs(-X, n) / qs(X, 2*n + 1) for n in range(NN)), zero)
z2 = sum((X**(n*n) * qs(-X, n) / qs(X, 2*n) for n in range(NN)), zero)
z3 = X * sum((X**(n*n + 2*n) * qs(-X, n) / qs(X, 2*n + 1) for n in range(NN)), zero)
G = lambda c: sum((X**(n*n + c*n) / (qs(X, n) * qs(X, n, 2)) for n in range(NN)), zero)
Qinf = qs(X, CAP)
ser = lambda p: fmpq_series([int(v) for v in p.coeffs()[:CAP]])
eq = lambda u, v: all(u[i] == v[i] for i in range(CAP))
rep("(Q)_inf zeta_1 = Theta_3 = (Q^4, Q^10, Q^14; Q^14)_inf", eq(Qinf * z1, ser(Th3)))
rep("(Q)_inf zeta_2 = Theta_1 = (Q^6, Q^8, Q^14; Q^14)_inf", eq(Qinf * z2, ser(Th1)))
rep("(Q)_inf zeta_3 = Q Theta_5 = Q (Q^2, Q^12, Q^14; Q^14)_inf", eq(Qinf * z3, ser(tr(q * Th5))))
rep("zeta_2 = G_0, zeta_3 = G_0 - G_1", eq(z2, G(0)) and eq(z3, G(0) - G(1)))
rep("Q zeta_1 = (1 + Q) G_1 - G_2", eq(X * z1, (1 + X) * G(1) - G(2)))
def prod14(a):                                     # (Q^a, Q^(14-a), Q^14; Q^14)_inf
    p = one
    for k in range(CAP // 14 + 2): p = p * (1 - X**(14*k + a)) * (1 - X**(14*k + 14 - a)) * (1 - X**(14*k + 14))
    return p
rep("the three theta series are the triple products", eq(ser(Th3), prod14(4)) and eq(ser(Th1), prod14(6)) and eq(ser(Th5), prod14(2)))
print("\nALL CHECKS PASS" if ok else "\nSOME CHECK FAILED")
