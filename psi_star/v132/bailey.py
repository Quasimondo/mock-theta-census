"""Checks for docs/addendum-v132.md (Lemma P107, Theorem 127: the theta formulas for Z_1, Z_2, Z_3 of k = 3).

Exact arithmetic throughout (python-flint): polynomials in r for the finite identities, power series in r for the sums.
Q = r^2, s_m = (-1)^floor(m/2).  A Bailey pair relative to 1 is used in the polynomial form
    sum_{j=0}^n alpha_j [2n; n-j]_Q = (Q)_{2n} beta_n ,   here (Q)_{2n} beta_n = Q^{cn} (-r;Q)_n for c = 0, 1, 2.

 1. the pair I(3) (c = 0), the input from the literature, n = 0..NMAX;
 2. Lemma P107 on I(3): T_n is one monomial, and the new sequence is the pair for c = 1 (Slater's I(4));
 3. Lemma P107 again: T'_n has three terms, the new sequence is alpha''_n = u_{n-2} - u_{n-1}, the pair for c = 2;
 4. Lemma P107 on a random sequence (the lemma itself, n = 0..12);
 5. the three theta evaluations  sum Q^{n^2} alpha_n = A,  C/r,  A - B + C  as power series;
 6. the series: (Q)_inf Z_l against A, B, C, and Z_2 = Z_1 + Z_3 - S_2.
Run time: about ten seconds.  python3 bailey.py > run_log.txt
"""
import random
from flint import fmpz_poly, fmpq_series, ctx
NMAX = 40
r = fmpz_poly([0, 1])
s = lambda m: 1 if (m // 2) % 2 == 0 else -1
def qp(a, n):
    p = fmpz_poly([1])
    for i in range(n): p = p * (1 - a * r**(2 * i))
    return p
Qp = lambda n: qp(r * r, n)
def binom(n, j):
    q, rem = divmod(Qp(2 * n), Qp(n - j) * Qp(n + j)); assert rem == 0; return q
B = lambda al, n: sum((al(j) * binom(n, j) for j in range(n + 1)), fmpz_poly([0]))
ok = True
def rep(name, val):
    global ok; ok = ok and bool(val); print("%-88s %s" % (name, "true" if val else "FALSE"))
# Laurent monomials are handled by multiplying with r^SH
def a0(m):                                         # I(3)
    if m == 0: return fmpz_poly([1])
    j = m // 2
    if m % 2 == 0: return s(m) * (r**(6*j*j + j) + r**(6*j*j - j))
    return -s(m - 1) * (r**(6*j*j + 7*j + 2) - r**(6*j*j + 5*j + 1))
def a1(m):                                         # c = 1
    if m == 0: return fmpz_poly([1])
    return s(m) * r**(3*m*(m + 1)//2) - s(m - 1) * r**(3*m*(m - 1)//2)
def u(m):
    a, b, c = (3*m*m + 7*m + 4)//2, (3*m*m + 9*m + 8)//2, (3*m*m + 11*m + 10)//2
    return s(m) * (r**a - r**c) - s(m + 1) * r**b
def a2(m): return fmpz_poly([1]) if m == 0 else u(m - 2) - u(m - 1)
print("1. The pair I(3)")
rep("sum_j alpha_j [2n; n-j] = (-r;Q)_n, n = 0..%d" % NMAX, all(B(a0, n) == qp(-r, n) for n in range(NMAX + 1)))
print("\n2. Lemma P107 applied to I(3)")
def Tsum(al, n, SH):                               # r^SH * sum_{k<=n} Q^{-k^2} alpha_k
    return sum((al(k) * r**(SH - 2*k*k) for k in range(n + 1)), fmpz_poly([0]))
SH = 2 * NMAX * NMAX + 2 * NMAX
rep("T_n = s_n r^(-n(n+1)/2), n = 0..%d" % NMAX, all(Tsum(a0, n, SH) == s(n) * r**(SH - n*(n + 1)//2) for n in range(NMAX + 1)))
def lem(al, n, SH):                                # r^SH * (Q^{n^2+n} T_n - Q^{n^2-n} T_{n-1})
    return r**(2*n*n + 2*n) * Tsum(al, n, SH) - r**(2*n*n - 2*n) * Tsum(al, n - 1, SH)
rep("Q^(n^2+n) T_n - Q^(n^2-n) T_(n-1) = s_n r^(3n(n+1)/2) - s_(n-1) r^(3n(n-1)/2), n = 1..%d" % NMAX, all(lem(a0, n, SH) == r**SH * a1(n) for n in range(1, NMAX + 1)))
rep("sum_j alpha'_j [2n; n-j] = Q^n (-r;Q)_n, n = 0..%d" % NMAX, all(B(a1, n) == r**(2*n) * qp(-r, n) for n in range(NMAX + 1)))
print("\n3. Lemma P107 applied again")
def T1closed(n, SH): return -sum((s(k - 1) * r**(SH - k*(k + 3)//2) for k in range(n - 2, n + 1)), fmpz_poly([0]))
rep("T'_n = -sum_{k=n-2}^{n} s_(k-1) r^(-k(k+3)/2), n = 1..%d" % NMAX, all(Tsum(a1, n, SH) == T1closed(n, SH) for n in range(1, NMAX + 1)))
rep("Q^(n^2+n) T'_n - Q^(n^2-n) T'_(n-1) = u_(n-2) - u_(n-1), n = 1..%d" % NMAX, all(lem(a1, n, SH) == r**SH * a2(n) for n in range(1, NMAX + 1)))
rep("sum_j alpha''_j [2n; n-j] = Q^(2n) (-r;Q)_n, n = 0..%d" % NMAX, all(B(a2, n) == r**(4*n) * qp(-r, n) for n in range(NMAX + 1)))
print("\n4. Lemma P107 on a random sequence")
random.seed(1); SH2 = 400
rnd = [fmpz_poly([random.randint(-3, 3) for _ in range(6)]) for _ in range(13)]
al = lambda j: rnd[j]
def alp(n): return r**SH2 * rnd[0] if n == 0 else lem(al, n, SH2)
rep("sum_j alpha'_j [2n; n-j] = Q^n sum_j alpha_j [2n; n-j], n = 0..12", all(B(alp, n) == r**(SH2 + 2*n) * B(al, n) for n in range(13)))
print("\n5. The theta evaluations (power series to r^%d)" % 599)
N = 600
def trunc(p): return fmpz_poly(p.coeffs()[:N])
def th(e, sg, lo=-40, hi=40):                      # sum_n sg(n) r^{e(n)}
    c = [0] * N
    for n in range(lo, hi + 1):
        if 0 <= e(n) < N: c[e(n)] += sg(n)
    return fmpz_poly(c)
A = th(lambda n: (7*n*n - n)//2, s); Bt = th(lambda n: (7*n*n - 5*n + 2)//2, s); C = th(lambda n: (7*n*n + 3*n + 2)//2, s)
def bsum(al, K=20): return trunc(sum((trunc(al(n) * r**(2*n*n)) if 2*n*n < N else fmpz_poly([0]) for n in range(K)), fmpz_poly([0])))
rep("sum_n Q^(n^2) alpha_n   = A", bsum(a0) == A)
rep("sum_n Q^(n^2) alpha'_n  = C / r", trunc(bsum(a1) * r) == C)
rep("sum_n Q^(n^2) alpha''_n = A - B + C", bsum(a2) == A - Bt + C)
print("\n6. The series of v125 (power series to r^%d)" % 159)
CAP = 160; ctx.cap = CAP
R = fmpq_series([0, 1]); Q = R * R; one = fmpq_series([1]); zero = fmpq_series([0])
def qps(a, n):
    p = one
    for i in range(n): p = p * (1 - a * Q**i)
    return p
NN = 12
beta = [1 / (qps(Q, 2 * n) / qps(-R, n)) for n in range(NN)]          # (-r;Q)_n / (Q)_{2n}
S = lambda c: sum((Q**(n*n + c*n) * beta[n] for n in range(NN)), zero)
Z1 = S(0); Z3 = R * S(1)
Z2 = R * sum((R**(2*t*t - 2*t) * qps(-R, t) / qps(Q, 2*t - 1) for t in range(1, NN)), zero)
Qinf = qps(Q, CAP)
ser = lambda p: fmpq_series([int(v) for v in p.coeffs()[:CAP]])
eq = lambda x, y: all(x[i] == y[i] for i in range(CAP - 1))
rep("(Q)_inf Z_1 = A = sum_n s_n r^(n(7n-1)/2)", eq(Qinf * Z1, ser(A)))
rep("(Q)_inf Z_2 = B = r sum_n s_n r^(n(7n-5)/2)", eq(Qinf * Z2, ser(Bt)))
rep("(Q)_inf Z_3 = C = r sum_n s_n r^(n(7n+3)/2)", eq(Qinf * Z3, ser(C)))
rep("Z_2 = Z_1 + Z_3 - S_2", eq(Z2, Z1 + Z3 - S(2)))
print("\nALL CHECKS PASS" if ok else "\nSOME CHECK FAILED")
