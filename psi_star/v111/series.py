"""Addendum v111: the series in the dual nome, as exact power series (python-flint, to order 300).

With (a)_n = (a; q)_n:
   X(q) = sum (-1)^n q^(n^2)/(-q)_(2n),  chi(q) = sum (-1)^n q^((n+1)^2)/(-q)_(2n+1)       (tenth order mock theta functions)
   X1 = sum (-1)^n q^(n^2+n)/(-q)_(2n),  chi1 = sum (-1)^n q^(n^2+n)/(-q)_(2n+1),
   phi(q) = sum q^(n(n+1)/2)/(q;q^2)_(n+1),  psi(q) = sum q^((n+1)(n+2)/2)/(q;q^2)_(n+1)   (tenth order mock theta functions)
   phif, psif: the same two series with the extra sign (-1)^(n+1)
 1. Observation M19: X1, chi1, psif, phif are false theta functions (four formulas)
 2. Lemma P93, the relations from the equation in W:
       sum (-1)^n q^(n^2-n)/(-q)_(2n) = 2 - chi1 - X1,    sum (-1)^n q^(n^2)/(-q)_(2n+1) = X - chi,    X + chi + sum (-1)^n q^(n^2+2n)/(-q)_(2n) = 2
 3. the first coefficients of phi, psi, X, chi (for comparison with the literature)
 4. the two series in Q of the correction for k = 2 at the special points with j = 1 (first coefficients; not identified)

python3 series.py        (seconds)
"""
from flint import fmpz_series, ctx
N = 300
ctx.cap = N
q = fmpz_series([0, 1], N); one = fmpz_series([1], N); zero = fmpz_series([0], N)
def P(e): return q**e if e < N else zero
negp = [one]
for i in range(1, 80): negp.append(negp[-1]*(one + P(i)))                     # (-q; q)_n
oddp = [one]
for i in range(0, 80): oddp.append(oddp[-1]*(one - P(2*i + 1)))                # (q; q^2)_n
def S(expo, den, sign): 
    tot = zero
    for n in range(0, 40):
        if expo(n) < N: tot += sign(n)*P(expo(n))/den(n)
    return tot
alt = lambda n: (-1)**n
X = S(lambda n: n*n, lambda n: negp[2*n], alt); chi = S(lambda n: (n + 1)**2, lambda n: negp[2*n + 1], alt)
X1 = S(lambda n: n*n + n, lambda n: negp[2*n], alt); chi1 = S(lambda n: n*n + n, lambda n: negp[2*n + 1], alt)
phi = S(lambda n: n*(n + 1)//2, lambda n: oddp[n + 1], lambda n: 1); psi = S(lambda n: (n + 1)*(n + 2)//2, lambda n: oddp[n + 1], lambda n: 1)
phif = S(lambda n: n*(n + 1)//2, lambda n: oddp[n + 1], lambda n: (-1)**(n + 1)); psif = S(lambda n: (n + 1)*(n + 2)//2, lambda n: oddp[n + 1], lambda n: (-1)**(n + 1))
def sparse(terms):
    tot = zero
    for c, e in terms:
        if 0 <= e < N: tot += c*P(e)
    return tot
R = range(0, 40)
ok = True
tests = [("X1   = sum_(n>=0) q^(n(5n+1)/2) - sum_(n>=1) q^(n(5n-1)/2)", X1, sparse([(1, n*(5*n + 1)//2) for n in R] + [(-1, n*(5*n - 1)//2) for n in R if n >= 1])),
         ("chi1 = sum_(n>=0) q^(n(5n+3)/2) - sum_(n>=1) q^(n(5n-3)/2)", chi1, sparse([(1, n*(5*n + 3)//2) for n in R] + [(-1, n*(5*n - 3)//2) for n in R if n >= 1])),
         ("psif = sum_(n>=1) (-1)^n (q^(5n^2-6n+2) + q^(5n^2-4n+1))", psif, sparse([((-1)**n, 5*n*n - 6*n + 2) for n in R if n >= 1] + [((-1)**n, 5*n*n - 4*n + 1) for n in R if n >= 1])),
         ("phif = sum_(n>=0) (-1)^(n+1) (q^(5n^2+2n) + q^(5n^2+8n+3))", phif, sparse([((-1)**(n + 1), 5*n*n + 2*n) for n in R] + [((-1)**(n + 1), 5*n*n + 8*n + 3) for n in R]))]
print("1. Observation M19 (to q^%d)" % N)
for name, a, b in tests:
    good = all(a[i] == b[i] for i in range(N)); ok = ok and good; print("   %-62s %s" % (name, "holds" if good else "FAILS"))
print("2. the relations of Lemma P93 (to q^%d)" % N)
Xm = S(lambda n: n*n - n, lambda n: negp[2*n], alt); chi0 = S(lambda n: n*n, lambda n: negp[2*n + 1], alt); X2 = S(lambda n: n*n + 2*n, lambda n: negp[2*n], alt)
for name, a, b in (("sum (-1)^n q^(n^2-n)/(-q)_(2n) = 2 - chi1 - X1", Xm, 2*one - chi1 - X1), ("sum (-1)^n q^(n^2)/(-q)_(2n+1) = X - chi", chi0, X - chi), ("X + chi + sum (-1)^n q^(n^2+2n)/(-q)_(2n) = 2", X + chi + X2, 2*one)):
    good = all(a[i] == b[i] for i in range(N)); ok = ok and good; print("   %-62s %s" % (name, "holds" if good else "FAILS"))
print("3. first coefficients")
for name, f in (("phi", phi), ("psi", psi), ("X  ", X), ("chi", chi)): print("   %s %s" % (name, [int(f[i]) for i in range(16)]))
print("4. the series in Q of the correction for k = 2 at u_(1,N) (section 2, Remark 4), as power series in s = Q^(1/4)")
M = 120; ctx.cap = M
s_ = fmpz_series([0, 1], M); one_ = fmpz_series([1], M); zero_ = fmpz_series([0], M)
def geo(e): return one_/(one_ - s_**e) if e < M else one_
def A(t, j=1):                       # A_t = Q^(t^2/2 - jt/2) omega(Q^(3/4 - t/2); Q) / (Q^(3/2); Q)_(t-1)
    tot = zero_; den = one_
    for n in range(0, 60):
        e = 2*t*t - 2*j*t + n*n + 3*n - 2*t*n
        assert e >= 0
        if e < M: tot += s_**e*den
        den = den*geo(4*(n + 1))
    for i in range(t - 1): tot = tot*geo(6 + 4*i)
    return tot
S1 = zero_; S2 = zero_
for t in range(1, 14): S1 += A(t); S2 += (-1)**t*A(t)
print("   sum A_t        (coefficients of Q^(n/2), n = 0..39):", [int(S1[2*i]) for i in range(40)])
print("   sum (-1)^t A_t (coefficients of Q^(n/2), n = 0..39):", [int(S2[2*i]) for i in range(40)])
print("   odd powers of s absent:", all(int(S1[2*i + 1]) == 0 and int(S2[2*i + 1]) == 0 for i in range(59)))
print("all hold" if ok else "FAILURE")
