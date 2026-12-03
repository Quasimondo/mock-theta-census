"""Addendum v113: the two series in Q of the correction of v111 (k = 2, j = 1), as exact power series in p = Q^(1/2) (python-flint, to p^240).

   G(x) = sum_{r,s>=0} x^r p^(r^2+r-rs+s(s+1)/2) / ((p^3;p^2)_r (p^2;p^2)_s),    S_+ = G(1),  S_- = -G(-1)      (S_+-: the series of v111, section 2, Remark 4)
   F(y) = sum_r y^r p^(r^2+r)/(p^3;p^2)_r,     w_s = p^(s(s+1)/2)/(p^2;p^2)_s,     G(eps) = sum_s w_s F(eps p^(-s))
 1. the rank-two form against the sums of A_t of v111
 2. Lemma P94: F(y) = (1-p) + p(1+yp) F(y p^2);  G(eps) = alpha_eps F(eps) + beta_eps F(eps/p) + gamma_eps, with
       alpha_eps = sum_l eps^l p^(l^2+2l) (-eps p;p^2)_l/(p^2;p^2)_(2l),   beta_eps = sum_l eps^l p^(l^2+3l+1) (-eps p^2;p^2)_l/(p^2;p^2)_(2l+1),
       gamma_eps = sum_s w_s c_s,  c_0 = c_1 = 0,  c_(s+2) = (1-p) + (p + eps p^(-s)) c_s
 3. the values of F: F(1) = (1-p) nu(-p), F(1/p) = (1-p)(1 + 2 psi(p)) (third order mock theta functions), F(-1/p) = 1-p,
       F(-1) = (1-p) sum_j (-1)^j p^(j(3j+2)) (1 + p^(2j+1))                                                      (Observation M21)
 4. Observation M21: alpha_+, beta_+ are products of modulus 28 in p; alpha_-(p) = alpha_+(-p); beta_- is a false theta series
 5. the remainders gamma_+, gamma_- (first coefficients; not identified)

python3 qside.py        (about a minute)
"""
from flint import fmpz_series, ctx
N = 240
ctx.cap = N
p = fmpz_series([0, 1], N); one = fmpz_series([1], N); zero = fmpz_series([0], N)
def P(e, c=1): return c*p**e if 0 <= e < N else zero
def geo(e): return one/(one - p**e) if e < N else one
inv_s = [one]                                   # 1/(p^2;p^2)_s
for s in range(1, 80): inv_s.append(inv_s[-1]*geo(2*s))
inv_r = [one]                                   # 1/(p^3;p^2)_r
for r in range(1, 40): inv_r.append(inv_r[-1]*geo(2*r + 1))
w = [P(s*(s + 1)//2)*inv_s[s] for s in range(80)]
def eq(a, b): return all(a[i] == b[i] for i in range(N))
def F(eps, k):                                  # F(eps p^k), k >= -1 (the exponent r^2 + r + kr is >= 0)
    return sum((P(r*r + r + k*r, eps**r)*inv_r[r] for r in range(40)), zero)
def G(eps):
    tot = zero
    for r in range(40):
        for s in range(80):
            e = r*r + r - r*s + s*(s + 1)//2
            if 0 <= e < N: tot += eps**r*P(e)*inv_r[r]*inv_s[s]
    return tot
ok = True
print("1. the rank-two form")
def A(t):                                       # A_t of v111 at j = 1, in p: p^(t^2-t) omega(Q^(3/4-t/2)) / (p^3;p^2)_(t-1)
    om = sum((P(t*t - t + s*(s + 3)//2 - t*s)*inv_s[s] for s in range(80)), zero)
    return om*inv_r[t - 1]
Sp = sum((A(t) for t in range(1, 30)), zero); Sm = sum(((-1)**t*A(t) for t in range(1, 30)), zero)
Gp, Gm = G(1), G(-1)
good = eq(Sp, Gp) and eq(Sm, -1*Gm); ok = ok and good
print("   S_+ = G(1), S_- = -G(-1):", "hold" if good else "FAIL")
print("2. Lemma P94")
good = all(eq(F(eps, k), one - p + p*(one + eps*p**(k + 1))*F(eps, k + 2)) for eps in (1, -1) for k in (-1, 0, 1, 2, 3)); ok = ok and good
print("   F(y) = (1-p) + p(1+yp)F(yp^2) at y = +-p^k, k = -1..3:", "holds" if good else "FAILS")
def pochpm(sg, base, step, n):                  # prod_{i<n} (1 + sg p^(base + step i))
    r = one
    for i in range(n): r = r*(one + sg*P(base + step*i))
    return r
parts = {}
for eps in (1, -1):
    alpha = sum((P(l*l + 2*l, eps**l)*pochpm(eps, 1, 2, l)*inv_s[2*l] for l in range(20)), zero)
    beta = sum((P(l*l + 3*l + 1, eps**l)*pochpm(eps, 2, 2, l)*inv_s[2*l + 1] for l in range(20)), zero)
    # gamma from the recurrence of the Laurent polynomials c_s (dictionaries exponent -> coefficient)
    c = {0: {}, 1: {}}
    for s in range(0, 60):
        d = {0: 1, 1: -1}
        for e, v in c[s].items():
            d[e + 1] = d.get(e + 1, 0) + v; d[e - s] = d.get(e - s, 0) + eps*v
        c[s + 2] = {e: v for e, v in d.items() if v}
    gamma = zero
    for s in range(0, 62):
        base = s*(s + 1)//2
        for e, v in c[s].items():
            assert base + e >= 0
            if base + e < N: gamma += v*P(base + e)*inv_s[s]
    F0 = F(eps, 0); Fm1 = F(eps, -1)
    good = eq(Gp if eps == 1 else Gm, alpha*F0 + beta*Fm1 + gamma); ok = ok and good
    print("   eps = %2d: G(eps) = alpha F(eps) + beta F(eps/p) + gamma:" % eps, "holds" if good else "FAILS")
    parts[eps] = (alpha, beta, gamma, F0, Fm1)
print("3. the values of F")
nu_neg = sum((P(n*(n + 1))*geo(1)*inv_r[n] for n in range(20)), zero)             # nu(-p) = sum p^(n(n+1))/(p;p^2)_(n+1)
psi3 = sum((P(n*n)*geo(1)*inv_r[n - 1] for n in range(1, 20)), zero)                # psi(p) = sum_{n>=1} p^(n^2)/(p;p^2)_n
ft = sum(((-1)**j*(P(j*(3*j + 2)) + P(j*(3*j + 2) + 2*j + 1)) for j in range(0, 12)), zero)
tests = [("F(1) = (1-p) nu(-p)", parts[1][3], (one - p)*nu_neg), ("F(1/p) = (1-p)(1 + 2 psi(p))", parts[1][4], (one - p)*(one + 2*psi3)),
         ("F(-1/p) = 1 - p", parts[-1][4], one - p), ("F(-1) = (1-p) sum (-1)^j p^(j(3j+2)) (1 + p^(2j+1))", parts[-1][3], (one - p)*ft)]
for name, a, b in tests:
    good = eq(a, b); ok = ok and good; print("   %-58s %s" % (name, "holds" if good else "FAILS"))
print("4. Observation M21")
def prod(res_plus, res_minus, mod, var=1):       # prod over n = 1.. of (1 - p^(var n))^(-1) for n in res_plus, (1 - p^(var n))^(+1) for n in res_minus (classes mod `mod`)
    r = one
    for n in range(1, N):
        if var*n >= N: break
        if n % mod in res_plus: r = r*geo(var*n)
        if n % mod in res_minus: r = r*(one - p**(var*n))
    return r
ap = prod({3, 4, 5, 7, 8, 9, 11, 17, 19, 20, 21, 23, 24, 25}, {14}, 28)
bp = p*prod({1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13}, set(), 14, 2)*prod({5, 9}, set(), 14, 2)
am = fmpz_series([(-1)**i*int(parts[1][0][i]) for i in range(N)], N)
bm = sum(((-1)**j*(P(21*j*j + 11*j + 1) + P(21*j*j + 17*j + 3) + P(21*j*j + 25*j + 7) + P(21*j*j + 31*j + 11)) for j in range(0, 6)), zero)
tests = [("alpha_+ = (p^14;p^28)/prod_{n = +-3,4,5,7,8,9,11 mod 28} (1-p^n)", parts[1][0], ap),
         ("beta_+ = p / prod_{m not 0,+-4 mod 14} (1-Q^m) prod_{m = +-5 mod 14} (1-Q^m)", parts[1][1], bp),
         ("alpha_-(p) = alpha_+(-p)", parts[-1][0], am),
         ("beta_- = sum_j (-1)^j (p^(21j^2+11j+1) + p^(21j^2+17j+3) + p^(21j^2+25j+7) + p^(21j^2+31j+11))", parts[-1][1], bm)]
for name, a, b in tests:
    good = eq(a, b); ok = ok and good; print("   %-96s %s" % (name, "holds" if good else "FAILS"))
print("5. the remainders")
print("   gamma_+:", [int(parts[1][2][i]) for i in range(40)])
print("   gamma_-:", [int(parts[-1][2][i]) for i in range(40)])
print("all hold" if ok else "FAILURE")
