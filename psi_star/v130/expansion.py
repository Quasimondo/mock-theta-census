"""Addendum v130: the two estimates behind Theorem 69 (b) of v74 (Lemma P106 and the Laplace expansion with remainder).

P = e^(-eps).  f(u) = Li_2(-e^u) - u^2/2,  g(u) = e^(u/2)/(1 + e^u),  beta_n = B_n(1/2) 2^(n-1)/n!.

 1. Lemma P106: for all real u and N >= 2 even,
        log(-P e^u; P^2)_inf = -Li_2(-e^u)/(2 eps) - sum_{n even, 2 <= n <= N} beta_n eps^(n-1) Li_(2-n)(-e^u) + r_N(u, eps),
        |r_N| <= ((2 eps)^(N-1)/N!) |B_N| M_N,     M_N = int_R |(d/dv)^N log(1 + e^v)| dv.
    The largest |r_N| on a grid -30 <= u <= 30 against the bound, N = 2, 4, 6, eps = 0.2, 0.1, 0.05.
 2. rho_0-hat = (1/2 pi) int e^(-u^2/(4 eps)) g(u)/(-P e^u; P^2)_inf du against its expansion
        (eps/pi)^(1/2) 5^(-1/4) phi e^(-pi^2/(30 eps)) (1 + a_1 eps + a_2 eps^2 + a_3 eps^3 + O(eps^4)),
    a_1, a_2, a_3 the closed forms of v74:  (quotient - partial sum)/eps^(K+1) stays bounded for K = 0, 1, 2, 3.
 3. The tail: f(u) <= f(u_0) - (u - u_0)^2/2 on a grid (f'' <= -1).

python3 expansion.py      (half a minute)
"""
from mpmath import mp, mpf, pi, exp, log, sqrt, polylog, quad, qp, bernoulli, factorial, diff, inf
mp.dps = 30
ok = True
def check(c):
    global ok
    ok = ok and bool(c)
    return "   ok" if c else "   FAILED"
def beta(n): return bernoulli(n)*(mpf(2)**(1 - n) - 1)*mpf(2)**(n - 1)/factorial(n)      # B_n(1/2) = (2^(1-n) - 1) B_n
def Lineg(s, u):
    """Li_s(-e^u) for integer s <= 2, stable for large |u| (inversion for u > 0)"""
    if u <= 0: return polylog(s, -exp(u)).real
    if s == 2: return -pi**2/6 - u*u/2 - polylog(2, -exp(-u)).real
    if s == 0: return -1/(1 + exp(-u))
    # s < 0 even order pairs: Li_s(-e^u) = (-1)^(s-1) Li_s(-e^-u) for s <= -1
    return (-1)**(s - 1)*polylog(s, -exp(-u)).real
def logprod(u, eps):
    P = exp(-eps)
    if u <= 20: return log(qp(-P*exp(u), P*P)).real
    # for large u use the sum of logs directly
    tot = mpf(0); k = 0
    while True:
        t = u - (2*k + 1)*eps
        term = log(1 + exp(t)) if t < 40 else t + exp(-t)
        tot += term
        if t < -80: break
        k += 1
    return tot
print("1. Lemma P106: the Euler-Maclaurin remainder, uniformly in u")
def dN(N):
    # (d/dv)^N log(1 + e^v) = -Li_(1-N)(-e^v)
    return lambda v: abs(Lineg(1 - N, v))
grid = [mpf(k)/2 for k in range(-60, 61)]
for N in (2, 4, 6):
    M = 2*quad(dN(N), [0, 1, 2, 4, 8, 16, 40]) if True else None     # the integrand is even in v
    for eps in (mpf(1)/5, mpf(1)/10, mpf(1)/20):
        worst = mpf(0)
        for u in grid:
            approx = -Lineg(2, u)/(2*eps) - sum(beta(n)*eps**(n - 1)*Lineg(2 - n, u) for n in range(2, N + 1, 2))
            worst = max(worst, abs(logprod(u, eps) - approx))
        bound = (2*eps)**(N - 1)/factorial(N)*abs(bernoulli(N))*M
        print("   N = %d, eps = %s: largest |r_N| = %s, bound %s (M_N = %s)" % (N, mp.nstr(eps, 3), mp.nstr(worst, 4), mp.nstr(bound, 4), mp.nstr(M, 6)) + check(worst <= bound))
print("2. the expansion of rho_0-hat")
phi = (sqrt(5) - 1)/2; s5 = sqrt(5)
a = [mpf(1), mpf(97)/120 - 17*s5/40, mpf(57863)/14400 - 1693*s5/960, mpf(39053069)/1296000 - 972059*s5/72000]
u0 = log(phi)
def rho0(eps):
    P = exp(-eps)
    fn = lambda u: exp(-u*u/(4*eps) - logprod(u, eps) + pi**2/(30*eps))*exp(u/2)/(1 + exp(u))
    w = 6*sqrt(eps)
    return quad(fn, [u0 - 8*w, u0 - 2*w, u0 - w, u0, u0 + w, u0 + 2*w, u0 + 8*w])/(2*pi)
rows = []
for eps in (mpf(1)/5, mpf(1)/10, mpf(1)/20, mpf(1)/40):
    T = rho0(eps)/(sqrt(eps/pi)*phi/mpf(5)**(mpf(1)/4))
    rem = [(T - sum(a[k]*eps**k for k in range(K + 1)))/eps**(K + 1) for K in range(4)]
    rows.append(rem)
    print("   eps = %s: quotient = %s;  (quotient - S_K)/eps^(K+1), K = 0..3: %s" % (mp.nstr(eps, 3), mp.nstr(T, 14), ", ".join(mp.nstr(r, 7) for r in rem)))
good = all(abs(rows[-1][K] - a[K + 1]) < mpf(1)/5*max(1, abs(a[K + 1])) for K in range(3)) and abs(rows[-1][3]) < 400
print("   the first three columns tend to a_1, a_2, a_3 = %s, %s, %s; the fourth stays bounded" % (mp.nstr(a[1], 7), mp.nstr(a[2], 7), mp.nstr(a[3], 7)) + check(good))
print("3. f(u) <= f(u_0) - (u - u_0)^2/2")
f = lambda u: Lineg(2, u) - u*u/2
f0 = f(u0)
worst = max(f(u) - f0 + (u - u0)**2/2 for u in [mpf(k)/10 for k in range(-300, 301)])
print("   f(u_0) + pi^2/15 = %s; largest value of f(u) - f(u_0) + (u - u_0)^2/2 on -30 <= u <= 30: %s" % (mp.nstr(f0 + pi**2/15, 3), mp.nstr(worst, 3)) + check(abs(f0 + pi**2/15) < mpf(10)**(-25) and worst <= mpf(10)**(-25)))
print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
