"""Addendum v126: the corrected Step 3 of the proof of Theorem 124 (v121), after an audit by another model.

On the ray arg x = arctan(1/2): s = sin(eps_1) = 1/sqrt 5.  Lambda(a, b) <= pi^2/(3s) - gamma (a^2 + b^2), gamma = lambda_0 s/2,
lambda_0 = (3 - sqrt 5)/4 the smaller eigenvalue of the form a^2 - ab + b^2/2.

 1. lambda_0: the eigenvalue, the form minus lambda_0 (a^2 + b^2) on a grid of directions, and the audit's point: with lambda_0
    rounded up to three decimals the inequality fails in the direction of the eigenvector.
 2. The exponent outside the square: pi^2/(3s) - gamma 12.5^2.
 3. The number of pairs of non-negative integers with r^2 + s^2 = n is at most sqrt(n) + 1 (n <= 40000).
 4. The sum over the pairs outside: S(rho) = sum over r^2 + s^2 > 12.5^2/rho^2 of exp(pi^2/(3 s rho) - gamma rho (r^2 + s^2)),
    against exp(E/rho), E the exponent of 2: rho times the quotient stays bounded, and rho log S -> E.
 5. Step 5: sum_{l >= L} exp(-c l^2) <= exp(-c L^2)/(1 - exp(-2 c L)), at the values used (c = s rho/2, L = 6/rho).

python3 tail.py      (a few seconds)
"""
from mpmath import mp, mpf, sqrt, pi, exp, log, cos, sin, floor, ceil
mp.dps = 40
ok = True
def check(c):
    global ok
    ok = ok and bool(c)
    return "   ok" if c else "   FAILED"
s = 1/sqrt(5); lam = (3 - sqrt(5))/4; gam = lam*s/2
print("1. lambda_0 = (3 - sqrt 5)/4 = %s" % mp.nstr(lam, 12))
disc = lam**2 - mpf(3)/2*lam + mpf(1)/4          # characteristic polynomial of [[1, -1/2], [-1/2, 1/2]]
print("   characteristic polynomial x^2 - (3/2) x + 1/4 at lambda_0: %s" % mp.nstr(disc, 3) + check(abs(disc) < mpf(10)**(-35)))
worst = min(cos(th)**2 - cos(th)*sin(th) + sin(th)**2/2 - lam for th in [pi*k/20000 for k in range(20000)])
print("   min over 20000 directions of (form - lambda_0) on the unit circle: %s" % mp.nstr(worst, 3) + check(worst > -mpf(10)**(-30) and worst < mpf(10)**(-7)))
up = ceil(lam*1000)/1000
worst_up = min(cos(th)**2 - cos(th)*sin(th) + sin(th)**2/2 - up for th in [pi*k/20000 for k in range(20000)])
print("   the same with lambda_0 rounded up to three decimals: %s (negative: that constant is not a lower bound)" % mp.nstr(worst_up, 3) + check(worst_up < 0))
A = pi**2/(3*s); E = A - gam*mpf("12.5")**2
print("2. pi^2/(3s) = %s, gamma = %s, exponent outside: %s" % (mp.nstr(A, 9), mp.nstr(gam, 9), mp.nstr(E, 9)) + check(mpf("0.68369") < E < mpf("0.6837")))
print("3. representations r^2 + s^2 = n with r, s >= 0")
NMAX = 40000; cnt = [0]*(NMAX + 1)
r = 0
while r*r <= NMAX:
    t = 0
    while r*r + t*t <= NMAX:
        cnt[r*r + t*t] += 1; t += 1
    r += 1
bad = [n for n in range(NMAX + 1) if cnt[n] > int(n**0.5) + 1]
print("   n <= %d: the largest number is %d; cases above sqrt(n) + 1: %d" % (NMAX, max(cnt), len(bad)) + check(not bad))
print("4. the sum outside the disc")
vals = []
for rho in (mpf(1)/5, mpf(1)/10, mpf(1)/20, mpf(1)/40):
    T = mpf("12.5")**2/rho**2
    c = gam*rho; S = mpf(0)
    rmax = int(sqrt(T + 60/c)) + 2          # beyond T + 60/c the terms are below e^-60 of the first
    for r in range(0, rmax + 1):
        t0 = 0 if r*r > T else int(floor(sqrt(T - r*r))) + 1
        if r*r + t0*t0 <= T: t0 += 1
        t = t0
        while True:
            n = r*r + t*t
            if n > T + 60/c: break
            S += exp(-c*(n - T)); t += 1
    # S = exp(c T) * sum exp(-c n) = exp(gamma 12.5^2/rho) * (sum); so the full sum is exp(E/rho) * S
    q = S*rho
    vals.append(q)
    print("   rho = %s: sum = exp(E/rho) * %s;  rho * that factor = %s;  rho log(sum) = %s" % (mp.nstr(rho, 4), mp.nstr(S, 6), mp.nstr(q, 6), mp.nstr(E + rho*log(S), 7)))
print("   rho * factor stays bounded: the sum is of the size rho^-1 exp(E/rho), within the proved bound C rho^-2 exp(E/rho); (pi/4)/gamma = %s" % mp.nstr(pi/4/gam, 5) + check(max(vals) < 20 and min(vals) > 17))
print("5. the one-dimensional tail of Step 5")
good = True
for rho in (mpf(1)/5, mpf(1)/20, mpf(1)/80):
    c = s*rho/2; L = int(ceil(6/rho))
    tail = sum(exp(-c*(l*l - L*L)) for l in range(L, L + int(80/(2*c*L)) + 50))
    bound = 1/(1 - exp(-2*c*L))
    good = good and tail <= bound
    print("   rho = %s: sum_{l >= L} exp(-c (l^2 - L^2)) = %s <= 1/(1 - exp(-2cL)) = %s" % (mp.nstr(rho, 4), mp.nstr(tail, 8), mp.nstr(bound, 8)))
print("   " + ("ok" if good else "FAILED")); ok = ok and good
print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
