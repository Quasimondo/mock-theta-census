"""L15 part 2: Cohen, Invent. Math. 91 (1988) 409-422, section 4 (pp. 419-421, page images).
Checks Corollary 4.2 (19), Remark 4.6 (k even and odd), Corollary 4.3/(20) and, against them,
our statement sigma(zeta) = -sqrt2 N e(-N/48) + O(1) for zeta = e(-1/N), N even."""
from mpmath import mp, mpf, exp, pi, sqrt, mpc, im, fabs
mp.dps = 30
def e(x): return exp(2j*pi*x)
def sigma(x, k):      # Cohen (1), right form, terminating at a k-th root of unity
    s, p = mpc(1), mpc(1)
    for n in range(k + 1):
        s += (-1)**n * x**(n+1) * p
        p *= 1 - x**(n+1)
    return s
def lhs19(x, k):
    s, p = mpc(0), mpc(1)
    for n in range(k + 1):
        s += x**(n+1) * p
        p *= 1 - x**(2*n+2)
    return s
def rhs19(x, k):
    s, p = mpc(0), mpc(1)
    for n in range(k + 1):
        s += p
        p *= x**(-(n+1)) - 1
    return s
def sigstar(x, k): return -2*lhs19(x, k)          # Cohen (2), second form
def rem46_even(x, k):
    s, p = mpc(0), mpc(1)
    for n in range(k//2):
        s += p; p *= 1 + x**(-(n+1))
    return -s
def rem46_odd(x, k):
    s, p = mpc(0), mpc(1)
    for n in range((k-1)//2 + 1):
        s += p; p *= 1 - x**(2*n+1)
    return s
worst = mpf(0)
for k in range(1, 41):
    for a in range(1, k+1):
        from math import gcd
        if gcd(a, k) != 1: continue
        x = e(mpf(a)/k)
        r = [lhs19(x, k) - rhs19(x, k),
             (rem46_even(x, k) if k % 2 == 0 else rem46_odd(x, k)) - rhs19(x, k),
             sigma(1/x, k) + sigstar(x, k),             # sigma(q) = -sigma*(1/q) at roots of unity
             sigma(x, k) - 2*rhs19(1/x, k)]             # proof of Cor. 4.3 (rearrangement)
        worst = max([worst] + [fabs(t) for t in r])
print('Cor 4.2 (19), Rem 4.6, sigma(1/x) = -sigma*(x), sigma = 2 rhs19(1/x): worst residual %.1e over k <= 40' % worst)
print(' N   sigma(e(-1/N)) + sqrt2 N e(-N/48)   |.|')
for N in (8, 16, 32, 64, 128, 256, 512, 1024):
  with mp.workdps(30 + N // 2):            # the products cancel: about N/2 digits are lost
    z = e(mpf(-1)/N)
    d = sigma(z, N) + sqrt(2)*N*e(mpf(-N)/48)
    # our form: sum_{i<M} (-z;z)_i = -sigma(z)/2 is Remark 4.6 with xi = 1/z
    s, p = mpc(0), mpc(1)
    for i in range(N//2):
        s += p; p *= 1 + z**(i+1)
    print('%4d  %s  %.3f   (sum + sigma/2: %.1e)' % (N, mp.nstr(d, 8), fabs(d), fabs(s + sigma(z, N)/2)))
