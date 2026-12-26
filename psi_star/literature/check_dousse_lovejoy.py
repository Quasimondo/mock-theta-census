"""S9 reading: Dousse-Lovejoy, arXiv:2509.21230v1, Props. 3.1, 3.2 (pp. 6-7, page images).
Convention (p. 5): sum_{j=a}^{b} f(j) = -sum_{j=b+1}^{a-1} f(j) when a > b; so for k < 0 the inner
sum over j = -k..k is minus the sum over |j| <= -k-1.  (3.1), (3.2) carry no sgn(k); (3.4), (3.5) do.
Checks all four at every primitive root of order <= 20, and (3.5) = sum_{k<n}(-q)_k = -sigma(q)/2
(Cohen Remark 4.6) at q = e(-1/N) for even N up to 200."""
from mpmath import mp, mpf, exp, pi, mpc, fabs, sqrt
from math import gcd
mp.dps = 30
e = lambda x: exp(2j*pi*x)
def poch(a, q, k):
    r = mpc(1)
    for i in range(k): r *= 1 - a*q**i
    return r
def inner(k, f):                      # sum_{j=-k}^{k} f(j) with the standard convention
    if k >= 0: return sum(f(j) for j in range(-k, k+1))
    return -sum(f(j) for j in range(k+1, -k))
def D(n, g, with_sgn):                # sum_{k=-n}^{n-1} [sgn(k)] sum_{j=-k}^{k} g(k, j)
    return sum((1 if (k >= 0 or not with_sgn) else -1)*inner(k, lambda j: g(k, j)) for k in range(-n, n))
T = lambda k, j: k*k - j*(3*j+1)//2
w = {}
for n in range(1, 21):
    for a in range(1, n+1):
        if gcd(a, n) != 1: continue
        q = e(mpf(a)/n); r = {}
        r['(3.1)'] = sum(poch(q, q, k) for k in range(n)) + D(n, lambda k, j: T(k, j)*q**(-k*k + j*(3*j+1)//2)*(-1)**j, False)/n
        r['(3.2)'] = sum(poch(q, q, k)**2*q**(k+1) for k in range(n)) + D(n, lambda k, j: T(k, j)*q**(k*k - j*(3*j+1)//2)*(-1)**j, False)/n
        lhs = sum(poch(q*q, q*q, k)*q**(k+1) for k in range(n))
        if n % 2:
            r['(3.4) odd'] = lhs + D(n, lambda k, j: T(k, j)*(-1)**(k+j)*q**(k*k - j*(3*j+1)//2), True)/n**2
        else:
            r['(3.4) even'] = lhs + D(n, lambda k, j: (-1)**(k+j)*q**(k*k - j*(3*j+1)//2), True)/4
            r['(3.5)'] = sum(poch(-q, q, k) for k in range(n)) - D(n, lambda k, j: (-1)**(k+j)*q**(-k*k + j*(3*j+1)//2), True)/4
        for key, v in r.items(): w[key] = max(w.get(key, 0), fabs(v))
print('worst residuals at all primitive roots of order <= 20:', {k: '%.1e' % v for k, v in w.items()})
def sigma(x, k):
    s, p = mpc(1), mpc(1)
    for m in range(k + 1):
        s += (-1)**m * x**(m+1) * p; p *= 1 - x**(m+1)
    return s
for N in (20, 50, 100, 200):
    with mp.workdps(30 + N // 2):
        z = e(mpf(-1)/N)
        rhs = D(N, lambda k, j: (-1)**(k+j)*z**(-k*k + j*(3*j+1)//2), True)/4
        print('N = %3d: (3.5) + sigma/2 = %.1e, |(3.5) - (N/sqrt2) e(-N/48)| = %.3f'
              % (N, fabs(rhs + sigma(z, N)/2), fabs(rhs - N/sqrt(2)*e(mpf(-N)/48))))
