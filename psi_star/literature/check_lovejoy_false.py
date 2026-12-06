"""Lovejoy, Bailey pairs and indefinite quadratic forms, II. False indefinite theta functions
(author's draft of 29 Nov 2021, uploaded by Mario; published version behind a paywall).
Numerical check of Corollary 1.6 (1.27), (1.28) and Corollary 1.5 (1.24), k = 2, 3, all 1 <= l < k.
Opus, 6 Dec 2026."""
from mpmath import mp, mpf
from itertools import combinations_with_replacement
from math import comb
mp.dps = 40
q = mpf('0.27')
def qp(n):
    p = mpf(1)
    for i in range(1, n+1): p *= 1 - q**i
    return p
QP = [qp(n) for n in range(80)]
def sg(j): return 1 if j >= 0 else -1   # sgn(j) = 1 for j >= 0, -1 for j < 0 (see the note in the log)
def tuples(k, N):  # n_1 <= ... <= n_{2k-1} <= N  (all nondecreasing)
    for t in combinations_with_replacement(range(N+1), 2*k-1):
        yield (0,) + t  # 1-based
def lhs(which, k, l, N, m=0):
    s = mpf(0)
    for n in tuples(k, N):
        top = n[2*k-1]
        den = QP[n[1]]**2
        for i in range(2, 2*k): den *= QP[n[i]-n[i-1]]
        common = -comb(n[k]+1, 2) - sum(n[i]*n[i+1] for i in range(1, k)) + comb(n[1]+1, 2)
        if which == '1.28':
            e = comb(top+1, 2) + sum(n[k+i]**2 + n[k+i] for i in range(0, k-1)) + common - sum(n[i] for i in range(1, l+1))
            s += q**e*QP[top]*(-1)**(top+n[k]+n[1])/den
        elif which == '1.27':
            e = comb(top+1, 2) + sum(n[k+i]**2 + n[k+i] for i in range(0, k-1)) + common - sum(n[i] for i in range(2, l+1))
            s += 2*q**e*QP[top]*(-1)**(top+n[k]+n[1])/(den*(1+q**n[1]))
        elif which == '1.24':
            e = top**2 + sum(n[k+i]**2 for i in range(0, k-1)) + sum(n[k+i] for i in range(0, m)) + common - sum(n[i] for i in range(2, l+1))
            s += 2*q**e*(-1)**(n[k]+n[1])/(den*(1+q**n[1]))
    return s
def rhs(which, k, l, N, m=0):
    s = mpf(0)
    for n in range(N+1):
        for j in range(-n, n+1):
            if which == '1.28':
                s += (-1)**n*sg(j)*q**(k*n*n + (k-1)*n + comb(n+1, 2) - k*j*j - l*j)*(1 - q**(2*n+1))
            elif which == '1.27':
                s += (-1)**n*sg(j)*q**(k*n*n + (k-1)*n + comb(n+1, 2) - mpf((2*k-1)*j*j + (2*l-1)*j)/2)*(1 - q**(2*n+1))
            elif which == '1.24':
                s += sg(j)*q**((k+1)*n*n + m*n - mpf((2*k-1)*j*j + (2*l-1)*j)/2)
                if n >= 1 and abs(j) <= n-1:
                    s -= sg(j)*q**((k+1)*n*n - m*n - mpf((2*k-1)*j*j + (2*l-1)*j)/2)
    if which == '1.24': s /= QP[79]*qp(200)/QP[79]
    return s
for which in ('1.28', '1.27', '1.24'):
    for k in (2, 3):
        N = 16 if k == 2 else 9
        for l in range(1, k):
            for m in ((0, 1, 2) if which == '1.24' else (0,)):
                a, b = lhs(which, k, l, N, m), rhs(which, k, l, 40, m)
                print(f"({which}) k={k} l={l}" + (f" m={m}" if which == '1.24' else "") + f": {mp.nstr(a,15)}  diff {mp.nstr(abs(a-b),3)}")
