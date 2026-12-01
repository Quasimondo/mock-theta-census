# Witten-Reshetikhin-Turaev invariants of surgeries on the Whitehead link (library; see wrt_whitehead.py for the formulas and tests).
import numpy as np
from mpmath import *
mp.dps = 40
W_WORD = [1, -2, 1, -2, -2]
def setup(r, j=1):
    A = exp(2j*pi*mpf(j)/(4*r)); a = A*A
    br = [a**x - a**(-x) for x in range(0, 4*r + 4)]
    qi = lambda k: (a**k - a**(-k))/(a - 1/a)
    Delta = [(-1)**n*qi(n + 1) for n in range(r - 1)]
    mu = [(-1)**n*A**(n*(n + 2)) for n in range(r - 1)]
    return A, a, br, qi, Delta, mu
def unknot_pm(r, j, sign):
    A, a, br, qi, Delta, mu = setup(r, j)
    return sum(Delta[n]**2*mu[n]**sign for n in range(r - 1))
def lap(r, j, f, hopf=None):
    """over n: sum_M Delta_{M-1} mu_{M-1}^f (-1)^{M-1} {M+n}!/{M-n-1}! (times a weight);  the terms with 2n+1 >= r vanish"""
    A, a, br, qi, Delta, mu = setup(r, j)
    out = []; coef = []
    for n in range((r - 2)//2 + 1):
        s = mpc(0)
        for M in range(n + 1, r):
            p = mpc(1)
            for x in range(M - n, M + n + 1): p *= br[x]
            wgt = Delta[M - 1]*mu[M - 1]**f*(-1)**(M - 1)
            if hopf is not None: wgt *= hopf[M - 1]
            s += wgt*p
        out.append(s)
        fn = mpc(1); f2 = mpc(1)
        for i in range(1, n + 1): fn *= br[i]
        for i in range(1, 2*n + 2): f2 *= br[i]
        coef.append((-1)**n*A**(n*(n + 3))*fn/(f2*br[1]))
    return out, coef
def wrt_whitehead(r, j, fA, chainB):
    """framing fA on one component of W; on the other a chain of integer framings (f_1 on the component, f_2 on its meridian, ...),
    which is the rational slope f_1 - 1/(f_2 - 1/...)."""
    A, a, br, qi, Delta, mu = setup(r, j)
    def chain_weight(fs):
        if not fs: return [mpc(1)]*(r - 1)
        nxt = chain_weight(fs[1:])
        return [sum(Delta[k]*mu[k]**fs[0]*(-1)**k*qi((n + 1)*(k + 1))/qi(n + 1)*nxt[k] for k in range(r - 1)) for n in range(r - 1)]
    LA, coef = lap(r, j, fA)
    LB, _ = lap(r, j, chainB[0], hopf=chain_weight(list(chainB[1:])))
    val = sum(c*x*y for c, x, y in zip(coef, LA, LB))
    k = len(chainB); Mx = np.zeros((k + 1, k + 1)); Mx[0, 0] = fA
    for i in range(k):
        Mx[i + 1, i + 1] = chainB[i]
        if i + 1 < k: Mx[i + 1, i + 2] = Mx[i + 2, i + 1] = 1
    ev = np.linalg.eigvalsh(Mx)
    return val/(unknot_pm(r, j, 1)**int(sum(ev > 0))*unknot_pm(r, j, -1)**int(sum(ev < 0)))
def wrt_knot(r, j, f, knot):
    """integer surgery on a knot with J_N = sum_n c_n prod_{k=1}^n {N+k}{N-k}: figure-eight c_n = 1; left-handed trefoil c_n = (-1)^n a^{n(n+3)}"""
    A, a, br, qi, Delta, mu = setup(r, j); tot = mpc(0)
    for N in range(1, r):
        J = mpc(0)
        for n in range(0, N):
            p = mpc(1)
            for k in range(1, n + 1): p *= br[N + k]*br[N - k]
            J += (1 if knot == '41' else (-1)**n*a**(n*(n + 3)))*p
        tot += Delta[N - 1]*mu[N - 1]**f*(-1)**(N - 1)*qi(N)*J
    return tot/unknot_pm(r, j, 1 if f > 0 else -1)
def Ffam(z, q, N):                       # F(z; q) = sum z^n q^{n(n+1)/2} (-q;q)_n at a root of unity of even order
    s = mpc(0); poch = mpc(1)
    for n in range(N):
        s += z**n*q**(n*(n + 1)//2)*poch; poch *= 1 + q**(n + 1)
        if abs(poch) < mpf(10)**(-25): return s
    return None

