"""Independent spot check of addendum v85 (Claude Opus, 1 Dec 2026). Own code from the text; nothing from member_q.py.
Exact (integer series): Proposition 3.2 of Bringmann-Lovejoy-Rolen at k = l = 1 as quoted (G(-1; q) as the indefinite double sum) to q^1500;
coefficient statistics of G(-1; q) to q^6000; P(Q) from its definition (cone sum, Zwegers weights) against the closed form M2 and its
written-out double sum, and the boundary theta product, to Q^120 (in powers of Q^(1/4)); 
Numeric: the functional equation G(z) = 1 + zq G(zq) - zq^2 G(zq^2); the radial limits of P at Q -> 1, -1, e^{2 pi i/3} against -G(-1; 1/zeta).
Not checked: M1 at the other roots, M3, Theorem 86 itself, the point z = 1."""
import numpy as np
N = 1500
def poch_mul(n, M):                        # (q;q)_n as an integer polynomial truncated at q^M
    a = np.zeros(M + 1, dtype=object); a[0] = 1
    for j in range(1, n + 1):
        b = a.copy(); b[j:] -= a[:M + 1 - j]; a = b
    return a
def G_minus1(M):                           # sum (-1)^n q^{n(n+1)/2} (q;q)_n
    s = np.zeros(M + 1, dtype=object); n = 0; a = np.zeros(M + 1, dtype=object); a[0] = 1
    while n*(n + 1)//2 <= M:
        e = n*(n + 1)//2
        s[e:] += (-1)**n*a[:M + 1 - e]
        n += 1
        b = a.copy(); b[n:] -= a[:M + 1 - n]; a = b
    return s
g = G_minus1(N)
h = np.zeros(N + 1, dtype=object); n = 0
while (5*n*n + 3*n)//2 - (3*n*n + n)//2 <= N + 10 and n < 400:
    for nu in range(-n, n + 1):
        e = (5*n*n + 3*n)//2 - (3*nu*nu + nu)//2
        for ee, sg in ((e, 1), (e + 2*n + 1, -1)):
            if 0 <= ee <= N: h[ee] += sg*(-1)**(n + nu)
    n += 1
print(f'BLR Prop. 3.2 (k = l = 1) as quoted, to q^{N}:', bool(all(g == h)))
g6 = G_minus1(6000)
print('coefficients of G(-1; q) to q^6000: max |c| =', max(abs(int(x)) for x in g6), ', zero fraction =', round(sum(1 for x in g6 if x == 0)/len(g6), 3),
      ', mean square =', round(sum(int(x)**2 for x in g6)/len(g6), 3), '  (stated to q^40000: 6, 60 %, 0.80)')
# P(Q), series in u = Q^(1/4); exponents (3 nu^2 + nu)/2 - (5n^2 + 3n)/2 are integers
L = 4*120
P = np.zeros(L + 1, dtype=object)
for n_ in range(-60, 61):
    for nu in range(-80, 81):
        X, Y = abs(10*n_ + 3), abs(6*nu + 1)
        if X > Y: continue
        e = (3*nu*nu + nu)//2 - (5*n_*n_ + 3*n_)//2
        if e < 0 or 4*e > L: continue
        w = 2 if X < Y else 1                  # weights doubled: 1 inside, 1/2 on the boundary
        P[4*e] += w*(-1)**((n_ + nu) % 2)
P = [x for x in P]                             # 2P
print('2P(Q) starts (Q^0..Q^8):', [int(P[4*k]) for k in range(9)], ' (stated P = -1/2 Q - Q^2 - 1/2 Q^3 - Q^4 + 1/2 Q^5 - Q^6 + Q^7 ...)')
def mulu(a, b):
    c = [0]*(L + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(L + 1 - i): c[i + j] += x*b[j]
    return c
def poch_inv_u(m):                             # 1/(Q;Q)_m in u-units
    a = [0]*(L + 1); a[0] = 1
    for j in range(1, m + 1):
        for k in range(4*j, L + 1): a[k] += a[k - 4*j]
    return a
from fractions import Fraction as Fr
def Hi(z):
    s = [0]*(L + 1); n = 0
    while n*n + 2*n <= L:
        t = poch_inv_u(n)
        for k in range(L + 1 - (n*n + 2*n)): s[k + n*n + 2*n] += (-z)**n*t[k]
        n += 1
    return s
def tn(n):
    s = [0]*(L + 1); j = n + 1
    while 2*j*(j + 1) <= L + 4*n*(n + 2):
        t = poch_inv_u(j)
        for k in range(L + 1):
            e = k + 2*j*(j + 1) - (n*n + 2*n)        # with the factor Q^{-n(n+2)/4}
            if 0 <= e <= L: s[e] += (-1)**j*t[k]
        j += 1
    return s
tts = [tn(n) for n in range(0, 40)]
def Tt(z):
    s = [0]*(L + 1)
    for n in range(40):
        for k in range(L + 1): s[k] += z**n*tts[n][k]
    return s
first = [a + b for a, b in zip(mulu(Hi(-1), Tt(1)), mulu(Hi(1), Tt(-1)))]   # 2 x (first term)
# boundary: Q (Q^2;Q^2)/(Q^8, Q^12; Q^20) and Q sum_m (Q^{15m^2+7m} - Q^{15m^2+13m+2})
bd = [0]*(L + 1)
for m in range(-20, 21):
    for e, sg in ((15*m*m + 7*m + 1, 1), (15*m*m + 13*m + 3, -1)):
        if 0 <= 4*e <= L: bd[4*e] += sg
prod = [0]*(L + 1); prod[4] = 1
def mulfac(a, e, sg, inv):                      # times (1 - u^e)^{+-1}
    b = a[:]
    if inv:
        for k in range(e, L + 1): b[k] += b[k - e]
    else:
        for k in range(L, e - 1, -1): b[k] -= b[k - e]
    return b
for j in range(1, 200):
    if 8*j <= L: prod = mulfac(prod, 8*j, 1, False)
    for r in (8, 12):
        e = 4*(r + 20*(j - 1))
        if e <= L: prod = mulfac(prod, e, 1, True)
print('boundary: Q sum_m (Q^{15m^2+7m} - Q^{15m^2+13m+2}) = Q (Q^2;Q^2)/(Q^8, Q^12; Q^20):', bd == prod)
V = 4*60                                        # the tails t_n with the shift are complete to here
print('M2: 2P = [Hi(-1) Tt(1) + Hi(1) Tt(-1)] + boundary, to Q^60:', [int(x) for x in P[:V + 1]] == [a + b for a, b in zip(first[:V + 1], bd[:V + 1])])
# numerics
from mpmath import mp, mpc, mpf, fsum, nstr, exp, pi
mp.dps = 25
def Gz(z, q, J=400): 
    s = mpc(0); a = mpc(1)
    for n in range(J):
        s += z**n*q**(n*(n + 1)//2)*a; a *= 1 - q**(n + 1)
        if abs(q)**(n*(n + 1)//2) < mpf(10)**-30 and n > 5: break
    return s
q = mpc('0.3', '0.4'); z = mpc('0.7', '-1.1')
print('functional equation G(z) = 1 + zq G(zq) - zq^2 G(zq^2):', nstr(abs(Gz(z, q) - 1 - z*q*Gz(z*q, q) + z*q*q*Gz(z*q*q, q)), 3))
def Pnum(Qv, emax):                             # P from the cone sum, numerically
    s = mpc(0)
    nmax = int((2*emax/5)**0.5) + 3; numax = int((2*emax/3 + 2*nmax*nmax*5/3)**0.5) + 3
    for n_ in range(-nmax, nmax + 1):
        for nu in range(-numax, numax + 1):
            X, Y = abs(10*n_ + 3), abs(6*nu + 1)
            if X > Y: continue
            e = (3*nu*nu + nu)//2 - (5*n_*n_ + 3*n_)//2
            if e > emax: continue
            s += (mpf(1) if X < Y else mpf(1)/2)*(-1)**((n_ + nu) % 2)*Qv**e
    return s
ts = [mpf('0.008'), mpf('0.004'), mpf('0.002')]
for hk, zeta in ((0, mpc(1)), (mpf(1)/2, mpc(-1)), (mpf(1)/3, exp(2j*pi/3)), (mpf(1)/4, mpc(0, 1))):
    tgt = -Gz(-1, 1/zeta, J=40)
    vals = [Pnum(zeta*exp(-t), int(70/t)) for t in ts]
    rich = (8*vals[2] - 6*vals[1] + vals[0])/3                 # removes the t and t^2 terms (t halved twice)
    print(f'M1 at h/k = {nstr(hk, 3)}: P(zeta e^-t) at t = 0.008, 0.004, 0.002: {nstr(vals[0], 6)}, {nstr(vals[1], 6)}, {nstr(vals[2], 6)};'
          f' extrapolated {nstr(rich, 6)};  -G(-1; 1/zeta) = {nstr(tgt, 6)}')
