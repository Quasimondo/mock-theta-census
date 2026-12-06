"""Full reading of Bringmann-Lovejoy-Rolen, arXiv:1603.01783v3: numerical checks of the
statements not checked before (Opus, 6 Dec 2026).
 (a) (1.5), (1.6): 2F2(1,1;q) = sigma(q^2), F4(1,1;q) = -sigma*(-q) (with Cohen's (1.8)-(1.11));
 (b) Proposition 3.2 for all four F_j, k <= 3, all l (F2 by averaging even and odd partial sums);
 (c) Section 4, question 4): the triple-sum expansion of U~_k^(l)(-x;q), stated without proof."""
from mpmath import mp, mpf, mpc
from itertools import product
mp.dps = 30
def qp(a, q, n):
    p = mpf(1)
    for i in range(n): p *= 1 - a*q**i
    return p
def gb(N, K, q):
    if K < 0 or K > N: return mpf(0)
    return qp(q, q, N)/(qp(q, q, K)*qp(q, q, N-K))
def H(n, k, l, b, q):
    if k == 1: return mpf(1)
    tot = mpf(0)
    def rec(j, prev, ns):
        nonlocal tot
        if j == k-1:
            seq = ns + [n]; term = mpf(1)
            for jj in range(1, k):
                nj, nj1 = seq[jj-1], seq[jj]
                top = nj1 - nj - b*jj + sum(2*seq[r-1] + (1 if l > r else 0) for r in range(1, jj+1))
                term *= q**(nj*nj + (1-b)*nj)*gb(top, nj1 - nj, q)
            tot += term; return
        for m in range(prev, n+1): rec(j+1, m, ns + [m])
    rec(0, 0, []); return tot
out = []
def rep(name, a, b): out.append(f"{name}: {mp.nstr(a,14)}  diff={mp.nstr(abs(a-b),3)}")
q = mpf('0.23')
# (a)
sigma = lambda q: sum(q**(n*(n+1)//2)/qp(-q, q, n) for n in range(60))
sigma_c = lambda q: 1 + sum((-1)**n*q**(n+1)*qp(q, q, n) for n in range(200))
sstar = lambda q: 2*sum((-1)**n*q**(n*n)/qp(q, q**2, n) for n in range(1, 60))
sstar_c = lambda q: -2*sum(q**(n+1)*qp(q**2, q**2, n) for n in range(300))
rep("Cohen (1.8)", sigma(q), sigma_c(q)); rep("Cohen (1.11)", sstar(q), sstar_c(q))
def F2_avg(k, l, q, N=80):
    ps = []; s = mpf(0)
    for n in range(N):
        s += qp(q**2, q**2, n)*(-1)**n*H(n, k, l, 0, q); ps.append(s)
    return (ps[-1] + ps[-2])/2
rep("(1.5) 2F2(1,1;q) vs sigma(q^2)", 2*F2_avg(1, 1, q), sigma(q**2))
F4 = lambda k, l, q, N=120: sum((-1)**n*qp(q**2, q**2, n-1)*(-q)**n*H(n, k, l, 1, q) for n in range(1, N))
F4_printed = lambda k, l, q, N=120: sum((-1)**n*qp(q, q, n-1)*(-q)**n*H(n, k, l, 1, q) for n in range(1, N))
rep("(1.6) F4(1,1;q) with (q^2;q^2)_{n-1} vs -sigma*(-q)", F4(1, 1, q), -sstar(-q))
rep("(1.6) F4(1,1;q) with (q)_{n-1} as printed vs -sigma*(-q)", F4_printed(1, 1, q), -sstar(-q))
# (b)
def tri(n, lo, hi): return range(lo, hi+1)
for k in (1, 2, 3):
    N = 26 if k < 3 else 14
    Hb0 = [H(n, k, l, 0, q) for n in range(N) for l in [None]] if False else None
    for l in range(1, k+1):
        H0 = [H(n, k, l, 0, q) for n in range(N)]; H1 = [H(n, k, l, 1, q) for n in range(N)]
        e = lambda nu: -mpf((2*k+1)*nu*nu + (2*k-(2*l-1))*nu)/2
        F1 = sum(qp(q, q, n)*(-1)**n*q**(n*(n+1)//2)*H0[n] for n in range(N))
        R1 = sum((-1)**(n+nu)*q**((k+1)*n*n + k*n + n*(n+1)//2 + e(nu))*(1-q**(2*n+1)) for n in range(N) for nu in range(-n, n+1))
        ps = []; s = mpf(0)
        for n in range(N): s += qp(q**2, q**2, n)*(-1)**n*H0[n]; ps.append(s)
        F2 = (ps[-1] + ps[-2])/2
        R2 = sum((-1)**(n+nu)*q**((k+1)*n*n + k*n + e(nu))*(1-q**(2*n+1)) for n in range(N) for nu in range(-n, n+1))/2
        F3 = sum(qp(q, q, n-1)*(-1)**n*q**(n*(n+1)//2)*H1[n] for n in range(1, N))
        R3 = -sum((-1)**(n+nu)*q**((k+1)*n*n + n*(n-1)//2 + e(nu))*(1+q**n) for n in range(1, N) for nu in range(-n, n))
        F4v = sum((-1)**n*qp(q**2, q**2, n-1)*(-q)**n*H1[n] for n in range(1, N))
        R4 = -2*sum((-1)**(n+nu)*q**((k+1)*n*n + e(nu)) for n in range(1, N) for nu in range(-n, n))
        for nm, a, b in (("F1", F1, R1), ("F2", F2, R2), ("F3", F3, R3), ("F4 ((q^2;q^2)_{n-1})", F4v, R4)):
            rep(f"Prop 3.2 {nm} k={k} l={l}", a, b)
# (c)
def Ut(k, l, x, q, N=26):
    return sum(q**n*qp(x, q, n)*qp(q/x, q, n)*H(n, k, l, 0, q) for n in range(N))  # U~(-x;q)
def tripl(k, l, x, q, R=60, sign=1):
    s = mpf(0)
    for r in range(-R, R):
        for t2 in range(-R, R):
            if (r - t2) % 2 or (r >= 0) != (t2 >= 0): continue
            ex = mpf(r*r)/8 + mpf(4*k+3)/4*r*t2 + mpf(t2*t2)/8 + mpf(4*k+3-2*l)/4*r + mpf(1+2*l)/4*t2
            h = (r + t2)//2
            geo = 1/(1 - x*q**h) if r >= 0 else (1/(x*q**h))/(1 - 1/(x*q**h))
            s += (sign if r < 0 else 1)*(-1)**((r - t2)//2)*q**ex*geo
    return qp(x, q, 200)*qp(q/x, q, 200)/qp(q, q, 200)**2*s
x = mpc('0.52', '0.31')
for k in (1, 2):
    for l in range(1, k+1):
        u = Ut(k, l, x, q)
        rep(f"Q4 k={k} l={l} (+ on the negative cone, as printed)", u, tripl(k, l, x, q))
        rep(f"Q4 k={k} l={l} (- on the negative cone)", u, tripl(k, l, x, q, sign=-1))
print("\n".join(out))

# (d) the F4 definition: printed F4 = sum (-1)^n (q)_{n-1} (-q)^n H_n(k,l;1;q).  What fits (1.6) and Prop. 3.2:
out = []
for k in (1, 2, 3):
    N = 26 if k < 3 else 14
    for l in range(1, k+1):
        H1 = [H(n, k, l, 1, q) for n in range(N)]
        e = lambda nu: -mpf((2*k+1)*nu*nu + (2*k-(2*l-1))*nu)/2
        F4fix = 2*sum(qp(q**2, q**2, n-1)*(-q)**n*H1[n] for n in range(1, N))
        R4 = -2*sum((-1)**(n+nu)*q**((k+1)*n*n + e(nu)) for n in range(1, N) for nu in range(-n, n))
        rep(f"Prop 3.2 F4 := 2*sum (q^2;q^2)_(n-1) (-q)^n H_n(k,l;1;q), k={k} l={l}", F4fix, R4)
rep("(1.6) with that F4", 2*sum(qp(q**2, q**2, n-1)*(-q)**n for n in range(1, 200)), -sstar(-q))
# (e) Theorem 1.1, the data (M, a, b) for F1..F4: exact check of the relations stated in the proof
from fractions import Fraction as Fr
def gam(M, v): return (M*v[0] + (M-1)*v[1], (M+1)*v[0] + M*v[1])
def add(v, c): return (v[0] + c, v[1] + c)
st = lambda v: (-v[0], v[1])
def Bf(M, r, m): return (M+1)*r[0]*m[0] + (1-M)*r[1]*m[1]
ok = True
for k in range(1, 9):
    for l in range(1, k+1):
        M = 2*k+2; a = (Fr(2*k+1, 2*(2*k+3)), Fr(2*k-2*l+1, 2*(2*k+1))); b = (Fr(1, 2*(2*k+3)), Fr(1, 2*(2*k+1)))
        ok &= add(gam(M, a), l-2*k-1) == st(a) and add(gam(M, st(a)), l) == a and add(gam(M, b), -1) == st(b) and gam(M, st(b)) == b and Bf(M, a, (-1, -1)) == -l
        ok &= 0 < a[0]-a[1] < 1 and 0 < a[0]+a[1] < 1
        M = 4*k+3; a = (Fr(k, 2*(k+1)), Fr(2*k-2*l+1, 2*(2*k+1))); b = (Fr(1, 8*(k+1)), Fr(1, 4*(2*k+1)))
        ok &= add(gam(M, a), 2*l-4*k-1) == st(a) and add(gam(M, st(a)), 2*l-1) == a and add(gam(M, b), -1) == st(b) and gam(M, st(b)) == b and Bf(M, a, (-1, -1)) == -2*l+1
        M = 2*k+2; a = (Fr(-1, 2*(2*k+3)), Fr(2*k-2*l+1, 2*(2*k+1))); b = (Fr(1, 2*(2*k+3)), Fr(1, 2*(2*k+1)))
        ok &= add(gam(M, a), l-k) == st(a) and add(gam(M, st(a)), l-k-1) == a and add(gam(M, b), -1) == st(b) and gam(M, st(b)) == b and Bf(M, a, (-1, -1)) == k-l+1
        M = 4*k+3; a = (Fr(0), Fr(2*k-2*l+1, 2*(2*k+1))); b = (Fr(1, 8*(k+1)), Fr(1, 4*(2*k+1)))
        ok &= add(gam(M, a), 2*l-2*k-1) == a and gam(M, st(b)) == b and add(gam(M, b), -1) == st(b) and Bf(M, a, (-1, -1)) == 2*k-2*l+1
out.append(f"Theorem 1.1, proof data for F1..F4, k <= 8, all l: all stated relations hold exactly: {ok}")
print("\n".join(out))
