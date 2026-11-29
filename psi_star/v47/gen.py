"""Addendum v47.  General formal saddle-point expansion (numeric, mpmath) for sums  sum_k s^k Qq^(A k^2/2 + B k) prod_f 1/(c_f Qq^(a_f); Qq)_k,  Qq = e^(-h)
   each factor: 1/(c Qq^a;Qq)_k = (c Qq^(a+k);Qq)_inf/(c Qq^a;Qq)_inf, and
   log(c x Qq^a; Qq)_inf = - sum_(j>=0) B_j(1-a) h^(j-1) Li_(2-j)(c x)/j!
   The sum is replaced by the integral over u = log x (x = Qq^k), s^k = e^(-lam u/h); Laplace expansion at the saddle x0.
   Not included: the infinite products prod_f 1/(c_f Qq^(a_f);Qq)_inf (an elementary prefactor, supplied by the caller).
   series() returns dPhi (must vanish at the saddle), Phi0, D = -Phi'', g0, and a_1 .. a_order of
       sum ~ [prefactor] (1/h) e^(Phi0/h) g0 sqrt(2 pi h/D) (1 + a_1 h + a_2 h^2 + ...).
   This is the numeric counterpart of ../v45/formal.py (which is exact, for one factor (1, 1))."""
from mpmath import mp, mpf, mpc, polylog, log, exp, pi, sqrt, bernpoly, factorial, findroot, nstr
def series(A, B, lam, factors, x0, order):
    """factors: list of (c, a).  saddle x0 = e^(u0) must satisfy  sum_f log(1 - c x0) ... (checked).  lam = log s (branch)."""
    S = 2*order
    def pdiff(p):
        dp = [k*p[k] for k in range(1, len(p))] + [mpc(0)]
        out = [mpc(0)]*(len(dp) + 2)
        for k, c in enumerate(dp): out[k + 1] += c; out[k + 2] += c
        return out
    def peval(p, y):
        v = mpc(0)
        for c in reversed(p): v = v*y + c
        return v
    ys = [c*x0/(1 - c*x0) for c, a in factors]
    # Phi(u) = -sum_f Li2(c e^u) - A u^2/2 - lam u ; Phi' = sum_f log(1 - c x) - A u - lam
    u0 = log(x0)
    dPhi = sum(log(1 - c*x0) for c, a in factors) - A*u0 - lam
    Phi0 = -sum(polylog(2, c*x0) for c, a in factors) - A*u0*u0/2 - lam*u0
    D = A + sum(ys)
    E = {}
    def addE(i, j, c):
        if i <= S and c != 0: E[(i, j)] = E.get((i, j), mpc(0)) + c
    # non-Gaussian part of Phi/h: derivatives j >= 3:  Phi^(j) = -sum_f Dop^(j-2) y_f
    for f, (c, a) in enumerate(factors):
        p = [mpc(0), mpc(-1)]
        for j in range(3, S + 3):
            p = pdiff(p); addE(j - 2, j, peval(p, ys[f])/factorial(j))
    # order h^0: l(u) = B u - sum_f B_1(1-a) Li_1(c x):  l' = B - sum_f B_1(1-a) y_f
    addE(1, 1, mpc(B))
    for f, (c, a) in enumerate(factors):
        p = [mpc(0), -bernpoly(1, 1 - a)]
        for j in range(1, S + 1):
            addE(j, j, peval(p, ys[f])/factorial(j)); p = pdiff(p)
    # orders h^(k-1), k >= 2:  - B_k(1-a) Li_(2-k)(c x)/k!
    for f, (c, a) in enumerate(factors):
        lip = [mpc(0), mpc(1)]                     # Li_0 = y
        for k in range(2, S//2 + 2):
            deg = 2*(k - 1)
            if deg > S: break
            cf = -bernpoly(k, 1 - a)/factorial(k); p = lip
            for j in range(0, S - deg + 1):
                addE(deg + j, j, peval(p, ys[f])*cf/factorial(j)); p = pdiff(p)
            lip = pdiff(lip)
    def mul(P, Q):
        out = {}
        for (i1, j1), c1 in P.items():
            for (i2, j2), c2 in Q.items():
                if i1 + i2 <= S: out[(i1 + i2, j1 + j2)] = out.get((i1 + i2, j1 + j2), mpc(0)) + c1*c2
        return out
    ex = {(0, 0): mpc(1)}; term = {(0, 0): mpc(1)}
    for n in range(1, S + 1):
        term = {k: v/n for k, v in mul(term, E).items()}
        for k, v in term.items(): ex[k] = ex.get(k, mpc(0)) + v
    out = []
    for n in range(1, order + 1):
        val = mpc(0)
        for (i, j), c in ex.items():
            if i == 2*n and j % 2 == 0:
                df = 1
                for m in range(1, j, 2): df *= m
                val += c*df/D**(j//2)
        out.append(val)
    g0 = exp(B*u0 + sum(bernpoly(1, 1 - a)*log(1 - c*x0) for c, a in factors))     # e^(B u) prod (1 - c x)^(B_1(1-a))
    return dict(dPhi=dPhi, Phi0=Phi0, D=D, g0=g0, a=out)

