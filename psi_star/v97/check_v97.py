"""Independent spot check of addendum v97 (Claude Opus, 2 Dec 2026). Own code from the text; nothing from limits.py.
A. Theorem 104 (a)-(c) with Lemma P76: at x0 = 0, 1/2, 1/3, -2/5, 3/4 the vector F (above: q^{11/60} G(-1;q), q^{59/60} G(-q;q); below:
   -(Q^{-11/60} P1, Q^{1/60} P3), from the cone sums) on the vertical lines x0 +- i t, extrapolated to t = 0 by polynomial fits in t,
   against the finite sums (e(11 x0/60) G(-1; xi), e(59 x0/60) G(-xi; xi)), xi = e(x0). Heights t <= 0.004/k^2 so that the term
   x^{-1} N F(-1/x) is below 1e-11; nodes in [t_max/2, t_max], series exact to q^170000. Two node sets (7, 10) give the extrapolation error.
B. Theorem 105 at x0 = 0 for k = 1, 2, -2: u_k = G^(-Q^k) from the double sums of Theorem 94 (b) of v92 (not the three-term relation),
   evaluated numerically at Q = e^{-2 pi t}, extrapolated, against G(-xi^{-k}; xi) = 1 for xi = 1; and the recurrence of the finite sums
   v_k = 1 - xi^{1-k} v_{k-1} + xi^{2-k} v_{k-2} at xi = e(1/5), e(2/7) for k = -6..6.
Not checked: Lemma P75 and the proofs (read only), Remark 3 (L-values)."""
from mpmath import mp, mpf, mpc, exp, pi, nstr, expj
import time
mp.dps = 30
t0 = time.time()
E = 170000
def gser(shift):                               # G(-q^shift; q) = sum (-1)^n q^{n shift + n(n+1)/2} (q)_n, exact integers to q^E
    S = [0]*(E + 1); poch = [1] + [0]*E; n = 0
    while n*shift + n*(n + 1)//2 <= E:
        e = n*shift + n*(n + 1)//2
        for t in range(E + 1 - e):
            if poch[t]: S[e + t] += (-1)**n*poch[t]
        n += 1
        for k in range(E, n - 1, -1): poch[k] -= poch[k - n]
    return S
def cone(shift):                               # 2 x cone sum on |10n + shift| <= |6nu + 1|
    S = [0]*(E + 1)
    R = int((60*E)**0.5) + 20
    for n in range(-R//10 - 2, R//10 + 3):
        for nu in range(-R//6 - 2, R//6 + 3):
            X, Y = abs(10*n + shift), abs(6*nu + 1)
            if X > Y: continue
            e = ((3*nu*nu + nu) - (5*n*n + shift*n))//2
            if 0 <= e <= E: S[e] += (2 if X < Y else 1)*(-1)**((n + nu) % 2)
    return S
G1, G3, P1x2, P3x2 = gser(0), gser(1), cone(3), cone(1)
print(f'series to q^{E} ({time.time() - t0:.0f} s)', flush=True)
def ev(c, z, scale=1):
    s = mpc(0); zk = mpc(1)                   # plain summation; terms decay, |z| < 1
    for k, ck in enumerate(c):
        if ck: s += ck*zk
        zk *= z
        if k > 50 and abs(zk) < mpf(10)**-34: break
    return s/scale
e = lambda t: expj(2*pi*t)
def F(x):
    if x.imag > 0:
        q = e(x); return (e(11*x/60)*ev(G1, q), e(59*x/60)*ev(G3, q))
    Q = e(-x); return (-e(11*x/60)*ev(P1x2, Q, 2), -e(-x/60)*ev(P3x2, Q, 2))
def finite(z, xi, K):                          # G(z; xi) as the finite sum over n < K
    s = mpc(0); p = mpc(1)
    for n in range(K):
        s += z**n*xi**(n*(n + 1)//2)*p
        p *= 1 - xi**(n + 1)
    return s
def lagr(ts, ys):                              # value at t = 0 of the interpolating polynomial
    tot = 0
    for i, ti in enumerate(ts):
        L = 1
        for j, tj in enumerate(ts):
            if j != i: L *= tj/(tj - ti)
        tot += L*ys[i]
    return tot
for (h, k) in [(0, 1), (1, 2), (1, 3), (-2, 5), (3, 4)]:
    x0 = mpf(h)/k; xi = e(x0)
    target = (e(11*x0/60)*finite(-1, xi, k + 1), e(59*x0/60)*finite(-xi, xi, k + 1))
    tm = mpf('0.004')/k**2
    res = []
    for side in (1, -1):
        vals = {}
        for J in (7, 10):                   # nodes in [tm/2, tm]: the series to q^E converge there to 1e-30
            ts = [tm*(1 + mpf(j)/(J - 1))/2 for j in range(J)]
            ys = [F(x0 + side*1j*t) for t in ts]
            vals[J] = [lagr(ts, [y[i] for y in ys]) for i in range(2)]
        err = max(abs(vals[10][i] - target[i]) for i in range(2)); ext = max(abs(vals[10][i] - vals[7][i]) for i in range(2))
        res.append(f'{"above" if side > 0 else "below"}: |lim - finite sum| = {nstr(err, 3)} (node-set difference {nstr(ext, 3)})')
    print(f'A. x0 = {h}/{k}: target ({nstr(target[0], 6)}, {nstr(target[1], 6)});  ' + ';  '.join(res), f'({time.time() - t0:.0f} s)', flush=True)
# B. lattice at x0 = 0: u_k from the double sums of Theorem 94 (b) of v92, evaluated numerically at Q (not the three-term relation)
def u(k, Q, A=4000):
    P = [mpc(1)]
    for n in range(1, 2*A + 4): P.append(P[-1]*(1 - Q**n))
    Qi = P[-1]*0 + P[-1]
    for n in range(2*A + 4, 40*A):            # (Q)_inf to working precision
        f = Q**n
        if abs(f) < mpf(10)**-34: break
        Qi *= 1 - f
    ip = lambda n: 1/P[n] if 0 <= n < len(P) else (0 if n < 0 else None)
    tot = mpc(0); eps = mpf(10)**-33
    if k >= 0:
        for a in range(1, A):
            if abs(Q)**(k*(a - 1) + a*max(1 - a, min(a, a + 1 - 2*k))) < eps and a > 2*k + 2: break
            for b in range(max(1 - a, min(a, a + 1 - 2*k)), A):
                w = (b >= a) + (b >= a + 1 - 2*k)
                term = Q**(k*(a - 1) + a*b)
                if abs(term) < eps and b > a: break
                if w and a + b - 1 >= 0: tot += w*term*ip(a + b - 1)
    else:
        for a in range(1, A):
            if abs(Q)**(k*(a - 1) + a*a) < eps: break
            for b in range(a, A):
                term = Q**(k*(a - 1) + a*b)
                if abs(term) < eps: break
                tot += 2*term*ip(a + b - 1)
        for a in range(-10, A):
            for b in range(a, a - 2*k + 1):
                if a + b - 1 < 0: continue
                term = Q**(k*(a - 1) + a*b)
                if a > 5 and abs(term) < eps: break
                tot -= term*ip(a + b - 1)
    return Qi*tot/2
for k in (1, 2, -2):
    vals = {}
    for J in (7, 10):
        ts = [mpf('0.004')*(1 + mpf(j)/(J - 1))/2 for j in range(J)]
        vals[J] = lagr(ts, [u(k, exp(-2*pi*t)) for t in ts])
    print(f'B. u_{k} as Q -> 1 (double sums of v92): limit {nstr(vals[10], 12)}; against G(-1; 1) = 1: {nstr(abs(vals[10] - 1), 3)} (node sets {nstr(abs(vals[10] - vals[7]), 3)}) ({time.time() - t0:.0f} s)', flush=True)
for xi in (e(mpf(1)/5), e(mpf(2)/7)):
    K = 40
    v = {kk: finite(-xi**(-kk), xi, K) for kk in range(-8, 9)}
    r = max(abs(v[kk] - (1 - xi**(1 - kk)*v[kk - 1] + xi**(2 - kk)*v[kk - 2])) for kk in range(-6, 9))
    print(f'B. recurrence of the finite sums at xi = {nstr(xi, 4)}, k = -6..8: {nstr(r, 3)}')
