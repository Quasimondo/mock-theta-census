"""Further check of addendum v98 (Claude Opus, 9 Dec 2026): Lemma P78 and Theorem 107, without integrals. Own code from the text
(the cone sums P1, P3 as in my check_v98_103.py, recomputed here); nothing from the scripts of v98.
A. Lemma P78: (q;q)_n is divisible by Phi_k(q)^floor(n/k) (exactly, n <= 30, k <= 6); the tail sum_{n >= Mk} |t_n(r xi)| falls like
   (1 - r)^M (the log-slope between two radii), for xi = 1, -1, e(1/3), j = 0, 1.
B. Theorem 107 at zeta = 1 (k = 1, 2, -2) and zeta = -1 (k = 1): the lattice values u_k from u_0 = -P1, u_-1 = -Q P3 by the
   recursion u_k = 1 - Q^(k-1) u_(k-1) + Q^(k-2) u_(k-2), against the formal series of G(-q^-k; q), q = 1/Q, truncated at s^K."""
import sympy as sp, mpmath, time
from mpmath import mp, mpf, mpc, exp, nstr, taylor, expj, pi
t0 = time.time(); ok = True
# ---------- A
q = sp.symbols('q')
bad = 0
for k in range(1, 7):
    Ph = sp.cyclotomic_poly(k, q)
    for n in range(0, 31):
        P = sp.prod([1 - q**i for i in range(1, n + 1)]) if n else sp.Integer(1)
        rem = sp.rem(sp.expand(P), sp.expand(Ph**(n//k)), q)
        if rem != 0: bad += 1
print('A. Lemma P78: Phi_k^floor(n/k) divides (q;q)_n for k <= 6, n <= 30:', 'ok' if not bad else f'FAIL ({bad})'); ok &= not bad
mp.dps = 30
def tn(n, qq, j): return (-qq**j)**n*qq**(n*(n + 1)//2)*mpmath.qp(qq, qq, n)
for xi, kk in ((mpc(1), 1), (mpc(-1), 2), (expj(2*pi/3), 3)):
    for j in (0, 1):
        for M in (1, 2, 3):
            tails = []
            for eps in (mpf('0.002'), mpf('0.001')):
                r = 1 - eps; s = mpf(0); n = M*kk
                while True:
                    t = abs(tn(n, r*xi, j)); s += t; n += 1
                    if n > M*kk + 20 and t < s*mpf(10)**-25: break
                tails.append(s)
            slope = mpmath.log(tails[0]/tails[1])/mpmath.log(2)
            good = slope > M - 0.2; ok &= good
            print(f'   xi = {nstr(xi, 3)}, j = {j}, M = {M}: tail at eps = 0.002, 0.001: {nstr(tails[0], 3)}, {nstr(tails[1], 3)}; log2 ratio {nstr(slope, 3)} (>= M expected)', 'ok' if good else 'FAIL')
# ---------- B
def cone_int(alpha, beta, p, pp, E):           # 2 x sum over the cone, weights 2 inside |X| < |Y|, 1 on the boundary (as in check_v98_103.py)
    S = [0]*(E + 1); R = int((8*pp*E)**0.5) + 40
    for n in range(-R//(2*p) - 3, R//(2*p) + 4):
        X = abs(2*p*n + alpha)
        for nu in range(-R//(2*pp) - 3, R//(2*pp) + 4):
            Y = abs(2*pp*nu + beta)
            if X > Y: continue
            e2 = -(n*(alpha + p*n) - nu*(beta + pp*nu))
            e = e2//2
            if 0 <= e <= E: S[e] += (2 if X < Y else 1)*(-1)**((n + nu) % 2)
    return S
def evalser(c, z, scale=1):
    s = mpc(0); zk = mpc(1)
    for k, ck in enumerate(c):
        if ck: s += ck*zk
        zk *= z
        if k > 50 and abs(zk) < mpf(10)**-34: break
    return s/scale
E = 30000
P1x2 = cone_int(3, 1, 5, 3, E); P3x2 = cone_int(1, 1, 5, 3, E)
print(f'B. cone sums to Q^{E} ({time.time() - t0:.0f} s)', flush=True)
def lattice_u(Q, k):
    P1, P3 = evalser(P1x2, Q, 2), evalser(P3x2, Q, 2)
    u = {0: -P1, -1: -Q*P3}
    for m in range(1, k + 1): u[m] = 1 - Q**(m - 1)*u[m - 1] + Q**(m - 2)*u[m - 2]
    for m in range(-2, k - 1, -1): u[m] = Q**(-m)*(u[m + 2] - 1 + Q**(m + 1)*u[m + 1])   # from u_(m+2) = 1 - Q^(m+1) u_(m+1) + Q^m u_m
    return u[k]
for zeta, k, smax, nn in ((1, 1, mpf('0.025'), 16), (1, 2, mpf('0.025'), 18), (1, -2, mpf('0.025'), 16), (-1, 1, mpf('0.0063'), 28)):
    form = lambda s: sum((-(zeta*exp(s))**(-k))**n*(zeta*exp(s))**(n*(n + 1)//2)*mpmath.qp(zeta*exp(s), zeta*exp(s), n) for n in range(nn))
    fc = taylor(form, 0, 8)
    ts = [smax*(1 + mpf(j)/4)/2 for j in range(5)]
    vals = [lattice_u(zeta*exp(-s), k) for s in ts]
    r = lambda K: max(abs(v - sum(fc[i]*t**i for i in range(K + 1))) for t, v in zip(ts, vals))
    errs = [r(K) for K in (0, 2, 4, 6, 8)]
    good = all(errs[i + 1] < errs[i] for i in range(4)) and errs[-1] < errs[0]*1e-4; ok &= good
    print(f'   zeta = {zeta:+d}, k = {k:+d}: |u_k - formal series to s^K| over s in [{nstr(smax/2, 2)}, {nstr(smax, 2)}]:',
          ', '.join(f'K={K}: {nstr(e, 3)}' for K, e in zip((0, 2, 4, 6, 8), errs)), 'ok' if good else 'FAIL', f'({time.time() - t0:.0f} s)', flush=True)
print('ALL OK' if ok else 'SOME FAILED')
