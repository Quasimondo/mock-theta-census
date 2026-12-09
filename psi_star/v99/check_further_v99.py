"""Further check of addendum v99 (Claude Opus, 9 Dec 2026): Theorem 109 and Corollary 6 for k = 2 (and k = 3 at zeta = 1), at the
roots of unity zeta = 1 and -1. Own code: F_1, F_3 and H_n(k, l; b; q) from (1.1)-(1.4) of Bringmann-Lovejoy-Rolen as in my
psi_star/literature/check_blr_full.py, here with the Gaussian binomials by the q-Pascal rule (no division, so the formal series at a
root of unity can be differentiated); the cone sums N+ (positive half, w = 1 on p'|X| > p|Y|) and N- (negative half, w = 1 inside
|X| < |Y|, 1/2 on |X| = |Y|), normalised as in v105: N+ = q^{-Q(a)} N_a^+, N- = Q^{Q(a)} N_a^-, as exact integer series to E.
For each component (2k+1, beta) (F_1) and (1, beta) (F_3), with f(s) the formal series of N+ at q = zeta^-1 e^s (by Corollary 9 of
v105, N+ = F_1 resp. -F_3 for these two columns):
  (A) the positive side from inside: N+(zeta^-1 e^-t) against f(-t) truncated at t^K (the expansion that v99 Remark 1 needs);
  (B) the negative side: N-(zeta e^-s) against -f(s) truncated at s^K (Corollary 6 at order 0, Theorem 109 to all orders);
  each residual must fall with K as an asymptotic expansion does.  And the limit itself: N-(Q) -> -F_1(k, l; zeta^-1), +F_3."""
import time
from mpmath import mp, mpf, mpc, exp, nstr, taylor, expjpi
from fractions import Fraction
mp.dps = 40; t0 = time.time(); ok = True
def gbn(A, B, q):                                # [A; B]_q by the q-Pascal rule
    if B < 0 or B > A: return mpf(0)
    row = [mpc(1)]
    for n in range(1, A + 1):
        new = [mpc(1)] + [row[j - 1] + q**j*row[j] if j < len(row) else row[j - 1] for j in range(1, min(n, B) + 1)]
        row = new[:B + 1]
    return row[B] if B < len(row) else mpf(0)
def qpn(q, n):
    p = mpc(1)
    for i in range(1, n + 1): p *= 1 - q**i
    return p
def H(n, k, l, b, q):
    if k == 1: return mpc(1)
    tot = mpc(0)
    def rec(j, prev, ns):
        nonlocal tot
        if j == k - 1:
            seq = ns + [n]; term = mpc(1)
            for jj in range(1, k):
                nj, nj1 = seq[jj - 1], seq[jj]
                top = nj1 - nj - b*jj + sum(2*seq[r - 1] + (1 if l > r else 0) for r in range(1, jj + 1))
                term *= q**(nj*nj + (1 - b)*nj)*gbn(top, nj1 - nj, q)
            tot += term; return
        for m in range(prev, n + 1): rec(j + 1, m, ns + [m])
    rec(0, 0, []); return tot
def F1(k, l, q, N): return sum((-1)**n*q**(n*(n + 1)//2)*qpn(q, n)*H(n, k, l, 0, q) for n in range(N))
def F3(k, l, q, N): return sum((-1)**n*q**(n*(n + 1)//2)*qpn(q, n - 1)*H(n, k, l, 1, q) for n in range(1, N))
def cones(k, al, be, E):                         # integer lists: N+ and 2 N-
    p, pp = 2*k + 3, 2*k + 1
    Qa = Fraction(al*al, 8*p) - Fraction(be*be, 8*pp)
    Np = [0]*(E + 1); Nm2 = [0]*(E + 1)
    Xmax = int((8*p*p*(E + 1)/(p - pp))**0.5) + 2*p
    Ymax = int((8*p*pp*(E + 1))**0.5) + 2*pp + int(Xmax*pp/p)
    for n in range(-Xmax//(2*p) - 2, Xmax//(2*p) + 3):
        X = 2*p*n + al
        for nu in range(-Ymax//(2*pp) - 2, Ymax//(2*pp) + 3):
            Y = 2*pp*nu + be
            sg = (-1)**((n + nu) % 2)
            if pp*abs(X) > p*abs(Y):
                e = Fraction(X*X, 8*p) - Fraction(Y*Y, 8*pp) - Qa
                assert e.denominator == 1
                if e <= E: Np[int(e)] += sg
            elif abs(X) <= abs(Y):
                e = Fraction(Y*Y, 8*pp) - Fraction(X*X, 8*p) + Qa
                assert e.denominator == 1
                if e <= E: Nm2[int(e)] += sg*(2 if abs(X) < abs(Y) else 1)
    return Np, Nm2
def ev(c, z, scale=1):
    s = mpc(0); zk = mpc(1)
    for kk, ck in enumerate(c):
        if ck: s += ck*zk
        zk *= z
        if kk > 50 and abs(zk) < mpf(10)**-45: break
    return s/scale
E = 60000
for k, zetas in ((2, (1, -1)), (3, (1,))):
    for l in range(1, k + 1):
        be = 2*k - 2*l + 1
        for al, kind in ((2*k + 1, 'F1'), (1, 'F3')):
            Np, Nm2 = cones(k, al, be, E)
            for zeta in zetas:
                smax, nn = (mpf('0.006'), 14) if zeta == 1 else (mpf('0.0025'), 24)   # the coefficients grow fast; s must be small
                Fq = (lambda q: F1(k, l, q, nn)) if kind == 'F1' else (lambda q: -F3(k, l, q, nn))   # = formal N+
                f = taylor(lambda s: Fq(zeta*exp(s)), 0, 6)        # zeta^-1 = zeta for zeta = +-1
                lim = (F1(k, l, mpc(zeta), 3*k + 6) if kind == 'F1' else -F3(k, l, mpc(zeta), 3*k + 6))   # the finite sums at the root
                ts = [smax*(1 + mpf(j)/4)/2 for j in range(5)]
                posv = [ev(Np, zeta*exp(-t)) for t in ts]
                negv = [ev(Nm2, zeta*exp(-t), 2) for t in ts]
                rA = [max(abs(v - sum(f[i]*(-t)**i for i in range(K + 1))) for t, v in zip(ts, posv)) for K in (0, 2, 4, 6)]
                rB = [max(abs(v + sum(f[i]*t**i for i in range(K + 1))) for t, v in zip(ts, negv)) for K in (0, 2, 4, 6)]
                good = all(r[i + 1] < r[i] for r in (rA, rB) for i in range(3)) and rA[-1] < 1e-3*rA[0] and rB[-1] < 1e-3*rB[0]
                limit_ok = abs(f[0] - lim) < mpf(10)**-25
                ok &= good and limit_ok
                print(f'k = {k}, l = {l}, {kind} ({al},{be}), zeta = {zeta:+d}: f(0) = {nstr(f[0], 8)} = {"F1" if kind == "F1" else "-F3"}(zeta^-1) [{limit_ok}];  '
                      f'(A) N+ from inside vs f(-t): K=0,2,4,6: {", ".join(nstr(r, 2) for r in rA)};  (B) N- vs -f(s): {", ".join(nstr(r, 2) for r in rB)}  '
                      f'{"ok" if good and limit_ok else "FAIL"} ({time.time() - t0:.0f} s)', flush=True)
print('ALL OK' if ok else 'SOME FAILED')
