"""Perturbative series at a saddle of a one-dimensional state integral (Claude Opus, 1 Dec 2026).
In z = 2 pi b v the integrand is exp( V(z)/hbar + sum_{n>=1} hbar^{2n-1} C_n(z) ), hbar = 2 pi i b^2, from
  log Phi_b(z/(2 pi b)) ~ sum_{n>=0} B_{2n}(1/2) hbar^{2n-1}/(2n)! Li_{2-2n}(-e^z)   (GGM (2.x), GK),
so with factors Phi_b(...)^{e_i} at shifts z + d_i and a quadratic part Q(z)/hbar:
  V(z) = Q(z) + sum_i e_i Li_2(-e^{z+d_i}),   C_n(z) = sum_i e_i B_{2n}(1/2)/(2n)! Li_{2-2n}(-e^{z+d_i}).
Laplace method after the Lagrange change of variable V(z0 + w) - V0 = (A/2) sigma^2, exact in arb (python-flint).
Returns V0, A and a_0 = 1, ..., a_N with  Z ~ const * e^{V0/hbar} (hbar/(-A))^{1/2} * sum_k a_k hbar^k."""
import sys, time
from flint import acb, acb_series, ctx, fmpq
def _log(msg): print(f'  [{time.strftime("%H:%M:%S")}] {msg}', file=sys.stderr, flush=True)
def bern_half(n2): return (fmpq(2)**(1 - n2) - 1)*fmpq.bernoulli(n2)
def fact(n):
    r = 1
    for i in range(2, n + 1): r *= i
    return r
def li_shift(s, t0, L):
    """Li_s(t0 e^w) as a series in w: sum_k Li_{s-k}(t0) w^k/k!"""
    return acb_series([acb(t0).polylog(s - k)/fact(k) for k in range(L)])
def series(z0, terms, qcoef, N, prec=1500):
    """terms: [(e_i, d_i)]; qcoef: Taylor coefficients of Q at z0 as a list [Q(z0), Q'(z0), Q''(z0)/2] (Q quadratic)."""
    ctx.prec = prec; L = 2*N + 4; ctx.cap = L
    z0 = acb(z0)
    F = acb_series([acb(c) for c in qcoef])
    for e, d in terms: F = F + e*li_shift(2, -(z0 + d).exp(), L)
    c = F.coeffs(); c += [acb(0)]*(L + 2 - len(c))
    V0, V1, A = c[0], c[1], 2*c[2]
    G = acb_series(c[2:L + 2])*(2/A)                         # 2(F - V0)/(A w^2)
    wsig = (acb_series([0, 1])*G.sqrt()).reversion()          # w(sigma)
    dws = wsig.derivative()
    _log(f'saddle set up (series length {L}); polylog corrections for n = 1..{N//2 + 1}')
    k = {}
    for n in range(1, N//2 + 2):
        if n % 25 == 0: _log(f'  correction {n}/{N//2 + 1}')
        s = acb_series([0])
        for e, d in terms: s = s + e*li_shift(2 - 2*n, -(z0 + d).exp(), L)
        k[2*n - 1] = s(wsig)*(acb(bern_half(2*n))/fact(2*n))
    _log('exponential: orders 1..%d (the slow part, quadratic in the order)' % N)
    e = [dws]
    for m in range(1, N + 1):
        if m % 20 == 0: _log(f'  order {m}/{N}')
        s = acb_series([0])
        for j in range(1, m + 1, 2):
            if j in k: s = s + k[j]*e[m - j]*j
        e.append(s/m)
    a = []; mA = -1/A
    for Nn in range(N + 1):
        tot = acb(0); df = acb(1); pw = acb(1)
        for j in range(Nn + 1):
            cs = e[Nn - j].coeffs()
            if 2*j < len(cs): tot += cs[2*j]*df*pw
            df *= 2*j + 1; pw *= mA
        a.append(tot)
    return V0, V1, A, a
