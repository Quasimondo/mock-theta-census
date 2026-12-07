"""Values at roots of unity of odd order of the rank-2 census sums of sign-twist type (addendum v159).

  f(q) = sum_{m,n>=0} s1^m s2^n q^{(a m^2 + 2b mn + c n^2 + d m + e n)/2} F1(m) F2(n),   F = 1/(-q;q)_k or (-q;q)_k.

For N odd and zeta a primitive N-th root of unity, (-zeta;zeta)_{Nk+r} = 2^k (-zeta;zeta)_r and the power of zeta is
periodic, so the sum over the periods is a geometric series: ratio s/2 for a factor 1/(-q), ratio 2s for a factor (-q)
(divergent; taken as 1/(1 - 2s)).  value() returns

  1/(1 - s1/2 or 2 s1) * 1/(1 - s2/2 or 2 s2) * sum_{r,s<N} s1^r s2^s zeta^{E(r,s)} F1(r) F2(s).

python3 rootval.py   compares it with the function on the radius (Lemma P155, Observation M39 of v159). Needs python-flint, numpy.
"""
import sys, math, time
from flint import acb, ctx

def value(par, N, h=1, prec=None):
    a, b, c, d, e, s1, s2, f1, f2 = par
    assert N % 2 == 1 and (a - d) % 2 == 0 and (c - e) % 2 == 0
    ctx.prec = prec or int(64 + 1.2*N)
    z = (acb(0, 2*h)*acb.pi()/N).exp()
    zp = [acb(1)]
    for j in range(1, N): zp.append(zp[-1]*z)
    poch = [acb(1)]
    for j in range(1, N): poch.append(poch[-1]*(1 + zp[j]))
    def vec(aa, dd, s, f):
        out = []
        for r in range(N):
            t = zp[((aa*r*r + dd*r)//2) % N]*(s**r)
            out.append(t/poch[r] if f == '1/(-q)' else t*poch[r])
        return out
    A = vec(a, d, s1, f1); B = vec(c, e, s2, f2)
    Bh = []                                   # Bh(t) = sum_s B_s zeta^{t s}
    for t in range(N):
        acc = acb(0); idx = 0
        for s in range(N):
            acc += B[s]*zp[idx]; idx += t
            if idx >= N: idx -= N
        Bh.append(acc)
    tot = acb(0)
    for r in range(N): tot += A[r]*Bh[(b*r) % N]
    geo = lambda s, f: 1/(1 - acb(s)/2) if f == '1/(-q)' else 1/(1 - 2*acb(s))
    return tot*geo(s1, f1)*geo(s2, f2)

def radial(par, N, h, delta):
    """f at q = (1 - delta) e^{2 pi i h/N}, by the double sum in double precision."""
    import numpy as np
    a, b, c, d, e, s1, s2, f1, f2 = par
    M = int((2*50/delta)**0.5) + 5
    q = np.exp(2j*np.pi*h/N)*(1 - delta)
    k = np.arange(M + 1)
    poch = np.concatenate(([1.0 + 0j], np.cumprod(1 + q**k[1:])))
    F1 = 1/poch if f1 == '1/(-q)' else poch
    F2 = 1/poch if f2 == '1/(-q)' else poch
    m = k[:, None]; n = k[None, :]
    E = (a*m*m + 2*b*m*n + c*n*n + d*m + e*n)/2
    return (np.exp(E*np.log(q))*(float(s1)**m)*(float(s2)**n)*F1[:, None]*F2[None, :]).sum()

def radial_hp(par, N, h, delta):
    """The same in ball arithmetic (needed for a factor (-q), whose terms grow like 2^{m/N} before they decay)."""
    a, b, c, d, e, s1, s2, f1, f2 = par
    M = 100
    for _ in range(60): M = int((2*(50 + 0.7*M/N)/delta)**0.5) + 5      # the cut: the terms grow like 2^{m/N} at most
    old = ctx.prec; ctx.prec = 300 + int(2*delta*M*M) + int(1.5*M/N)      # q^{b m n} is as large as e^{delta M^2}
    q = (acb(0, 2*h)*acb.pi()/N).exp()*(1 - acb(delta))
    qp = [acb(1)]
    for k in range(1, M + 1): qp.append(qp[-1]*q)
    poch = [acb(1)]
    for k in range(1, M + 1): poch.append(poch[-1]*(1 + qp[k]))
    fac = lambda f, k: 1/poch[k] if f == '1/(-q)' else poch[k]
    lq = q.log(); tot = acb(0)
    Bn = [(s2**n)*fac(f2, n)*(lq*((c*n*n + e*n)//2)).exp() for n in range(M + 1)]
    for m in range(M + 1):
        Am = (s1**m)*fac(f1, m)*(lq*((a*m*m + d*m)//2)).exp()
        w = (lq*(b*m)).exp(); wp = acb(1); acc = acb(0)
        for n in range(M + 1):
            acc += Bn[n]*wp; wp *= w
        tot += Am*acc
    ctx.prec = old
    return complex(tot)

PARS = {'d1151': (2, -1, 2, 0, 0, 1, 1, '1/(-q)', '1/(-q)'), 'd429': (1, -1, 3, 1, -1, 1, 1, '1/(-q)', '1/(-q)'),
        'd2613': (3, -1, 1, -1, 1, -1, 1, '1/(-q)', '1/(-q)'), 'd3711': (3, -1, 3, -1, -1, 1, 1, '1/(-q)', '1/(-q)'),
        'd900': (2, -1, 1, 0, 1, -1, 1, '(-q)', '1/(-q)')}

if __name__ == '__main__':
    import numpy as np
    t0 = time.time(); ok = True
    print('1. both factors 1/(-q): the closed value against the radius, delta = 8e-4 ... 1e-4, extrapolated (three Richardson steps)')
    for name in ['d1151', 'd429', 'd2613', 'd3711']:
        for N, h in [(3, 1), (5, 1), (5, 2), (7, 1)]:
            v = complex(value(PARS[name], N, h, 200))
            r = [radial(PARS[name], N, h, dl) for dl in (8e-4, 4e-4, 2e-4, 1e-4)]
            r1 = [2*r[i+1] - r[i] for i in range(3)]; r2 = [(4*r1[i+1] - r1[i])/3 for i in range(2)]; r3 = (8*r2[1] - r2[0])/7
            rel = abs(r3 - v)/abs(v); ok &= rel < 5e-3
            print('   %-6s zeta = e(%d/%d)  closed %s  radius %s  relative difference %.1e' % (name, h, N, np.round(v, 5), np.round(r3, 5), rel))
    print('2. one factor (-q) (d900): the regularised value against the radius (ball arithmetic), same extrapolation; steps 8, 4, 4, 1 times those of part 1')
    for N, h, sc in [(3, 1, 8), (5, 1, 4), (5, 2, 4), (7, 1, 1)]:      # larger steps at the small orders, to keep the cut small
        v = complex(value(PARS['d900'], N, h, 200))
        r = [radial_hp(PARS['d900'], N, h, sc*dl) for dl in (8e-4, 4e-4, 2e-4, 1e-4)]
        r1 = [2*r[i+1] - r[i] for i in range(3)]; r2 = [(4*r1[i+1] - r1[i])/3 for i in range(2)]; r3 = (8*r2[1] - r2[0])/7
        rel = abs(r3 - v)/abs(v); ok &= rel < 5e-3
        print('   %-6s zeta = e(%d/%d)  closed %s  radius %s  relative difference %.1e' % ('d900', h, N, np.round(v, 5), np.round(r3, 5), rel))
    print('all checks passed:', ok, ' [%.0f s]' % (time.time() - t0))
