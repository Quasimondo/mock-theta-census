"""Run D: exact values at roots of odd order N of the twisted rank-2 sums
    f(z1, z2) = sum_{m,n>=0} (s1 z1)^m (s2 z2)^n q^{E(m,n)} F1(m) F2(n),   z_i = e(k_i/M_i),
copied from psi_star/v159/rootval.py `value` and `radial`; the only changes: s_i^r -> (s_i z_i)^r, and the geometric
factor of the periods uses (s_i z_i)^N (ratio (s z)^N/2 for 1/(-q); 1/(1 - 2 (s z)^N) for (-q)).
python census5/rootval_z.py   checks value_z against the radius (factors 1/(-q) only), as rootval.py part 1."""
import sys, time
from flint import acb, ctx
def unit(fr):            # fr = (k, M) -> e(k/M) as acb
    k, M = fr; return (acb(0, 2*k)*acb.pi()/M).exp() if M > 1 else acb(1)
def value_z(par, N, h=1, z1=(0, 1), z2=(0, 1), prec=None):
    a, b, c, d, e, s1, s2, f1, f2 = par
    assert N % 2 == 1 and (a - d) % 2 == 0 and (c - e) % 2 == 0
    ctx.prec = prec or int(64 + 1.2*N)
    t1 = acb(s1)*unit(z1); t2 = acb(s2)*unit(z2)
    z = (acb(0, 2*h)*acb.pi()/N).exp()
    zp = [acb(1)]
    for j in range(1, N): zp.append(zp[-1]*z)
    poch = [acb(1)]
    for j in range(1, N): poch.append(poch[-1]*(1 + zp[j]))
    def vec(aa, dd, s, f):
        out = []; sp = acb(1)
        for r in range(N):
            t = zp[((aa*r*r + dd*r)//2) % N]*sp; sp *= s
            out.append(t/poch[r] if f == '1/(-q)' else t*poch[r])
        return out
    A = vec(a, d, t1, f1); B = vec(c, e, t2, f2)
    Bh = []
    for t in range(N):
        acc = acb(0); idx = 0
        for s in range(N):
            acc += B[s]*zp[idx]; idx += t
            if idx >= N: idx -= N
        Bh.append(acc)
    tot = acb(0)
    for r in range(N): tot += A[r]*Bh[(b*r) % N]
    geo = lambda s, f: 1/(1 - s**N/2) if f == '1/(-q)' else 1/(1 - 2*s**N)
    return tot*geo(t1, f1)*geo(t2, f2)
def radial_z(par, N, h, delta, z1=(0, 1), z2=(0, 1)):
    import numpy as np
    a, b, c, d, e, s1, s2, f1, f2 = par
    M = int((2*50/delta)**0.5) + 5
    q = np.exp(2j*np.pi*h/N)*(1 - delta)
    w1 = s1*np.exp(2j*np.pi*z1[0]/z1[1]); w2 = s2*np.exp(2j*np.pi*z2[0]/z2[1])
    k = np.arange(M + 1)
    poch = np.concatenate(([1.0 + 0j], np.cumprod(1 + q**k[1:])))
    F1 = 1/poch if f1 == '1/(-q)' else poch
    F2 = 1/poch if f2 == '1/(-q)' else poch
    m = k[:, None]; n = k[None, :]
    E = (a*m*m + 2*b*m*n + c*n*n + d*m + e*n)/2
    return (np.exp(E*np.log(q))*(w1**m)*(w2**n)*F1[:, None]*F2[None, :]).sum()
if __name__ == '__main__':
    import numpy as np
    t0 = time.time(); ok = True
    P = (2, -1, 2, 0, 0, 1, 1, '1/(-q)', '1/(-q)')
    for z1, z2 in [((1, 3), (0, 1)), ((0, 1), (1, 4)), ((1, 5), (1, 5)), ((2, 7), (0, 1)), ((0, 1), (0, 1))]:
        for N, h in [(3, 1), (5, 2), (7, 1)]:
            v = complex(value_z(P, N, h, z1, z2, 200))
            r = [radial_z(P, N, h, dl, z1, z2) for dl in (8e-4, 4e-4, 2e-4, 1e-4)]
            r1 = [2*r[i+1] - r[i] for i in range(3)]; r2 = [(4*r1[i+1] - r1[i])/3 for i in range(2)]; r3 = (8*r2[1] - r2[0])/7
            rel = abs(r3 - v)/abs(v); ok &= rel < 5e-3
            print('   d1151 z1=e(%d/%d) z2=e(%d/%d) zeta=e(%d/%d)  closed %s  radius %s  rel %.1e' % (z1 + z2 + (h, N) + (np.round(v, 5), np.round(r3, 5), rel)), flush=True)
    print('all checks passed:', ok, ' [%.0f s]' % (time.time() - t0))
