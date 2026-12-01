"""Independent spot check of addendum v75 (Claude Opus, 1 Dec 2026). Own code from the text (series in r, or in u = Q^(1/4),
with rational coefficients); nothing from halves.py. Exact: the bilateral sums against Lemma P43; w_check = w - b (the definitions of
u_check, v_check against the negative halves); theta = (r;r^2)(r^4;r^4); the frame identity U+ = (-Q;Q)(R0(Q), -Q R1(Q)) of Theorem 71;
the integrality of 2 Psi0/Q. Not checked: Theorem 70 (the law), Lemma P44, Theorem 71 beyond the frame identity (they need the state integrals)."""
from fractions import Fraction as Fr
N = 80                                       # order in r
def z(): return [Fr(0)]*(N + 1)
def mul(a, b):
    c = z()
    for i, x in enumerate(a):
        if x:
            for j in range(N + 1 - i): c[i + j] += x*b[j]
    return c
def add(*xs): return [sum(t) for t in zip(*xs)]
def sc(k, a): return [k*x for x in a]
def sh(a, k): return [Fr(0)]*k + a[:N + 1 - k] if k >= 0 else a[-k:] + [Fr(0)]*(-k)
def inv(a):
    b = z(); b[0] = 1/a[0]
    for n in range(1, N + 1): b[n] = -sum(a[k]*b[n - k] for k in range(1, n + 1))/a[0]
    return b
def mono(e, c=1): a = z(); a[e] = Fr(c); return a
def poch(start, step, sg, n):               # prod_{i<n} (1 + sg r^{start + i step})
    a = mono(0)
    for i in range(n):
        e = start + i*step
        if e <= N: a = add(a, sc(sg, sh(a, e)))
    return a
def poch_inf(start, step, sg): return poch(start, step, sg, N)
mr = poch_inf(1, 2, 1)                       # (-r;r^2)_inf
eps = lambda m: (1, 1, -1, -1)[m % 4]; epsp = lambda m: (1, -1, -1, 1)[m % 4]
def A(lin, sig):                             # sum sig_m r^{(m^2 + lin m)/2}/(r^2;r^2)_m
    s = z(); m = 0
    while (m*m + lin*m)//2 <= N:
        s = add(s, sc(sig(m), sh(inv(poch(2, 2, -1, m)), (m*m + lin*m)//2))); m += 1
    return s
A1, A2 = A(1, eps), A(3, epsp)
def bilateral(zsig, zpow, extra=0):          # r^extra * sum_{n in Z} z^n r^{n(n+1)} (-r;r^2)_n,  z = zsig r^zpow
    s = z(); n = 0
    while n*(n + 1) + zpow*n + extra <= N:
        s = add(s, sc(zsig**n, sh(poch(1, 2, 1, n), n*(n + 1) + zpow*n + extra))); n += 1
    m = 1                                    # n = -m: z^{-m} r^{m(m-1)} r^{m^2}/(-r;r^2)_m
    while 2*m*m - m - zpow*m + extra <= N:
        e = 2*m*m - m - zpow*m + extra
        assert e >= 0
        s = add(s, sc(Fr(1, zsig**m), sh(inv(poch(1, 2, 1, m)), e))); m += 1
    return s
U1, rU2 = bilateral(-1, 0), bilateral(-1, 2, 1)  # U(-1), r U(-r^2)
theta = z()
for n in range(0, 20):
    if n*(n + 1)//2 <= N: theta[n*(n + 1)//2] += epsp(n)
print('theta = (r;r^2)(r^4;r^4):', theta == mul(poch_inf(1, 2, -1), poch_inf(4, 4, -1)))
that = mul(theta, inv(mr))
print('P43  U(-1) = that A1      :', U1 == mul(that, A1))
print('P43  r U(-r^2) = -that A2  :', rU2 == sc(-1, mul(that, A2)))
def onesided(zsig, zpow):
    s = z(); n = 0
    while n*(n + 1) + zpow*n <= N:
        s = add(s, sc(zsig**n, sh(poch(1, 2, 1, n), n*(n + 1) + zpow*n))); n += 1
    return s
u, v = onesided(-1, 0), onesided(-1, 2)
def checksum(lin, c):                        # sum_k (-1)^k r^{2k^2 + lin k + c}/(-r;r^2)_{k+1}, c may be -1 (track via shift)
    s = z(); k = 0
    while 2*k*k + lin*k + c + 1 <= N + 1:
        e = 2*k*k + lin*k + c
        t = inv(poch(1, 2, 1, k + 1))
        s = add(s, sc((-1)**k, sh(t, e) if e >= 0 else sh(t, e)))
        k += 1
    return s
uc = checksum(3, 1)
vc_r = checksum(1, 0)                        # r * v_check
print('w_check = w - b:  u_check = u - U(-1):', uc == add(u, sc(-1, U1)))
print('                  r v_check = r v - r U(-r^2):', vc_r == add(sh(v, 1), sc(-1, rU2)))
# Theorem 71 frame identity in Q: h_e = (-Q;Q) R0(Q), Q^{3/4} h'_o = Q (-Q;Q) R1(Q) (series in Q^(1/4); reuse v73's helpers)
import runpy, io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    g = runpy.run_path('../v73/check_v73.py')
L4 = g['L']; mQ = g['mQ']; he = g['he']; hpo = g['hpo']; gm = g['mul']; gsh = g['sh']
def R(lin):
    s = [Fr(0)]*L4; n = 0
    while 4*(n*n + lin*n) < L4:
        s = g['add'](s, g['sc']((-1)**n, gsh(g['poch_inv'](n), 4*(n*n + lin*n)))); n += 1
    return s
V = 4*40 + 1
print('Thm 71: h_e = (-Q;Q) R0(Q)         :', he[:V] == gm(mQ, R(0))[:V])
print('Thm 71: Q^(3/4) h\'_o = Q (-Q;Q) R1(Q):', gsh(hpo, 3)[:V] == gsh(gm(mQ, R(1)), 4)[:V])
P0 = g['add'](g['sc'](-1, gm(g['X'], gsh(hpo, 3))), gm(g['Y'], gsh(g['hpe'], 4)))
print('2 Psi0/Q (from v72 X, Y; to Q^19):', [int(2*P0[4*k + 4]) for k in range(8)], ' (claimed 1, 6, 21, 64, 150, 326, ...)')
print('P43 (Weber form): theta = (r^2;r^2)/(-r;r^2), i.e. that r^{1/12}/(r^2;r^2) = f^{-2}:', theta == mul(poch_inf(2, 2, -1), inv(mr)))
