"""Independent spot check of v62, v63, v64 (Claude Opus, 30 Nov 2026). Own code: the series s0, S[theta], mu, A, B in the
ORIGINAL variable t and definitions of v57/v59 come from my own ../v59/check_v59.py; Appell-Lerch sums, j, a(zeta) and the
Lambert series are implemented here from the text. Nothing from psi_star/v57-v64."""
import sys, io, contextlib, runpy
from fractions import Fraction as Fr
NN = int(sys.argv[1]) if len(sys.argv) > 1 else 300
with contextlib.redirect_stdout(io.StringIO()):
    old = sys.argv; sys.argv = ['check_v59.py', str(NN)]; g = runpy.run_path('../v59/check_v59.py'); sys.argv = old
N = g['N']; mul, inv, add, scal, shift, sq, qsub = g['mul'], g['inv'], g['add'], g['scal'], g['shift'], g['sq'], g['qsub']
odd, t2, s0, MU, A, B, Bo = g['odd'], g['t2'], g['s0'], g['MU'], g['A'], g['B'], g['Bo']
Bfull = B[:N + 1]
St = g['S_theta']()
def stretch(a, k):                                                       # f(t) -> f(t^k)
    b = [0]*(N + 1)
    for i, x in enumerate(a):
        if k*i <= N: b[k*i] = x
        else: break
    return b
def e(k):                                                                # (t^k;t^k)_inf
    a = [1] + [0]*N; j = 1
    while k*j <= N:
        a = g['times1'](a, k*j, -1); j += 1
    return a
def pw(a, n):
    r = [1] + [0]*N
    for _ in range(abs(n)): r = mul(r, a)
    return r if n >= 0 else inv(r)
def eq(*fs):                                                             # eta quotient prod e(k)^n
    r = [1] + [0]*N
    for k, n in fs: r = mul(r, pw(e(k), n))
    return r
Pi = odd                                                                 # (-t;t^2)_inf
Delta = mul(St, inv(mul(Pi, t2)))
# Lambert form of the m-function: 4 m(q) = Lam(q)/((-q;q)^2 (q;q)),  Lam = 1 + 4 sum q^{n(n+1)/2}/(1+q^n)
Lam = [1] + [0]*N
n = 1
while n*(n + 1)//2 <= N:
    Lam = add(Lam, g['div1'](scal(4, shift([1] + [0]*N, n*(n + 1)//2)), n, 1)); n += 1
mq = [1] + [0]*N                                                         # (-q;q)_inf
for j in range(1, N + 1): mq = g['times1'](mq, j, 1)
m4 = mul(Lam, inv(mul(mul(mq, mq), e(1))))                               # 4*frak m(q), integer series
# Theorem 47 (times 4), in t: 4(s0 - Delta) = -Pi*4m(-t) + 2*4m(t^2)/Pi^2 - Pi^6 (t^2;t^2)
lhs = scal(4, add(s0, scal(-1, Delta)))
rhs = add(add(scal(-1, mul(Pi, qsub(m4, -1))), scal(2, mul(stretch(m4, 2), inv(mul(Pi, Pi))))), scal(-1, mul(pw(Pi, 6), t2)))
print(f'v64 Theorem 47 (original t-definitions of s0, S[theta]): {lhs == rhs}')
# Theorem 48.1: 4m = 2mu - e1^5/e2^4 = mu - 4A(-q)
print(f'v64 Theorem 48.1: 4m = 2 mu - e1^5/e2^4: {m4 == add(scal(2, MU), scal(-1, eq((1, 5), (2, -4))))};  4m = mu - 4A(-q): {m4 == add(MU, scal(-4, qsub(A, -1)))}')
# (AL), (G), (F)
AL = [1] + [0]*N; k = 1
while 2*k*k + k <= N:
    AL = add(AL, g['div1'](scal(4, shift([1] + [0]*N, 2*k*k + k)), 2*k, 1)); k += 1
print(f'v64 (AL) mu = (q;q^2)/(q^2;q^2) [1 + 4 sum q^(2k^2+k)/(1+q^(2k))]: {MU == mul(eq((1, 1), (2, -2)), AL)}')
phi = [0]*(N + 1); n = 0
while n*n <= N: phi[n*n] += 1 if n == 0 else 2; n += 1
G = [1] + [0]*N; n = 1
while n*(n + 1)//2 <= N:
    G = add(G, g['div1'](scal(4*(-1)**n, shift([1] + [0]*N, n*(n + 1)//2)), n, 1)); n += 1
pm = qsub(phi, -1)
F = [1] + [0]*N
for n in range(1, N + 1): F = add(F, g['div1'](g['div1'](scal(8*(-1)**n, shift([1] + [0]*N, n)), n, 1), n, 1))
print(f'v64 (G) phi(-q)^2 = 1 + 4 sum (-1)^n q^(n(n+1)/2)/(1+q^n): {mul(pm, pm) == G};  (F) phi(-p)^4 = 1 + 8 sum (-1)^n p^n/(1+p^n)^2: {pw(pm, 4) == F};  phi(-p) = e1^2/e2: {pm == eq((1, 2), (2, -1))}')
# v62 (I4') and (B); v63 Proposition B, (K5), B_e, U0/U1 relations, (I4'')
I4p = add(add(mul(stretch(MU, 2), inv(mul(Pi, Pi))), scal(Fr(-1, 2), mul(Pi, qsub(MU, -1)))), scal(Fr(-1, 2), mul(eq((2, 5), (4, -4)), inv(mul(Pi, Pi)))))
print(f'v62 (I4\'): {add(s0, scal(-1, Delta)) == I4p}')
print(f'v62 (B) 4t B_o = Pi^8 (t^2;t^2) - mu(t^2) + 4A(-t^2): {scal(4, shift(Bo, 1)) == add(add(mul(pw(Pi, 8), t2), scal(-1, stretch(MU, 2))), scal(4, stretch(qsub(A, -1), 2)))}')
print(f'v63 Prop. B: mu(t^2) + 2t B_o = 1/2 Pi^8 (t^2;t^2) + 1/2 (t^2;t^4)^5 (t^4;t^4): '
      f'{scal(2, add(stretch(MU, 2), scal(2, shift(Bo, 1)))) == add(mul(pw(Pi, 8), t2), eq((2, 5), (4, -4)))};  '
      f'B_e(x) = e2^5/e1^4: {[Bfull[2*i] if 2*i <= N else 0 for i in range(N + 1)][:N//2] == eq((2, 5), (1, -4))[:N//2]}')
print(f'v63 (K5) mu(q^4) + 2q B(q) = e2 e4^3 e8/(e1^2 e16^2) (e8 in the numerator): {add(stretch(MU, 4), scal(2, shift(Bfull, 1))) == eq((2, 1), (4, 3), (8, 1), (1, -2), (16, -2))};  '
      f'with e8 in the denominator: {add(stretch(MU, 4), scal(2, shift(Bfull, 1))) == eq((2, 1), (4, 3), (8, -1), (1, -2), (16, -2))}')
def U(which):                                                            # Gordon-McIntosh eighth order U0, U1 (series in q)
    s = [0]*(N + 1); n = 0
    while (n + which)**2 <= N:
        t = shift([1] + [0]*N, (n + which)**2)
        for j in range(n): t = g['times1'](t, 2*j + 1, 1)               # (-q;q^2)_n
        if which == 0:
            for j in range(n): t = g['div1'](t, 4*j + 4, 1)            # /(-q^4;q^4)_n
        else:
            for j in range(n + 1): t = g['div1'](t, 4*j + 2, 1)        # /(-q^2;q^4)_{n+1}
        s = add(s, t); n += 1
    return s
U0, U1 = U(0), U(1)
print(f'v63 U0 - 2U1 = mu: {add(U0, scal(-2, U1)) == MU};  U0 + 2U1 = e2^8/(e1^3 e4^4): {add(U0, scal(2, U1)) == eq((2, 8), (1, -3), (4, -4))}')
I4pp = add(add(scal(2, mul(stretch(U0, 2), inv(mul(Pi, Pi)))), scal(-1, mul(Pi, qsub(U0, -1)))), scal(-1, eq((1, 2), (4, 10), (2, -7), (8, -4))))
print(f'v63 (I4\'\'): {add(s0, scal(-1, Delta)) == I4pp}')
print(f'(all exact, in t, to t^{N}; B_o and statements with B_o likewise, B computed to order {2*N + 1})')
# ---- numerics for v64 §2-§4 in the base p, own implementation from the text
from mpmath import mp, mpf, mpc, nprod, inf, fsum
mp.dps = 40
def qp(a, q, tol=mpf(10)**-45):                                         # (a;q)_inf
    r = mpc(1); x = mpc(a)
    while abs(x) > tol: r *= 1 - x; x *= q
    return r
def jj(z, q): return qp(z, q)*qp(q/z, q)*qp(q, q)
def mAL(x, q, z, R=60):
    return -z/jj(z, q)*fsum((-1)**r*q**(r*(r + 1)//2)*z**r/(1 - x*z*q**r) for r in range(-R, R + 1))
def calA(zeta, p, R=40):
    Q = p*p
    def term(r):
        den = (1 - zeta*Q**r)
        # (zeta p Q^r; Q)_inf, finite part for negative r times the tail
        return (-1)**r*Q**(r*(r + 1)//2)*zeta**r/(den*qp(zeta*p*Q**r, Q))
    return fsum(term(r) for r in range(-R, R + 1))
def a_(zeta, p): return -zeta*calA(zeta, p)/jj(zeta, p*p)
def series_at(coeffs, x): return fsum(c*x**k for k, c in enumerate(coeffs))
for p in (mpf('0.3'), mpc('0.25', '0.2'), mpf('-0.35')):
    Q = p*p; t = -p
    e1, e2 = qp(p, p), qp(Q, Q); Pi_ = qp(p, Q)
    s0v, Dv = series_at(s0, t), series_at(Delta, t)
    lP19 = a_(-1/p, p) - a_(-1, p) + e1**7/(4*e2**6)
    zt = mpc('0.3', '0.7')
    stepA = s0v - (-Pi_*mAL(1, p, zt) + (a_(zt, p) + a_(zt/p, p))/Pi_)
    stepA1 = s0v - (-Pi_*mAL(1, p, -1) + (a_(-1, p) + a_(-1/p, p))/Pi_)
    stepB = Dv - (-2*mAL(1, Q, -1)/Pi_**2 + 2*a_(-1, p)/Pi_)
    per = a_(Q*mpc('0.6', '-0.9'), p) - a_(mpc('0.6', '-0.9'), p)
    # Lemma P17: 1. at M = 3, z = 0.4-0.2i; 2.; 3. at j = 2
    z = mpc('0.4', '-0.2'); M = 3
    sig = fsum((-1)**n*p**(-n*(n + 1)//2) for n in range(M))
    l17a = mAL(p**M, p, z) - (-1)**M*p**(M*(M - 1)//2)*(mAL(1, p, z) - sig)
    l17b = mAL(p, Q, -1) - mpf(1)/2
    jx = 2; th = fsum((-1)**n*p**(-n*n) for n in range(-jx, jx + 1))
    l17c = (th - 2*(-1)**jx*p**(-jx*jx)*mAL(p**(2*jx + 1), Q, -1))/abs(th)
    eps_ = mpf(10)**-12; l18 = (eps_)**2*a_(1 - eps_, p) + 1/(Pi_*qp(Q, Q)**3)
    print(f'p={complex(p)}: P19 |a(-1/p)-a(-1)+e1^7/(4e2^6)| = {float(abs(lP19)):.0e}; Step A at z=-1: {float(abs(stepA1)):.0e}, z=0.3+0.7i: {float(abs(stepA)):.0e}; '
          f'Step B: {float(abs(stepB)):.0e}; a(Qz)-a(z): {float(abs(per)):.0e}; P17.1-3: {float(abs(l17a)):.0e}, {float(abs(l17b)):.0e}, {float(abs(l17c)):.0e}; P18.3 (eps=1e-12): {float(abs(l18)):.0e}')
