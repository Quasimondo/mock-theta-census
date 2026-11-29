# Spot check of addendum v39 (Claude Opus, own code: kernel integrals, line choice and the continuation below the axis of my v38 check;
# own series u, v, A_0, A_1, A_2). (1) the law w = N + M w(r~) above the axis; (2) E = M M' has trace 0, det -1 above and below;
# (3) D_+ = M D_+' above; (4) M V(R~) = rho V(R) below.
import os, mpmath as mp
R0 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
exec(open(os.path.join(R0, 'v38', 'check_v38.py')).read().split("s1, s2 =")[0])
def poch(a, q, n):
    r = mp.mpc(1)
    for j in range(n): r *= 1 - a*q**j
    return r
def uv(r, N=80):
    u = mp.fsum((-1)**n*r**(n*n + n)*poch(-r, r*r, n) for n in range(N)); v = mp.fsum((-1)**n*r**(n*n + 3*n)*poch(-r, r*r, n) for n in range(N))
    return mp.matrix([u, v])
eps, epsp = (1, 1, -1, -1), (1, -1, -1, 1)
A1 = lambda t, K=80: mp.fsum(eps[m % 4]*t**(m*(m+1)//2)/poch(t*t, t*t, m) for m in range(K))
A2 = lambda t, K=80: mp.fsum(epsp[m % 4]*t**(m*(m+3)//2)/poch(t*t, t*t, m) for m in range(K))
A0 = lambda t, K=80: mp.fsum(epsp[m % 4]*t**(m*(m-1)//2)/poch(t*t, t*t, m) for m in range(K))
def NM(tau):
    P = Pt(0.5, -tau/2, tau); b = P.b; a1 = (1 + tau)/2; nv = nu(P); p = P.p
    I = lambda v: integ(P, v, 0, False); J = lambda v: integ(P, v)
    N = nv*mp.matrix([J(a1/b), J((a1 + tau)/b)])
    M = nv*mp.matrix([[I((a1 - 1)/b), -p*I(a1/b)], [I((a1 + tau - 1)/b), -p*I((a1 + tau)/b)]])
    return N, M
mx = lambda X: max(abs(X[i, j]) for i in range(X.rows) for j in range(X.cols))
for tau in (mp.mpc(0.3, 0.8), mp.mpc(-0.4, 0.6)):
    N, M = NM(tau); N1, M1 = NM(-1/tau); E_ = M*M1
    r = E(tau); rt = E(-1/tau)
    law = mx(uv(r) - N - M*uv(rt))
    Dp = lambda t: E(-t/12)*mp.qp(E(2*t), E(2*t))*mp.matrix([A1(E(t)), -A2(E(t))/E(t)])
    print(f'  above, tau = {mp.nstr(tau,3)}: law {mp.nstr(law,2)};  trace E {mp.nstr(abs(E_[0,0] + E_[1,1]),2)}, det E + 1 {mp.nstr(abs(mp.det(E_) + 1),2)};  |D+ - M D+\'| {mp.nstr(mx(Dp(tau) - M*Dp(-1/tau)),2)} (|D+| {mp.nstr(mx(Dp(tau)),3)})', flush=True)
for tau in (mp.mpc(0.6, -0.7), mp.mpc(-0.3, -0.9)):
    N, M = NM(tau); N1, M1 = NM(-1/tau); E_ = M*M1
    Rr, Rt = E(-tau), E(1/tau)
    V = lambda t: mp.matrix([A1(t), t*A0(t)])
    rho = E(mp.mpf(3)/4)*tau**mp.mpf(-0.5)*E(-tau/6)*E(-1/(6*tau))
    print(f'  below, tau = {mp.nstr(tau,3)}: trace E {mp.nstr(abs(E_[0,0] + E_[1,1]),2)}, det E + 1 {mp.nstr(abs(mp.det(E_) + 1),2)};  |M V(R~) - rho V(R)| {mp.nstr(mx(M*V(Rt) - rho*V(Rr)),2)} (|V| {mp.nstr(mx(V(Rr)),3)})', flush=True)
