# Spot check of addendum v38 (Claude Opus, own code). (1) Observation F1: below the axis, G = 1/2 [N(tau) + c(tau) S N(-1/tau)]
# equals 1/2 (Theta_1, -Theta_7). N from the kernel integrals of my v34-v36 check, continued below the axis with Phi_b taken from the
# product formula at 1/b (Phi_b = Phi_{1/b}) - a different route from v38, which uses unitarity at the conjugate modulus.
# (2) Observation W: the level-60 sine matrix on span(u_1, u_7).
import os, mpmath as mp, numpy as np
R0 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
src = open(os.path.join(R0, 'v34', 'check_v34_36.py')).read().split("pts = [")[0]
src = src.replace("""        x = s.x; s.b = mp.sqrt(x); s.q = E(2*x); s.p = E(-1/x)""",
"""        x = s.x; s.b = mp.sqrt(x); s.q = E(2*x); s.p = E(-1/x)
        s.bb = s.b if mp.im(x) > 0 else 1/s.b; s.qq = E(2*s.bb**2); s.pp = E(-1/s.bb**2)""")
src = src.replace("""    return pinf(E(P.x)*mp.exp(2*mp.pi*P.b*sv), P.q)/pinf(P.p*mp.exp(2*mp.pi*sv/P.b), P.p**2)""",
"""    return pinf(E(P.bb**2)*mp.exp(2*mp.pi*P.bb*sv), P.qq)/pinf(P.pp*mp.exp(2*mp.pi*sv/P.bb), P.pp**2)""")
assert "P.bb**2" in src and "s.bb" in src
exec(src)
s1, s2 = mp.sin(mp.pi/5), mp.sin(2*mp.pi/5); Sm = 2/mp.sqrt(5)*mp.matrix([[s2, s1], [s1, -s2]])
def N(tau):
    P = Pt(1 - tau/2, -tau/2, tau); P2 = Pt(1 + tau/2, -tau/2, tau); b = P.b
    return mp.matrix([(1j/b)*E(2*tau/60)*E(1/(24*tau))*integ(P, 1/b), (1j/b)*E(2*tau*19/60)*E(1/(24*tau))*integ(P2, b + 1/b)])
c = lambda tau: E(mp.mpf(1)/4)*tau**mp.mpf(-0.5)
chi1 = {1: 1, 59: 1, 11: -1, 19: -1, 29: -1, 31: -1, 41: -1, 49: -1}; chi7 = {7: 1, 17: 1, 23: 1, 37: 1, 43: 1, 53: 1, 13: -1, 47: -1}
def Theta(chi, tau, M=400):
    Rr = E(-tau); s = 0
    for n in range(1, M):
        r = n % 120; v = chi.get(r, 0) if r < 60 else -chi.get(120 - r, 0)
        if v: s += v*E(-tau*n*n/mp.mpf(120))
    return s
print('(0) sanity above the axis: N(i) =', [mp.nstr(v, 12) for v in N(mp.mpc(0, 1))], '  (v36: 0.07827368345, -0.2755348736)')
print('(1) Observation F1 below the axis, 20 digits')
for tau in (mp.mpc(0.6, -0.7), mp.mpc(-0.3, -0.9), mp.mpc(1.1, -0.5)):
    G = (N(tau) + c(tau)*Sm*N(-1/tau))/2
    print(f'   tau = {mp.nstr(tau,3)}: G = ({mp.nstr(G[0],10)}, {mp.nstr(G[1],10)});  |G0 - Theta1/2| {mp.nstr(abs(G[0] - Theta(chi1, tau)/2),2)},  |G1 + Theta7/2| {mp.nstr(abs(G[1] + Theta(chi7, tau)/2),2)}', flush=True)
print('(2) Observation W: level-60 sine matrix on span(u1, u7)')
Mx = np.array([[np.sqrt(2/60)*np.sin(np.pi*a*b/60) for b in range(1, 60)] for a in range(1, 60)])
u1 = np.zeros(59); u7 = np.zeros(59)
for k, v in chi1.items(): u1[k-1] = v
for k, v in chi7.items(): u7[k-1] = v
B = np.stack([u1, -u7], 1); coef, res, *_ = np.linalg.lstsq(B, Mx@B, rcond=None)
print(f'   residual of the invariant subspace {np.max(np.abs(B@coef - Mx@B)):.1e};  max|matrix + S| {np.max(np.abs(coef + np.array(Sm.tolist(), dtype=complex).real)):.1e}')
