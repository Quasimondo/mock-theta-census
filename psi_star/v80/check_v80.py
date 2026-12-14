"""Independent check of addendum v80 (Claude Opus, 14 Dec 2026). Own code: ../v88/check_lib_v88.py (integrals I, J below the axis by
quadrature with the product for 1/Phi_b; q-Borel sums from Theorem 78 of v81) and the definitions of Psi_k, nu_k, alpha_n of v76, v77
as typed in for my check of v82 (psi_star/v82/check_v79_82.py). Nothing from lattice_points.py or the stress-test scripts.
Observation L1 at x = 0.3 - 0.6i, -0.4 - 0.7i and k = -3 ... 4, a = 1/2 + kx, z = -q^k, T = 1:
  Psi°_k = c_a J(a/b) - c_a I((a-1)/b) G1(-P) + c_a P^{-1} I(a/b) G2(-P)  with c_a = nu_y(a) at c0 = 0 and
  G = (U(-1), U(-1/P^2)), U = (g_{-1} + g_{-P})/2 the mean of the sums of the pair at the nome -P (Theorem 80 of v82),
  F°(-q^k) = (f_{Q^{1/2}} + f_{-Q^{1/2}})(-q^k)/2 by the q-Borel sums of the member (Q, 1),
  -(-1)^k Q^{k(k+1)/2} Psi^_k/(2(-Q;Q)_inf),  Psi^_k = Psi_k - (m - c^) nu_k,  m - c^ = [m(1,Q,Q^{1/2}) + m(1,Q,-Q^{1/2})]/2 (Theorem 75 (b)).
The table of §1 gives |value| for each k; it is compared too. §2 is an argument (read, nothing to compute)."""
import sys, os, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'v88'))
from check_lib_v88 import *
mp.mp.dps = 24
t0 = time.time(); ok = True
def poch_inv(q, n): return 0 if n < 0 else 1/qp(q, q, n)
def nu_(i, q, J=60): return mp.fsum((-1)**j*q**(j*j + i*j)*poch_inv(q, j) for j in range(J))
def alpha(n, q):
    if n == -1: return 0
    if n < -1: return alpha(-n - 2, q)
    return mp.fsum((-1)**m*q**(-(m*(m + 1)//2)) for m in range(n + 1))
def Psi(i, q, J=60): return mp.fsum((-1)**j*q**(j*j + i*j)*alpha(j + i - 1, q)*poch_inv(q, j) for j in range(J))
table = {0: [1.0, 0.98, 0.51, 0.056, 0.011, 2.7e-4, 6.1e-6, 1.4e-7], 1: [1.0, 0.98, 0.51, 0.030, 0.0058, 7.6e-5, 9.3e-7, 1.1e-8]}
for ix, x in enumerate((mp.mpc(0.3, -0.6), mp.mpc(-0.4, -0.7))):
    p = Pt(x, mp.mpc(0)); Q, P = p.Q, p.P; R2 = mp.exp(-1j*pi*x)
    U = lambda w: (p.dual(w, mp.mpc(-1)) + p.dual(w, -P))/2
    G1, G2 = U(mp.mpc(-1)), U(-1/P**2)
    mc = (mAL(1, Q, R2) + mAL(1, Q, -R2))/2
    print(f'x = {mp.nstr(x, 2)}: G = ({mp.nstr(G1, 8)}, {mp.nstr(G2, 8)}), m - c^ = {mp.nstr(mc, 8)}')
    for k in range(-3, 5):
        a = mp.mpf(0.5) + k*x; z = -Q**(-k); ca = p.nu_y(a)
        assert abs(p.T(a) - 1) < 1e-15
        Pso = ca*p.J0(a) - ca*p.I(a - 1)*G1 + ca*p.I(a)*G2/P
        Fo = (p.left(z, R2) + p.left(z, -R2))/2
        Ph = Psi(k, Q) - mc*nu_(k, Q)
        ser = -(-1)**k*Q**(k*(k + 1)//2)*Ph/qp(-1, Q)
        e1, e2 = rel(Pso, Fo), rel(Fo, ser)
        tv = table[ix][k + 3]; e3 = abs(abs(Fo) - tv)/tv
        good = e1 < 1e-15 and e2 < 1e-18 and e3 < 0.1; ok &= good
        print(f'  k = {k:2d}: |F°| = {mp.nstr(abs(Fo), 4)} (table {tv}); Psi°_k vs F°: {mp.nstr(e1, 3)}; F° vs the formula with Psi^_k: {mp.nstr(e2, 3)}  {"ok" if good else "FAIL"}', flush=True)
print(f'{"ALL OK" if ok else "SOME FAILED"}  ({time.time() - t0:.0f} s)')
