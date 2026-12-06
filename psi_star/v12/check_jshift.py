# The b-shift equation for the kernel integral J (a note by another model, ChatGPT, 6 Dec 2026; checked by Claude Opus):
#   J(u) = q^(1/2) e^(2 pi i u b) J(u + b) + q e^(2 pi i u b) J(u + 2b) - i b q^(1/8) e^(pi i u b) (p;p^2)_inf/(-q;q)_inf,
# from Phi_b(y + ib) = Phi_b(y)/(1 + q^(1/2) v), w invariant under y -> y + ib, and the one pole y = ib/2 of 1/(1 + w)
# between L and L + ib. Tested here by quadrature (common.py), and the q-difference equation of Psi that makes it
# equivalent to (A-up) given (B1): Psi(z) = 1 + q z Psi(q z) + q^2 z Psi(q^2 z).
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import Setup, I, mp, mpc, qp, exp, pi, nstr
mp.dps = 30
for x in (mpc('0.3', '0.2'), mpc('0.45', '0.3')):
    S = Setup(x); b = S.b; q = S.q; p = S.p
    src = lambda u: -I*b*S.qpow(mpc(1)/8)*exp(pi*I*u*b)*qp(p, p**2)/qp(-q, q)
    for u in (mpc('0.3', '-0.2'), 1/b, b + 1/b):
        e = exp(2*pi*I*u*b)
        lhs = S.Ju(u); rhs = S.qpow(mpc(1)/2)*e*S.Ju(u + b) + q*e*S.Ju(u + 2*b) + src(u)
        print(f'x = {nstr(x, 3)}, u = {nstr(u, 4)}: relative residual of the b-shift equation {nstr(abs(lhs - rhs)/abs(lhs), 3)}', flush=True)
q = mpc('0.2', '0.3')
Psi = lambda z: sum(q**(n*(n + 1)//2)*z**n*qp(-q, q, n) for n in range(200))
for z in (mpc('0.7', '-0.4'), mpc(-1), mpc('-2', '0.5')):
    print(f'Psi(z) - 1 - qz Psi(qz) - q^2 z Psi(q^2 z) at q = {nstr(q, 2)}, z = {nstr(z, 2)}: {nstr(abs(Psi(z) - 1 - q*z*Psi(q*z) - q**2*z*Psi(q**2*z)), 3)}')
