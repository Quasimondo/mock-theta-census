"""Further check of addenda v48, v49 (Claude Opus, 9 Dec 2026): Proposition K (v48) and Proposition K' (v49) with the state integrals
I(u_k) computed by quadrature; half powers of p as e^{-pi i a/x} (my own Phi_b and contour from psi_star/v12/check_thmAC.py, exec'd), not from Proposition J.
J_k = e^{pi i u_k^2/2} I(u_k)/c, u_k = b/2 + k/(2b), q = e^{pi i x}, p = e^{-pi i/x}, c as in Theorem C of v12. 30 digits."""
import os, mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, '..', 'v12', 'check_thmAC.py')).read().split("for x in [mp.mpc(0.3, 0.2)]:")[0]
exec(src)
mp.mp.dps = 30
def poch(a, q, n):
    r = mp.mpc(1)
    for j in range(n): r *= 1 - a*q**j
    return r
def G(z, q, K=200): return mp.fsum(z**m*q**(m*(m + 1)//2)/poch(q*q, q*q, m) for m in range(K))
eps, epsp = (1, 1, -1, -1), (1, -1, -1, 1)
ok = True
for x in (mp.mpc(0.3, 0.2), mp.mpc(0.7, 0.5), mp.mpc(-0.4, 0.6)):
    b = mp.sqrt(x); q = mp.expjpi(x); p = mp.expjpi(-1/x)
    c = 1/mp.sqrt(2)*mp.expjpi(-mp.mpf(1)/4)*mp.expjpi(-x/12)*mp.expjpi(-1/(12*x))
    Jk = {}
    for k in (-1, 0, 1, 2):
        u = b/2 + k/(2*b)
        Jk[k] = mp.exp(mp.pi*1j*u**2/2)*I_quad(u, x)/c
    A3 = mp.fsum(eps[n % 4]*p**(n*(n + 3)//2)/poch(p*p, p*p, n) for n in range(150))
    B1 = mp.fsum(epsp[n % 4]*p**(n*(n + 1)//2)/poch(p*p, p*p, n) for n in range(150))
    O = lambda t: G(1, t)
    lhs = O(-q); rhs = (1 + 1j)/2*Jk[1]*A3 + (1 - 1j)/2*Jk[-1]*B1
    e1 = abs(lhs - rhs)/abs(lhs); e0 = abs(B1 - O(-p))
    E2 = mp.fsum((1j)**n*mp.expjpi(-mp.mpf(n*n)/(2*x))/poch(p*p, p*p, n) for n in range(0, 150, 2))
    O2 = mp.fsum((1j)**n*mp.expjpi(-mp.mpf(n*n)/(2*x))/poch(p*p, p*p, n) for n in range(1, 150, 2))
    E0 = mp.fsum((1j)**n*mp.expjpi(-mp.mpf(n*(n + 2))/(2*x))/poch(p*p, p*p, n) for n in range(0, 150, 2))
    O0 = mp.fsum((1j)**n*mp.expjpi(-mp.mpf(n*(n + 2))/(2*x))/poch(p*p, p*p, n) for n in range(1, 150, 2))
    e2 = abs(O(q) - E2*Jk[0] - O0*Jk[2])/abs(O(q))
    alt = G(-1, q)
    e3 = abs(alt - O2*Jk[0] - E0*Jk[2])/abs(alt)
    # the half powers p^{n^2/2}, p^{n(n+2)/2} are taken as e^{-pi i n^2/(2x)}, e^{-pi i n(n+2)/(2x)}; with the principal power of p
    # instead the odd sums change sign when the principal square root of p is not e^{-pi i/(2x)}:
    O0p = mp.fsum((1j)**n*p**(mp.mpf(n*(n + 2))/2)/poch(p*p, p*p, n) for n in range(1, 150, 2))
    e4 = abs(O0p - O0)/abs(O0)
    print(f'x = {mp.nstr(x, 3)} (|p| = {mp.nstr(abs(p), 2)}): Prop. K {mp.nstr(e1, 2)}, B1(p) = O(-p) {mp.nstr(e0, 2)};  Prop. K\' first {mp.nstr(e2, 2)}, second {mp.nstr(e3, 2)}  (O0 with the principal p^(1/2) differs by {mp.nstr(e4, 2)})', flush=True)
    ok &= max(e1, e0, e2, e3) < mp.mpf(10)**-24
print('ALL OK' if ok else 'SOME FAILED')
