"""Independent spot check of v54 §0 items 2-3 (Claude Opus, 30 Nov 2026; own code, direct summation outside the disc).
 (a) chi0(X) = 2 - A(1/X), chi1(X) = -(1/X) B(1/X) for |X| > 1, with the defining series of chi0, chi1 and
     A(t) = sum chi_A(n) t^{(n^2-1)/120}, B(t) = sum chi_B(n) t^{(n^2-49)/120} (chi_A + i chi_B = Garvan's chi_60).
 (b) fstar(1/q) = 2 psi(q), fstar(q) = 1 + sum_{n>=1} (-1)^{n+1} q^n/(-q;q)_n, psi(q) = sum (-1)^n q^{n(n+1)/2}/(-q;q)_n.
 (c) the table of v53 §0 against Ramanujan's relations (R1), (R2), (A0) (exact algebra in units of A, B)."""
import mpmath as mp
mp.mp.dps = 30
def poch(a, q, n, sgn=-1):                    # prod_{j<n} (1 + sgn a q^j)
    p = mp.mpc(1)
    for j in range(n): p *= 1 + sgn*a*q**j
    return p
def chi0(q, M=200): return mp.fsum(q**n/poch(q**(n+1), q, n) for n in range(M))
def chi1(q, M=200): return mp.fsum(q**n/poch(q**(n+1), q, n+1) for n in range(M))
X60 = {}
for m in (1, 11, 19, 29): X60[m] = 1
for m in (7, 13, 17, 23): X60[m] = 1j
for m in (31, 41, 49, 59): X60[m] = -1
for m in (37, 43, 47, 53): X60[m] = -1j
def A(t): return mp.fsum(complex(X60.get(n % 60, 0)).real*t**((n*n - 1)//120) for n in range(1, 900))
def B(t): return mp.fsum(complex(X60.get(n % 60, 0)).imag*t**((n*n - 49)//120) for n in range(1, 900))
for X in (mp.mpc(1.3, 0.6), mp.mpc(-0.9, 1.1), mp.mpc(0.2, -1.5)):
    print(f'(a) X = {mp.nstr(X, 3)} (|X| = {mp.nstr(abs(X), 3)}): |chi0(X) - 2 + A(1/X)| = {mp.nstr(abs(chi0(X) - 2 + A(1/X)), 3)};'
          f'  |chi1(X) + B(1/X)/X| = {mp.nstr(abs(chi1(X) + B(1/X)/X), 3)};  |chi1(X)| = {mp.nstr(abs(chi1(X)), 3)}')
fstar = lambda q: 1 + mp.fsum((-1)**(n+1)*q**n/poch(-q, q, n, 1)*1 if False else (-1)**(n+1)*q**n/poch(q, q, n, 1) for n in range(1, 300))
psi = lambda q: mp.fsum((-1)**n*q**(n*(n+1)//2)/poch(q, q, n, 1) for n in range(300))
for q in (mp.mpc(0.5, 0.4), mp.mpc(-0.3, 0.6)):
    print(f'(b) q = {mp.nstr(q, 3)}: |fstar(1/q) - 2 psi(q)| = {mp.nstr(abs(fstar(1/q) - 2*psi(q)), 3)}')
# (c) other sides in units: (coefficient of A(Q), of Q B(Q)) at nome Q; and of A(Q^2), Q B(Q^2) at Q^2
chi0m2, chi1_ = -1.5, -1.5          # chi0 - 2 -> -3/2 A(Q);  chi1 -> -3/2 Q B(Q)
F0m1, F1_ = -0.5, -0.5              # F0 - 1 -> -1/2 A(Q);  F1 -> -1/2 Q B(Q)
phi0m, phi1m = 0.5, -0.5            # phi0(-q) -> 1/2 A(Q); phi1(-q) -> -1/2 B(Q)
f0, psi0 = 1.0, -0.5                # f0 -> A(Q^2); psi0 -> -1/2 A(Q^2); F0(q^2)-1 -> -1/2 A(Q^2); phi0(-q^2) -> 1/2 A(Q^2)
print('(c) (R1) chi0 - 2 = 2(F0 - 1) - phi0(-q):', chi0m2 == 2*F0m1 - phi0m)
print('    (R2) q chi1 = 2 q F1 + phi1(-q)  [q Q = 1]:', chi1_ == 2*F1_ + phi1m)
print('    (A0) f0(q) + 2(F0(q^2) - 1) = phi0(-q^2) + psi0(q):', f0 + 2*F0m1 == phi0m + psi0)
