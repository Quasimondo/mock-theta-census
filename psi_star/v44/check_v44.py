# Spot check of addendum v44 (Claude Opus, own code): exact OE(n) by my own recursion; the main term M(n) and the parity term W(n)
# with the constants of v43 (lambda, A0, c1 = sqrt5/40; alpha, A = i Cl2/2, kappa = 0.13635 as measured there).
import mpmath as mp
mp.mp.dps = 60
Nmax = 6030
# O(q) = sum_m q^{m(m+1)/2} / (q^2; q^2)_m  -> exact integers
f = [0]*(Nmax + 1); f[0] = 1; OE = [0]*(Nmax + 1); m = 0
while m*(m+1)//2 <= Nmax:
    if m:
        for n in range(2*m, Nmax + 1): f[n] += f[n - 2*m]        # f = coefficients of 1/(q^2;q^2)_m
    e = m*(m+1)//2
    for n in range(Nmax + 1 - e): OE[n + e] += f[n]
    m += 1
print('OE(0..19):', OE[:20], ';  OE(6000) has', len(str(OE[6000])), 'digits')
lam = mp.sqrt(2/mp.sqrt(5)); A0 = mp.pi**2/20; c1 = mp.sqrt(5)/40
al = mp.sqrt(2/mp.sqrt(3)); Cl2 = mp.clsin(2, mp.pi/3); A = 1j*Cl2/2; kap = mp.mpf('0.13635')
M = lambda n: lam*(mp.sqrt(A0/n)*mp.besseli(1, 2*mp.sqrt(A0*n)) - c1*(A0/n)*mp.besseli(2, 2*mp.sqrt(A0*n)))
W = lambda n: mp.re((1 + 1j)*al*(mp.sqrt(A/n)*mp.besseli(1, 2*mp.sqrt(A*n)) - 1j*kap*(A/n)*mp.besseli(2, 2*mp.sqrt(A*n))))
print('(a) OE(n)/M(n) - 1')
for n in (400, 1600, 6000): print(f'   n = {n}: {mp.nstr(OE[n]/M(n) - 1, 5)}')
print('(b) T(n) = sum_j (-1)^j C(24,j) OE(n+j) against (-1)^n sum_j C(24,j) W(n+j)')
for n in (400, 1600, 6000):
    T = sum((-1)**j*mp.binomial(24, j)*OE[n + j] for j in range(25)); P = (-1)**n*sum(mp.binomial(24, j)*W(n + j) for j in range(25))
    print(f'   n = {n}: T = {mp.nstr(T, 9)};  P = {mp.nstr(P, 9)};  T/P - 1 = {mp.nstr(T/P - 1, 3)}')
