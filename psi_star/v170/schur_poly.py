"""Addendum v170: Observation M46 of v169 proved from Schur's polynomial identities (Lemma P88 of v107), and the
Rogers-Ramanujan continued fraction at the roots of unity of even order.
python3 schur_poly.py     about 20 seconds; python-flint; reads nothing

zeta = zeta_N^h primitive of even order N.  y_{k+2} = y_{k+1} + zeta^k y_k:  D_0 = 0, D_1 = 1;  e_0 = 1, e_1 = 0.
A_k = [[1, zeta^{k+1}], [1, 0]],  S_n = A_0 ... A_{n-1} = [[D_{n+1}, zeta^n D_n], [e_{n+1}, zeta^n e_n]],  T = S_N.
K(zeta) = 1 + zeta/(1 + zeta^2/(1 + ...)), approximants f_n = S_n(1) = D_{n+2}/e_{n+2}.
All tests in part 1 are exact (polynomials in zeta_N modulo the cyclotomic polynomial); part 2 is in floats.
"""
import cmath, math, sys, time
from flint import fmpq_poly, fmpq
t0 = time.time(); ok = True
def check(name, cond):
    global ok
    ok &= bool(cond); print('   %-100s %s' % (name, 'ok' if cond else 'FAILED'))
phi = (1 + 5**0.5)/2
def Lam(e, h, N):
    z = cmath.exp(2j*cmath.pi*h/N); x = phi**(-1.0/N); s = 0; p = 1
    for c in range(N):
        s += z**((c*c + (e//2)*c) % N)*x**(2*c + e//2)/p; p *= 1 + z**(c + 1)*x
    return s
def cyclo(n):
    p = fmpq_poly([-1] + [0]*(n - 1) + [1])
    for d in range(1, n):
        if n % d == 0: p = p // cyclo(d)
    return p
class F:                             # Q(zeta_N)
    C = None; N = None
    def __init__(s, a): s.a = a % F.C
    def __add__(s, o): return F(s.a + o.a)
    def __sub__(s, o): return F(s.a - o.a)
    def __mul__(s, o): return F(s.a*o.a)
    def __eq__(s, o): return s.a == o.a
    def num(s):
        z = cmath.exp(2j*cmath.pi/F.N); return sum(complex(float(c.p)/float(c.q))*z**i for i, c in enumerate(s.a.coeffs()))
zp = lambda k: F(fmpq_poly([0]*(k % F.N) + [1]))
const = lambda c: F(fmpq_poly([c]))
legendre5 = lambda n: {0: 0, 1: 1, 4: 1, 2: -1, 3: -1}[n % 5]

print('Part 1. Exact, all primitive roots of even order N <= 60')
g = dict(binom=True, mat=True, dettr=True, vals=True, diag=True, rho=True, schur=True, rev=True, conv=True, div=True)
cnt = 0; cases = {}
for N in range(2, 61, 2):
    F.C = cyclo(N); F.N = N; one, zero = const(1), const(0)
    for h in range(1, N):
        if math.gcd(h, N) != 1: continue
        cnt += 1; z = lambda k: zp(h*k)
        # q-binomials [N; c] at zeta by Pascal's rule (P1): [L; c] = [L-1; c] + zeta^{L-c} [L-1; c-1]
        row = [one]
        for L in range(1, N + 1):
            row = [(row[c] if c < L else zero) + (z(L - c)*row[c - 1] if c >= 1 else zero) for c in range(L + 1)]
        g['binom'] &= row[0] == one and row[N] == one and all(row[c] == zero for c in range(1, N))
        # the two solutions of the recurrence up to index N + 2
        D = [zero, one]; e = [one, zero]
        for k in range(N + 2): D.append(D[-1] + z(k)*D[-2]); e.append(e[-1] + z(k)*e[-2])
        # S_N as a product of the A_k
        S = [[one, zero], [zero, one]]
        for k in range(N):
            S = [[S[i][0] + S[i][1], S[i][0]*z(k + 1)] for i in range(2)]
        g['mat'] &= S[0][0] == D[N + 1] and S[0][1] == D[N] and S[1][0] == e[N + 1] and S[1][1] == e[N]
        det = D[N + 1]*e[N] - D[N]*e[N + 1]
        g['dettr'] &= det == const(-1) and D[N + 1] + e[N] == one
        r = N % 10; l0, l2 = Lam(0, h, N), Lam(2, h, N)
        if r == 2: pred = (zero, z((N - 2)//10))
        elif r == 8: pred = (zero, z(-(N + 2)//10))
        elif r == 6: pred = (one, z((N - 1)//5))
        elif r == 4: pred = (one, z(-(N + 1)//5))
        else: pred = (z(N//10) + z(-N//10), zero)
        g['vals'] &= D[N + 1] == pred[0] and e[N + 1] == pred[1]
        if r:
            lam = legendre5(N); sig = N % 5
            rho_pred = -e[N + 1].num()/(D[N + 1].num() + 1/phi)
            g['rho'] &= abs(rho_pred - l2/l0) < 1e-9*abs(l2/l0) and abs(abs(rho_pred) - phi**(-lam)) < 1e-12
            # Schur's formula as quoted: K = lam zeta^{(1 - lam sig N)/5} K(lam), K(1) = phi, K(-1) = 1/phi.  Here K = (D_{N+1} + 1/phi)/e_{N+1}:
            # exactly, e_{N+1} * lam * zeta^{(1 - lam sig N)/5} = 1 if lam = -1 (D_{N+1} = 0), and = 1 if lam = +1 (D_{N+1} = 1, (1 + 1/phi)/phi = 1)
            assert (1 - lam*sig*N) % 5 == 0
            g['schur'] &= e[N + 1]*z((1 - lam*sig*N)//5) == const(lam)
            # convergence: no approximant f_j = D_{j+2}/e_{j+2}, j < N, is the repelling fixed point (which is not in Q(zeta)): nothing to test exactly;
            # in floats: the distance of the approximants from the repelling fixed point
            um = (D[N + 1].num() - phi)/e[N + 1].num()
            dist = min(abs(D[j + 2].num() - um*e[j + 2].num())/(abs(D[j + 2].num()) + abs(e[j + 2].num())) for j in range(N))
            g['conv'] &= dist > 1e-6
        else:
            g['diag'] &= D[N] == zero and e[N + 1] == zero and D[N + 1]*D[N + 1] - D[N + 1] - one == zero
            big = abs(D[N + 1].num() - phi) < 1e-9
            g['diag'] &= big == (h % 5 in (1, 4)) and (abs(l2) < 1e-8) == big and (abs(l0) < 1e-8) == (not big)
            # divergence: an approximant equal to the repelling fixed point: f_{N-2} = 0 if D_{N+1} = phi, f_{N-1} = infinity otherwise
            g['div'] &= (D[N] == zero and not e[N] == zero) if big else (e[N + 1] == zero and not D[N + 1] == zero)
        cases[r] = cases.get(r, 0) + 1
check('%d roots: [N; c] at zeta is 1 for c = 0, N and 0 for 0 < c < N' % cnt, g['binom'])
check('S_N = [[D_{N+1}, D_N], [e_{N+1}, e_N]]; det = -1, trace = 1', g['mat'] and g['dettr'])
check('D_{N+1}, e_{N+1} = (0, zeta^{(N-2)/10}), (1, zeta^{-(N+1)/5}), (1, zeta^{(N-1)/5}), (0, zeta^{-(N+2)/10}) for N = 2, 4, 6, 8 mod 10', g['vals'])
check('N = 0 mod 10: D_{N+1} = zeta^{N/10} + zeta^{-N/10}, e_{N+1} = 0, D_N = 0 (T is diagonal); D_{N+1} = phi iff h = +-1 mod 5 iff Lambda_2 = 0', g['diag'])
check('5 does not divide N: Lambda_2/Lambda_0 = -e_{N+1}/(D_{N+1} + 1/phi) (floats), modulus phi^{-(N/5)}', g['rho'])
check('5 does not divide N: (D_{N+1} + 1/phi)/e_{N+1} equals Schur\'s value lam zeta^{(1 - lam sigma N)/5} phi^lam, exactly', g['schur'])
check('5 | N: an approximant equals the repelling fixed point (f_{N-2} = 0 or f_{N-1} = infinity)', g['div'])
check('5 does not divide N: no approximant f_j, j < N, is the repelling fixed point (floats)', g['conv'])
print('   number of roots by N mod 10: ' + ', '.join('%d: %d' % (r, cases[r]) for r in sorted(cases)))

print('Part 2. The continued fraction K(zeta) evaluated directly (floats)')
def approximants(h, N, depth):
    z = cmath.exp(2j*cmath.pi*h/N); out = []
    a, b, c, d = 1, 0, 0, 1          # S_n = [[a, b], [c, d]]
    for n in range(depth):
        a, b, c, d = a + b, a*z**((n + 1) % N), c + d, c*z**((n + 1) % N)
        s = abs(a) + abs(b) + abs(c) + abs(d); a, b, c, d = a/s, b/s, c/s, d/s
        out.append((a + b, c + d))   # f_n = S_n(1), as a pair numerator, denominator
    return out
worst = 0; nconv = 0
for N in range(2, 41, 2):
    if N % 5 == 0: continue
    for h in range(1, N):
        if math.gcd(h, N) != 1: continue
        ap = approximants(h, N, 60*N); val = -Lam(0, h, N)/Lam(2, h, N); nconv += 1
        worst = max(worst, max(abs(p/q - val)/abs(val) for p, q in ap[-N:]))
check('5 does not divide N <= 40 (%d roots): the last N of 60 N approximants equal -Lambda_0/Lambda_2 within %.1e' % (nconv, worst), worst < 1e-9)
print('all checks passed:', ok, ' [%.0f s]' % (time.time() - t0))
sys.exit(0 if ok else 1)
