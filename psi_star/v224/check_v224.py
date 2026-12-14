"""Independent check of docs/addendum-v224.md (Claude Opus). Own code (exact integer power series, mpmath); nothing from
mirror.py. The beta_j and alpha_j from my ball recipe of psi_star/v214/check_v214.py (executed from its source).
The papers of section 3 were not read by me; their formulas are tested only in the form quoted in the addendum."""
import sys, time, math, io, contextlib, os
import mpmath as mp
from flint import acb, arb, ctx
T0 = time.time()
ALL = []
def report(name, ok, extra=''):
    ALL.append(bool(ok)); print(('OK   ' if ok else 'FAIL ') + name + ('  ' + extra if extra else '')); sys.stdout.flush()
def mul_inv(s, e, sign, N):        # s / (1 - sign*q^e), in place
    for k in range(e, N + 1): s[k] += sign*s[k - e]
def G_series(sgn, N):              # G(s; q) = sum s^m q^{m(m+1)/2}/(q^2;q^2)_m for s = +-1, exact
    out = [0]*(N + 1); inv = [0]*(N + 1); inv[0] = 1; m = 0
    while m*(m + 1)//2 <= N:
        if m > 0: mul_inv(inv, 2*m, 1, N)
        e = m*(m + 1)//2; c = sgn**m
        for k in range(0, N + 1 - e): out[k + e] += c*inv[k]
        m += 1
    return out
def v1_series(N):
    out = [0]*(N + 1); inv = [0]*(N + 1); inv[0] = 1; m = 0
    while m*(m + 1)//2 <= N:
        if m > 0: mul_inv(inv, 2*m, -1, N)
        e = m*(m + 1)//2
        for k in range(0, N + 1 - e): out[k + e] += inv[k]
        m += 1
    return out
# ---------------------------------------------------------------- A: Lemma P284
print('Part A. Lemma P284')
N = 400
g = G_series(-1, N); O = G_series(1, N)
def count(n):
    def rec(rem, last, parity, k):
        if rem == 0: return (1 if k % 2 == 0 else -1)
        return sum(rec(rem - p, p, 1 - parity, k + 1) for p in range(last + 1, rem + 1) if p % 2 == parity)
    return rec(n, 0, 1, 0)
ok = all(g[n] == count(n) for n in range(31))
first = [1, -1, 0, 0, 0, 0, -1, 1, -1, 1, -1, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -1, 1, -1]
ok &= g[:25] == first
report('P284 (b): g(n) = E(n) - O(n) by a direct count for n <= 30; the first 25 values as printed', ok)
mp.mp.dps = 30
q = mp.mpf('0.37')
ok = all(abs((1/q)**(m*(m + 1)/2)/mp.qp(q**-2, q**-2, m) - (-1)**m*q**(m*(m + 1)/2)/mp.qp(q**2, q**2, m)) < 1e-20 for m in range(12))
report('P284 (a): the term-by-term identity at q = 0.37 for m <= 11', ok)
# (c): G(-1; -q) and O(-q) from G(+-i; q) (Gaussian integers as pairs)
def Gc(cre, cim, N):
    re_ = [0]*(N + 1); im_ = [0]*(N + 1); inv = [0]*(N + 1); inv[0] = 1; m = 0; pr, pi_ = 1, 0
    while m*(m + 1)//2 <= N:
        if m > 0:
            mul_inv(inv, 2*m, 1, N); pr, pi_ = pr*cre - pi_*cim, pr*cim + pi_*cre
        e = m*(m + 1)//2
        for k in range(0, N + 1 - e): re_[k + e] += pr*inv[k]; im_[k + e] += pi_*inv[k]
        m += 1
    return re_, im_
Gir, Gii = Gc(0, 1, N); Gmr, Gmi = Gc(0, -1, N)
ok = True
for n in range(N + 1):
    # 1/2 (1 - i) G(i) + 1/2 (1 + i) G(-i)   and   1/2 (1 + i) G(i) + 1/2 (1 - i) G(-i)   (real parts; imaginary parts 0)
    a = ((Gir[n] + Gii[n]) + (Gmr[n] - Gmi[n])); b = ((Gir[n] - Gii[n]) + (Gmr[n] + Gmi[n]))
    ok &= a == 2*(-1)**n*g[n] and b == 2*(-1)**n*O[n]
report('P284 (c): G(-1; -q) = (1-i)/2 G(i) + (1+i)/2 G(-i), O(-q) = (1+i)/2 G(i) + (1-i)/2 G(-i), exact to q^400', ok)
# (c) of M90: not a false theta function
nz = sum(1 for x in g[:401] if x != 0); mx = max(abs(x) for x in g[:401])
h = [g[n] + (g[n - 1] if n else 0) for n in range(N + 1)]
report(f'M90 (c): {nz} of g(0..400) are not zero, max |g| = {mx}; (1+q)G(-1;q) begins ' + ', '.join(str(h[n]) for n in range(12)) + f'; largest |coefficient| up to q^400 = {max(abs(x) for x in h)}',
       nz == 395 and mx == 1424802 and h[:12] == [1, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 1] and max(abs(x) for x in h) == 24062)
# Rogers's identities (the family)
mp.mp.dps = 40
q = mp.mpf('0.3'); p = mp.sqrt(q)
Gs = lambda s: mp.nsum(lambda m: s**m*q**(m*(m + 1)/2)/mp.qp(q*q, q*q, m), [0, mp.inf])
r1 = 1/(mp.qp(-p**2, p**2)*mp.qp(p, p**5)*mp.qp(p**4, p**5)); r2 = 1/(mp.qp(-p**2, p**2)*mp.qp(p**2, p**5)*mp.qp(p**3, p**5))
report('The family: G(q^{-1/2}; q) and G(q^{1/2}; q) are the two Rogers-Ramanujan type products at q = 0.3', abs(Gs(q**-0.5) - r1) < 1e-30 and abs(Gs(q**0.5) - r2) < 1e-30)
# ---------------------------------------------------------------- B: M90 (a), (b)
print('Part B. Observation M90')
src214 = open('../v214/check_v214.py').read(); cut = src214.index("t = time.time(); al = recipe_ball")
ns2 = {'__name__': 'v214'}; cwd = os.getcwd(); os.chdir('../v214')
with contextlib.redirect_stdout(io.StringIO()): exec(src214[:cut], ns2)
os.chdir(cwd); ctx.prec = 400
al = ns2['recipe_ball'](acb((arb(5).sqrt() - 1)/2), 32); be = ns2['recipe_ball'](acb(arb(-1)/2, -arb(3).sqrt()/2), 32)
mp.mp.dps = 60
alj = [mp.mpf(x.real.mid().str(70, radius=False)) for x in al]
bej = [mp.mpc(mp.mpf(x.real.mid().str(70, radius=False)), mp.mpf(x.imag.mid().str(70, radius=False))) for x in be]
V = mp.clsin(2, mp.pi/3); A0 = mp.pi**2/20; A1 = 1j*V/2
def Gval(s, eps):
    with mp.workdps(60 + int(A0/eps/2.3)):
        q = mp.exp(-eps); Q = q*q; tot = 0; term = mp.mpf(1); m = 0; big = 0
        while True:
            tot += term; big = max(big, abs(term))
            if m > 5 and abs(term) < mp.mpf(10)**-50*big: return +tot
            m += 1; term = term*s*q**m/(1 - Q**m)
tab = {8: ('1.00734573885', (1.051, 1.063, 1.152, 1.363)), 16: ('1.00358058105', (1.025, 1.030, 1.069, 1.149)), 32: ('1.00176828929', (1.012, 1.014, 1.033, 1.068)), 64: ('1.00087876587', (1.006, 1.007, 1.016, 1.033))}
ok = True
for k, (rv, qs) in tab.items():
    eps = mp.mpf(1)/k
    R = Gval(-1, eps)*mp.exp(A0/eps)/mp.sqrt(2/mp.sqrt(5))
    quo = [(R - mp.fsum(alj[j]*(-eps)**j for j in range(J)))/(alj[J]*(-eps)**J) for J in (1, 2, 4, 8)]
    ok &= abs(R - mp.mpf(rv)) < 1e-10 and all(abs(a - b) < 2e-3 for a, b in zip(quo, qs))
report('M90 (a): R(eps) at eps = 1/8 .. 1/64 and the quotients for J = 1, 2, 4, 8 as in the table', ok)
def B12(j, A, n): return (A/n)**(mp.mpf(j + 1)/2)*mp.besseli(j + 1, 2*mp.sqrt(A*n))
def Z(n, J): return mp.sqrt(2/mp.sqrt(3))*mp.fsum(bej[j]*B12(j, A1, n) for j in range(J))
gN = G_series(-1, 6401)
tabg = {100: (0.98254, 0.0041), 400: (0.98620, -0.0036), 401: (0.98578, 0.0045), 1600: (1.00115, 0.0005), 1601: (1.00104, -0.0013), 6400: (1.01462, -0.0005), 6401: (1.01358, 0.0002)}
ok = True; rows = []
for n, (r1_, r2_) in tabg.items():
    J = min(30, math.isqrt(n)//2 + 2)
    Wt = mp.im((1 + 1j)*Z(n, J))
    lead = (V/(6*mp.pi**2))**0.25*mp.mpf(n)**-0.75*mp.exp(mp.sqrt(V*n))*mp.sin(mp.sqrt(V*n) + 3*mp.pi/8)
    a = (-1)**n*gN[n]/lead; b = (gN[n] - (-1)**n*Wt)*mp.exp(-mp.sqrt(V*n)/2)
    rows.append((n, a, b)); ok &= abs(a - r1_) < 2e-5 and abs(b - r2_) < 1.5e-4
for n, a, b in rows: print(f'    n = {n}: (-1)^n g/(lead) = {mp.nstr(a, 6)}, (g - (-1)^n W~_J) e^(-sqrt(Vn)/2) = {mp.nstr(b, 2)}')
report('M90 (b): g(n) = (-1)^n W~_J(n) + O(e^(sqrt(Vn)/2)) and the leading term with the sine and 3 pi/8, at seven n as in the table', ok)
# ---------------------------------------------------------------- C: KKSW (10), Corollary 90, Observation M91
print('Part C. KKSW identity (10), Corollary 90, Observation M91')
N = 3700
Tq = [0]*(N + 1); inv = [0]*(N + 1); inv[0] = 1; m = 0
while m*(m + 1)//2 <= N:
    if m > 0:
        mul_inv(inv, m, -1, N); mul_inv(inv, m, -1, N)        # 1/(1 + q^m)^2
    e = m*(m + 1)//2
    for k in range(0, N + 1 - e): Tq[k + e] += (-1)**m*inv[k]
    m += 1
v1 = v1_series(N); Os = G_series(1, N)
th = [0]*(N + 1); j = 0
while j*j <= N: th[j*j] += 1 if j == 0 else 2*(-1)**j; j += 1
def theta_mul(th, a, N): return [sum(th[k]*a[n - k] for k in range(0, n + 1) if th[k]) for n in range(N + 1)]
c = theta_mul(th, Os, N)
P2 = [(-1)**n*v1[n] - c[n] for n in range(N + 1)]       # 2P by (L1) (checked in my check of v220)
ok = all(Tq[n] == (-1)**n*v1[n] + P2[n] for n in range(N + 1))
report('KKSW (10): T = v1(-q) + 2P, exact to q^3700 (P from (L1))', ok)
kap = 17*mp.sqrt(3*V)/432
L4 = lambda n: (-1)**n/(2*3**mp.mpf(0.25))*mp.mpf(n)**-0.5*mp.exp(mp.sqrt(V*n))
V4 = lambda n: -P2[n]//2
r = [(V4(n)/L4(n), (-Tq[n])/((-1)**n*(-3**mp.mpf(-0.25))*mp.mpf(n)**-0.5*mp.exp(mp.sqrt(V*n)))) for n in (400, 900, 1600, 2500, 3600)]
# ratios of V3, V4 to the leading term (cosine included): compare with cos
rat = [(V4(n)/L4(n))/mp.cos(mp.sqrt(V*n) + mp.pi/4) for n in (400, 900, 1600, 2500, 3600)]
report('KKSW Theorem B, alpha_4 = 1/(2 3^{1/4}): V4/(leading term) at n = 400, 900, 1600, 2500, 3600: ' + ', '.join(mp.nstr(x, 5) for x in rat) + ' (text 0.9973, 1.0013, 1.0021, 1.0031, 1.0405)',
       all(abs(a - b) < 2e-4 for a, b in zip(rat, (0.9973, 1.0013, 1.0021, 1.0031, 1.0405))))
rem = [(V4(n)/L4(n) - mp.cos(mp.sqrt(V*n) + mp.pi/4))*mp.sqrt(n) for n in (3238, 3239, 3603, 3604)]
report('Sec. 3 remark (i): (V4/L - cos)sqrt(n) at n = 3238, 3239, 3603, 3604: ' + ', '.join(mp.nstr(x, 3) for x in rem), all(abs(abs(x) - 0.069) < 0.004 for x in rem))
report('Cor 90: kappa = 17 sqrt(3V)/432 = %s, 2 kappa/sqrt V = 17 sqrt3/216 = %s, beta_1 = -17 sqrt3 i/216' % (mp.nstr(kap, 6), mp.nstr(2*kap/mp.sqrt(V), 6)),
       abs(kap - mp.mpf('0.068667')) < 1e-6 and abs(2*kap/mp.sqrt(V) - 17*mp.sqrt(3)/216) < 1e-40 and abs(bej[1] + 17*mp.sqrt(3)*1j/216) < 1e-40)
# M91: up to 12000 (p from (L1) with exact series)
N = 12000
v1 = v1_series(N); Os = G_series(1, N)
th = [0]*(N + 1); j = 0
while j*j <= N: th[j*j] += 1 if j == 0 else 2*(-1)**j; j += 1
nzk = [k for k in range(N + 1) if th[k]]
c = [sum(th[k]*Os[n - k] for k in nzk if k <= n) for n in range(N + 1)]
V4 = [-((-1)**n*v1[n] - c[n])//2 for n in range(N + 1)]
pairs = [n for n in range(40, N - 1) if V4[n]*V4[n + 1] > 0]
tm = lambda m: mp.pi**2*(4*m + 1)**2/(16*V)
shift = 17*mp.sqrt(3)/216
pred = [int(mp.floor(tm(m) + shift)) for m in range(2, 35)]
unsh = [int(mp.floor(tm(m))) for m in range(2, 35)]
diffm = [m for m, a, b in zip(range(2, 35), pred, unsh) if a != b]
two = max(abs((mp.mpf(V4[n])/L4(n) - ((1 + kap/mp.sqrt(n))*mp.cos(mp.sqrt(V*n) + mp.pi/4) + kap/mp.sqrt(n)*mp.sin(mp.sqrt(V*n) + mp.pi/4)))*n) for n in range(3000, 11900, 45))
report(f'M91: {len(pairs)} pairs with V4(n)V4(n+1) > 0 for 40 <= n < 12000; they are floor(t_m + 17 sqrt3/216), m = 2..34: {pairs == pred}; the unshifted floor differs at m = {diffm}; two-term formula: max |...| n = {mp.nstr(two, 3)} (text 0.0021)',
       len(pairs) == 33 and pairs == pred and diffm == [27, 32] and two < 0.0025)
# ---------------------------------------------------------------- D: Observation M92
print('Part D. Observation M92')
N = 80000
t0 = time.time()
v1 = v1_series(N)
print(f'    V1(n) to n = 80000 in {time.time() - t0:.0f} s')
trip = [n for n in range(250, N - 2) if (v1[n] > 0) == (v1[n + 1] > 0) == (v1[n + 2] > 0) and v1[n] != 0 and v1[n + 1] != 0 and v1[n + 2] != 0]
al_ = 4*mp.pi**2/V
dm_ = 77*mp.sqrt(3)/216 - (mp.sqrt(3) - mp.sqrt(2))/3; dp_ = 77*mp.sqrt(3)/216 - (mp.sqrt(3) + mp.sqrt(2))/3
tmm = lambda m: al_*(m + mp.mpf(1)/4)**2; umm = lambda m: al_*(m + mp.mpf(3)/4)**2
ev = [int(2*mp.floor((tmm(m) + dm_)/2)) for m in range(0, 60) if 250 <= tmm(m) < N - 2]
od = [int(2*mp.floor((umm(m) + dp_ - 1)/2) + 1) for m in range(0, 60) if 250 <= umm(m) < N - 2]
shifted = sorted(set(ev + od))
report(f'M92: {len(trip)} triples of the same sign for 250 <= n < 80000; equal to the shifted indices (43 even, 43 odd): {trip == shifted}; Delta- = {mp.nstr(dm_, 6)}, Delta+ = {mp.nstr(dp_, 6)}; alpha = 4 pi^2/V = {mp.nstr(al_, 5)}',
       len(trip) == 86 and trip == shifted and abs(dm_ - mp.mpf('0.511498')) < 1e-6 and abs(dp_ + mp.mpf('0.431311')) < 1e-6 and abs(al_ - mp.mpf('38.897')) < 1e-3)
def dist(x): return abs(x - mp.nint(x))
bad_e = [m for m in range(0, 60) if 250 <= tmm(m) < N - 2 and dist(tmm(m)) >= 0.25 and int(2*mp.floor(tmm(m)/2)) not in trip]
bad_o = [m for m in range(0, 60) if 250 <= umm(m) < N - 2 and dist(umm(m)) >= 0.25 and int(2*mp.floor((umm(m) - 1)/2) + 1) not in trip]
report(f'M92: the indices of El Bachraoui (2 floor(t_m/2), 2 floor((u_m - 1)/2) + 1) with dist >= 1/4 that are not triples: even m = {bad_e}, odd m = {bad_o} (text: 27, 31, 32, 39, 43 and 25, 26, 27, 40); V1(28882..28886) signs ' +
       ''.join('+' if v1[n] > 0 else '-' for n in range(28882, 28887)), bad_e == [27, 31, 32, 39, 43] and bad_o == [25, 26, 27, 40] and ''.join('+' if v1[n] > 0 else '-' for n in range(28882, 28887)) == '++---')

print(f'\n{sum(ALL)}/{len(ALL)} checks passed; {time.time()-T0:.0f} s')
print('ALL OK' if all(ALL) else 'SOME FAILED')
