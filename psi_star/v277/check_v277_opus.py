# Independent check of addendum v277 (Claude Opus 5.5, 26 Dec 2026). Own code; nothing imported from sigma_root.py.
#  1. sigma-hat: its coefficients from the definition 2 sum (-1)^m (e^-t; e^-t)_m (exact, sympy).
#  2. Psi-hat: its coefficients by summing the Taylor coefficients of a_k(e^-t) over k (numerically), and the identity
#     of Lemma P379 (c) with L_s from Hurwitz zeta, to order 6.
#  3. Lemma P378 (a)-(e) at primitive roots of order 2M (all residues h prime to 2M, M <= 30), (d) for M <= 300.
#  4. Theorem 309: sigma(e(-1/N)) from Cohen's terminating sum against -sqrt2 N e(-N/48 + 1/(24N)) + sigma-hat_J(2 pi i/N),
#     J = 0..6, N up to 4000: N^J |remainder| -> |s_J| (2 pi)^J.
#  5. Corollary 144 (a) and (b): the sum of (-zeta; zeta)_i, and Delta_e computed from Theorem 194 of v187
#     (Delta_e = 4 (-1)^{M+(e-1)/2} P(M-1) A) against the stated expansion; Delta_e against 2N Psi(zeta).
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, zeta, fsum
import sympy as sp, math, sys
res = []
def rep(name, ok, info=''):
    res.append(bool(ok)); print(('ok   ' if ok else 'FAIL ') + name + ('  ' + info if info else '')); sys.stdout.flush()
J = 7
t = sp.symbols('t')
# 1. sigma-hat
s = 0; prod = sp.Integer(1)
for m in range(J + 1):
    s += (-1)**m*prod
    prod = sp.expand(sp.series(prod*(1 - sp.exp(-(m + 1)*t)), t, 0, J + 1).removeO())
sh = [sp.nsimplify(2*sp.series(s, t, 0, J + 1).removeO().coeff(t, j)) for j in range(J)]
claimed = [2, -2, 5, sp.Rational(-55, 3), sp.Rational(1073, 12), sp.Rational(-32671, 60)]
rep('sigma-hat coefficients 2, -2, 5, -55/3, 1073/12, -32671/60', sh[:6] == claimed, str(sh))
# 2. Psi-hat and Lemma P379 (c)
mp.dps = 40
u = sp.symbols('u')
LOGS = sp.series(sp.log(1 + sp.exp(-u)), u, 0, 9).removeO()
LC = [mpf(sp.N(LOGS.coeff(u, m), 50)) for m in range(9)]
def expser(a, K):
    b = [mpf(0)]*K; b[0] = mp.exp(a[0])
    for k in range(1, K):
        b[k] = fsum(m*a[m]*b[k - m] for m in range(1, k + 1))/k
    return b
def hk_coeffs(k, J):
    # a_k(e^{-u}) = (-1)^k exp(-u k(k+1)/2 - sum_{j<=k} log(1 + e^{-j u})), as a power series in u
    a = [-LC[m]*fsum(mpf(j)**m for j in range(1, k + 1)) for m in range(J)]
    if J > 1: a[1] += -mpf(k*(k + 1))/2
    return [(-1)**k*x for x in expser(a, J)]
JJ = 6
psi = [mpf(0)]*JJ
for k in range(0, 400):
    c = hk_coeffs(k, JJ)
    for j in range(JJ): psi[j] += c[j]
    if k > 40 and max(abs(x) for x in c) < mpf(10)**-25: break
L = lambda s_: pi/3 if s_ == 1 else sqrt(3)/2*mpf(6)**(-s_)*(zeta(s_, mpf(1)/6) + zeta(s_, mpf(2)/6) - zeta(s_, mpf(4)/6) - zeta(s_, mpf(5)/6))
rhs = [mpf(0)]*JJ
for m in range(JJ):
    cm = 2/pi*sp.factorial2(2*m - 1)*L(2*m + 1)*(3/(4*pi**2))**m
    for i in range(JJ - m):          # times e^{tau/24}
        rhs[m + i] += cm/(mpf(24)**i*math.factorial(i))
err = max(abs(psi[j] - rhs[j]) for j in range(JJ))
rep('Psi-hat = e^{tau/24} sum (2/pi)(2m-1)!! L_{2m+1} (3 tau/4 pi^2)^m to order %d' % JJ, err < 1e-18,
    'Psi-hat: ' + ', '.join(nstr(x, 8) for x in psi) + '; err %s' % nstr(err, 3))
rep('Psi-hat first coefficients 2/3, 2/27, 1/81, 1/243', abs(psi[0] - mpf(2)/3) + abs(psi[1] - mpf(2)/27) + abs(psi[2] - mpf(1)/81) + abs(psi[3] - mpf(1)/243) < 1e-25)
# 3. Lemma P378
def poch(z, n):
    r = mpc(1)
    for j in range(1, n + 1): r *= 1 - z**j
    return r
ok = True; worst = 0
for M in range(1, 31):
    N = 2*M
    for h in range(1, N):
        if math.gcd(h, N) != 1: continue
        z = exp(2j*pi*mpf(h)/N)
        sig = 1 + fsum((-1)**n*z**(n + 1)*poch(z, n) for n in range(N))
        P = [mpc(1)]
        for i in range(1, M): P.append(P[-1]*(1 + z**i))
        S = fsum((-1)**m*poch(z, m) for m in range(M)); B = fsum((-1)**i*P[i] for i in range(M)); A = fsum(P)
        a = lambda k: (-1)**k*z**(k*(k + 1)/2)/(P[k] if k < M else 0)
        R = fsum(a(k) for k in range(M))
        e = [abs(sig - 2*fsum((-1)**n*poch(z, n) for n in range(N))),
             abs(sig - 2*S - 2*(-1)**M*poch(z, M)*B),
             abs(poch(z, M) - 2*poch(z, M - 1)),
             max([abs(poch(z, M - 1 - k) - poch(z, M - 1)*z**(k*(k + 1)/2)/P[k]) for k in range(M)]),
             abs(sig + 2*A),
             abs(A - (-1)**M*z**(-M*(M + 1)/2)*P[M - 1]*(2*B - R))]
        worst = max(worst, max(e))
rep('Lemma P378 (a), (b), (c), (e) at all primitive roots of order 2M, M <= 30', worst < 1e-25, nstr(worst, 3))
worst = 0
for M in range(1, 301):
    N = 2*M; z = exp(-2j*pi/N)
    worst = max(worst, abs(poch(z, M - 1) - sqrt(M)*exp(2j*pi*(M - 1)/8)))
rep('Lemma P378 (d) for M <= 300', worst < 1e-25, nstr(worst, 3))
# 4. Theorem 309
shn = [mpf(sp.N(x, 60)) for x in sh]
def sigma_root(N):
    z = exp(-2j*pi/mpf(N)); s_ = mpc(1); P = mpc(1)
    for n in range(N):
        s_ += (-1)**n*z**(n + 1)*P; P *= 1 - z**(n + 1)
    return s_
table = {}
for N in [100, 250, 500, 1000, 2000, 4000]:
    mp.dps = int(0.16*N/2.3) + 60
    tau = 2j*pi/mpf(N)
    rem0 = sigma_root(N) + sqrt(2)*N*exp(2j*pi*(-mpf(N)/48 + 1/(24*mpf(N))))
    table[N] = [abs(rem0 - fsum(shn[j]*tau**j for j in range(Jt)))*mpf(N)**Jt for Jt in range(7)]
mp.dps = 30
lim = [abs(shn[j])*(2*pi)**j for j in range(7)]
for Jt in range(7):
    r = table[4000][Jt]/lim[Jt]; r2 = table[2000][Jt]/lim[Jt]
    rep('Thm 309 J = %d: N^J |remainder| / (|s_J| (2 pi)^J) at N = 2000, 4000' % Jt, abs(r - 1) < 0.02 and abs(r - 1) <= abs(r2 - 1) + 1e-6,
        '%s, %s' % (nstr(r2, 7), nstr(r, 7)))
# 5. Corollary 144
for N in [200, 800]:
    mp.dps = int(0.16*N/2.3) + 60
    M = N//2; z = exp(-2j*pi/mpf(N)); tau = 2j*pi/mpf(N)
    P = [mpc(1)]
    for i in range(1, M): P.append(P[-1]*(1 + z**i))
    A = fsum(P); B = fsum((-1)**i*P[i] for i in range(M))
    Jt = 4
    ea = abs(A - (N/sqrt(2)*exp(2j*pi*(-mpf(N)/48 + 1/(24*mpf(N)))) - fsum(shn[j]*tau**j for j in range(Jt))/2))
    w = exp(1j*pi/4)
    eb = 0; ec = 0
    for e in [-1, 1, 3, 5]:
        D = 4*(-1)**(M + (e - 1)//2)*P[M - 1]*A
        pred = (-1)**((e + 1)//2)*(-2*w*mpf(N)**1.5*exp(1j*pi*N/3)*exp(2j*pi/(24*N))
                                   + (-1)**M*sqrt(2*N)*exp(-2j*pi*(M - 1)/8)*fsum(shn[j]*tau**j for j in range(Jt)))
        eb = max(eb, abs(D - pred)/mpf(N)**(0.5 - Jt))
        ec = max(ec, abs(D/((-1)**((e + 1)//2)*2*N*2*B) - 1)*sqrt(N))   # Psi(zeta) = 2B
    mp.dps = 30
    nxt = abs(shn[Jt])*(2*pi)**Jt
    rep('Cor 144 (a) at N = %d (J = 4): N^4 |error| / (|s_4| (2 pi)^4 / 2), the next term' % N, abs(ea*mpf(N)**Jt/(nxt/2) - 1) < 0.05, nstr(ea*mpf(N)**Jt/(nxt/2), 6))
    rep('Cor 144 (b) at N = %d (J = 4), e = -1, 1, 3, 5: |error| / (N^{1/2-J} sqrt2 |s_4| (2 pi)^4), and sqrt(N) |Delta_e/(+-2N Psi) - 1|' % N, abs(eb/(sqrt(2)*nxt) - 1) < 0.05 and ec < 3,
        '%s; %s' % (nstr(eb/(sqrt(2)*nxt), 6), nstr(ec, 4)))
print('all pass' if all(res) else '%d FAIL' % res.count(False))
