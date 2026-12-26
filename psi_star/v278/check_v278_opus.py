# Independent check of addendum v278 (Claude Opus 5.5, 26 Dec 2026). Own code; nothing imported from verify_odd_k_hk.py.
#  1. Lemma P380 (1): the block multipliers term_{n+k} = 2 z^k term_n and u_{n+h} = -2 T^h u_n, for h = 1..8, k odd;
#     (2) the radial limits at Im a = 0.6 against S/(1 - 2z^k) and W~/(1 - 2z^k).
#  2. Theorem 311 (2): the growth of S_{h,k}/W~_[h](T_0) against Vol(z)/(2 pi h), Vol(z) = -Im xi_ker(a) computed from
#     the saddle w + log(1 + e^w) + 2 pi i a = 0 (own code), from the slope in k of log|S/W~| - (1/2) log(k/h).
#  3. Corollary 145: the factorisation at h = 3; the cancellation locus by brute force over a = u/v, v <= 60 (which
#     rationals have T_0 = p_0^2 for some odd k, 3 not dividing k); S_{3,k} -> 3/(1 - 2z) along 5 | k at a = 7/10, with the
#     first two c_m of v33.
#  4. Theorem 312 / Corollary 146: N~_2, M~_2, N~_4, M~_4 by numerical norms of resultants (rounded); the F_q gcd
#     criterion of Theorem 312 (1) with my own coefficients for every h <= 2000 (python-flint nmod_poly), and that h = 3
#     fails it for all primes q tried.
from mpmath import mp, mpf, mpc, exp, log, pi, sqrt, findroot, polylog, im, re, nstr, polyroots, fprod
import math, sys
res = []
def rep(name, ok, info=''):
    res.append(bool(ok)); print(('ok   ' if ok else 'FAIL ') + name + ('  ' + info if info else '')); sys.stdout.flush()
I1 = mpc(0, 1); mp.dps = 40
def S_hk(a, h, k, N=None):
    z = exp(2*pi*I1*a); q0 = exp(2*pi*I1*mpf(h)/k); s = mpc(0); P = mpc(1)
    N = k if N is None else N
    out = []
    for n in range(N):
        tn = z**n*q0**(n*(n + 1)/2)*P; out.append(tn); s += tn
        P *= 1 + q0**(n + 1)
    return s, out
def W_h(T, p, h, N=None):
    s = mpc(0); P = mpc(1); out = []
    for n in range(h if N is None else N):
        un = (-T)**n*p**(n*(n + 1))*P; out.append(un); s += un
        P *= 1 - p**(2*n + 1)
    return s, out
# 1. P380
ok1 = True; worst = 0
for h in range(1, 9):
    for k in [1, 3, 5, 7, 9, 11, 13]:
        if math.gcd(h, k) != 1: continue
        a = mpf('0.37') + mpf('0.21')*I1; z = exp(2*pi*I1*a)
        _, tq = S_hk(a, h, k, N=3*k)
        e1 = max(abs(tq[n + k] - 2*z**k*tq[n]) for n in range(2*k))
        p0 = exp(-pi*I1*k/mpf(h)); T = mpc('0.3', '-0.8')
        _, tu = W_h(T, p0, h, N=3*h)
        e2 = max(abs(tu[n + h] + 2*T**h*tu[n]) for n in range(2*h))
        T0 = exp(pi*I1*(2*a - 1)*k/h)
        e3 = abs(-2*T0**h - 2*z**k) + abs(-2*(p0**2*T0)**h - 2*z**k)
        worst = max(worst, e1, e2, e3)
rep('P380 (1) block multipliers, h <= 8, k <= 13 odd coprime', worst < 1e-25, nstr(worst, 3))
worst = 0
for (h, k) in [(2, 5), (3, 7), (4, 5), (6, 7)]:
    a = mpf('0.3') + mpf('0.6')*I1; z = exp(2*pi*I1*a)
    S, _ = S_hk(a, h, k)
    eps = mpf(10)**-7; x = mpf(h)/k + I1*eps; q = exp(2*pi*I1*x)
    Fv = mpc(0); P = mpc(1); n = 0
    while True:
        tn = z**n*q**(n*(n + 1)/2)*P; Fv += tn
        if n > 50 and abs(tn) < mpf(10)**-30: break
        n += 1; P *= 1 + q**n
    p0 = exp(-pi*I1*k/mpf(h)); T0 = exp(pi*I1*(2*a - 1)*k/h)
    p = exp(-pi*I1/x); T = exp(pi*I1*(2*a - 1)/x)
    Wv = mpc(0); P = mpc(1)
    for n in range(400):
        Wv += (-T)**n*p**(n*(n + 1))*P; P *= 1 - p**(2*n + 1)
    Wt, _ = W_h(T0, p0, h)
    e = max(abs(Fv - S/(1 - 2*z**k)), abs(Wv - Wt/(1 - 2*z**k)))
    worst = max(worst, e)
rep('P380 (2) radial limits at Im a = 0.6, eps = 1e-7 (h, k) = (2,5), (3,7), (4,5), (6,7)', worst < 1e-5, nstr(worst, 3))
# 2. Theorem 311: growth
def Vol(a):
    w = -log((1 + sqrt(5))/2)
    for i in range(1, 201):
        w = findroot(lambda w: w + log(1 + exp(w)) + 2j*pi*a*i/200, w)
    xi = -(-w**2/2 + polylog(2, -exp(w)) - 2j*pi*a*w + pi**2/12)
    return -im(xi)
mp.dps = 60
for a in [mpf('0.3'), mpf('0.62')]:
    V = Vol(a)
    for h in [1, 2, 3, 4, 5, 6]:
        ks = [k for k in range(301, 340, 2) if math.gcd(h, k) == 1][:1] + [k for k in range(601, 640, 2) if math.gcd(h, k) == 1][:1]
        L = []
        for k in ks:
            S, _ = S_hk(a, h, k); p0 = exp(-pi*I1*k/mpf(h)); T0 = exp(pi*I1*(2*a - 1)*k/h)
            Wt, _ = W_h(T0, p0, h)
            L.append(log(abs(S/Wt)) - log(mpf(k)/h)/2)
        slope = (L[1] - L[0])/(ks[1] - ks[0]); target = V/(2*pi*h)
        rep('Thm 311 slope a = %s, h = %d (k = %d, %d)' % (nstr(a, 3), h, ks[0], ks[1]), abs(slope/target - 1) < 2e-3,
            'slope/(Vol/2 pi h) = %s' % nstr(slope/target, 8))
mp.dps = 40
# 3. Corollary 145
okf = True
for k in [1, 5, 7, 11, 13, 25]:
    p0 = exp(-pi*I1*k/mpf(3))
    for T in [mpc('0.3', '0.4'), mpc('-1.2', '0.5'), mpc(2, -1)]:
        Wt, _ = W_h(T, p0, 3)
        okf &= abs(Wt - (1 - p0**-2*T)*(1 - 2*p0*T)) < 1e-30 and abs(Wt - (1 - p0*T + 2*T**2/p0)) < 1e-30
rep('Cor 145 (1) factorisation of W~_[3]', okf)
from fractions import Fraction
found = []
for v in range(2, 61):
    for u in range(1, v):
        if math.gcd(u, v) != 1: continue
        a = Fraction(u, v)
        hits = [k for k in range(1, 6*v*v + 1, 2) if k % 3 and ((2*a + 1)*k) % 6 == 0]
        if hits: found.append((u, v, min(hits)))
rule = [(u, v) for v in range(2, 61) for u in range(1, v) if math.gcd(u, v) == 1 and v % 2 == 0
        and (v//2) % 2 == 1 and (v//2) % 3 and (u + v//2) % 3 == 0]
rep('Cor 145 (2) the locus rule = brute force for v <= 60', sorted((u, v) for u, v, _ in found) == sorted(rule),
    'first: ' + ', '.join('%d/%d' % (u, v) for u, v, _ in sorted(found, key=lambda t: t[1]/1000 + t[0]/1e6)[:6]))
rep('Cor 145 (2) a = 1/14 is NOT in the locus (stated as an example in item 4 of section 0)', (1, 14) not in rule,
    'the m_0 = 7 members are 5/14 and 11/14')
# S_{3,k} at a = 7/10 along 5 | k
a = mpf(7)/10; z = exp(2*pi*I1*a)
c0 = 1/(1 - 2*z); c1 = None
# c_1 from the recursion of L Y = 1: (1 - 2z) y_1 = z * sum_j ((-1)^j + (-2)^j)/j! (D + 1)^j y_0, j = 1: (-3)(D + 1) y_0
y0 = lambda zz: 1/(1 - 2*zz)
Dy0 = 2*z/(1 - 2*z)**2
c1 = z*(-3)*(Dy0 + c0)/(1 - 2*z)
out = []
for k in [115, 235, 475, 955]:
    S, _ = S_hk(a, 3, k); t = -6*pi*I1/k
    out.append((k, abs(S/3 - c0)/abs(c1*t), abs(S/3 - c0 - c1*t)))
ok = all(abs(r - 1) < 0.15 for _, r, _ in out[1:]) and out[-1][2] < out[0][2]/30
rep('Cor 145 (2) S_{3,k}/3 - 1/(1-2z) ~ c_1 t along 5 | k, a = 7/10', ok,
    '; '.join('k=%d: ratio %s, |S/3 - c0 - c1 t| %s' % (k, nstr(r, 5), nstr(e, 3)) for k, r, e in out))
S, _ = S_hk(a, 3, 323)
rep('Cor 145: k = 323 (5 does not divide k) grows', abs(S) > 1e6, nstr(abs(S), 4))
# 4. Theorem 312 / Corollary 146
def coeffs_num(h, rho):
    c = []; P = mpc(1)
    for n in range(h):
        c.append((-1)**n*rho**(n*(n + 1))*P); P *= 1 - rho**(2*n + 1)
    return c   # W~_[h](T) = sum c_n T^n
def res_monicB(A, Broots, degA):
    # Res(A, B) with B monic of degree m: (-1)^{deg A * m} prod_j A(beta_j)
    m = len(Broots)
    Av = lambda x: sum(A[i]*x**i for i in range(len(A)))
    return (-1)**(degA*m)*fprod([Av(b) for b in Broots])
def norms(r):
    N = mpc(1); M = mpc(1)
    for j in range(1, 2*r, 2):
        if math.gcd(j, 2*r) != 1: continue
        rho = exp(pi*I1*j/r)
        A = coeffs_num(r, rho); Ab = coeffs_num(r, 1/rho)
        B = list(reversed(Ab))     # T^{r-1} W~(1/T; rho^{-1}): monic (constant term of W~ is 1)
        Broots = polyroots(list(reversed(B)), maxsteps=200, extraprec=200) if r > 1 else []
        N *= res_monicB(A, Broots, r - 1)
        Mroots = [(-2)**(mpf(1)/r)*exp(2*pi*I1*i/r) for i in range(r)]   # roots of T^r + 2
        M *= res_monicB(A, Mroots, r - 1)
    return N, M
mp.dps = 60
for r, (Nexp, Mexp) in [(2, (1, 17)), (4, (17**2*41**2, 3**4*73*89*3217))]:
    N, M = norms(r)
    rep('Cor 146 (4): N~_%d = %d, M~_%d = %d' % (r, Nexp, r, Mexp), abs(abs(N) - Nexp) < 1e-20 and abs(abs(M) - Mexp) < 1e-20,
        '|N| = %s, |M| = %s' % (nstr(abs(N), 15), nstr(abs(M), 15)))
import flint
def primes_1mod(m, count):
    out = []; q = m + 1
    while len(out) < count:
        if flint.fmpz(q).is_prime(): out.append(q)
        q += m
    return out
def has_order(r, n, q):
    if pow(r, n, q) != 1: return False
    for pr in flint.fmpz(n).factor():
        if pow(r, n//int(pr[0]), q) == 1: return False
    return True
def prim_root_2h(q, h):
    # an element of exact order 2h in F_q^* (q = 1 mod 2h)
    for x in range(2, q):
        r = pow(x, (q - 1)//(2*h), q)
        if has_order(r, 2*h, q): return r
def cert(h, q):
    r = prim_root_2h(q, h)
    rinv = pow(r, q - 2, q)
    def co(rho):
        c = []; P = 1
        for n in range(h):
            c.append(((-1)**n*pow(rho, n*(n + 1), q)*P) % q); P = P*(1 - pow(rho, 2*n + 1, q)) % q
        return c
    A = flint.nmod_poly(co(r), q); Bc = co(rinv); B = flint.nmod_poly(list(reversed(Bc)), q)
    return A.gcd(B).degree() == 0
fails = []; extra = {}
for h in range(1, 2001):
    if h == 3: continue
    okh = False
    for i, q in enumerate(primes_1mod(2*h, 4)):
        if cert(h, q): okh = True; extra[h] = i; break
    if not okh: fails.append(h)
rep('Cor 146 (5): F_q gcd certificate for every h <= 2000, h != 3 (first four primes q = 1 mod 2h)', not fails,
    'failures %s; needed a later prime: %s' % (fails[:10], {h: i for h, i in extra.items() if i > 0}))
h3 = [cert(3, q) for q in primes_1mod(6, 30)]
rep('h = 3 fails the certificate at the first 30 primes q = 1 mod 6 (it has the zero T = p_0^2)', not any(h3))
print('all pass' if all(res) else '%d FAIL' % res.count(False))
