# Ancillary program to 'The fifth-order mock theta functions psi_0, psi_1, f_0, f_1 modulo 4'.
# Sections 5 to 7: the class number relation (Theorem 5.1) and the steps of its proof, the parity of H(D - 15y^2)
# (Lemma 6.1), the formula (6.1), and Theorem 2.1 with the steps of its proof.
# Exact rational arithmetic for the class numbers and the congruences; mpmath and sympy for the analytic part
# (the kernel P, the equation of Vigneras, the transformation laws). Python 3 with mpmath and sympy. Run without arguments.
import time
from fractions import Fraction
from math import isqrt, gcd
t0 = time.time(); results = []
pm = lambda n: 1 if n % 2 == 0 else -1
def chk(name, cond, note=''):
    results.append(bool(cond)); print(('PASS  ' if cond else 'FAIL  ') + name + ('   [' + note + ']' if note else ''))
NMAX = 16000
# Hurwitz class numbers: 6H(N) as integers, by reduced forms [a,b,c], b^2 - 4ac = -N
H6 = [0]*(NMAX+1); hprim = [0]*(NMAX+1)
a = 1
while 3*a*a <= NMAX:
    for b in range(-a+1, a+1):
        c = a
        while 4*a*c - b*b <= NMAX:
            if not (a == c and b < 0):
                N = 4*a*c - b*b
                w = 3 if (a == c and b == 0) else (2 if (a == b == c) else 6)
                H6[N] += w
                if gcd(gcd(a, abs(b)), c) == 1: hprim[N] += 1
            c += 1
    a += 1
H = lambda N: Fraction(-1, 12) if N == 0 else (Fraction(H6[N], 6) if N > 0 else Fraction(0))
chk('H(3), H(4), H(7), H(8), H(11), H(12), H(15), H(20), H(23), H(24), H(71)', [H(n) for n in (3, 4, 7, 8, 11, 12, 15, 20, 23, 24, 71)] == [Fraction(1, 3), Fraction(1, 2), 1, 1, 1, Fraction(4, 3), 2, 2, 3, 2, 7])
def FD(D):
    out = []; y = 1
    while 6*y*y < D:
        x2 = 15*y*y - D
        if x2 > 0:
            x = isqrt(x2)
            if x*x == x2 and 0 < x < 3*y: out.append((x, y))
        y += 1
    return out
sg = lambda v: (v > 0) - (v < 0)
def lhs330(D): return sum(pm(y)*H(D - 15*y*y) for y in range(-isqrt(D//15)-1, isqrt(D//15)+2))
def Nplus(D):        # coefficient of N^+ : (1/4) sum (-1)^y (sgn x + sgn(15y-4x)) (x-4y) over 15y^2 - x^2 = D
    tot = Fraction(0)
    Y = 4*isqrt(D) + 8      # for a nonzero weight, 0 < x < 15y/4, so D = 15y^2 - x^2 > (15/16) y^2
    for y in range(-Y, Y+1):
        x2 = 15*y*y - D
        if x2 >= 0:
            x = isqrt(x2)
            if x*x == x2:
                for xx in ({x, -x}):
                    tot += Fraction(pm(y)*(sg(xx) + sg(15*y - 4*xx))*(xx - 4*y), 4)
    return tot
cls = [D for D in range(1, 3000) if D % 4 == 3 and D % 5 in (1, 4)]
chk('Lemma 5.3: coefficient of N^+ = sum over F(D) of (-1)^(y-1)(3y-x), D = 3 (4), 5 not | D, D < 1500', all(Nplus(D) == sum(pm(y-1)*(3*y-x) for x, y in FD(D)) for D in range(3, 1500, 4) if D % 5))
chk('Theorem 5.1: D = 3 (4), D = +-1 (5), D < 3000 (%d values)' % len(cls), all(lhs330(D) == sum(pm(y-1)*(3*y-x) for x, y in FD(D)) for D in cls))
chk('proof of Theorem 5.1, the finite check: a(D) = 0 for the %d values D <= 480 of the class' % len([D for D in cls if D <= 480]), all(lhs330(D) == Nplus(D) for D in cls if D <= 480))
others = [(D, lhs330(D) - Nplus(D)) for D in range(1, 200) if not (D % 4 == 3 and D % 5 in (1, 4))]
print('      F = theta_4(15 tau) H - N^+ outside the class, first nonzero coefficients:', [(D, str(c)) for D, c in others if c != 0][:8], ' a(0) =', lhs330(0) - 0)
# index
idx = 1200
for p in (2, 3, 5): idx = idx*(p+1)//p
chk('[SL_2(Z) : Gamma_0(1200)] = 2880, and 2*481 > 4*2880/12 = 960', idx == 2880 and 2*481 > 960)
# Section 6: parity of H(D - 15 y^2), y odd; the class number formula
okpar = True; cnt = 0
for D in range(11, NMAX, 60):
    for DD in (D, D+48):
        y = 1
        while 15*y*y < DD:
            if DD <= NMAX:
                v = H(DD - 15*y*y); okpar = okpar and v.denominator == 1 and v.numerator % 2 == 0; cnt += 1
            y += 2
chk('Lemma 6.1: H(D - 15y^2) is an even integer for odd y, D = 11, 59 (60), D < %d' % NMAX, okpar, '%d values' % cnt)
def kron(a, n):          # Kronecker symbol (a/n), n > 0
    if n == 1: return 1
    r = 1
    while n % 2 == 0:
        n //= 2
        r *= 0 if a % 2 == 0 else (1 if a % 8 in (1, 7) else -1)
    if r == 0: return 0
    a %= n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5): r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3: r = -r
        a %= n
    return r if n == 1 else 0
def squarefree(m):
    p = 2
    while p*p <= m:
        if m % (p*p) == 0: return False
        p += 1
    return True
okF = True; cntF = 0
for d0 in range(3, 700):
    fund = (d0 % 4 == 3 and squarefree(d0)) or (d0 % 4 == 0 and (d0//4) % 4 in (1, 2) and squarefree(d0//4))
    if not fund: continue
    w = 6 if d0 == 3 else (4 if d0 == 4 else 2)
    f = 1
    while d0*f*f <= NMAX:
        prod = Fraction(2*hprim[d0], w); m = f; p = 2
        while m > 1:
            if m % p == 0:
                a_ = 0
                while m % p == 0: m //= p; a_ += 1
                prod *= 1 + sum(p**(k-1)*(p - kron(-d0, p)) for k in range(1, a_+1))
            p += 1
        okF = okF and prod == H(d0*f*f); cntF += 1
        f += 1
chk('(6.1): H(d_0 f^2) = (2h(-d_0)/w) prod_{q^a || f} (1 + sum_k q^(k-1)(q - (-d_0/q)))', okF, '%d pairs (d_0, f)' % cntF)
# Section 7: the master congruences, n < N
N = 260
def mul(a, b, mod=None):
    c = [0]*N
    for i, x in enumerate(a):
        if x:
            for k in range(N-i):
                if b[k]: c[i+k] += x*b[k]
    return c
def mono(e, c=1):
    a = [0]*N
    if 0 <= e < N: a[e] = c
    return a
one = mono(0)
def poch_m(n):   # (-q;q)_n
    p = one
    for k in range(1, n+1):
        if k >= N: break
        p = mul(p, [1 if i in (0, k) else 0 for i in range(N)])
    return p
psi0 = [0]*N; psi1 = [0]*N; n_ = 0; P = one
while n_*(n_+1)//2 < N:
    t = mul(mono(n_*(n_+1)//2), P); psi1 = [x+y for x, y in zip(psi1, t)]
    t = mul(mono((n_+1)*(n_+2)//2), P); psi0 = [x+y for x, y in zip(psi0, t)]
    n_ += 1
    if n_ < N: P = mul(P, [1 if i in (0, n_) else 0 for i in range(N)])
kap = {0: {1: 1, 4: 1, 26: 1, 29: 1, 11: -1, 14: -1, 16: -1, 19: -1}, 1: {2: 1, 7: 1, 23: 1, 28: 1, 8: -1, 13: -1, 17: -1, 22: -1}}
ok1 = ok2 = oks = True
th4 = [0]*N
for k in range(-20, 21):
    if k*k < N: th4[k*k] += pm(k)
for i, (alpha, delta, psi) in enumerate(((1, -1, psi0), (3, 11, psi1))):
    thpsi = mul(th4, psi)
    for n_ in range(0, N):
        D = 60*n_ + delta
        if D <= 0: continue
        F = FD(D)
        A = sum(1 for x, y in F if kap[i][x % 30] == 1); B = len(F) - A
        Hn = H(D); assert Hn.denominator == 1
        ok1 = ok1 and (psi[n_] - int(Hn) - 2*(A if i == 0 else B)) % 4 == 0
        MM = A - B
        ok2 = ok2 and ((psi[n_] - MM - int(Hn) - len(F)) % 4 == 0 if i == 0 else (psi[n_] + MM - int(Hn) - len(F)) % 4 == 0)
        # termwise: sigma_1 = (-1)^s eps_X, sigma_2 = (-1)^(y-1)(3y-x) mod 4, and the coefficient of theta_4 psi
        tot = 0
        for x, y in F:
            Xt, Yt = 5*y - x, 3*y - x
            eX = 1 if Xt % 10 == alpha else -1; assert (eX*Xt) % 10 == alpha
            eY = 1 if Yt % 6 == 1 else -1; assert (eY*Yt) % 6 == 1
            s = (eY*Yt - 1)//6
            s1 = pm(s)*eX; tot += s1
            oks = oks and (s1 - pm(y-1)*Yt - (1 - pm((alpha+1)//2)*kap[i][x % 30])) % 4 == 0
        oks = oks and tot == thpsi[n_]
        oks = oks and (sum(pm(k)*H(D - 60*k*k) for k in range(-isqrt(D//60)-1, isqrt(D//60)+2)) - sum(pm(y-1)*(3*y-x) for x, y in F)) % 4 == 0
chk('Theorem 2.1, first form: c(psi_0;n) = H + 2A, c(psi_1;n) = H + 2B (mod 4), n < %d' % N, ok1)
chk('Theorem 2.1, second form', ok2)
chk('Section 7, the steps of the proof: coefficient of theta_4 psi as a sum over F(D); sigma_1 - sigma_2 = 1 -+ kappa (mod 4); the sum over 60k^2 (mod 4)', oks)
from mpmath import mp as _mp, mpf as _mpf, sqrt as _sqrt
_mp.dps = 120
okorb = True
for D in (11, 59, 71, 119, 131, 179, 239, 1019):
    for x0, y0 in FD(D):
        tot = _mpf(0); r15 = _sqrt(15)
        xs, ys = x0, y0
        for n_ in range(0, 40):
            tot += pm(ys)*(r15*ys - abs(xs)); xs, ys = 4*xs + 15*ys, xs + 4*ys
        xs, ys = 4*x0 - 15*y0, -x0 + 4*y0
        for n_ in range(1, 40):
            tot += pm(ys)*(r15*ys - abs(xs)); xs, ys = 4*xs - 15*ys, -xs + 4*ys
        okorb = okorb and abs(tot - pm(y0)*(3*y0 - x0)) < _mpf(10)**(-30)
chk('Remark 5.7 (b): the sum of (-1)^y (sqrt15 y - |x|) over the orbit of the unit is (-1)^(y_0)(3y_0 - x_0)', okorb)
print('exact part: %.0f s' % (time.time()-t0))

# ---------- analytic part ----------
from mpmath import mp, mpf, mpc, exp, pi, sqrt, erf, erfc, quad, inf
mp.dps = 25
E = lambda z: erf(sqrt(pi)*z)
beta = lambda t: quad(lambda w: w**(-mpf(3)/2)*exp(-t*w), [1, 2, 5, 20, inf])
e1 = 0
for x, v in ((1, mpf('0.3')), (2, mpf('0.11')), (3, mpf('0.02'))):
    t = 4*pi*x*x*v
    e1 = max(e1, abs(beta(t)/(16*pi*sqrt(v)) - (mpf(x)/4*(E(2*x*sqrt(v)) - 1) + exp(-4*pi*x*x*v)/(8*pi*sqrt(v)))))
chk('beta(4 pi x^2 v)/(16 pi sqrt v) = (x/4)(E(2x sqrt v) - 1) + e^(-4 pi x^2 v)/(8 pi sqrt v)', e1 < mpf(10)**(-18), mp.nstr(e1, 3))
import sympy as sp
x, y = sp.symbols('x y', real=True)
Es = lambda z: sp.erf(sp.sqrt(sp.pi)*z)
Pk = sp.Rational(1, 4)*(x - 4*y)*(Es(2*x) + Es(30*y - 8*x)) + sp.exp(-4*sp.pi*x**2)/(8*sp.pi)
vig = lambda p: sp.simplify(x*sp.diff(p, x) + y*sp.diff(p, y) - p - (sp.diff(p, y, 2)/30 - sp.diff(p, x, 2)/2)/(4*sp.pi))
chk("Vigneras's equation (E - 1)P = (Delta/4 pi)P for the kernel P (sympy, exact)", vig(Pk) == 0)
chk('... and it fails without the Gaussian term', vig(Pk - sp.exp(-4*sp.pi*x**2)/(8*sp.pi)) != 0, str(vig(Pk - sp.exp(-4*sp.pi*x**2)/(8*sp.pi))))
def bracket(xx, yy, rv):       # E(2x rv) + E((30y-8x) rv), computed without cancellation
    a_ = 2*xx*rv; b_ = (30*yy - 8*xx)*rv
    if a_ >= 0 and b_ <= 0: return -erfc(sqrt(pi)*a_) + erfc(-sqrt(pi)*b_)
    if a_ <= 0 and b_ >= 0: return erfc(-sqrt(pi)*a_) - erfc(sqrt(pi)*b_)
    return E(a_) + E(b_)
def Nhat(tau, X, Y):
    v = tau.imag; rv = sqrt(v); tot = mpc(0)
    for yy in range(-Y, Y+1):
        for xx in range(-X, X+1):
            Q = 15*yy*yy - xx*xx
            if Q*v > 12 or (Q < 0 and min(2*xx*xx + 30*yy*yy, 62*xx*xx - 480*xx*yy + 930*yy*yy)*v > 18): continue
            term = mpf(xx - 4*yy)/4*bracket(xx, yy, rv) + exp(-4*pi*xx*xx*v)/(8*pi*rv)
            tot += pm(yy)*term*exp(2j*pi*tau*Q)
    return tot
def Ghat(tau, nmax):
    v = tau.imag; q = exp(2j*pi*tau)
    hol = sum(H(n)*q**n for n in range(0, nmax) if H6[n] or n == 0) if False else mpc(0)
    hol = -mpf(1)/12
    for n in range(1, nmax):
        if H6[n]: hol += mpf(H6[n])/6*q**n
    non = mpc(0)
    for xx in range(-400, 401):
        t = 4*pi*xx*xx*v
        if t > 60: continue
        b = 2*exp(-t) - 2*sqrt(pi*t)*erfc(sqrt(t))
        non += b*exp(-2j*pi*tau*xx*xx)
    Hh = hol + non/(16*pi*sqrt(v))
    th = sum(pm(k)*exp(2j*pi*tau*15*k*k) for k in range(-60, 61))
    return th*Hh, th*hol
chi60 = lambda d: {1: 1, 7: 1, 11: 1, 17: 1, 43: 1, 49: 1, 53: 1, 59: 1}.get(d % 60, -1)
for (a_, b_, c_, d_), t in (((37, 2, 240, 13), mpf('1.3')), ((379, 15, 480, 19), mpf('0.8')), ((343, 5, 480, 7), mpf('1.1'))):
    assert a_*d_ - b_*c_ == 1
    tau = mpc(-mpf(d_)/c_ + mpf('0.0003'), t/c_); gt = (a_*tau + b_)/(c_*tau + d_); fac = chi60(d_)*(c_*tau + d_)**2
    t1 = time.time()
    n1, n2 = Nhat(tau, 420, 110), Nhat(gt, 420, 110)
    g1, h1 = Ghat(tau, 9000); g2, h2 = Ghat(gt, 9000)
    eN = abs(n2 - fac*n1)/abs(n1); eG = abs(g2 - fac*g1)/abs(g1)
    F1 = g1 - n1; F2 = g2 - n2
    chk('Proposition 5.4 and Lemma 5.2, gamma = (%d %d; %d %d), chi_60(d) = %+d: N^(gamma tau) = chi (c tau + d)^2 N^(tau); the same for theta_4(15 tau) H^(tau)' % (a_, b_, c_, d_, chi60(d_)), eN < mpf(10)**(-12) and eG < mpf(10)**(-12),
        'relative errors %s, %s; Im tau = %s, Im gamma tau = %s; %.0f s' % (mp.nstr(eN, 3), mp.nstr(eG, 3), mp.nstr(tau.imag, 3), mp.nstr(gt.imag, 3), time.time()-t1))
print('\n%d checks, %d passed, %d failed; %.0f s' % (len(results), sum(results), len(results)-sum(results), time.time()-t0))
