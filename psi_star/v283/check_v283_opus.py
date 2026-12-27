# Independent check of addendum v283 (Claude Opus 5.5, 27 Dec 2026). Own code, nothing imported from verify_mordell_direct.py.
import sys, math
from fractions import Fraction as Fr
res = []
def rep(name, ok, info=''):
    res.append(bool(ok)); print(('ok   ' if ok else 'FAIL ') + name + ('  ' + info if info else '')); sys.stdout.flush()
N = 240
def z(): return [0]*(N + 1)
def mono(e, c=1):
    a = z()
    if 0 <= e <= N: a[e] = c
    return a
def add(*xs):
    out = z()
    for x in xs:
        for i in range(N + 1): out[i] += x[i]
    return out
def sc(a, c): return [c*v for v in a]
def mul(a, b):
    out = z()
    for i, ai in enumerate(a):
        if ai:
            for j in range(N + 1 - i):
                if b[j]: out[i + j] += ai*b[j]
    return out
def inv(a):
    out = z(); out[0] = a[0]
    for n in range(1, N + 1): out[n] = -a[0]*sum(a[k]*out[n - k] for k in range(1, n + 1) if a[k])
    return out
def one_minus(c, e):
    a = mono(0)
    if e <= N: a[e] -= c
    return a
def poch(c, e, step, n):
    out = mono(0)
    for k in range(n):
        if e + k*step > N: break
        out = mul(out, one_minus(c, e + k*step))
    return out
def pinf(c, e, step): return poch(c, e, step, N//step + 2)
def eq(a, b): return all(a[i] == b[i] for i in range(N + 1))
def neg(a): return [v*(-1)**i for i, v in enumerate(a)]
# phi_0(q) = sum q^{n^2}(-q;q^2)_n, phi_1(q) = sum q^{(n+1)^2}(-q;q^2)_n; psi(q) = sum q^{k(k+1)/2}
phi0 = z(); phi1 = z(); n = 0
while n*n <= N:
    phi0 = add(phi0, mul(mono(n*n), poch(-1, 1, 2, n)))
    if (n + 1)**2 <= N: phi1 = add(phi1, mul(mono((n + 1)**2), poch(-1, 1, 2, n)))
    n += 1
psi = z()
for k in range(40):
    if k*(k + 1)//2 <= N: psi[k*(k + 1)//2] += 1
pre = mul(pinf(-1, 1, 2), inv(pinf(1, 2, 2)))
def dsum(f):
    out = z()
    for n in range(0, 12):
        for j in range(-n, n + 1):
            for (e, c) in f(n, j):
                if 0 <= e <= N: out[e] += c
    return out
s64 = dsum(lambda n, j: [(5*n*n + 2*n - 3*j*j - j, (-1)**(j % 2)), (5*n*n + 8*n + 3 - 3*j*j - j, -(-1)**(j % 2))])
s68c = dsum(lambda n, j: [(5*n*n + 4*n + 1 - 3*j*j - j, (-1)**(j % 2)), (5*n*n + 6*n + 2 - 3*j*j - j, -(-1)**(j % 2))])
s68p = dsum(lambda n, j: [(5*n*n + 4*n - 3*j*j - j, (-1)**(j % 2)), (5*n*n + 6*n + 1 - 3*j*j - j, (-1)**(j % 2))])
rep('Lemma P395 (1): Andrews (6.4) for phi_0(q) and the corrected (6.8) for phi_1(q) (factor q, 1 - q^{2n+1}), exact to q^240', eq(phi0, mul(pre, s64)) and eq(phi1, mul(pre, s68c)))
rep('the form of (6.8) quoted in docs/errata.md item 23 (no factor q, 1 + q^{2n+1}) is false as an identity (exact series)', not eq(phi1, mul(pre, s68p)))
lhs0 = mul(psi, neg(phi0)); lhs1 = mul(psi, neg(phi1))
d0 = dsum(lambda n, j: [(5*n*n + 2*n - 3*j*j - j, (-1)**((n + j) % 2)), (5*n*n + 8*n + 3 - 3*j*j - j, (-1)**((n + j) % 2))])
d1 = dsum(lambda n, j: [(5*n*n + 4*n + 1 - 3*j*j - j, (-1)**((n + j + 1) % 2)), (5*n*n + 6*n + 2 - 3*j*j - j, (-1)**((n + j + 1) % 2))])
rep('Lemma P395 (1): psi(q) phi_0(-q) and psi(q) phi_1(-q) as the stated double sums (exact)', eq(lhs0, d0) and eq(lhs1, d1))
# ======== b_{j,m}, K_j and the asymptotics
from mpmath import mp, mpf, mpc, exp as mexp, log as mlog, pi as mpi, sqrt as msqrt, sin as msin, cos as mcos, cosh as mcosh, quad, inf, taylor, bernpoly, factorial, nsum
mp.dps = 40
def chi(j, a):
    a %= 60
    if j == 0: return 1 if a in (1, 11, 19, 29) else (-1 if a in (31, 41, 49, 59) else 0)
    return 1 if a in (7, 13, 17, 23) else (-1 if a in (37, 43, 47, 53) else 0)
def b(j, m): return -mpf(30)**m/(factorial(m)*(2*m + 1))*sum(chi(j, a)*bernpoly(2*m + 1, mpf(a)/60) for a in range(1, 60))
K = [lambda v: 2*mcosh(mpf(9)/10*v)/(2*mcosh(v) - 1), lambda v: 2*mcosh(mpf(3)/10*v)/(2*mcosh(v) - 1)]
ok = True
for j in (0, 1):
    tc = taylor(K[j], 0, 16)
    for m in range(8):
        ok &= abs(tc[2*m]*factorial(2*m)/factorial(m)*(mpf(5)/3)**m - 2**m*b(j, m)) < mpf(10)**-30
    ok &= all(abs(tc[2*m + 1]) < mpf(10)**-30 for m in range(7))
    v = mpf('0.37')
    ok &= abs(K[j](v) - sum(chi(j, a)*mexp(-a*v/10) for a in range(1, 60))/(1 - mexp(-6*v))) < mpf(10)**-35
rep('Lemma P396 (2): K_j^{(2m)}(0)/m! (5/3)^m = 2^m b_{j,m} for m <= 7 (mpmath Taylor), K_j even, and K_j(v) = sum chi_j(a) e^{-av/10}/(1 - e^{-6v})', ok,
    'b_0 = %s; b_1 = %s' % ([mp.nstr(b(0, m), 6) for m in range(4)], [mp.nstr(b(1, m), 6) for m in range(4)]))
def phin(j, q, K_=4000):
    s = mpc(0); pc = mpc(1)
    for n in range(K_):
        term = q**(n*n)*pc if j == 0 else q**((n + 1)**2)*pc
        s += term
        if n > 10 and abs(term) < mpf(10)**-38: break
        pc *= (1 + q**(2*n + 1))
    return s
ok = True; info = []
for j in (0, 1):
    for s_ in (mpf('0.08'), mpf('0.04')):
        val = 2*mexp(s_/120)*phin(0, -mexp(-s_)) if j == 0 else -2*mexp(49*s_/120)*phin(1, -mexp(-s_))
        ser = sum(b(j, m)*s_**m for m in range(6))
        e = abs(val - ser); info.append('%.1e' % float(e))
        ok &= e < 50*abs(b(j, 6))*s_**6
rep('Lemma P395 (2): 2e^{s/120} phi_0(-e^{-s}) and -2e^{49s/120} phi_1(-e^{-s}) against sum_{m<6} b_{j,m} s^m (error of size b_{j,6} s^6)', ok, ' '.join(info))
# ======== B_j(t): the Gaussian form and its rotation; the phi/psi representation of Lemma P398 (2), the involution
def Bj(j, t):
    th = mp.arg(t); e = mexp(1j*th/2)
    return msqrt(mpf(3)/(5*mpi*abs(t)))*quad(lambda u: mexp(-3*u*u/(20*abs(t)))*K[j](e*u), [0, 1, 3, inf])
def Bj_plain(j, t):
    return msqrt(3/(5*mpi*t))*quad(lambda v: mexp(-3*v*v/(20*t))*K[j](v), [0, 1, 3, inf])
ok = True
for t in (mpf('0.7'), mpc('0.5', '0.3'), mpc('0.4', '-0.35')):
    ok &= abs(Bj(0, t) - Bj_plain(0, t)) < mpf(10)**-25 and abs(Bj(1, t) - Bj_plain(1, t)) < mpf(10)**-25
rep('Lemma P396 (1): the rotated integral v = e^{i theta/2}u agrees with the plain Gaussian form on Re t > 0 (three points)', ok)
s1, s2 = msin(mpi/5), msin(2*mpi/5)
def psi0(q): return nsum(lambda n: q**((n + 1)*(n + 2)/2)*_pqp(-q, q, int(n)), [0, inf])
def _pqp(a, q, n):
    r = mpc(1)
    for k in range(n): r *= 1 - a*q**k
    return r
def psi0f(q, K_=400):
    s = mpc(0); pc = mpc(1)
    for n in range(K_):
        s += q**((n + 1)*(n + 2)//2)*pc; pc *= (1 + q**(n + 1))
        if abs(q)**((n + 1)*(n + 2)//2) < mpf(10)**-40: break
    return s
def psi1f(q, K_=400):
    s = mpc(0); pc = mpc(1)
    for n in range(K_):
        s += q**(n*(n + 1)//2)*pc; pc *= (1 + q**(n + 1))
        if abs(q)**(n*(n + 1)//2) < mpf(10)**-40 and n > 3: break
    return s
def M_rep(t):
    qp = mexp(-mpi**2/t)
    lq = -mpi**2/t                                     # log q'
    m0 = 2*mexp(t/60)*phin(0, -mexp(-2*t)) - 2*msqrt(mpi/t)*2/msqrt(5)*(s1*mexp(-lq/60)*psi0f(qp) + s2*mexp(11*lq/60)*psi1f(qp))
    m1 = -2*mexp(49*t/60)*phin(1, -mexp(-2*t)) - 2*msqrt(mpi/t)*2/msqrt(5)*(s2*mexp(-lq/60)*psi0f(qp) - s1*mexp(11*lq/60)*psi1f(qp))
    return m0, m1
worst = 0
for t in (mpf('0.6'), mpf('1.3'), mpc('0.9', '0.5'), mpc('0.5', '-0.4')):
    m0, m1 = M_rep(t)
    worst = max(worst, float(abs(m0 - Bj(0, t))), float(abs(m1 - Bj(1, t))))
rep('Lemma P398 (2) with Theorem 326: the phi/psi representation of M_0, M_1 equals the Mordell integrals B_0, B_1 (four t with Re t > 0, one real pair)', worst < 1e-25, 'max difference %.1e' % worst)
A1 = [[2/msqrt(5)*s1, 2/msqrt(5)*s2], [2/msqrt(5)*s2, -2/msqrt(5)*s1]]
worst = 0
for t in (mpf('0.8'), mpc('1.1', '0.6')):
    v = [Bj(0, t), Bj(1, t)]; w = [Bj(0, mpi**2/t), Bj(1, mpi**2/t)]
    for i in range(2): worst = max(worst, float(abs(v[i] - msqrt(mpi/t)*(A1[i][0]*w[0] + A1[i][1]*w[1]))))
rep('Lemma P398 (1): the involution M(t) = sqrt(pi/t) A_1 M(pi^2/t), with A_1^2 = I and s_1^2 + s_2^2 = 5/4', worst < 1e-25 and abs(s1**2 + s2**2 - mpf(5)/4) < 1e-35, 'max difference %.1e' % worst)
# ======== Theorem 326 / Corollary 152 (2): the residue (termwise) series of M_0, M_1 equal sum 2^m b_{j,m} t^m
KK = 9
def ps_mul(a, c): return [sum(a[i]*c[k - i] for i in range(k + 1)) for k in range(KK)]
def ps_exp(c0):  # e^{c0 t}
    return [mpf(c0)**k/factorial(k) for k in range(KK)]
def ps_inv(a):
    out = [1/a[0]] + [mpf(0)]*(KK - 1)
    for k in range(1, KK): out[k] = -sum(a[i]*out[k - i] for i in range(1, k + 1))/a[0]
    return out
def termwise(shift):   # sum_n e^{-t(n^2 + shift n)}/prod_{j<=n}(1 + e^{-jt}) as a power series in t
    tot = [mpf(0)]*KK; den = [mpf(1)] + [mpf(0)]*(KK - 1)
    for n in range(0, 700):
        term = ps_mul(ps_exp(-(n*n + shift*n)), ps_inv(den))
        tot = [tot[k] + term[k] for k in range(KK)]
        if n > 30 and max(abs(x) for x in term) < mpf(10)**-35: break
        f = [mpf(1) + 1 if k == 0 else (-(n + 1))**k/factorial(k) for k in range(KK)]   # 1 + e^{-(n+1)t}
        den = ps_mul(den, f)
    return tot
T0 = ps_mul(ps_exp(mpf(1)/60), termwise(0))            # -2e^{-29t/60} sum(-tau_n^{(0)}) = e^{t/60} sum q^{n^2}/(-q;q)_n termwise
T1 = [x*(-mpf(1)/2) for x in termwise(1)]              # F(1; t) = sum(-tau_n), tau_n = q^{n^2+n}/(2(-q;q)_n)
M1s = ps_mul([x*(-2) for x in ps_exp(-mpf(11)/60)], T1)
ok0 = all(abs(T0[m] - 2**m*b(0, m)) < mpf(10)**-25*(1 + abs(b(0, m))*2**m) for m in range(KK))
ok1 = all(abs(M1s[m] - 2**m*b(1, m)) < mpf(10)**-25*(1 + abs(b(1, m))*2**m) for m in range(KK))
okc = all(abs(T1[k] - c) < mpf(10)**-25 for k, c in enumerate([-1, 3, -mpf(57)/2, mpf(873)/2]))
rep('Theorem 326 / Corollary 152 (2): the residue series of M_0 (e^{t/60} sum q^{n^2}/(-q;q)_n termwise) and of M_1 (-2e^{-11t/60} F(1; t)) equal sum 2^m b_{j,m} t^m to t^8; F(1; t) = -1 + 3t - 57/2 t^2 + 873/2 t^3',
    ok0 and ok1 and okc, 'F(1;t): %s' % [mp.nstr(x, 8) for x in T1[:5]])
# ======== Corollary 152 (1): the chi_0, chi_1 laws with the Mordell integrals (3/2) B_j
def chi0(q, K_=400):
    s = mpc(0)
    for n in range(K_):
        d = mpc(1)
        for k in range(n): d *= 1 - q**(n + 1 + k)
        s += q**n/d
        if abs(q)**n < mpf(10)**-38: break
    return s
def chi1(q, K_=400):
    s = mpc(0)
    for n in range(K_):
        d = mpc(1)
        for k in range(n + 1): d *= 1 - q**(n + 1 + k)
        s += q**n/d
        if abs(q)**n < mpf(10)**-38: break
    return s
worst = 0
for t in (mpf('1.0'), mpc('1.4', '0.5')):
    q = mexp(-t); lp = -2*mpi**2/t; p = mexp(lp)
    cp, cm = 2/msqrt(5)*s2*msqrt(mpi/t), 2/msqrt(5)*s1*msqrt(mpi/t)
    l1 = mexp(t/60)*(chi0(q*q) - 2); r1 = -cm*mexp(-lp/120)*(chi0(p) - 2) - cp*mexp(71*lp/120)*chi1(p) - mpf(3)/2*Bj(0, t)
    l2 = mexp(-71*t/60)*chi1(q*q); r2 = -cp*mexp(-lp/120)*(chi0(p) - 2) + cm*mexp(71*lp/120)*chi1(p) - mpf(3)/2*Bj(1, t)
    worst = max(worst, float(abs(l1 - r1)), float(abs(l2 - r2)))
rep('Corollary 152 (1): the transformation laws of chi_0, chi_1 with sqrt(135t/pi) L = (3/2) B_j (t = 1, 1.4 + 0.5i)', worst < 1e-25, 'max difference %.1e' % worst)
# continuation beyond Re t > 0: independence of the rotation angle, and the Gevrey-1 expansion at arg t = -90, -155 degrees
def Bj_phi(j, t, phi):
    e = mexp(1j*phi)
    return msqrt(3/(5*mpi*t))*quad(lambda u: mexp(-3*(e*u)**2/(20*t))*K[j](e*u), [0, 1, 3, inf])*e
ok = True; info = []
for (r, ang, phis) in ((mpf('0.3'), -90, (-0.6, -0.9)), (mpf('0.3'), -155, (-1.2, -1.45))):
    t = r*mexp(1j*mpi*ang/180)
    for j in (0, 1):
        vals = [Bj(j, t)] + [Bj_phi(j, t, ph) for ph in phis]
        ok &= max(abs(vals[0] - v_) for v_ in vals[1:]) < mpf(10)**-25
for ang in (-90, -155):
    errs = []
    for r in (mpf('0.02'), mpf('0.01')):
        t = r*mexp(1j*mpi*ang/180)
        errs.append(float(abs(Bj(1, t) - sum(2**m*b(1, m)*t**m for m in range(4)))))
    ok &= 10 < errs[0]/errs[1] < 22
    info.append('%d deg: %.1e -> %.1e' % (ang, errs[0], errs[1]))
rep('Lemma P396 (1), (3): on arg t = -90, -155 degrees the continuation does not depend on the rotation angle, and B_1 - sum_{m<4} 2^m b_{1,m} t^m = O(|t|^4)', ok, '; '.join(info))
# Lemma P397: the constants of the M_0 estimate
c = 0.3; lam = math.exp(c)/(1 + math.exp(-c)*math.cos(c)); B0_ = 1/(c*(1 - lam))
d = min(1, math.pi/2*math.cos(math.radians(82))); Ld = 2 + 1/(2*math.exp(-d/2)*math.sin(d/2)); nu = math.log(2) - Ld*0.005
rep('Lemma P397: lambda = %.5f, B_0 = %.2f, d = %.5f, L(d) = %.5f, nu = %.5f; L(d) c_1 < kappa\'/2 = 0.045; c_1 < pi cos 82 - d' % (lam, B0_, d, Ld, nu),
    abs(lam - 0.79044) < 1e-5 and abs(B0_ - 15.91) < 0.01 and abs(d - 0.21861) < 1e-5 and abs(Ld - 7.11283) < 1e-5 and abs(nu - 0.65758) < 1e-5 and Ld*0.005 < 0.045 and 0.005 < math.pi*math.cos(math.radians(82)) - d)
print('all pass' if all(res) else '%d FAIL' % res.count(False))
