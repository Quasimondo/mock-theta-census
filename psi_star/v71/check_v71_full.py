"""Second, complete check of v71 (Claude Opus, 14 Dec 2026): Lemmas P34, P35 and the parts of Theorem 62 my spot check of 30 Nov left
out ((a) beyond the rate, (d), (e), (f)). Own code: s0, m, W, omega, phi0, phi1 from their definitions in the notation of v71; N2 by
quadrature; Weber's functions, theta3, s^h, Z as in my check of v67 (psi_star/v69/check_v67_69.py). Nothing from radial_rates.py.
 1. Lemma P34: the three dilogarithm values; the maxima Phi* of the three cases (pi^2/20, pi^2/12, pi^2/120) by numerical
    maximization; the bounds c eps^k e^{Phi*/eps} <= T_{n*} <= sum T_n <= C eps^{-k} e^{Phi*/eps} seen as |eps log(sum/e^{Phi*/eps})| -> 0
    and sum/T_{n*} growing like a power of 1/eps, for the sums of (a), (d), (e).
 2. Lemma P35 (i) |N2| <= 1 at four u, (ii) and (iii) at three u.
 3. Theorem 62 (a): the second form of s0(-p) and 1 - p^(M-1) <= c_M <= 1; 0 < W - s0 < 1; (c) 0 < m(q) < 1; (d) omega(e^-eps) against
    (1/2) e^{2 eps/3} (pi/eps)^{1/2} e^{pi^2/(12 eps)} and 0 < omega(-e^-eps) <= 1 + (pi/(8 eps))^{1/2}; (e) phi0, phi1 against the leading
    terms of Remark 1; (f) [W + (3 - 2Z + Z^2) s^h]/rho+ -> 13/4."""
from mpmath import mp, mpf, mpc, exp, pi, sqrt, fsum, log, polylog, quad, inf, cosh, sin, findroot, diff
import time
mp.dps = 30
I = mpc(0, 1); t0 = time.time(); ok = True
def report(name, val, tol):
    global ok
    good = val < tol; ok &= good
    print(f'{name}: {mp.nstr(val, 3)}  {"ok" if good else "FAIL"}', flush=True)
def qp(a, q, tol=None):
    tol = tol or mpf(10)**(-mp.dps - 8)
    r = mpc(1); x = mpc(a)
    while abs(x) > tol: r *= 1 - x; x *= q
    return r
ph = (sqrt(5) - 1)/2
print('1. Lemma P34')
report('  Li2(phi^2) - (pi^2/15 - log^2 phi), Li2(-phi) - (-pi^2/15 + log^2(phi)/2), Li2(1/2) - (pi^2/12 - log^2(2)/2)',
       max(abs(polylog(2, ph**2) - (pi**2/15 - log(ph)**2)), abs(polylog(2, -ph) - (-pi**2/15 + log(ph)**2/2)), abs(polylog(2, mpf(1)/2) - (pi**2/12 - log(2)**2/2))), 1e-28)
cases = {'(i)': (lambda x: -x**2/2 + (pi**2/6 - polylog(2, exp(-2*x)))/2, pi**2/20, -log(ph)),
         '(ii)': (lambda x: -2*x**2 + pi**2/6 - polylog(2, exp(-2*x)), pi**2/12, log(2)/2),
         '(iii)': (lambda x: -x**2 + (pi**2/12 + polylog(2, -exp(-2*x)))/2, pi**2/120, -log(ph)/2)}
for nm, (Phi, val, xs) in cases.items():
    x0 = findroot(lambda x: diff(Phi, x), xs*1.1)
    report(f'  case {nm}: maximum of Phi at xi* = {mp.nstr(x0, 8)} (text {mp.nstr(xs, 8)}), Phi* - {mp.nstr(val, 6)}', abs(x0 - xs) + abs(Phi(x0) - val) + (Phi(x0 + 0.01) > Phi(x0)) + (Phi(x0 - 0.01) > Phi(x0)), 1e-25)
def terms_a(p):              # (a): p^{M(M+1)/2}/(p^2;p^2)_M
    out = []; poch = mpf(1); M = 0
    while True:
        M += 1; poch *= 1 - p**(2*M); t = p**(M*(M + 1)//2)/poch; out.append(t)
        if M > 10 and t < out[0]*mpf(10)**-40 and t < max(out)*mpf(10)**-40: return out
def terms_d(q):              # (d): q^{2n(n+1)}/(q;q^2)_{n+1}^2
    out = []; poch = mpf(1); n = -1
    while True:
        n += 1; poch *= 1 - q**(2*n + 1); t = q**(2*n*(n + 1))/poch**2; out.append(t)
        if n > 10 and t < max(out)*mpf(10)**-40: return out
def terms_e(r):              # (e): r^{n^2}(-r;r^2)_n
    out = []; poch = mpf(1); n = -1
    while True:
        n += 1
        if n: poch *= 1 + r**(2*n - 1)
        t = r**(n*n)*poch; out.append(t)
        if n > 10 and t < max(out)*mpf(10)**-40: return out
for nm, fn, val in (('(i) for s0', terms_a, pi**2/20), ('(ii) for omega', terms_d, pi**2/12), ('(iii) for phi0', terms_e, pi**2/120)):
    row = []
    for eps in (mpf('0.1'), mpf('0.05'), mpf('0.025'), mpf('0.0125')):
        T = terms_a(exp(-eps)) if fn is terms_a else fn(exp(-eps))
        s = fsum(T); row.append((eps, log(s/exp(val/eps))/log(1/eps), s/max(T)))
    good = all(abs(k) < 1.5 for _, k, _ in row) and row[-1][2] < 1/row[-1][0]; ok &= good
    print(f'  case {nm}: log(sum/e^(Phi*/eps))/log(1/eps) = ' + ', '.join(mp.nstr(k, 3) for _, k, _ in row) + '; sum/max term = ' + ', '.join(mp.nstr(m, 3) for _, _, m in row) + f' at eps = 0.1 ... 0.0125 (a fixed power of eps)  {"ok" if good else "FAIL"}')
print('2. Lemma P35')
def N2(u): return sqrt(2)*quad(lambda x: exp(2*pi*I*u*x*x)*cosh(pi*x)/cosh(2*pi*x), [-inf, -3, -1, 0, 1, 3, inf])
def frakm(q):
    tot = mpf(1); n = 0
    while True:
        n += 1; t = q**(n*(n + 1)//2)/(1 + q**n); tot += 4*t
        if abs(q)**(n*(n + 1)//2) < mpf(10)**(-mp.dps - 5): break
    return tot/(4*qp(-q, q)**2*qp(q, q))
def s0(R):
    epsn = lambda n: (1, 1, -1, -1)[n % 4]
    vals = []; m = 0; poch = mpc(1)
    while True:
        m += 1; poch *= 1 - R**(2*m); v = R**(m*m)/poch; vals.append(v)
        if abs(R)**(m*m) < mpf(10)**(-mp.dps - 10)*abs(R)**(m*(m + 1)//2) and m > 10: break
    tails = [fsum(vals[k:]) for k in range(len(vals))]
    return -fsum(epsn(n)*R**(-n*(n + 1)//2)*tails[n] for n in range(len(tails)))
def W(R): return s0(R) + qp(-R, R*R)*frakm(-R)
for u in (mpc(0.3, 0.5), mpc(-0.7, 0.4), mpc(1.2, 1.5), mpc(0, 0.04)):
    report(f'  (i) |N2({mp.nstr(u, 2)})| = {mp.nstr(abs(N2(u)), 4)} <= 1', max(abs(N2(u)) - 1, 0), 1e-30)
for u in (mpc(0.3, 0.5), mpc(-0.7, 0.4), mpc(0.1, 0.9)):
    R = exp(pi*I*u); P = exp(-pi*I/u); c = (-I*u)**mpf(-0.5)
    Ra = lambda a: exp(pi*I*a*u); Pa = lambda a: exp(-pi*I*a/u)
    ii = abs(frakm(-R) - (Ra(mpf(1)/8)*N2(u) - c*Ra(mpf(1)/8)/Pa(mpf(1)/8)*frakm(-P)))
    rho = -c*Ra(mpf(1)/6)/Pa(mpf(1)/6)
    iii = abs(W(R) - (rho*qp(-P, P*P)*frakm(-P) + s0(R) + qp(-R, R*R)*Ra(mpf(1)/8)*N2(u)))
    report(f'  u = {mp.nstr(u, 2)}: (ii) with c(u) = (-iu)^(-1/2), (iii)', max(ii, iii), 1e-25)
print('3. Theorem 62')
for eps in (mpf('0.2'), mpf('0.05')):
    p = exp(-eps); R = -p
    cM = lambda M: fsum((-1)**j*p**(j*M - j*(j + 1)//2) for j in range(M))
    second = fsum(cM(M)*t for M, t in enumerate(terms_a(p), start=1))
    bad = max((cM(M) > 1) or (cM(M) < 1 - p**(M - 1) - mpf(10)**-28) for M in range(1, 80))
    wd = W(R) - s0(R)
    report(f'  (a) eps = {eps}: the two forms of s0(-p); c_M in [1 - p^(M-1), 1] for M < 80; W - s0 = {mp.nstr(wd.real, 4)} in (0, 1)', abs(s0(R) - second)/abs(second) + bad + (not 0 < wd.real < 1) + abs(wd.imag), 1e-25)
report('  (c) 0 < m(q) < 1 at q = 0.1, 0.5, 0.9, 0.99', max((not 0 < frakm(mpf(qq)).real < 1) for qq in ('0.1', '0.5', '0.9', '0.99')), 0.5)
for eps in (mpf('0.1'), mpf('0.05'), mpf('0.025')):
    q = exp(-eps); om = fsum(terms_d(q)); lead = exp(2*eps/3)*sqrt(pi/eps)*exp(pi**2/(12*eps))/2
    qq = -q; tot = mpf(0); poch = mpf(1); n = -1
    while True:
        n += 1; poch *= 1 - qq**(2*n + 1); t = qq**(2*n*(n + 1))/poch**2; tot += t
        if n > 10 and abs(t) < mpf(10)**-40: break
    good = 0 < tot.real <= 1 + sqrt(pi/(8*eps)); ok &= good
    r = exp(-eps); f0 = fsum(terms_e(r)); f1 = fsum(r**((n + 1)**2)*qp(-r, r*r, None)/qp(-r**(2*n + 1), r*r, None) for n in range(400) if r**((n + 1)**2) > mpf(10)**-45)
    L0 = 2*sin(2*pi/5)/sqrt(5)*sqrt(pi/eps)*exp(pi**2/(120*eps)); L1 = 2*sin(pi/5)/sqrt(5)*sqrt(pi/eps)*exp(pi**2/(120*eps))
    print(f'  (d), (e) eps = {eps}: omega/leading = {mp.nstr(om/lead, 10)}; omega(-e^-eps) = {mp.nstr(tot, 5)} <= {mp.nstr(1 + sqrt(pi/(8*eps)), 4)}; phi0/leading = {mp.nstr(f0/L0, 6)}, phi1/leading = {mp.nstr(f1/L1, 6)}  {"ok" if good else "FAIL"}')
def weber(tau):
    r = exp(pi*I*tau)
    return exp(-pi*I*tau/24)*qp(-r, r*r), exp(-pi*I*tau/24)*qp(r, r*r), sqrt(2)*exp(pi*I*tau/12)*qp(-r*r, r*r)
def th3(tau): r = exp(pi*I*tau); return fsum(r**(n*n) for n in range(-80, 81))
for eps in (mpf('0.4'), mpf('0.2'), mpf('0.1')):
    u = I*eps/pi; R = exp(-eps); f, f1, f2 = weber(u)
    sh = exp(pi*I*u/6)*th3(u)*(f1**8 - f2**8)/f**4; Z = f**-24
    rho = -sqrt(pi/eps)*exp(-eps/6)*exp(pi**2/(6*eps))
    v = (W(R) + (3 - 2*Z + Z*Z)*sh)/rho
    print(f'  (f) eps = {eps}: [W + (3 - 2Z + Z^2) s^h]/rho+ = {mp.nstr(v.real, 9)} (+{mp.nstr(abs(v.imag), 2)}i), limit 13/4')
report('  (f) at eps = 0.1: distance from 13/4', abs(v - mpf(13)/4), 1e-6)
print(f'{"ALL OK" if ok else "SOME FAILED"}  ({time.time() - t0:.0f} s)')
