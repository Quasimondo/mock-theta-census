#!/usr/bin/env python3
"""Part VI (the free half of the sign twist): checks of the statements without integrals.
Python 3 with mpmath, 30 digits; run without arguments; about a minute.

 A  Section 2: the Lambert series of fm; the first coefficients of fm and of s_0 (exact)
 B  Section 3: (3.1), Theorem 3.1, Lemma 3.2, Lemma 3.3, Steps A and B
 C  Section 4: the theta constants, Lemma 4.4 (i), (ii), Lemma 4.6; W = Delta + Omega'
 D  Section 6: Lemma 6.4 (c) (the theta function), Lemma 6.5, Corollary 6.6, (6.1), the shadow
 E  Section 7: (W), Lemmas 7.1, 7.2, the 'if' of Theorem 7.3, Corollary 7.4, Lemmas 7.5, 7.6,
    Proposition 7.8 (b), (c), Remark 7.9 (a)
 F  Section 8: (AL), (AR), the partial fractions, Proposition 8.1, the forms of
    Hickerson and Mortenson, (8.1) (Hikami's two functions)
"""
from fractions import Fraction
from mpmath import mp, mpf, mpc, exp, pi, sqrt, qp, log
import time
mp.dps = 30
t0 = time.time(); results = []
def chk(name, err, tol=mpf(10)**(-24)):
    ok = abs(err) < tol; results.append(ok)
    print(('PASS  ' if ok else 'FAIL  ') + name + '   [' + mp.nstr(abs(err), 3) + ']')
def chk_true(name, cond, note=''):
    results.append(bool(cond)); print(('PASS  ' if cond else 'FAIL  ') + name + ('   [' + note + ']' if note else ''))
eps = [1, 1, -1, -1]; epp = [1, -1, -1, 1]; J = 60
jj = lambda z, q: qp(z, q)*qp(q/z, q)*qp(q, q)
def m(x, q, z, Rr=60): return -z/jj(z, q)*sum((-1)**r*q**(r*(r+1)//2)*z**r/(1 - x*z*q**r) for r in range(-Rr, Rr+1))
fm = lambda q: m(1, q, -1)
fm_l = lambda q: (1 + 4*sum(q**(n*(n+1)//2)/(1+q**n) for n in range(1, 400)))/(4*qp(-q, q)**2*qp(q, q))
Pi = lambda t: qp(-t, t*t)
phi = lambda t: sum(t**(n*n) for n in range(-200, 201))
th = lambda j, t: sum(t**(-n*n) for n in range(-j, j+1))
Sth = lambda t: sum((-1)**k*t**(2*k*k+3*k+1)*th(k, t)/(qp(t*t, t*t, k)*(1+t**(2*k+1))) for k in range(J))
Delta = lambda t: Sth(t)/(Pi(t)*qp(t*t, t*t))
tails = lambda sg, t: -sum(sg[n % 4]*t**(-n*(n+1)//2)*sum(t**(mm*mm)/qp(t*t, t*t, mm) for mm in range(n+1, J)) for n in range(36))
s0 = lambda t: tails(eps, t)
def s0b(t, MM=140):   # (3.1): s_0 in the base -t
    vp = -t; tot = 0
    for M in range(1, MM):
        sig = sum((-1)**n*vp**(-(n*(n+1)//2)) for n in range(M))
        tot -= (-1)**M*vp**(M*M)*sig/qp(vp*vp, vp*vp, M)
    return tot
W = lambda t: s0(t) + Pi(t)*fm(-t)
Wb = lambda t: s0b(t) + Pi(t)*fm_l(-t)

# ---------- A ----------
print('--- A: Section 2')
ORD = 14
def mul(a, b):
    c = [Fraction(0)]*ORD
    for i, x in enumerate(a):
        if x:
            for k, y in enumerate(b[:ORD-i]): c[i+k] += x*y
    return c
def inv(a):
    b = [Fraction(0)]*ORD; b[0] = 1/a[0]
    for n in range(1, ORD): b[n] = -sum(a[k]*b[n-k] for k in range(1, n+1))/a[0]
    return b
def mono(k, c=1):
    a = [Fraction(0)]*ORD
    if 0 <= k < ORD: a[k] = Fraction(c)
    return a
one = mono(0)
def add(a, b): return [x+y for x, y in zip(a, b)]
def poch_inv(step, n):       # 1/(t^step; t^step)_n
    a = one
    for k in range(1, n+1): a = mul(a, inv(add(one, mono(step*k, -1))))
    return a
num = one
for n in range(1, ORD): num = add(num, [4*x for x in mul(mono(n*(n+1)//2), inv(add(one, mono(n))))])
den = [Fraction(4)] + [Fraction(0)]*(ORD-1)
for k in range(1, ORD): den = mul(mul(den, mul(add(one, mono(k)), add(one, mono(k)))), add(one, mono(k, -1)))
fms = mul(num, inv(den))
chk_true('A1  fm(q) = 1/4 + 3/4 q - 7/4 q^2 + 7/2 q^3 - 21/4 q^4 + ... (exact)', fms[:5] == [Fraction(1, 4), Fraction(3, 4), Fraction(-7, 4), Fraction(7, 2), Fraction(-21, 4)])
s0s = [Fraction(0)]*ORD
for n in range(0, 6):
    for mm in range(n+1, 6):
        e = mm*mm - n*(n+1)//2
        s0s = add(s0s, [-eps[n % 4]*x for x in mul(mono(e), poch_inv(2, mm))])
chk_true('A2  s_0 = -t - 2t^3 - t^4 - 2t^5 - 3t^7 - 2t^8 - 4t^9 - 5t^11 - ... (exact)', [int(x) for x in s0s[:12]] == [0, -1, 0, -2, -1, -2, 0, -3, -2, -4, 0, -5], str([int(x) for x in s0s[:12]]))
for t in (mpc('0.3', '0.2'), mpc('-0.25', '0.4')):
    chk('A3  (2.6): the Lambert series of fm = m(1, q, -1), q = ' + mp.nstr(-t, 3), fm(-t) - fm_l(-t))

# ---------- B ----------
print('--- B: Section 3')
for t in (mpc('0.3', '0.2'), mpc('-0.25', '0.4')):
    w = -t; Q = t*t; lab = ' at t = ' + mp.nstr(t, 3)
    chk('B1  (3.1): s_0 in the base -t' + lab, s0(t) - s0b(t))
    chk('B2  Theorem 3.1' + lab, s0(t) - Delta(t) + Pi(t)*fm(-t) - 2*fm(t*t)/Pi(t)**2 + Pi(t)**6*qp(Q, Q)/4)
    sig = lambda M: sum((-1)**n*w**(-n*(n+1)//2) for n in range(M))
    z = mpc('0.7', '0.4')
    chk('B3  Lemma 3.2 (i), M = 0..4' + lab, max(abs(m(w**M, w, z) - (-1)**M*w**(M*(M-1)//2)*(m(1, w, z) - sig(M))) for M in range(5)))
    thw = lambda j: sum((-1)**n*w**(-n*n) for n in range(-j, j+1))
    chk('B4  Lemma 3.2 (ii), (iii), j = 0..3' + lab, abs(m(w, Q, -1) - mpf(1)/2) + max(abs(thw(j) - 2*(-1)**j*w**(-j*j)*m(w**(2*j+1), Q, -1)) for j in range(4)))
    cA = lambda ze: sum((-1)**r*Q**(r*(r+1)//2)*ze**r/((1 - ze*Q**r)*qp(ze*w*Q**r, Q)) for r in range(-40, 41))
    a = lambda ze: -ze*cA(ze)/jj(ze, Q)
    e1, e2 = qp(w, w), qp(Q, Q)
    chk('B5  Lemma 3.3: a(Q z) = a(z); a(-1/w) - a(-1) = -e_1^7/(4 e_2^6)' + lab, abs(a(Q*z) - a(z)) + abs(a(-1/w) - a(-1) + e1**7/(4*e2**6)))
    chk('B6  Steps A and B' + lab, abs(s0(t) + Pi(t)*m(1, w, z) - (a(z) + a(z/w))/Pi(t)) + abs(Delta(t) + 2*m(1, Q, -1)/Pi(t)**2 - 2*a(-1)/Pi(t)))
    chk('B7  (m1): m(qx, q, z) = 1 - x m(x, q, z)' + lab, m(w*mpc('0.4', '0.3'), w, z) - 1 + mpc('0.4', '0.3')*m(mpc('0.4', '0.3'), w, z))

# ---------- C ----------
print('--- C: Section 4')
for tau in (mpc('0.3', '-0.9'), mpc('-0.4', '-0.7')):
    u = -tau; R = exp(-1j*pi*tau); P = exp(1j*pi/tau); q = R*R; lab = ' at tau = ' + mp.nstr(tau, 3)
    Rp = lambda a: exp(-1j*pi*a*tau); Pp = lambda a: exp(1j*pi*a/tau)
    isq = 1/sqrt(-1j*u); w = mpc('0.23', '0.31')
    Af = lambda w: exp(1j*pi*w)*sum(R**(n*(n+1))/(1 - exp(2j*pi*w)*R**(2*n)) for n in range(-45, 46))
    Bf = lambda w: exp(1j*pi*w/u)*sum((-1)**n*P**(n*n)/(1 - exp(2j*pi*w/u)*P**(2*n)) for n in range(-45, 46))
    Th0 = jj(-1, q); Th1 = jj(P, P*P)
    chk('C1  the theta constants and (4.1)' + lab, abs(Th0 - 2*qp(-q, q)**2*qp(q, q)) + abs(Th1 - qp(P, P*P)**2*qp(P*P, P*P)) + abs(Th1 - Rp(mpf(1)/4)*Th0/isq))
    chk('C2  Lemma 4.4 (i), (ii)' + lab, abs(Af(w+1)+Af(w)) + abs(Af(w+u) - R*exp(1j*pi*w)*Th0 - R*exp(2j*pi*w)*Af(w)) + abs(Bf(w+u)+Bf(w)) + abs(Bf(w+1) - exp(-1j*pi*w/u)*Th1 + exp(-2j*pi*w/u)*Bf(w)))
    Pq = lambda ze, qq: -sum(ze*qq**k/(1-ze*qq**k)**2 for k in range(0, 120)) - sum((qq**k/ze)/(1-qq**k/ze)**2 for k in range(1, 120))
    ze = mpc('0.6', '-0.5'); q2 = P*P
    chk('C3  Lemma 4.6, general z and z = q^(1/2)' + lab, abs(m(1, q2, ze) - fm(q2) - (Pq(ze, q2) - Pq(-1, q2))/qp(q2, q2)**3) + abs(m(1, q2, P) - fm(q2) + phi(P)**4/(4*qp(q2, q2)**3)))
    Om = lambda t: 2*fm(t*t)/Pi(t)**2 - Pi(t)**6*qp(t*t, t*t)/4
    chk('C4  W = Delta + Omega\' (Theorem 3.1 in the form used in Theorem 5.1)' + lab, W(R) - Delta(R) - Om(R))

# ---------- D ----------
print('--- D: Section 6')
Theta = lambda q: jj(-1, q)
def sa(v, q): return exp(1j*pi*v)*sum(q**(n*(n+1)//2)/(1 + exp(2j*pi*v)*q**n) for n in range(-60, 61))
d = mpf(10)**(-8)
res = lambda f, x0: (f(x0+d)*d + f(x0+1j*d)*1j*d - f(x0-d)*d - f(x0-1j*d)*1j*d)/4     # residue at a simple pole, error O(d^4)
s_ = mpc('0.2', '0.6'); q_ = exp(2j*pi*s_); qh = exp(1j*pi*s_); v = mpc('0.11', '-0.07')
chk('D1  Lemma 6.5 (i), (ii), (iii) and a(0) = Theta fm', abs(sa(v+1, q_)+sa(v, q_)) + abs(sa(v+s_, q_) - qh*exp(1j*pi*v)*Theta(q_) + qh*exp(2j*pi*v)*sa(v, q_))
    + abs(sa(v+2*s_, q_) - q_*exp(1j*pi*v)*Theta(q_) + q_**2*exp(3j*pi*v)*Theta(q_) - q_**2*exp(4j*pi*v)*sa(v, q_))
    + abs(sa(v-2*s_, q_) - q_**2*exp(-4j*pi*v)*sa(v, q_) + q_**2*exp(-3j*pi*v)*Theta(q_) - q_*exp(-1j*pi*v)*Theta(q_)) + abs(sa(0, q_) - Theta(q_)*fm(q_)))
chk('D2  Lemma 6.5 (iv): the three residues (difference quotient)', abs(res(lambda x: sa(x, q_), mpf(1)/2)*2j*pi + 1j) + abs(res(lambda x: sa(x, q_), mpf(1)/2 + s_)*2j*pi + 1j*qh) + abs(res(lambda x: sa(x, q_), mpf(1)/2 - s_)*2j*pi + 1j*qh), mpf(10)**(-12))
eta = lambda z: exp(1j*pi*z/12)*qp(exp(2j*pi*z), exp(2j*pi*z))
for u in (mpc('-0.3', '0.9'), mpc('0.4', '0.7')):
    R = exp(1j*pi*u); P = exp(-1j*pi/u); lab = ' at u = ' + mp.nstr(u, 3)
    Rp = lambda a: exp(1j*pi*a*u); Pp = lambda a: exp(-1j*pi*a/u); w = mpc('0.13', '0.21')
    J2 = lambda w: exp(-2j*pi*w)*jj(exp(4j*pi*w), R**4)
    chk('D3  Lemma 6.4 (c): the theta function' + lab, abs(J2(w+1) - J2(w)) + abs(J2(w+u) + exp(-4j*pi*w)/R**2*J2(w)) + abs(J2(0)), mpf(10)**(-16))
    Cf = lambda w: 1j*sa(w, -R); Df = lambda w: sa(w/u, -P)
    chk('D4  Corollary 6.6 (i), (ii)' + lab, abs(Cf(w+1)+Cf(w)) + abs(Cf(w) + exp(-4j*pi*w)/R**2*Cf(w+u) - 1j*Theta(-R)*(exp(-1j*pi*w) + exp(-3j*pi*w)/R))
        + abs(Df(w+u)+Df(w)) + abs(Df(w+1) + P*P*exp(-4j*pi*w/u)*Df(w) - (P*P*exp(-3j*pi*w/u) + P*exp(-1j*pi*w/u))*Theta(-P)), mpf(10)**(-22))
    chk('D5  Corollary 6.6 (iii): the four residues (difference quotient)' + lab, abs(res(Cf, mpf(1)/2)*2j*pi - 1) + abs(res(Cf, u/2)*2j*pi + 1j*Rp(mpf(1)/2)) + abs(res(Df, mpf(1)/2)*2j*pi - u*Pp(mpf(1)/2)) + abs(res(Df, u/2)*2j*pi + 1j*u), mpf(10)**(-12))
    chk('D6  (6.1), with the product and the eta quotient' + lab, abs(Pp(mpf(1)/8)*Theta(-P) - sqrt(-1j*u)*Rp(mpf(1)/8)*Theta(-R)) + abs(Theta(-R) - 2*qp(R, R)*qp(R**4, R**4)/qp(R*R, R*R)) + abs(Rp(mpf(1)/8)*Theta(-R) - 2*eta(u/2)*eta(2*u)/eta(u)))
    rho_p = 1j*exp(1j*pi/4)/sqrt(-u)*Rp(mpf(1)/6)*Pp(-mpf(1)/6)
    chk('D7  rho_+ = i c(tau) (R/P)^(1/6) = -(-iu)^(-1/2) (R/P)^(1/6)' + lab, rho_p + Rp(mpf(1)/6)*Pp(-mpf(1)/6)/sqrt(-1j*u))
wt = mpc('0.3', '0.4')
g2d = sum(mm*[0, 1, 0, 1, 0, -1, 0, -1][mm % 8]*exp(1j*pi*mm*mm*wt/8) for mm in range(1, 300, 2))
chk('D8  Corollary 6.2: g_2(w) = e^(-pi i/8) eta((w+1)/2)^3', g2d - exp(-1j*pi/8)*eta((wt+1)/2)**3)
chk_true('D9  (-2/m) = sqrt2 (-1)^n cos(pi(2n+1)/4) for m = 2n+1 < 40', all(abs([0, 1, 0, 1, 0, -1, 0, -1][(2*n+1) % 8] - sqrt(2)*(-1)**n*mp.cos(pi*(2*n+1)/4)) < mpf(10)**(-25) for n in range(20)))

# ---------- E ----------
print('--- E: Section 7')
sh = lambda R: phi(R)*(qp(R, R*R)**8 - 16*R*qp(-R*R, R*R)**8)/qp(-R, R*R)**4
Zf = lambda R: R/qp(-R, R*R)**24
def web(u):
    R = exp(1j*pi*u)
    return exp(-1j*pi*u/24)*qp(-R, R*R), exp(-1j*pi*u/24)*qp(R, R*R), sqrt(2)*exp(1j*pi*u/12)*qp(-R*R, R*R)
for u in (mpc('-0.3', '0.9'), mpc('0.4', '0.7'), mpc('1.4', '0.6')):
    R = exp(1j*pi*u); P = exp(-1j*pi/u); lab = ' at u = ' + mp.nstr(u, 3)
    f, f1, f2 = web(u); g, g1, g2_ = web(-1/u); h, h1, h2 = web(u+1)
    chk('E1  (W): Weber\'s functions and theta_3' + lab, abs(f**8 - f1**8 - f2**8) + abs(f*f1*f2 - sqrt(2)) + abs(g - f) + abs(g1 - f2) + abs(g2_ - f1) + abs(h - exp(-1j*pi/24)*f1) + abs(h1 - exp(-1j*pi/24)*f)
        + abs(h2 - exp(1j*pi/12)*f2) + abs((f1**8 - f2**8)**2 - (f**24 - 64)/f**8) + abs(phi(P) - sqrt(-1j*u)*phi(R)))
    rho_p = -(1/sqrt(-1j*u))*exp(1j*pi*u/6)*exp(1j*pi/(6*u))
    chk('E2  Lemmas 7.1, 7.2: Z(R) = Z(P) = f^(-24), s^h in Weber\'s functions, s^h(R) = rho_+ s^h(P)' + lab, abs(sh(R) - exp(1j*pi*u/6)*phi(R)*(f1**8 - f2**8)/f**4) + abs(sh(R) - rho_p*sh(P)) + abs(Zf(R) - Zf(P)) + abs(Zf(R) - f**(-24)))
    chk('E3  Theorem 7.3, the \'if\': s = E(Z) s^h has s(R) = rho_+ s(P), for E = Z and E = e^Z - 3Z^2' + lab, max(abs(Ef*sh(R) - rho_p*EP*sh(P)) for Ef, EP in ((Zf(R), Zf(P)), (exp(Zf(R)) - 3*Zf(R)**2, exp(Zf(P)) - 3*Zf(P)**2))))
f, f1, f2 = web(mpc(0, 1))
chk('E4  X(i) = 64 and s^h = 0 at u = i', abs(f**24 - 64) + abs(sh(exp(-pi))))
x = mpf(10)**(-7)
chk('E5  s^h = 1 - 26R + 78R^2 - 300R^3 + O(R^4), Z = R - 24R^2 + O(R^3) (at R = 1e-7)', abs(sh(x) - (1 - 26*x + 78*x**2 - 300*x**3)) + abs(Zf(x) - x + 24*x*x), mpf(10)**(-18))
for w in (mpc(0, 1), mpc('0.5', '1'), mpc(0, 4), mpc('0.3', '6')):
    u = 1 - 1/w; R = exp(1j*pi*u); f, f1, f2 = web(w)
    th2 = sum(exp(1j*pi*w*(n+mpf(1)/2)**2) for n in range(-60, 60))
    form = exp(1j*pi*u/6)*exp(-1j*pi/6)*sqrt(-1j*w)*th2*(f**8 + f1**8)/f2**4
    lower = exp(-pi/6)/2*sqrt(abs(w))*exp(5*pi*w.imag/12)
    chk('E6  Lemma 7.6 at w = ' + mp.nstr(w, 3) + ': the formula for s^h, and Z = -f_2(w)^(-24)', abs(sh(R) - form)/abs(form) + abs(Zf(R) + f2**(-24))/abs(Zf(R)), mpf(10)**(-22))
    chk_true('E7  Lemma 7.6 at w = ' + mp.nstr(w, 3) + ': |s^h| >= the lower bound', abs(sh(R)) >= lower, 'ratio ' + mp.nstr(abs(sh(R))/lower, 5))
worst = [mpf(0), mpf(0)]
for rr in ('0.5', '0.8', '0.93'):
    for k in range(8):
        R = mpf(rr)*exp(2j*pi*k/8 + 0.1j); ep = log(1/abs(R))
        worst[0] = max(worst[0], abs(s0b(R))/exp(2/ep)); worst[1] = max(worst[1], abs(qp(-R, R*R)*fm_l(-R))/(mpf(5)/4/(1-abs(R))**2*exp((1+pi**2/12)/ep)))
chk_true('E8  Lemma 7.5 at 24 points with |R| = 0.5, 0.8, 0.93: both bounds hold', worst[0] <= 1 and worst[1] <= 1, 'largest ratios ' + mp.nstr(worst[0], 3) + ', ' + mp.nstr(worst[1], 3))
for e in ('1', '0.5', '0.3', '0.2', '0.15', '0.1'):
    ep = mpf(e); R = exp(-ep); P = exp(-pi**2/ep)
    rho = -sqrt(pi/ep)*exp(-ep/6)*exp(pi**2/(6*ep))
    wv = Wb(R); dl = 4*wv/rho - 1
    first = 4*(qp(-P, P*P)*fm_l(-P) - mpf(1)/4)
    rest = 16/ep**2*exp(-pi**2/(12*ep)) + 4*exp(-(pi**2/6 - mpf(1)/2)/ep)
    chk_true('E9  Proposition 7.8 (b) at eps = ' + e + ': |delta - (term with C_0)| <= the two other terms; |s_0| <= (4/eps^2) e^(pi^2/(12 eps))', abs(dl - first) <= rest and abs(s0b(R)) <= 4/ep**2*exp(pi**2/(12*ep)) and abs(rho) >= exp(pi**2/(6*ep)),
             'delta = ' + mp.nstr(dl, 4) + ', bound ' + mp.nstr(rest, 3))
    alt = wv - sh(R)/4
    chk_true('E10 Remark 7.9 (a) at eps = ' + e + ': |W - s^h/4| <= (5/eps^2) e^(pi^2/(12 eps))', abs(alt) <= 5/ep**2*exp(pi**2/(12*ep)), '(W - s^h/4)/rho_+ = ' + mp.nstr(alt/rho, 3))
chk('E11 W(0.95) = -1.6415e14 (the value of addendum v67 of the repository)', Wb(mpf('0.95'))/mpf('-1.6415e14') - 1, mpf(10)**(-4))
ep = mpf('0.2'); Rm = -exp(-ep)
chk_true('E12 Remark 7.9 (a) at R = -e^(-0.2): |s^h| >= (1/2) e^(-pi/6) (pi/eps)^(1/2) e^(5 pi^2/(12 eps)) and |W| <= e^(2.1/eps)', abs(sh(Rm)) >= exp(-pi/6)/2*sqrt(pi/ep)*exp(5*pi**2/(12*ep)) and abs(Wb(Rm)) <= exp(2.1/ep),
         '|s^h| = ' + mp.nstr(abs(sh(Rm)), 4) + ', |W| = ' + mp.nstr(abs(Wb(Rm)), 4))

# ---------- F ----------
print('--- F: Section 8')
N = 200
mu = lambda q: sum((-1)**n*q**(n*n)*qp(q, q*q, n)/qp(-q*q, q*q, n)**2 for n in range(N))
A = lambda q: sum(q**((n+1)**2)*qp(-q, q*q, n)/qp(q, q*q, n+1)**2 for n in range(N))
B = lambda q: sum(q**(n*(n+1))*qp(-q*q, q*q, n)/qp(q, q*q, n+1)**2 for n in range(N))
h1 = lambda q: sum(qp(-q, q, 2*n)*q**n/qp(q, q*q, n+1)**2 for n in range(400))
for q in (mpf('0.3'), mpc('0.2', '0.35'), mpc('-0.4', '0.1')):
    lab = ' at q = ' + mp.nstr(q, 3)
    AL = qp(q, q*q)/qp(q*q, q*q)*(1 + 4*sum(q**(2*k*k+k)/(1+q**(2*k)) for k in range(1, 80)))
    chk('F1  (AL)' + lab, mu(q) - AL)
    chk('F2  (AR)' + lab, mu(q) + 4*A(-q) - qp(q, q)**5/qp(q*q, q*q)**4)
    z = mpc('0.6', '-0.5')
    chk('F3  the partial fractions of 1/j(z; q), and their case z = -1' + lab, abs(sum((-1)**r*q**(r*(r+1)//2)/(1 - z*q**r) for r in range(-60, 61)) - qp(q, q)**3/jj(z, q))
        + abs(1 + 4*sum((-1)**n*q**(n*(n+1)//2)/(1+q**n) for n in range(1, 150)) - qp(q, q)**4/qp(q*q, q*q)**2))
    chk('F4  Proposition 8.1, both formulas' + lab, abs(fm(q) - mu(q)/2 + qp(q, q)**5/(4*qp(q*q, q*q)**4)) + abs(fm(q) - mu(q)/4 + A(-q)))
    chk('F5  the forms of Hickerson and Mortenson for A, B, mu' + lab, abs(A(q) + m(q, q**4, q*q)) + abs(B(q) + m(1, q**4, q**3)/q) + abs(mu(q) - 4*m(-q, q**4, -1) + jj(q*q, q**4)**4/qp(q, q)**3))
    chk('F6  (8.1), h_1 as the series (12) of Hikami: m(1, q^2, q) = -2q h_1(q)' + lab, m(1, q*q, q) + 2*q*h1(q))
    h1_14 = qp(-q, q)/(2*qp(q, q))*sum((-1)**n*q**(n*(n+2))/(1 - q**(2*n+1)) for n in range(-60, 61))
    chk('F7  (8.1), h_1 as printed in (14) of Hikami: h_1(q) = -m(1, q^2, q)/(2q)' + lab, h1_14 + m(1, q*q, q)/(2*q))
    h2_15 = qp(q, q)/qp(q*q, q*q)**2*sum(q**(n*(n+1)//2)/(1 + q**n) for n in range(-60, 61)) + qp(q, q)**5/(2*qp(q*q, q*q)**4)
    chk('F8  (8.1), h_2 as printed in (15) of Hikami: h_2 - (q;q)^5/(2 (q^2;q^2)^4) = 2 fm(q), and h_2 = mu' + lab, abs(h2_15 - qp(q, q)**5/(2*qp(q*q, q*q)**4) - 2*fm(q)) + abs(h2_15 - mu(q)))

print('\n%d checks, %d passed, %d failed; %.0f s' % (len(results), sum(results), len(results) - sum(results), time.time() - t0))
