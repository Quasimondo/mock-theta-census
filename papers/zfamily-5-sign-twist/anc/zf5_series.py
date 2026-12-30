#!/usr/bin/env python3
"""Part V (the sign twist at the fixed point): checks of the statements about power series.
Python 3 with mpmath, 30 digits; run without arguments; about half a minute.

Sections 2, 4, 6 and 8 of the paper. Part A is exact (power series with rational coefficients,
to order 80); parts B, C are numerical at complex points.

 A1  (2.6): G(+-i), G(+-i r) through A_1, B_1, A_2, A_3 (numerical; r complex)
 A2  Theorem 4.1 (a): G(ir) u - i r G(i) v = sum_j (-i)^j r^{j(j+1)/2} G(i r^{j+1}) = T(-i)
 A3  Theorem 4.1 (b) for J = -3, ..., 4
 A4  Theorem 4.1 (c), exact to order 80: the two single sums, A_1 A_3 + A_2 B_1 = 2, the inversion
 A5  Corollary 4.3: the leading terms; the full sum with the signs eps vanishes; eps' is symmetric
 B1  (6.4), (6.5): G(+-i/t) through A_0, B_0; A_1 B_0 + A_0 B_1 = 2
 C1  Theorem 8.1 (i), (ii), (iii), (iv) and Corollary 8.2 at three complex t
 C2  (8.3): the series in the base -t
 C3  Lemma 8.3 (ii) for N <= 9 (exact polynomials at a numerical base)
 C4  Lemma 8.6: the three recurrences, i = 0, ..., 4
 C5  (8.9), (8.10): the two Wronskians
"""
from fractions import Fraction
from mpmath import mp, mpf, mpc, qp
import time
mp.dps = 30
t0 = time.time(); results = []
def chk(name, err, tol=mpf(10)**(-24)):
    ok = abs(err) < tol; results.append(ok)
    print(('PASS  ' if ok else 'FAIL  ') + name + '   [' + mp.nstr(abs(mpf(err)) if not isinstance(err, mpc) else abs(err), 3) + ']')
eps = [1, 1, -1, -1]; epp = [1, -1, -1, 1]
J = 50

# ---------- part A: the variable r ----------
def Gf(x, r): return sum(x**m*r**(m*(m+1)//2)/qp(r*r, r*r, m) for m in range(J))
def S4(sg, k, r): return sum(sg[m % 4]*r**(m*(m+k)//2)/qp(r*r, r*r, m) for m in range(J))
def U(j, r): return sum((-1)**n*r**(n*n+n+2*j*n)*qp(-r, r*r, n) for n in range(J))
def Tn(n, r): return sum((-r)**m/qp(r*r, r*r, m) for m in range(n+1))
print('--- A: Sections 2 and 4')
for r in (mpc('0.35', '0.25'), mpc('-0.4', '0.3')):
    A1, B1, A3, A2 = S4(eps, 1, r), S4(epp, 1, r), S4(eps, 3, r), S4(epp, 3, r)
    e = max(abs(Gf(s*1j, r) - ((1+s*1j)*A1 + (1-s*1j)*B1)/2) + abs(Gf(s*1j*r, r) - ((1+s*1j)*A3 + (1-s*1j)*A2)/2) for s in (1, -1))
    chk('A1  (2.6) at r = ' + mp.nstr(r, 3), e)
    u, v = U(0, r), U(1, r)
    lhs = Gf(1j*r, r)*u - 1j*r*Gf(1j, r)*v
    mid = sum((-1j)**j*r**(j*(j+1)//2)*Gf(1j*r**(j+1), r) for j in range(J))
    rhs = sum((-1j)**n*r**(n*(n+1)//2)*Tn(n, r) for n in range(J))
    chk('A2  Theorem 4.1 (a), both equalities', abs(lhs-mid) + abs(mid-rhs))
    chk('A3  Theorem 4.1 (b), J = -3..4', max(abs(Gf(1j*r**Jx, r)*Gf(-1j*r**(Jx+1), r) + Gf(1j*r**(Jx+1), r)*Gf(-1j*r**Jx, r) - 2) for Jx in range(-3, 5)))

Nn = 80
def mul(a, b):
    c = [0]*Nn
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i+j >= Nn: break
                c[i+j] += x*y
    return c
def inv(a):
    b = [Fraction(0)]*Nn; b[0] = Fraction(1)/a[0]
    for n in range(1, Nn): b[n] = -sum(a[k]*b[n-k] for k in range(1, n+1))/a[0]
    return b
def mono(e, c=1):
    v = [0]*Nn
    if 0 <= e < Nn: v[e] = c
    return v
add = lambda a, b: [x+y for x, y in zip(a, b)]
one = mono(0)
def qp2(m):
    v = one[:]
    for k in range(1, m+1): v = mul(v, add(one, mono(2*k, -1)))
    return v
def poch(n):
    v = one[:]
    for k in range(n): v = mul(v, add(one, mono(2*k+1)))
    return v
def Sx(sg, k):
    v = [Fraction(0)]*Nn; m = 0
    while m*(m+k)//2 < Nn:
        v = add(v, [sg[m % 4]*x for x in mul(mono(m*(m+k)//2), inv(qp2(m)))]); m += 1
    return v
def Ux(j):
    v = [0]*Nn; n = 0
    while n*n+n+2*j*n < Nn:
        v = add(v, [(-1)**n*x for x in mul(mono(n*n+n+2*j*n), poch(n))]); n += 1
    return v
A1, B1, A3, A2 = Sx(eps, 1), Sx(epp, 1), Sx(eps, 3), Sx(epp, 3)
u, v = Ux(0), Ux(1)
T = []; acc = [Fraction(0)]*Nn
for n in range(14):
    acc = add(acc, [(-1)**n*x for x in mul(mono(n), inv(qp2(n)))]); T.append(acc[:])
def tsum(sg):
    w = [Fraction(0)]*Nn; n = 0
    while n*(n+1)//2 < Nn:
        w = add(w, [sg[n % 4]*x for x in mul(mono(n*(n+1)//2), T[n])]); n += 1
    return w
rm = mono(1)
mup = add(mul(A3, u), [-x for x in mul(mul(rm, B1), v)])
mum = add(mul(A2, u), mul(mul(rm, A1), v))
z = lambda a, b: max(abs(x-y) for x, y in zip(a, b))
e = z(mup, tsum(epp)) + z(mum, tsum(eps)) + z(add(mul(A1, A3), mul(A2, B1)), mono(0, 2)) \
    + z([2*x for x in u], add(mul(mup, A1), mul(mum, B1))) + z([2*x for x in mul(rm, v)], add(mul(mum, A3), [-x for x in mul(mup, A2)]))
chk('A4  Theorem 4.1 (c), exact to order %d' % Nn, mpf(float(e)), tol=mpf(10)**(-30))
print('        u   = ' + ' '.join(str(int(x)) for x in u[:16]))
print('        mu+ = ' + ' '.join(str(int(x)) for x in mup[:16]))
print('        mu- = ' + ' '.join(str(int(x)) for x in mum[:16]))
# Corollary 4.3
einf = inv(poch(60))   # 1/(-r; r^2)_inf to order 80
tail = [add(einf, [-x for x in T[n]]) for n in range(14)]
def lead(sg):
    th = [0]*Nn; n = 0
    while n*(n+1)//2 < Nn: th[n*(n+1)//2] += sg[n % 4]; n += 1
    w = mul(th, einf); n = 0
    while n*(n+1)//2 < Nn:
        w = add(w, [-sg[n % 4]*x for x in mul(mono(n*(n+1)//2), tail[n])]); n += 1
    return w
e = z(mup, lead(epp)) + z(mum, lead(eps))
sym = all(epp[(-1-n) % 4] == epp[n % 4] and eps[(-1-n) % 4] == -eps[n % 4] for n in range(8))
chk('A5  Corollary 4.3 (leading terms, exact; the symmetries of eps, eps\')', mpf(float(e)) + (0 if sym else 1), tol=mpf(10)**(-30))

# ---------- parts B, C: the variable t ----------
hp = lambda t, e: t**(mpf(e)/2)
A1f = lambda t: S4(eps, 1, t); B1f = lambda t: S4(epp, 1, t)
A0f = lambda t: sum(epp[m % 4]*t**(m*(m-1)//2)/qp(t*t, t*t, m) for m in range(J))
B0f = lambda t: sum(eps[m % 4]*t**(m*(m-1)//2)/qp(t*t, t*t, m) for m in range(J))
Pi = lambda t: qp(-t, t*t)
fN = lambda v, t: sum((-1)**j*t**(2*j*j)*v**j/qp(t*t, t*t, j) for j in range(J))
th = lambda j, t: sum(t**(-n*n) for n in range(-j, j+1))
ps = lambda j, t: sum((-1)**n*t**(-n*(n+1)) for n in range(0, j+1)) if j >= 0 else 0
Sg = lambda g, t: sum((-1)**k*t**(2*k*k+3*k+1)*g(k, t)/(qp(t*t, t*t, k)*(1+t**(2*k+1))) for k in range(J))
onef = lambda k, t: 1
phi = lambda t: sum(t**(n*n) for n in range(-70, 71))
ft = lambda t: -sum(epp[n % 4]*t**(-n*(n+1)//2)*sum(t**(m*m)/qp(t*t, t*t, m) for m in range(n+1, J)) for n in range(34))
Th1 = lambda t: sum((-1)**j*t**(2*j*j+j)*th(j, t)/qp(t*t, t*t, j) for j in range(J))
Th2 = lambda t: sum((-1)**j*t**(2*j*j+3*j+1)*th(j+1, t)/qp(t*t, t*t, j) for j in range(J))
q0 = lambda t: [-sum((-1)**j*t**(2*j*j+j)*ps(j-1, t)/qp(t*t, t*t, j) for j in range(J)), t*t*sum((-1)**j*t**(2*j*j+3*j)*ps(j, t)/qp(t*t, t*t, j) for j in range(J))]
q1 = lambda t: [sum((-1)**j*t**(2*j*j+j)*(th(j, t)-1)/qp(t*t, t*t, j) for j in range(J))/2, -t*t*sum((-1)**j*t**(2*j*j+3*j)*(th(j+1, t)-1)/qp(t*t, t*t, j) for j in range(J))/2]
print('--- B, C: Sections 6 and 8')
print('        t(t) at t = 0.1: ' + mp.nstr(ft(mpf('0.1')), 18) + '   (-t - t^4 + t^7 + t^11 + t^12 + t^13 + 2t^14 = ' + mp.nstr(-mpf('0.1') - mpf('0.1')**4 + mpf('0.1')**7 + mpf('0.1')**11 + mpf('0.1')**12 + mpf('0.1')**13 + 2*mpf('0.1')**14, 18) + ')')
for t in (mpc('0.3', '0.2'), mpc('-0.25', '0.4'), mpc('0.1', '-0.45')):
    print('    t = ' + mp.nstr(t, 3))
    A1, B1, A0, B0 = A1f(t), B1f(t), A0f(t), B0f(t)
    Gt = lambda x: sum(x**m*t**(m*(m+1)//2)/qp(t*t, t*t, m) for m in range(J))
    e = max(abs(Gt(s*1j/t) - ((1+s*1j)*B0 + (1-s*1j)*A0)/2) for s in (1, -1)) + abs(A1*B0 + A0*B1 - 2)
    chk('B1  (6.4), (6.5)', e)
    Vp = [A1, t*A0]; Vm = [B1, -t*B0]
    chk('C1  Theorem 8.1 (i)', abs(A1 - Pi(t)*fN(t, t)) + abs(A0 + t*Pi(t)*fN(t**3, t)))
    chk('C1  Theorem 8.1 (ii)', ft(t) + Pi(t)*Sg(onef, t))
    chk('C1  Theorem 8.1 (iii)', abs(Th1(t) - phi(t)*B1/Pi(t)) + abs(Th2(t) - phi(t)*B0/Pi(t)))
    al = Sg(th, t)/qp(t*t, t*t)/2; be = ft(t)*Pi(t)/2
    chk('C1  Theorem 8.1 (iv)', max(abs(q0(t)[i] - al*Vp[i] - be*Vm[i]) for i in range(2)))
    nv = [fN(t, t), -t*t*fN(t**3, t)]
    chk('C1  Corollary 8.2', max(abs(nv[i] - Vp[i]/Pi(t)) + abs(q1(t)[i] - (phi(t)*Vm[i] - Vp[i])/(2*Pi(t))) for i in range(2)))
    w = -t; Q = t*t
    h = lambda zz: sum(zz**m*w**(m*(m+1)//2)/qp(Q, Q, m) for m in range(J))
    n_ = lambda i: sum(w**(2*j*j+(2*i+1)*j)/qp(Q, Q, j) for j in range(J))
    thw = lambda j: sum((-1)**n*w**(-n*n) for n in range(-j, j+1))
    psw = lambda j: sum((-1)**n*w**(-n*(n+1)) for n in range(0, j+1)) if j >= 0 else 0
    e = abs(A1 - h(-1)) + abs(B1 - h(1)) + abs(A0 - h(-1/w)) + abs(B0 - h(1/w)) + abs(fN(t, t) - n_(0)) + abs(fN(t**3, t) - n_(1)) \
        + abs(Pi(t) - qp(w, Q)) + abs(Pi(t) - 1/qp(-w, w)) + abs(th(3, t) - thw(3)) + abs(ps(4, t) - psw(4)) \
        + abs(ft(t) + sum(w**(-n*(n+1)//2)*sum((-1)**m*w**(m*m)/qp(Q, Q, m) for m in range(n+1, J)) for n in range(34))) \
        + abs(Sg(th, t) + sum(w**(2*k*k+3*k+1)*thw(k)/(qp(Q, Q, k)*(1-w**(2*k+1))) for k in range(J)))
    chk('C2  (8.3), the base -t', e)
    gb = lambda N, m: qp(w, w, N)/(qp(w, w, m)*qp(w, w, N-m))
    e = 0
    for N in range(10):
        j = N//2
        e += abs(sum(gb(N, m)*(-1)**m for m in range(N+1)) - (qp(w, Q, j) if N % 2 == 0 else 0))
        e += abs(sum(gb(N, m)*(-w)**m for m in range(N+1)) - qp(w, w, N)/qp(Q, Q, j))
    chk('C3  Lemma 8.3 (ii), N <= 9', e)
    Ni = lambda i, g: sum(w**(2*j*j+(2*i+1)*j)*g(j)/qp(Q, Q, j) for j in range(J))
    Ups = lambda i: Ni(i, thw); Psi = lambda i: Ni(i, lambda j: psw(j+i-1))
    L = lambda Y, i: Y(i) - Y(i+1) - w**(2*i+3)*Y(i+2)
    e = max(abs(L(n_, i)) + abs(L(Ups, i) + 2*w**(2*i+2)*qp(Q, Q)/qp(Q, Q, i+1)) + abs(L(Psi, i) + (-1)**i*w**(-i*(i+1))*Pi(t))*abs(w)**(i*(i+1)) for i in range(5))
    chk('C4  Lemma 8.6, i = 0..4 (the third relative to |w|^{-i(i+1)})', e)
    r1 = Pi(t)*sum(w**(2*k*k+3*k)/(qp(Q, Q, k)*(1-w**(2*k+1))) for k in range(J))
    r2 = Pi(t)*sum(w**(2*k*k+3*k)*thw(k)/(qp(Q, Q, k)*(1-w**(2*k+1))) for k in range(J))
    e = abs(n_(0)*Psi(1) - n_(1)*Psi(0) - r1) + abs(Ni(0, thw)*Psi(1) - Ni(1, lambda j: thw(j+1))*Psi(0) - r2)
    chk('C5  (8.9), (8.10)', e)
print('%d checks, %d passed; %.0f s' % (len(results), sum(results), time.time() - t0))
