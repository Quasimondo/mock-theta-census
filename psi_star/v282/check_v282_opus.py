# Independent check of addendum v282 (Claude Opus 5.5, 27 Dec 2026). Own code, nothing imported from
# verify_bilateral_zfamily.py.
import sys, math, cmath
from fractions import Fraction as Fr
res = []
def rep(name, ok, info=''):
    res.append(bool(ok)); print(('ok   ' if ok else 'FAIL ') + name + ('  ' + info if info else '')); sys.stdout.flush()
# ======== Part A: exact integer series in q (truncated at q^N), with rational offsets where needed
N = 260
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
            bi = b
            for j in range(N + 1 - i):
                if bi[j]: out[i + j] += ai*bi[j]
    return out
def inv(a):
    assert abs(a[0]) == 1
    out = z(); out[0] = a[0]
    for n in range(1, N + 1):
        out[n] = -a[0]*sum(a[k]*out[n - k] for k in range(1, n + 1) if a[k])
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
def pinf(c, e, step): return poch(c, e, step, N//max(step, 1) + 2)
def eq(a, b): return all(a[i] == b[i] for i in range(N + 1))
qq = pinf(1, 1, 1); q2 = pinf(1, 2, 2); q4 = pinf(1, 4, 4)
mq = pinf(-1, 1, 1)                                  # (-q; q)_inf
def prod_res(base_sign, res_list, mod):              # prod over m >= 1, m = r mod `mod`, of (1 - (base_sign q)^m)
    out = mono(0)
    for m in range(1, N + 1):
        if m % mod in res_list: out = mul(out, one_minus(base_sign**m, m))
    return out
def subs_pow(a, k):                                  # a(q) -> a(q^k)
    out = z()
    for i, v in enumerate(a):
        if k*i <= N: out[k*i] += v
    return out
def subs_neg(a): return [v*(-1)**i for i, v in enumerate(a)]
Gq = inv(prod_res(1, [1, 4], 5)); Hq = inv(prod_res(1, [2, 3], 5))
G_mq, H_mq = subs_neg(Gq), subs_neg(Hq)
G_q4, H_q4 = subs_pow(Gq, 4), subs_pow(Hq, 4)
th3 = z(); th4 = z(); psi = z()
for n in range(-20, 21):
    if n*n <= N: th3[n*n] += 1; th4[n*n] += (-1)**(n % 2)
for n in range(0, 30):
    if n*(n + 1)//2 <= N: psi[n*(n + 1)//2] += 1
psi_q2 = subs_pow(psi, 2)
# the four fifth-order functions and the two bilateral series from their definitions
def fz(c, e):        # f(c q^e; q) = sum_k c^k q^{k^2 + e k}/(-q;q)_k, e >= 0
    out = z(); k = 0
    while k*k + e*k <= N:
        out = add(out, sc(mul(mono(k*k + e*k), inv(poch(-1, 1, 1, k))), c**k)); k += 1
    return out
def Fz(c, e):        # F(c q^e; q) = sum_n c^n q^{n(n+1)/2 + e n}(-q;q)_n
    out = z(); n = 0
    while n*(n + 1)//2 + e*n <= N:
        out = add(out, sc(mul(mono(n*(n + 1)//2 + e*n), poch(-1, 1, 1, n)), c**n)); n += 1
    return out
f0, f1, psi1 = fz(1, 0), fz(1, 1), Fz(1, 0)
psi0 = z()
n = 0
while (n + 1)*(n + 2)//2 <= N:
    psi0 = add(psi0, mul(mono((n + 1)*(n + 2)//2), poch(-1, 1, 1, n))); n += 1
def B0_direct(e):    # B_0(q^e; q) = sum_{k in Z} q^{k^2 + e k}/(-q;q)_k, with (-q;q)_{-m} = q^{m(m-1)/2}/(2(-q;q)_{m-1})
    out = fz(1, e)
    m = 1
    while m*m - e*m - m*(m - 1)//2 <= N + 5 and m < 60:
        ex = m*m - e*m - m*(m - 1)//2
        if ex >= 0: out = add(out, sc(mul(mono(ex), poch(-1, 1, 1, m - 1)), 2))
        m += 1
    return out
B01, B0q = B0_direct(0), B0_direct(1)
rep('Lemma P392 (1) at z = 1, q: B_0 = f_0 + 2 psi_0 and f_1 + 2 psi_1 from the bilateral definition (exact to q^260)',
    eq(B01, add(f0, sc(psi0, 2))) and eq(B0q, add(f1, sc(psi1, 2))))
# Theorem 323 (2): Watson's forms; Theorem 324: unary-theta forms and bridges
w1 = add(mul(th3, G_mq), sc(mul(mono(1), mul(psi_q2, H_q4)), 2))
w3 = add(mul(th3, H_mq), sc(mul(psi_q2, G_q4), 2))
rep('Theorem 323 (2): B_0(1) = th3 G(-q) + 2q psi(q^2) H(q^4), B_0(q) = th3 H(-q) + 2 psi(q^2) G(q^4)', eq(B01, w1) and eq(B0q, w3))
pref = mul(q2, inv(mul(qq, mul(qq, qq))))
R1 = z(); R3 = z()
for n in range(-12, 13):
    e1 = n*(5*n + 1)//2; e3 = n*(5*n + 3)//2
    if 0 <= e1 <= N: R1[e1] += 10*n + 1
    if 0 <= e3 <= N: R3[e3] += 10*n + 3
rep('Theorem 324: f_0 + 2psi_0 = (q^2;q^2)/(q;q)^3 sum (10n+1) q^{n(5n+1)/2}, f_1 + 2psi_1 likewise with (10n+3) (exact to q^260, beyond the Sturm bound 144)',
    eq(B01, mul(pref, R1)) and eq(B0q, mul(pref, R3)))
rep('Theorem 324: the two Bajpai bridge identities (exact)',
    eq(add(mul(th3, G_mq), sc(mul(th4, Gq), -1)), sc(mul(mono(1), mul(psi_q2, H_q4)), 2)) and
    eq(add(mul(th3, H_mq), mul(th4, Hq)), sc(mul(psi_q2, G_q4), 2)))
# Theorem 323 (1): U-evaluations
def U0(e):           # U_0(q^e; q) = sum_r q^{r^2 + r - e r}/(q;q)_{2r}
    out = z(); r = 0
    while r*r + r - e*r <= N:
        out = add(out, mul(mono(r*r + r - e*r), inv(poch(1, 1, 1, 2*r)))); r += 1
    return out
def U1(e):
    out = z(); r = 0
    while r*r + 2*r + 1 - e*r <= N:
        out = add(out, mul(mono(r*r + 2*r + 1 - e*r), inv(poch(1, 1, 1, 2*r + 1)))); r += 1
    return out
rep('Theorem 323 (1): U_0(1) = (-q;q) G(-q), U_1(1) = (-q;q) q H(q^4), U_0(q) = (-q;q) G(q^4), U_1(q) = (-q;q) q H(-q)',
    eq(U0(0), mul(mq, G_mq)) and eq(U1(0), mul(mq, mul(mono(1), H_q4))) and eq(U0(1), mul(mq, G_q4)) and eq(U1(1), mul(mq, mul(mono(1), H_mq))))
# Pairs C and D
def alphaC(n):
    if n == 0: return mono(0)
    k, r = divmod(n, 3)
    if r == 0: return add(mono(6*k*k - k), mono(6*k*k + k))
    if r == 1: return sc(mono(6*k*k + 5*k + 1), -1)
    return sc(mono(6*k*k + 7*k + 2), -1)
def alphaD(n):
    if n == 0: return mono(0)
    k, r = divmod(n, 3)
    if r == 0: return mono(6*k*k + k)
    if r == 1: return sc(add(mono(6*k*k + 5*k + 1), mono(6*k*k + 7*k + 2)), -1)
    return mono(6*k*k + 11*k + 5)
ok = True
for n in range(0, 11):
    lhsC = inv(poch(1, 1, 1, 2*n)); rhsC = z()
    lhsD = mul(one_minus(1, 1), inv(poch(1, 1, 1, 2*n + 1))); rhsD = z()
    for r in range(n + 1):
        rhsC = add(rhsC, mul(alphaC(r), inv(mul(poch(1, 1, 1, n - r), poch(1, 1, 1, n + r)))))
        rhsD = add(rhsD, mul(alphaD(r), inv(mul(poch(1, 1, 1, n - r), poch(1, 2, 1, n + r)))))
    ok &= eq(lhsC, rhsC) and eq(lhsD, rhsD)
rep('Theorem 323 proof: Pair C (a = 1) and Pair D (a = q) are Bailey pairs for n <= 10 (exact)', ok)
# Theorem 323 (3): the lattice recursion with integer Laurent polynomials, for -4 <= m <= 6 (series with offset)
def B0_lattice(m):   # B_0(q^m; q) as (offset, series): sum_k q^{k^2 + m k}/(-q;q)_k; minimum exponent of k^2 + mk is about -m^2/4
    off = -m*m - 2
    out = [0]*(N + 1)
    for k in range(0, 40):
        ex = k*k + m*k - off
        if 0 <= ex <= N:
            t = mul(mono(ex), inv(poch(-1, 1, 1, k))); out = add(out, t)
    for mm in range(1, 40):
        ex = mm*mm - m*mm - mm*(mm - 1)//2 - off
        if 0 <= ex <= N:
            out = add(out, sc(mul(mono(ex), poch(-1, 1, 1, mm - 1)), 2))
    return off, out
# P_m, Q_m as dicts exponent -> coeff
def lpoly_recursion(mmax, mmin):
    P = {0: {0: 1}, 1: {}}; Q = {0: {}, 1: {0: 1}}
    def comb(X, Y, sh):
        d = {}
        for D_ in (X, Y):
            for e, c in D_.items(): d[e + sh] = d.get(e + sh, 0) + c
        return {e: c for e, c in d.items() if c}
    for m in range(0, mmax - 1):
        P[m + 2] = comb(P[m], P[m + 1], -m - 1); Q[m + 2] = comb(Q[m], Q[m + 1], -m - 1)
    for m in range(-1, mmin - 1, -1):          # X_m = q^{m+1} X_{m+2} - X_{m+1}
        P[m] = {e: c for e, c in ({**{e + m + 1: c for e, c in P[m + 2].items()}}).items()}
        for e, c in P[m + 1].items(): P[m][e] = P[m].get(e, 0) - c
        Q[m] = {e + m + 1: c for e, c in Q[m + 2].items()}
        for e, c in Q[m + 1].items(): Q[m][e] = Q[m].get(e, 0) - c
    return P, Q
P_, Q_ = lpoly_recursion(7, -4)
ok = True
for m in range(-4, 7):
    off, ser = B0_lattice(m)
    comb_ = [0]*(N + 1)
    for (poly, base) in ((P_[m], B01), (Q_[m], B0q)):
        for e, c in poly.items():
            sh = e - off
            for i in range(N + 1):
                if 0 <= i - sh <= N: comb_[i] += c*base[i - sh]
    lim = N - 60
    ok &= all(ser[i] == comb_[i] for i in range(lim))
rep('Theorem 323 (3): B_0(q^m; q) = P_m B_0(1) + Q_m B_0(q) with the recursion X_{m+2} = q^{-m-1}(X_m + X_{m+1}), -4 <= m <= 6 (exact)', ok)
# eta / theta rewritings of Lemma P393 (series with rational offsets)
class S:
    def __init__(s, off, ser): s.off = Fr(off); s.ser = ser
    def __mul__(s, o): return S(s.off + o.off, mul(s.ser, o.ser))
    def inv(s): return S(-s.off, inv(s.ser))
    def __eq__(s, o):
        d = s.off - o.off
        if d.denominator != 1: return False
        d = int(d); a, b = s.ser, o.ser
        return all((a[i - d] if 0 <= i - d <= N else 0) == (b[i] if i <= N else 0) for i in range(max(0, d), N - abs(d) - 5))
def eta(m): return S(Fr(m, 24), subs_pow(qq, m))
def Theta5(r, k=1):   # Theta_{5,r}(k tau) = sum (-1)^n q^{k(10n+5-2r)^2/40}
    lo = Fr(k*(5 - 2*r)**2, 40); ser = z()
    for n in range(-15, 16):
        e = Fr(k*(10*n + 5 - 2*r)**2, 40) - lo
        if e.denominator == 1 and e <= N: ser[int(e)] += (-1)**(n % 2)
    return S(lo, ser)
def Theta10(r):       # sum (-1)^n q^{(5n + (5-r)/2)^2/5}
    h = Fr(5 - r, 2); lo = h*h/5; ser = z()
    for n in range(-15, 16):
        e = (5*n + h)**2/5 - lo
        if e.denominator == 1 and e <= N: ser[int(e)] += (-1)**(n % 2)
    return S(lo, ser)
E1 = eta(1)*eta(1)*eta(1)*eta(1)*eta(1)*eta(5)*(eta(2)*eta(2)).inv()
E2 = eta(1)*eta(1)*eta(1)*eta(4)*eta(4)*eta(20)*(eta(2)*eta(2)).inv()
E3 = eta(1)*eta(2)*eta(2)*eta(2)*(eta(4)*eta(4)*eta(20)).inv()
pre = eta(1)*eta(1)*eta(1)*eta(2).inv()
two = S(0, sc(mono(0), 2)); mone = S(0, sc(mono(0), -1))
W11 = pre*S(Fr(-1, 60), th3)*S(0, G_mq);  W12 = two*pre*S(Fr(59, 60), mul(psi_q2, H_q4))
W31 = pre*S(Fr(11, 60), th3)*S(0, H_mq);  W32 = two*pre*S(Fr(11, 60), mul(psi_q2, G_q4))
T11 = pre*S(Fr(-1, 60), th4)*S(0, Gq);    T31 = mone*pre*S(Fr(11, 60), th4)*S(0, Hq)
ok = (W11 == E3*Theta10(1)*Theta5(2, 4)) and (W12 == two*E2*Theta5(2, 4).inv()) and (W31 == E3*Theta10(3)*Theta5(1, 4)) \
     and (W32 == two*E2*Theta5(1, 4).inv()) and (T11 == E1*Theta5(1).inv()) and (T31 == mone*E1*Theta5(2).inv())
rep('Lemma P393: the six eta/theta rewritings of W_{1,1}, W_{1,2}, W_{3,1}, W_{3,2}, T_{1,1}, T_{3,1} (exact, offsets included)', ok)
# psi_0^* sign: docs/formulas.md defines psi_0^*(q) = sum (-1)^n q^{(n+1)(n+2)/2}(-q;q)_n
psi0s = z(); n = 0
while (n + 1)*(n + 2)//2 <= N:
    psi0s = add(psi0s, sc(mul(mono((n + 1)*(n + 2)//2), poch(-1, 1, 1, n)), (-1)**n)); n += 1
rep('notation: psi_0^*(q) = +q F(-q; q) (docs/formulas.md), so the notation line of v282 ("-q F(-q; q) = psi_0^*") has the wrong sign; B_0(-1) = f_0^* - 2psi_0^* is right with +',
    eq(psi0s, mul(mono(1), Fz(-1, 1))))
# ======== Part B: Lemma P392 for general complex z, q (mpmath)
from mpmath import mp, mpf, mpc, exp as mexp, log as mlog, pi as mpi, sqrt as msqrt, sin as msin, cos as mcos, polylog, clsin, fabs, re as mre, im as mim, findroot, quad, inf
mp.dps = 40
def poch_m(a, q, n):
    r = mpc(1)
    if n >= 0:
        for k in range(n): r *= 1 - a*q**k
    else:
        for k in range(1, -n + 1): r /= 1 - a*q**(-k)
    return r
def B0n(zz, q, K=60): return sum(zz**k*q**(k*k)/poch_m(-q, q, k) for k in range(-K, K + 1))
def Bn(zz, q, K=80): return sum(zz**n*q**(n*(n + 1)//2)*poch_m(-q, q, n) for n in range(-K, K + 1))
def fn(zz, q, K=60): return sum(zz**k*q**(k*k)/poch_m(-q, q, k) for k in range(0, K + 1))
def Fn(zz, q, K=80): return sum(zz**n*q**(n*(n + 1)//2)*poch_m(-q, q, n) for n in range(0, K + 1))
def Th0(zz, q, K=40): return sum(zz**j*q**(j*j) for j in range(-K, K + 1))
def Th1(zz, q, K=40): return sum(zz**j*q**(j*j + j) for j in range(-K, K + 1))
def U0n(zz, q, K=60): return sum(zz**(-r)*q**(r*r + r)/poch_m(q, q, 2*r) for r in range(K))
def U1n(zz, q, K=60): return sum(zz**(-r)*q**(r*r + 2*r + 1)/poch_m(q, q, 2*r + 1) for r in range(K))
ok = True; worst = 0
for (zz, q) in ((mpc('0.7', '-1.3'), mpc('0.35', '0.42')), (mpc('-2.5', '0.4'), mpc('-0.3', '0.5')), (mpc('0.05', '0.11'), mpc('0.6', '-0.1'))):
    vals = [abs(B0n(zz, q) - fn(zz, q) - 2*q/zz*Fn(q/zz, q)),
            abs(Bn(zz, q) - B0n(q/zz, q)/(2*zz)), abs(Bn(zz, q) - Fn(zz, q) - fn(q/zz, q)/(2*zz)),
            abs(B0n(zz, q) + B0n(q*zz, q) - q*zz*B0n(q*q*zz, q)),
            abs(Bn(zz, q) - q*zz*Bn(q*zz, q) - q*q*zz*Bn(q*q*zz, q)),
            abs(fn(zz, q) + fn(q*zz, q) - q*zz*fn(q*q*zz, q) - 2),
            abs(B0n(zz, q) - (Th0(zz, q)*U0n(zz, q) + Th1(zz, q)*U1n(zz, q))/poch_m(-q, q, 400))]
    worst = max(worst, max(float(v) for v in vals))
q = mpc('0.4', '0.3'); qi = poch_m(q, q, 600); mqi = poch_m(-q, q, 600)
v1 = abs(B0n(-1, q) - qi/mqi**2*sum((-1)**r*q**(r*r + r)/poch_m(q, q, 2*r) for r in range(60)))
v2 = abs(B0n(-q, q) + qi/mqi**2*sum((-1)**r*q**(r*r + r)/poch_m(q, q, 2*r + 1) for r in range(60)))
rep('Lemma P392 (1)-(3) at three random (z, q), including |z| small and large: splitting, duality, the three q-difference equations, the theta-U decomposition; the z = -1, -q single sums',
    worst < 1e-30 and v1 < 1e-30 and v2 < 1e-30, 'max residual %.1e; %.1e, %.1e' % (worst, float(v1), float(v2)))
# ======== Part C: Lemma P393 numerically: the cusp orders (slopes of log|f|gamma|) and the multiplier nu_s on Gamma
import numpy as np
TP = 2j*np.pi
def P2(x): x = x - math.floor(x); return x*x - x + 1/6
def lsum(tau, start, step):           # sum_{n>=0} log(1 - e^{2 pi i tau (start + n step)})
    im = (tau*step).imag
    nmax = int(45/(2*np.pi*im)) + 5
    n = np.arange(nmax)
    return np.sum(np.log(1 - np.exp(TP*tau*(start + n*step))))
def leta(m, tau): return TP*m*tau/24 + lsum(tau, m, m)
def letadr(d, r, m, tau): return TP*m*tau*d/2*P2(r/d) + lsum(tau, m*r, m*d) + lsum(tau, m*(d - r), m*d)
def lTheta5(r, k, tau): return leta(5*k, tau) + letadr(5, r, k, tau)
def lTheta10(r, tau): return leta(10, tau) + letadr(10, r, 1, tau)
def lE1(tau): return 5*leta(1, tau) + leta(5, tau) - 2*leta(2, tau)
def lE2(tau): return 3*leta(1, tau) + 2*leta(4, tau) + leta(20, tau) - 2*leta(2, tau)
def lE3(tau): return leta(1, tau) + 3*leta(2, tau) - 2*leta(4, tau) - leta(20, tau)
LF = {'W11': lambda t: lE3(t) + lTheta10(1, t) + lTheta5(2, 4, t), 'W12': lambda t: np.log(2) + lE2(t) - lTheta5(2, 4, t),
      'T11': lambda t: lE1(t) - lTheta5(1, 1, t), 'W31': lambda t: lE3(t) + lTheta10(3, t) + lTheta5(1, 4, t),
      'W32': lambda t: np.log(2) + lE2(t) - lTheta5(1, 4, t), 'T31': lambda t: lE1(t) - lTheta5(2, 1, t)}
table = {(1, 1): (Fr(1, 10), Fr(1, 10), Fr(3, 20), Fr(1, 10), Fr(1, 10), Fr(3, 20)), (1, 2): (Fr(9, 40), Fr(1, 40), Fr(1, 40), Fr(9, 40), Fr(1, 40), Fr(1, 40)),
         (1, 4): (Fr(1, 40), Fr(9, 40), Fr(1, 40), Fr(1, 40), Fr(9, 40), Fr(1, 40)), (1, 5): (Fr(3, 20), Fr(3, 20), Fr(3, 20), Fr(1, 10), Fr(1, 10), Fr(7, 20)),
         (2, 5): (Fr(1, 10), Fr(1, 10), Fr(7, 20), Fr(3, 20), Fr(3, 20), Fr(3, 20)), (1, 10): (Fr(41, 40), Fr(1, 40), Fr(1, 40), Fr(9, 40), Fr(9, 40), Fr(9, 40)),
         (3, 10): (Fr(9, 40), Fr(9, 40), Fr(9, 40), Fr(41, 40), Fr(1, 40), Fr(1, 40)), (1, 20): (Fr(1, 40), Fr(41, 40), Fr(1, 40), Fr(9, 40), Fr(9, 40), Fr(9, 40)),
         (3, 20): (Fr(9, 40), Fr(9, 40), Fr(9, 40), Fr(1, 40), Fr(41, 40), Fr(1, 40))}
names = ['W11', 'W12', 'T11', 'W31', 'W32', 'T31']
bad = []; mx = 0
for (a, c), vals in table.items():
    g, b, d = None, None, None
    # gamma = (a b; c d) with a d - b c = 1
    for dd in range(1, 400):
        if (a*dd - 1) % c == 0: d = dd; b = (a*dd - 1)//c; break
    for nm, v in zip(names, vals):
        L = []
        for Y in (10.0, 20.0):
            tau = 1j*Y; gt = (a*tau + b)/(c*tau + d)
            L.append((LF[nm](gt) - 1.5*np.log(c*tau + d)).real)
        vn = -(L[1] - L[0])/(2*np.pi*10.0)
        mx = max(mx, abs(vn - float(v)))
        if abs(vn - float(v)) > 0.005: bad.append((a, c, nm, round(vn, 4), str(v)))
rep('Lemma P393 (1): the 54 invariant cusp orders of the table, measured as slopes of log|(c tau + d)^{-3/2} f(gamma tau)| at Im tau = 10, 20 (all >= 1/40)',
    not bad, 'max deviation %.4f; %s' % (mx, bad[:4]))
# multiplier on Gamma: f(gamma tau) = nu_s(gamma) (c tau + d)^{3/2} f(tau), nu_s = (40c/d) e^{2 pi i s^2 b d/40}, c, d > 0; R_s in mpmath
from sympy import jacobi_symbol
def Rs_mp(s, tau):
    return sum((10*n + s)*mexp(2j*mpi*tau*mpf((10*n + s)**2)/40) for n in range(-400, 401))
def lin(nm, tau): return complex(np.exp(LF[nm](complex(tau))))
okm = True; worst = 0
mats = []
for (c, d) in ((160, 21), (160, 41), (320, 61), (480, 101), (160, 81)):
    a = pow(d, -1, c); b = (a*d - 1)//c
    assert a % 20 == 1 and d % 20 == 1 and a*d - b*c == 1
    mats.append((a, b, c, d))
mats.append((mats[0][0], mats[0][1] + 3*mats[0][0], mats[0][2], mats[0][3] + 3*mats[0][2]))   # gamma T^3
for (a, b, c, d) in mats:
    tau = complex(-d, 1.0)/c                      # c tau + d = i
    gt = (a*tau + b)/(c*tau + d)
    aut = cmath.exp(1.5*cmath.log(c*tau + d))
    for s, group in ((1, ['W11', 'W12', 'T11']), (3, ['W31', 'W32', 'T31'])):
        nu = int(jacobi_symbol((40*c) % d, d))*cmath.exp(2j*math.pi*s*s*b*d/40)
        for nm in group:
            r_ = lin(nm, gt)/(aut*lin(nm, tau))
            worst = max(worst, abs(r_/nu - 1))
        mp.dps = 25
        rr = complex(Rs_mp(s, gt)/(aut*Rs_mp(s, tau)))
        worst = max(worst, abs(rr/nu - 1))
okm = worst < 1e-8
rep('Lemma P393 (2): W, T and R_s transform with nu_s(gamma) = (40c/d) e^{2 pi i s^2 bd/40} for 6 matrices of Gamma_1(20) cap Gamma_0(160) (c up to 480)', okm, 'max relative error %.1e' % worst)
# all cusps a/c with c <= 20, and a few with c = 40, 160: the minimum invariant order of the six products
mn = (9, None)
cusps = [(a, c) for c in range(1, 21) for a in range(0 if c == 1 else 1, c if c > 1 else 1) if math.gcd(a, c) == 1] + [(1, 40), (3, 40), (7, 40), (1, 160), (13, 160)]
for (a, c) in cusps:
    d = next(dd for dd in range(1, 2000) if (a*dd - 1) % c == 0); b = (a*dd - 1)//c if False else (a*d - 1)//c
    for nm in names:
        L = []
        for Y in (10.0, 20.0):
            tau = 1j*Y; gt = (a*tau + b)/(c*tau + d)
            L.append((LF[nm](gt) - 1.5*np.log(c*tau + d)).real)
        vn = -(L[1] - L[0])/(2*np.pi*10.0)
        if vn < mn[0]: mn = (vn, (a, c, nm))
rep('Lemma P393 (1): minimum measured invariant order over all %d cusps a/c with c <= 20 and five with c = 40, 160: >= 1/40' % len(cusps), mn[0] > 1/40 - 0.004, 'min %.4f at %s' % mn)
# ======== Part D: Lemma P394
def Vbound(e):
    s, t = math.sin(e), math.tan(e)
    return 1.0 if abs(e - math.pi/2) < 1e-12 else (1 + math.exp(-math.pi*t)/(1 - math.exp(-math.pi*t/2)))/s
# (i) total variation of phi equals at most V(eps); (ii) g_2(u) <= 0.9 u^2 s, on a grid
okTV = True; okg = True; worst_g = -1e9
for ed in [10, 11, 12, 15, 20, 30, 45, 60, 75, 89]:
    e = math.radians(ed); s, c = math.sin(e), math.cos(e); w_ = complex(-s, c)
    vmax = 60/s; nv = 400000; v = np.linspace(0, vmax, nv + 1); dv = vmax/nv
    phi = -np.log(np.abs(1 + np.exp(w_*v)))
    TV = np.sum(np.abs(np.diff(phi)))
    okTV &= TV <= Vbound(e) + 1e-9
    g2 = np.concatenate([[0], np.cumsum((phi[1:] + phi[:-1])/2*dv)])
    m = np.max(g2 - 0.9*v*v*s); worst_g = max(worst_g, m); okg &= m <= 1e-12
rep('Lemma P394 step 1: the total variation of phi(v) = -log|1 + e^{(-s+ic)v}| is <= V(eps) (eps from 10 to 89 degrees, numerical)', okTV)
rep('Lemma P394 step 2: g_2(u; eps) <= (9/10) u^2 sin(eps) for all u (grid)', okg, 'max of g_2 - 0.9u^2 s: %.2e' % worst_g)
# (iii) the bound itself, |w| = 1 and |w| < 1, several eps and |x|
mp.dps = 20
mxr = 0
for ed in (10, 13, 20, 35, 60, 89.9):
    for rx in (0.3, 0.05, 0.01):
        xx = rx*mexp(1j*mpi*ed/180); q = mexp(2j*mpi*xx)
        for w_ in (1, -1, 1j, mexp(1j*2.3), mpf('0.5')):
            K = int(8/math.sqrt(float(rx)*math.sin(math.radians(ed)))) + 20
            val = abs(sum(w_**k*q**(k*k)/poch_m(-q, q, k) for k in range(K)))
            bnd = math.exp(Vbound(math.radians(ed)))*(1 + math.sqrt(5)/(2*math.sqrt(rx*math.sin(math.radians(ed)))))
            mxr = max(mxr, float(val)/bnd)
rep('Lemma P394: |f(w; e^{2 pi i x})| <= e^{V(eps)}(1 + sqrt5/(2 sqrt(|x| sin eps))) on 90 sample points (ratio well below 1)', mxr < 1, 'max ratio %.4f' % mxr)
# ======== Part E: Theorem 325, Corollary 150 (numbers), Corollary 151
mp.dps = 30
def W0(a):
    r1 = (-1 + msqrt(1 + 4*mexp(-2j*mpi*a)))/2; r2 = (-1 - msqrt(1 + 4*mexp(-2j*mpi*a)))/2
    return r1 if mim(r1) > 0 else r2
def growth(a):
    W = W0(a); w = mlog(W)
    V = -w**2/2 + 2j*mpi*(1 - a)*w + polylog(2, -W)
    return W, w, V
def rg(a, ed):
    W, w, V = growth(mpf(a)); e = mpi*ed/180
    return float(mcos(e)*(-mim(V)) + msin(e)*mre(V + mpi**2/12))
okc = abs(rg(0.5, 17) - 0.008729) < 1e-5 and abs(float(mpi**2/60*msin(mpi/18)) - 0.028564) < 1e-6
crit = float(__import__('mpmath').degrees(__import__('mpmath').atan(3*clsin(2, mpi/3)/mpi**2)))
mn = min(rg(a, ed) for a in [0.5 + 0.02*i for i in range(25)] + [0.999] for ed in [10, 11, 12, 13, 14, 15, 16, 17])
conc = all(rg(a - 0.01, ed) + rg(a + 0.01, ed) - 2*rg(a, ed) < 0 for a in [0.52 + 0.04*i for i in range(12)] for ed in (10, 13.5, 17))
rep('Theorem 325 (2): r_g(1/2, 17) = 0.008729, r_g(1, 10) = pi^2/60 sin 10 = 0.028564, critical angle %.4f; r_g concave in a and > 0 on [1/2, 1) x [10, 17] (grid min %.5f)' % (crit, mn),
    okc and abs(crit - 17.1453) < 1e-4 and conc and mn > 0)
def Bnum(a, xx, K):
    zz = mexp(2j*mpi*a); q = mexp(2j*mpi*xx)
    F = mpc(0); pc = mpc(1)
    for n in range(K):
        F += zz**n*q**(n*(n + 1)//2)*pc; pc *= (1 + q**(n + 1))
    f = mpc(0); pc = mpc(1); w_ = q/zz
    for k in range(K):
        f += w_**k*q**(k*k)/pc; pc *= (1 + q**(k + 1))
    return F + f/(2*zz)
rows = []; ok = True
for (a, ed) in ((0.5, 12), (0.7, 15), (0.9, 10), (0.25, 168)):
    errs = []
    for rx in (mpf('0.02'), mpf('0.01'), mpf('0.005')):
        xx = rx*mexp(1j*mpi*ed/180)
        aa = a if ed < 90 else 1 - a
        xr = xx if ed < 90 else -__import__('mpmath').conj(xx)
        W, w, V = growth(mpf(aa)); t = -2j*mpi*xr
        T = (1 + W)*msqrt(W)*msqrt(mpi/(t*(1 + 2*W)))*mexp((V + mpi**2/12)/t)
        if ed > 90: T = __import__('mpmath').conj(T)
        B = Bnum(mpf(a), xx, 500)
        r_ = B/T
        errs.append(float(min(abs(r_ - 1), abs(r_ + 1))))
    ok &= errs[2] < errs[1] < errs[0] and errs[2] < 0.03
    rows.append('a=%.2f, %d deg: %.4f %.4f %.4f' % (a, ed, *errs))
rep('Theorem 325 (1): B(e^{2 pi i a}; e^{2 pi i x}) = T_grow(1 + O(|x|)) on four rays (|x| = 0.02, 0.01, 0.005; relative errors)', ok, '; '.join(rows))
# Corollary 151
def diff_fb(zeta, zz, r, K=6000):
    q = r*zeta; w_ = q/zz; F = mpc(0); pc = mpc(1)
    for n in range(K):
        term = w_**n*q**(n*(n + 1)//2)*pc; F += term
        if n > 50 and abs(term) < mpf(10)**-25: break
        pc *= (1 + q**(n + 1))
    return -2*q/zz*F
def lim151(zeta, zz, k):
    s = mpc(0); pc = mpc(1)
    for n in range(k):
        s += (zeta/zz)**n*zeta**(n*(n + 1)//2)*pc; pc *= (1 + zeta**(n + 1))
    return -2*zeta/zz*s
ok = True; info = []
for (h, k, zz) in ((1, 2, mexp(2j*mpi*mpf('0.37'))), (1, 3, mexp(2j*mpi*mpf('0.37'))), (1, 2, mpf('1.7')), (3, 4, mpc('0.3', '1.2')), (1, 1, mpf('0.6'))):
    zeta = mexp(2j*mpi*h/(2*k)); L = lim151(zeta, zz, k)
    e = [float(abs(diff_fb(zeta, zz, mpf(r)) - L)) for r in ('0.99', '0.999', '0.9999')]
    ok &= e[2] < e[1] < e[0] and e[2] < 1e-2
    info.append('zeta = e(%d/%d), z = %s: %.1e %.1e %.1e' % (h, 2*k, mp.nstr(zz, 3), *e))
g = [float(abs(diff_fb(mpf(-1), 1j/10, mpf(r)))) for r in ('0.9', '0.99', '0.999')]
rep('Corollary 151: radial limits of f(z; q) - B_0(z; q) at zeta = e(1/4), e(1/6), e(3/8), -1 for |z| >= 1 and z = 0.6 at zeta = -1 (errors at r = 0.99, 0.999, 0.9999); at zeta = -1, z = i/10 the difference grows (%.2g, %.2g, %.2g)' % tuple(g),
    ok and g[2] > g[1] > g[0], '; '.join(info))
print('all pass' if all(res) else '%d FAIL' % res.count(False))
