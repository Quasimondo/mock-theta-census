"""Addendum v166: the classes (1,-1,2) and (1,1,2) as sums over the shifted fifth-order family.
python3 shifted.py     about 2 minutes; python-flint

Notation.  Phi(e) = sum_n q^{n^2+en/2}/(-q)_n (e even), f0 = Phi(0), f1 = Phi(2);
sigma_r = sum_m q^{m(m-1)/2+rm}/(-q)_m,  pi_k = sum_m (-1)^m q^{m(m-1)/2+km}/(-q)_m,  sigma = sigma_1, pi = pi_1;
F_A(d,e) = sum (-1)^m q^{(m^2-2mn+2n^2+dm+en)/2}/((-q)_m (-q)_n),  F_B(d,e) = sum q^{(m^2+2mn+2n^2+dm+en)/2}/((-q)_m (-q)_n).

Part 1 (exact, Laurent series compared below q^M): Lemma P159.
Part 2 (exact): Theorem 157 against the double sums and the census coefficients (read from ../../census2, nothing written).
Part 3 (ball arithmetic): Theorem 158 and Corollary 33, the expansions near q = -1.
Part 4 (ball arithmetic): the bounds of Lemma P160.
Part 5 (ball arithmetic): Observation M44, other roots of unity.
"""
import json, os, sys, time, cmath, math
t0 = time.time(); M = 200; ok = True
def check(name, cond):
    global ok
    ok &= bool(cond); print('   %-78s %s' % (name, 'ok' if cond else 'FAILED'))

# ---------- Laurent series q^v * p(q), p an fmpz_poly; everything is kept below q^BIG, compared below q^M ----------
from flint import fmpz_poly
BIG = M + 420                        # the negative shifts used below are smaller than 420 in total
class Lau:
    def __init__(self, p, v=0):
        if isinstance(p, dict):
            v = min(p) if p else 0; c = [0]*(max(p) - v + 1) if p else []
            for e, x in p.items(): c[e - v] = x
            p = fmpz_poly(c)
        n = BIG - v
        self.p = p if p.degree() < n else fmpz_poly(p.coeffs()[:max(n, 0)]); self.v = v
    def sh(self, s, c=1): return Lau(self.p*c, self.v + s)
    def __mul__(self, o): return Lau(self.p*o.p, self.v + o.v)
    def __add__(self, o):
        v = min(self.v, o.v)
        return Lau(self.p*fmpz_poly([0]*(self.v - v) + [1]) + o.p*fmpz_poly([0]*(o.v - v) + [1]), v)
    def low(self):                   # the coefficients below q^M as a dict
        return {i + self.v: int(c) for i, c in enumerate(self.p.coeffs()) if c != 0 and i + self.v < M}
    def __eq__(self, o): return self.low() == o.low()
def add(*xs):
    r = Lau({})
    for x in xs: r = r + x
    return r
mul = lambda x, y: (x if isinstance(x, Lau) else Lau(x))*(y if isinstance(y, Lau) else Lau(y))
sc = lambda x, c, sh=0: x.sh(sh, c)
ONE = Lau({0: 1}); TWO = Lau({0: 2}); NMAX = 90; JMAX = M + 10
POCH = [ONE]                         # (-q;q)_j
for j in range(1, JMAX + 1): POCH.append(POCH[-1]*Lau({0: 1, j: 1}))
IP = [ONE]; c = [1] + [0]*(BIG - 1)  # 1/(-q;q)_m
for m in range(1, NMAX):
    for i in range(m, BIG): c[i] -= c[i - m]
    IP.append(Lau(fmpz_poly(c)))
def single(sign, lin):               # sum_m sign^m q^{m(m-1)/2 + lin*m}/(-q)_m
    return add(*[sc(IP[m], sign**m, m*(m - 1)//2 + lin*m) for m in range(NMAX) if m*(m - 1)//2 + lin*m < BIG])
sigma_ = lambda r: single(1, r); pi_ = lambda k: single(-1, k)
def Phi(e, skip=0):                  # sum_{n >= skip} q^{n^2+en/2}/(-q)_n
    return add(*[sc(IP[n], 1, n*n + (e//2)*n) for n in range(skip, NMAX) if n*n + (e//2)*n < BIG])

print('Part 1. Lemma P159 (series below q^%d)' % M)
# (i) partial sums P^(J)_r = -2 sum_{j<=J} (-q)_{j-1} q^{j(1-r)}:  (1 - q^r) P_{r+1} + P_r = 2 - 2 (-q)_J q^{-Jr}
def P(J, r): return add(*[sc(POCH[j - 1], -2, j*(1 - r)) for j in range(1, J + 1)])
good = True
for J in range(0, 8):
    for r in range(-3, 5):
        lhs = add(mul({0: 1, r: -1}, P(J, r + 1)), P(J, r)) if r else P(J, r)
        rhs = add(TWO, sc(POCH[J], -2, -J*r))
        good &= lhs == rhs
check('(i) (1 - q^r) P_{r+1} + P_r = 2 - 2 (-q)_J q^{-Jr}, J <= 7, -3 <= r <= 4', good)
# (ii) pi = 1 - sum (-1)^n q^{n+1} (-q)_n ;  pi_k = 2 sum_{j>=1} (-1)^{j-1} (-q)_{j-1} q^{j(1-k)}, k <= 0
check('(ii) pi = 1 - sum_n (-1)^n q^{n+1} (-q)_n', pi_(1) == add(ONE, *[sc(POCH[n], -(-1)**n, n + 1) for n in range(JMAX)]))
def L(k): return add(*[sc(POCH[j - 1], 2*(-1)**(j - 1), j*(1 - k)) for j in range(1, JMAX)])
check('(ii) pi_k = 2 sum_j (-1)^{j-1} (-q)_{j-1} q^{j(1-k)} for k = 0, -1, ..., -6', all(pi_(k) == L(k) for k in range(0, -7, -1)))
check('     recurrences pi_{k-1} = 2 - (1 + q^{k-1}) pi_k, (1 - q^r) sigma_{r+1} = 2 - sigma_r',
      all(pi_(k - 1) == add(TWO, sc(pi_(k), -1), sc(pi_(k), -1, k - 1)) for k in range(-4, 5))
      and all(mul({0: 1, r: -1}, sigma_(r + 1)) == add(TWO, sc(sigma_(r), -1)) for r in range(1, 6)))
# (iii) at a root of even order 2Mo: 1 + sum_i (-1)^i z^{r+i} (z^r; z)_i = -2 sum_{j<=Mo} (-z; z)_{j-1} z^{j(1-r)}
worst = 0
for order in (2, 4, 6, 8, 10, 12, 14):
    Mo = order//2
    for h in range(1, order):
        if math.gcd(h, order) != 1: continue
        z = cmath.exp(2j*cmath.pi*h/order)
        for r in range(-3, 6):
            a, p = 1, 1
            for i in range(0, 2*order + 2):
                a += (-1)**i*z**(r + i)*p; p *= 1 - z**(r + i)
            b, p = 0, 1
            for j in range(1, Mo + 1):
                b += -2*p*z**(j*(1 - r)); p *= 1 + z**j
            worst = max(worst, abs(a - b))
check('(iii) terminating value of sigma_r at roots of order 2..14, -3 <= r <= 5: max diff %.1e' % worst, worst < 1e-9)
# classical bilateral sum (from memory): H(z) + 2 sum_j (-q)_{j-1} (-q/z)^j = (z, q/z, q)_inf/((-q)_inf (-q/z)_inf), |z| > |q|
def qp(a, q, n=400):
    p = 1
    for i in range(n): p *= 1 - a*q**i
    return p
worst = 0
for q, z in ((0.3, 0.7 + 0.2j), (-0.4, 1.3 - 0.5j), (0.25 + 0.2j, -0.9 + 0.1j)):
    H, p = 0, 1
    for m in range(80):
        H += (-z)**m*q**(m*(m - 1)//2)/p; p *= 1 + q**(m + 1)
    Lz, p = 0, 1
    for j in range(1, 400):
        Lz += 2*p*(-q/z)**j; p *= 1 + q**j
    worst = max(worst, abs(H + Lz - qp(z, q)*qp(q/z, q)*qp(q, q)/(qp(-q, q)*qp(-q/z, q))))
check('bilateral sum = theta quotient at three points (floats): max diff %.1e' % worst, worst < 1e-10)

print('Part 2. Theorem 157 (series below q^%d)' % M)
def FA(d, e):                        # the double sum, term by term
    r = Lau({})
    for m in range(NMAX):
        for n in range(NMAX):
            ex = (m*m - 2*m*n + 2*n*n + d*m + e*n)//2
            if ex < BIG: r = r + sc(IP[m]*IP[n], (-1)**m, ex)
    return r
def FA_formula(d, e):
    k0 = (d + 1)//2
    head = add(*[sc(mul(IP[n], pi_(k0 - n)), 1, n*n + (e//2)*n) for n in range(max(k0, 0))])
    tail = Lau({})
    for j in range(1, JMAX):
        tail = add(tail, sc(mul(POCH[j - 1], Phi(e + 2*j, skip=max(k0, 0))), 2*(-1)**(j - 1), j*(1 - k0)))
    return add(head, tail)
cands = {x['id']: x for x in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'census2', 'cands2.json')))}
def canon(cf):                       # census2/gen2.py: the census stores coefficients up to an additive constant, a monomial factor, the sign and q -> -q
    a = [int(x) for x in cf[1:]]; v = [i for i, x in enumerate(a) if x][0]; a = a[v:v + 25]
    if a[0] < 0: a = [-x for x in a]
    b = [x*(-1)**i for i, x in enumerate(a)]
    if b[0] < 0: b = [-x for x in b]
    return list(min(a, b))
ids = {(1, 0): 61, (1, 2): 81, (1, 4): 101, (3, 0): 124, (3, 2): 147, (3, 4): 170}
for d in (-3, -1, 1, 3):
    for e in (0, 2, 4):
        F = FA(d, e)
        good = F == FA_formula(d, e); extra = ''
        if (d, e) in ids:
            c = cands[ids[(d, e)]]; assert (c['a'], c['b'], c['c'], c['d'], c['e'], c['s1'], c['s2']) == (1, -1, 2, d, e, -1, 1)
            good &= canon([F.low().get(i, 0) for i in range(60)])[:len(c['coeffs'])] == c['coeffs']; extra = ' = d%d (census coefficients, canonical form)' % ids[(d, e)]
        check('F_A(%d,%d): double sum = formula of Theorem 157%s' % (d, e, extra), good)
# the leading terms: Phi(2j) in terms of f0, f1
f0, f1 = Phi(0), Phi(2)
check('Phi(e) + Phi(e+2) = 2 + q^{1+e/2} Phi(e+4), e = -8, ..., 8', all(add(Phi(e), Phi(e + 2)) == add(TWO, sc(Phi(e + 4), 1, 1 + e//2)) for e in range(-8, 10, 2)))
check('Phi(-2) = 2 + f1 - f0,  Phi(-4) = (1 + 1/q) f0 - f1', Phi(-2) == add(TWO, f1, sc(f0, -1)) and Phi(-4) == add(f0, sc(f0, 1, -1), sc(f1, -1)))

print('Part 3. Theorem 158 and Corollary 33 (q = -e^{-t}, ball arithmetic)')
from flint import arb, ctx
phi = (1 + 5**0.5)/2
def run(t, J=8):
    ctx.prec = 900 + int(3/t)
    u = arb(-t).exp()
    N = int((2*(90 + 1.0/t)/t)**0.5) + 20
    qpow = lambda e: (u**e)*(-1 if e % 2 else 1)
    qneg = lambda e: (-1 if e % 2 else 1)/(u**(-e)) if e < 0 else qpow(e)
    ip = [arb(1)]
    for k in range(1, N + 1): ip.append(ip[-1]/(1 + qpow(k)))
    ph = lambda e, skip=0: sum((qneg(n*n + (e//2)*n)*ip[n] for n in range(skip, N + 1)), arb(0))
    def dbl(b, s, d, e):             # sum s^m q^{(m^2 + 2 b mn + 2 n^2 + d m + e n)/2}/((-q)_m (-q)_n), b = +-1
        tot = arb(0)
        if b == 1:
            for n in range(N + 1):
                inner = arb(0)
                for m in range(N + 1): inner += qpow((m*m + d*m)//2 + m*n)*ip[m]
                tot += qpow(n*n + (e//2)*n)*ip[n]*inner
        else:                        # exponent (m - n)^2/2 + n^2/2 + ...: sum over m near n
            for n in range(N + 1):
                inner = arb(0)
                for m in range(0, n + N + 1):
                    ex = (m*m - 2*m*n + d*m)//2 if (m*m - 2*m*n + d*m) % 2 == 0 else None
                    inner += s**m*qneg(ex)*ip[min(m, N)]*(1 if m <= N else 0)
                tot += qpow(n*n + (e//2)*n)*ip[n]*inner
        return tot
    f0, f1 = ph(0), ph(2); res = {}
    # class B: F_B(2r-1, e) ~ -2 sum_j (-q)_{j-1} q^{j(1-r)} Phi(e - 2j)
    for name, r, e in (('d259', 1, 0), ('d287', 1, 2), ('d346', 2, 0)):
        acc = dbl(1, 1, 2*r - 1, e); poch = arb(1); errs = []
        for j in range(1, J + 1):
            acc = acc + 2*poch*qneg(j*(1 - r))*ph(e - 2*j); errs.append(float(acc/f0)); poch = poch*(1 + qpow(j))
        res[name] = errs
    # class A: F_A(1, e) = pi + 2 sum_j (-1)^{j-1} (-q)_{j-1} (Phi(e + 2j) - 1): partial sums
    pi1 = sum(((-1)**m*qpow(m*(m + 1)//2)*ip[m] for m in range(N + 1)), arb(0))
    acc = dbl(-1, -1, 1, 0) - pi1; poch = arb(1); errs = []
    for j in range(1, J + 1):
        acc = acc - 2*(-1)**(j - 1)*poch*(ph(2*j) - 1); errs.append(float(acc/f0)); poch = poch*(1 + qpow(j))
    res['d61'] = errs
    res['f1/f0'] = float(f1/f0)
    res['X/f0'] = float(dbl(1, 1, 1, 0)/f0)
    return res
ts = (0.02, 0.01, 0.005, 0.0025); data = {}
for t in ts:
    data[t] = run(t); print('   t = %g done [%.0f s]' % (t, time.time() - t0), flush=True)
for name in ('d259', 'd287', 'd346', 'd61'):
    print('   %s: (function - first J terms of the expansion)/f0' % name)
    print('      t        ' + ' '.join('J = %-7d' % j for j in range(1, 9)))
    for t in ts: print('      %-8g ' % t + ' '.join('%-11.3e' % x for x in data[t][name]))
    orders = [math.log(abs(data[ts[-2]][name][j]/data[ts[-1]][name][j]), 2) for j in range(8)]
    print('      order in t from the last two rows: ' + ' '.join('%.2f' % o for o in orders))
    check('%s: the order after J = 1, 3, 5, 7 terms is about 1, 2, 3, 4' % name, all(abs(orders[2*i] - (i + 1)) < 0.25 for i in range(4)))
c1 = [data[t]['d259'][0]/t for t in ts]; ex = 2*c1[-1] - c1[-2]
print('   d259: (X + 2 Phi(-2))/(t f0) = ' + ', '.join('%.3f' % c for c in c1) + '; extrapolated linearly %.3f; 6 phi + 4 = %.3f' % (ex, 6*phi + 4))
check('the coefficient of t is 6 phi + 4 within 0.05', abs(ex - 6*phi - 4) < 0.05)
# Corollary 33: X/f0 = 2 - 2 rho + (4 - 6 rho) t + O(t^2), rho = f1/f0
c2 = []
for t in ts:
    rho = data[t]['f1/f0']; c2.append((data[t]['X/f0'] - 2 + 2*rho - (4 - 6*rho)*t)/t**2)
print('   Corollary 33: (X/f0 - 2 + 2 rho - (4 - 6 rho) t)/t^2 = ' + ', '.join('%.1f' % c for c in c2) + '   (rho = f1/f0 = ' + ', '.join('%.5f' % data[t]['f1/f0'] for t in ts) + ')')
check('this quotient is bounded and settles (last two within 15 %)', abs(c2[-1] - c2[-2]) < 0.15*abs(c2[-1]) and max(map(abs, c2)) < 1e4)

print('Part 4. Lemma P160: the remainder tau^(J)(z) = G(z) + 2 sum_{j<=J} (-q)_{j-1} q^j z^{-j} and the terms T_n')
def lem(t, zs, Js):
    ctx.prec = 600 + int(3/t); u = arb(-t).exp(); N = int((2*(90 + 1.0/t)/t)**0.5) + 20
    qp = lambda e: (u**e)*(-1 if e % 2 else 1)
    ip = [arb(1)]
    for k in range(1, N + 1): ip.append(ip[-1]/(1 + qp(k)))
    poch = [arb(1)]
    for j in range(1, 12): poch.append(poch[-1]*(1 + qp(j)))
    out = {}
    for z in zs:
        za = arb(z); G = sum((za**m*qp(m*(m - 1)//2)*ip[m] for m in range(N + 1)), arb(0))
        for J in Js:
            tau = G + 2*sum((poch[j - 1]*qp(j)/za**j for j in range(1, J + 1)), arb(0))
            out[(z, J)] = abs(float(tau))/abs(float(poch[J]))
        out[(z, 'G')] = abs(float(G))*t
    Tn = [qp(n*n)*ip[n] for n in range(N + 1)]; mx = max(abs(float(x)) for x in Tn)
    out['rates'] = (t*math.log(float(sum((abs(x) for x in Tn), arb(0)))), t*math.log(abs(float(sum(Tn, arb(0))))))
    return out, mx*t*math.exp(-math.pi**2/60/t)/4, [abs(float(poch[J]))/t**((J + 1)//2) for J in Js]
zs = (1.0, 0.8, 0.5, -0.5, -0.8, -1.0); Js = (0, 1, 2, 3, 4, 5, 6); worst = 0; rows = {}
for t in (0.02, 0.01, 0.005):
    o, mx, pj = lem(t, zs, Js); rows[t] = o
    print('   t = %g:  max_n |T_n| / ((4/t) e^{pi^2/(60t)}) = %.4f;  |(-q)_J|/t^{ceil(J/2)}, J = 0..6: ' % (t, mx) + ' '.join('%.3g' % x for x in pj))
    print('      t log(sum_n |T_n|) = %.4f, t log|f0| = %.4f, pi^2/60 = %.4f' % (o['rates'][0], o['rates'][1], math.pi**2/60))
    print('      |tau^(J)(z)| / |(-q)_J|     ' + ' '.join('J = %-6d' % J for J in Js) + '  t |G(z)|')
    for z in zs: print('      z = %5.2f                 ' % z + ' '.join('%-10.3g' % o[(z, J)] for J in Js) + '  %.3f' % o[(z, 'G')])
    check('t = %g: |T_n| <= (4/t) e^{pi^2/(60t)}, t |G(z)| <= 9, |(-q)_J| <= 2^J J! t^{ceil(J/2)}' % t,
          mx <= 1 and all(o[(z, 'G')] <= 9 for z in zs) and all(pj[J] <= 2**J*math.factorial(J) for J in Js))
check('|tau^(J)(z)|/|(-q)_J| does not grow from t = 0.01 to t = 0.005 by more than 10 % (|z| >= 0.5, J <= 6)',
      all(rows[0.005][(z, J)] <= 1.1*rows[0.01][(z, J)] for z in zs for J in Js))

print('Part 5. Observation M44: other roots of unity')
from flint import acb
import cmath
def sig(r, h, m, eps):               # sigma_r at q = (1 - eps) e(h/m), from the definition
    ctx.prec = 200 + int(4/eps)
    z = (acb(0, 2*h)*acb.pi()/m).exp(); q = z*(1 - arb(eps))
    N = int((2*(60 + 2/eps)/eps)**0.5) + 20
    s = acb(0); ipp = acb(1)
    for k in range(N):
        s += q**(k*(k - 1)//2 + r*k)*ipp; ipp = ipp/(1 + q**(k + 1))
    return complex(s)
def term(r, h, m):                   # the terminating value 1 + sum_i (-1)^i z^{r+i} (z^r; z)_i
    z = cmath.exp(2j*cmath.pi*h/m); a, p = 1, 1
    for i in range(2*m + 2):
        a += (-1)**i*z**(r + i)*p; p *= 1 - z**(r + i)
    return a
print('   (a) sigma_r(rho zeta) at 1 - rho = 0.002, 0.001, extrapolated linearly, against the terminating value')
worst = 0
for (h, m) in ((1, 2), (1, 4), (1, 6), (3, 8), (1, 3), (1, 5)):
    for r in (1, 2):
        v = [sig(r, h, m, e) for e in (2e-3, 1e-3)]; ex = 2*v[1] - v[0]; tv = term(r, h, m); worst = max(worst, abs(ex - tv)/abs(tv))
        print('      zeta = e(%d/%d), r = %d: terminating value %9.5f%+9.5fi, radial %9.5f%+9.5fi, extrapolated %9.5f%+9.5fi' % (h, m, r, tv.real, tv.imag, v[1].real, v[1].imag, ex.real, ex.imag))
check('    relative difference after extrapolation at most %.1e' % worst, worst < 0.02)
def near_root(t, h, m, J=10):        # d259 at q = e(h/m) e^{-t}: X + 2 sum_{j<=J} (-q)_{j-1} Phi(-2j), relative to max(|f0|, |f1|)
    ctx.prec = 300 + int(2/t)
    u = arb(-t).exp(); z = (acb(0, 2*h)*acb.pi()/m).exp()
    N = int((2*(90 + 1.0/t)/t)**0.5) + 20
    zp = [z**k for k in range(m)]
    qp = lambda e: (acb(u)**e)*zp[e % m]
    ip = [acb(1)]
    for k in range(1, N + 1): ip.append(ip[-1]/(1 + qp(k)))
    X = acb(0)
    for n in range(N + 1):
        inner = acb(0)
        for mm in range(N + 1): inner += qp(mm*(mm + 1)//2 + mm*n)*ip[mm]
        X += qp(n*n)*ip[n]*inner
    Ph = lambda e: sum((qp(n*n + (e//2)*n)*ip[n] for n in range(N + 1)), acb(0))
    scale = max(abs(complex(Ph(0))), abs(complex(Ph(2))))
    out = []; acc = X; poch = acb(1)
    for j in range(1, J + 1):
        acc = acc + 2*poch*Ph(-2*j); out.append(abs(complex(acc))/scale); poch = poch*(1 + qp(j))
    return out
print('   (b) d259 at q = i e^{-t}: |X + 2 sum_{j<=J} (-q)_{j-1} Phi(-2j)| / max(|f0|, |f1|)')
print('      t        ' + ' '.join('J = %-5d' % j for j in range(1, 11)))
r4 = {}
for t in (0.005, 0.0025):
    r4[t] = near_root(t, 1, 4); print('      %-8g ' % t + ' '.join('%-9.1e' % x for x in r4[t]))
orders = [math.log(r4[0.005][j]/r4[0.0025][j], 2) for j in range(10)]
print('      order in t: ' + ' '.join('%.2f' % o for o in orders) + '   (at a root of order 4 the factors 1 + q^2, 1 + q^6, 1 + q^10 are small: J = 2, 6, 10)')
check('    orders after J = 2, 6, 10 terms between 1 and 1.5, 2 and 2.6, 3 and 3.8', 1 < orders[1] < 1.5 and 2 < orders[5] < 2.6 and 3 < orders[9] < 3.8)
print('all checks passed:', ok, ' [%.0f s]' % (time.time() - t0))
sys.exit(0 if ok else 1)
