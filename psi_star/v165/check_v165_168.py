"""Independent check of addenda v165 to v168, Claude Opus 5.5, 7 Dec 2026. Own code from the texts; nothing from cells.py,
ratio.py, shifted.py, limits.py or evenroots.py. Exact series (python-flint), ball arithmetic (arb, acb), mpmath.
v165: 1. Remark 1 to Theorem 156 from census2/ (the 300 functions, positive definite, 1525 cells at odd orders all Q, the
         252 others at even orders). 2. Observation M43: the table at t = 0.0125, 0.0025 and the coefficient 6 phi + 4.
v166: 3. Lemma P159 (i) at random points, (ii) as series, (iii) at roots of order 2, 4, 6, 8 for -3 <= r <= 6.
      4. Theorem 157 as Laurent series against the double sums, d = -3, -1, 1, 3, e = 0, 2, 4.
      5. Theorem 158 at q = -e^{-t} for d259: the orders 1, 1, 2, 2, 3, 3, 4, 4 after J = 1..8; Corollary 33 to second order.
      6. Lemma P160 (c): max over n of |T_n(e)| e^{-h(nt)/t} t/4 <= 1, h <= pi^2/60, Li2(1/phi) = pi^2/10 - log^2 phi.
      7. Observation M44 (a): radial limits of sigma_r at e(1/2), e(1/4), e(1/6), e(3/8) against the terminating sums.
v167: 8. Lemma P161 (c); Theorem 159 numerically (f1/f0 -> -phi, f0 < 0, |f0| t^(1/2) e^(-pi^2/60t) ~ 0.932).
      9. Corollary 34: the twelve ratios F/f0 from the double sums at t = 0.01, 0.005, 0.0025, two Richardson steps.
v168: 10. Lambda_e(zeta): Observation M45 (a) for the 63 roots of even order <= 24, the table of §5, the identity
          Lambda_e + Lambda_(e+2) = zeta^(1+e/2) Lambda_(e+4); (b) the twelve constants of Corollary 35 for N <= 20.
      11. Theorem 161 at zeta = i, t = 0.0005: Phi(e)/E against Lambda_e. 12. Corollary 35 at zeta = i for d259 and d61
          from the double sums (t = 0.002, 0.001, 0.0005, two Richardson steps).
"""
import json, math, cmath, random
import numpy as np
from flint import fmpz_poly, arb, acb, ctx
from mpmath import mp, mpf, polylog, log as mlog, sqrt as msqrt, pi as mpi
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
PHI = (1 + 5**0.5)/2
ROOT = '../../census2/'
C = {x['id']: x for x in json.load(open(ROOT + 'cands2.json'))}
R = json.load(open(ROOT + 'results/report2.json'))
REP = {x['id']: (cls, x) for cls, v in R.items() for x in v}

# ---------- 1. v165 Remark 1
keys = {}
for st in 'ABC':
    for line in open(ROOT + f'results/stage{st}.jsonl'):
        r = json.loads(line); keys.setdefault(int(r['name'][1:]), set()).add((r['h'], r['m']))
sel = [i for i in C if C[i]['cp'] == '' and C[i]['f1'] == '1/(-q)' and C[i]['f2'] == '1/(-q)']
import collections
byc = collections.Counter(REP[i][0] for i in sel)
posdef = all(C[i]['a'] > 0 and C[i]['c'] > 0 and C[i]['a']*C[i]['c'] - C[i]['b']**2 > 0 for i in sel)
odd = even_non_q = odd_non_q = 0
for i in sel:
    ks = sorted(keys[i]); cells = REP[i][1]['cells']; assert len(ks) == len(cells)
    for (h, m), c in zip(ks, cells):
        if m % 2: odd += 1; odd_non_q += c != 'Q'
        elif c != 'Q': even_non_q += 1
report(f'1. v165: {len(sel)} functions with two factors 1/(-q), no coupling {dict(byc)}, all positive definite; {odd} cells at odd orders, {odd_non_q} not Q; {even_non_q} non-Q cells, all at even orders',
       len(sel) == 300 and byc == {'quantum type': 126, 'R type': 158, 'neither': 15, 'mock': 1} and posdef and odd == 1525 and odd_non_q == 0 and even_non_q == 252)

# ---------- helpers at q = -e^{-t} (real balls)
def neg_setup(t, prec):
    ctx.prec = prec; q = -arb(-t).exp(); return q
def Phi_r(q, e, t, prec):                                  # Phi(e) = sum q^(n^2 + en/2)/(-q)_n, e even (any sign)
    nmax = int(math.sqrt((prec*0.7 + 50)/t)) + abs(e) + 20
    s = arb(0); mq = arb(1)
    for n in range(nmax):
        if n: mq *= 1 + q**n
        s += q**(n*n + e*n//2)/mq
    return s
def dbl_r(q, t, prec, a, b, c, s1, s2, d, e):
    MX = int(math.sqrt(2*(prec*0.7 + 50)/(t*min(a, c)*(1 - abs(b)/math.sqrt(a*c))))) + 20
    qp = {}
    mq = [arb(1)]
    for j in range(1, MX + 1): mq.append(mq[-1]*(1 + q**j))
    s = arb(0)
    for m in range(MX):
        for n in range(MX):
            E2 = a*m*m + 2*b*m*n + c*n*n + d*m + e*n
            if E2 > 2*(prec*0.7 + 50)/t and n > m: break
            s += (s1**m)*(s2**n)*q**(E2//2)/(mq[m]*mq[n])
    return s
def rich(vals, ts, steps):                                 # Richardson in powers of t, ts halving
    v = list(vals)
    for k in range(1, steps + 1): v = [(2**k*v[j + 1] - v[j])/(2**k - 1) for j in range(len(v) - 1)]
    return v[-1]

# ---------- 2. v165 M43
rows = {}
for t in (0.0125, 0.005, 0.0025):
    prec = 300 + int(2.5/t); q = neg_setup(t, prec)
    X = dbl_r(q, t, prec, 1, 1, 2, 1, 1, 1, 0); f0 = Phi_r(q, 0, t, prec); f1 = Phi_r(q, 2, t, prec)
    rows[t] = (X, f0, f1)
tab = {0.0125: (5.44144, -1.62208, 0.19727), 0.0025: (5.27280, -1.61884, 0.03512)}
ok = all(abs(float(rows[t][0]/rows[t][1]) - v[0]) < 1e-5 and abs(float(rows[t][2]/rows[t][1]) - v[1]) < 1e-5 and abs(float((rows[t][0] - 2*rows[t][1] + 2*rows[t][2])/rows[t][1]) - v[2]) < 1e-5 for t, v in tab.items())
cf = [float((rows[t][0] - 2*rows[t][1] + 2*rows[t][2])/rows[t][1])/t for t in (0.005, 0.0025)]
ex = 2*cf[1] - cf[0]
report(f'2. v165 M43: X/f0, f1/f0, (X - 2f0 + 2f1)/f0 as in the table at t = 0.0125, 0.0025; the last divided by t: {cf[0]:.2f}, {cf[1]:.2f}, extrapolated {ex:.2f} against 6 phi + 4 = {6*PHI + 4:.3f}',
       ok and abs(ex - (6*PHI + 4)) < 0.1)

# ---------- exact series
P = 200; OFF = 60; L = P + OFF
def tr(p, n=L): c = p.coeffs()[:n]; return fmpz_poly(c) if c else fmpz_poly(0)
def mono(e): return fmpz_poly([0]*e + [1]) if 0 <= e < L else fmpz_poly(0)
def inv(p):
    c = p.coeffs(); out = [0]*L; out[0] = 1
    for k in range(1, L): out[k] = -sum(c[i]*out[k - i] for i in range(1, min(k, len(c) - 1) + 1))
    return fmpz_poly(out)
MM = 45
mq = [fmpz_poly([1])]
for m in range(1, L): mq.append(tr(mq[-1]*(1 + mono(m))))
imq = [inv(p) for p in mq[:MM + 5]]
ONE = mono(OFF)
def cut(p): return tr(p, P)
def pik(k):                                                # pi_k = sum (-1)^m q^(m(m-1)/2 + km)/(-q)_m, offset series
    acc = fmpz_poly(0)
    for m in range(MM):
        E = m*(m - 1)//2 + k*m + OFF
        if E < L: assert E >= 0; acc += ((-1)**m)*tr(mono(E)*imq[m])
    return acc
# 3. Lemma P159
ok = True
random.seed(166)
for _ in range(6):
    qv = complex(random.uniform(-0.6, 0.6), random.uniform(-0.6, 0.6)); z = complex(random.uniform(-2, 2), random.uniform(-2, 2)); J = random.randint(1, 7)
    mqv = lambda j: np.prod([1 + qv**i for i in range(1, j + 1)])
    Pf = lambda zz: -2*sum(mqv(j - 1)*qv**j*zz**(-j) for j in range(1, J + 1))
    Gf = lambda zz: sum(zz**m*qv**(m*(m - 1)//2)/mqv(m) for m in range(80))
    ok &= abs(Pf(z) + (1 - z)*Pf(z*qv) - (2 - 2*mqv(J)*z**(-J))) < 1e-10 and abs(Gf(z) + (1 - z)*Gf(z*qv) - 2) < 1e-10
pi1 = pik(1)
ok &= cut(pi1) == cut(ONE - sum((((-1)**n)*tr(mono(n + 1 + OFF)*mq[n]) for n in range(L)), fmpz_poly(0)))
for k in range(-5, 1):
    rhs = 2*sum((((-1)**(j - 1))*tr(mono(j*(1 - k) + OFF)*mq[j - 1]) for j in range(1, L)), fmpz_poly(0))
    ok &= cut(pik(k)) == cut(rhs)
for N2 in (2, 4, 6, 8):
    M = N2//2; z = cmath.exp(2j*math.pi/N2)
    for r in range(-3, 7):
        def zp(r_, i): return np.prod([1 - z**(r_ + l) for l in range(i)])
        a = 1 + sum((-1)**i*z**(r + i)*zp(r, i) for i in range(3*N2))
        b = -2*sum(np.prod([1 + z**l for l in range(1, j)])*z**(j*(1 - r)) for j in range(1, M + 1))
        ok &= abs(a - b) < 1e-10
report('3. v166 Lemma P159: (i) at six random points; (ii) both claims as series (k = -5..0); (iii) at the roots of order 2, 4, 6, 8, -3 <= r <= 6', ok)
# 4. Theorem 157
def dbl_s(a, b, c, s1, s2, d, e):
    acc = fmpz_poly(0)
    for m in range(MM):
        for n in range(MM):
            E2 = a*m*m + 2*b*m*n + c*n*n + d*m + e*n; E = E2//2 + OFF
            if E < L: assert E >= 0, (d, e, m, n); acc += (s1**m)*(s2**n)*tr(mono(E)*tr(imq[m]*imq[n]))
    return acc
def Phi_s(e, nmin=0, shift=0):                            # q^shift * Phi^{>=nmin}(e), the shift inside the exponent (no loss at the top)
    acc = fmpz_poly(0)
    for n in range(nmin, MM):
        E = n*n + e*n//2 + OFF + shift
        if E < L: assert E >= 0; acc += tr(mono(E)*imq[n])
    return acc
ok = True; cnt = 0
for d in (-3, -1, 1, 3):
    k0 = (d + 1)//2
    for e in (0, 2, 4):
        lhs = dbl_s(1, -1, 2, -1, 1, d, e)
        rhs = sum((tr(tr(mono(n*n + e*n//2)*imq[n])*pik(k0 - n)) for n in range(0, max(k0, 0))), fmpz_poly(0))
        for j in range(1, P):                              # the terms are of order q^j: j up to the order
            ex_ = j*(1 - k0)
            if ex_ >= P: break
            term = tr(mq[j - 1]*Phi_s(e + 2*j, max(k0, 0), ex_))
            rhs += 2*((-1)**(j - 1))*term
        ok &= cut(lhs) == cut(rhs); cnt += 1
report(f'4. v166 Theorem 157 against the double sums for d = -3, -1, 1, 3 and e = 0, 2, 4 ({cnt} cases), below q^{P - OFF}', ok)

# ---------- 5. Theorem 158 for d259, Corollary 33
res = {}
for t in (0.005, 0.0025):
    prec = 300 + int(2.5/t); q = neg_setup(t, prec); X, f0, f1 = rows[t]
    acc = X; mqj = arb(1); out = []
    for j in range(1, 9):
        if j > 1: mqj *= 1 + q**(j - 1)
        acc = acc + 2*mqj*Phi_r(q, -2*j, t, prec)
        out.append(abs(float(acc/f0)))
    res[t] = out
orders = [math.log(res[0.005][J]/res[0.0025][J], 2) for J in range(8)]
print('   orders after J = 1..8:', [round(o, 2) for o in orders])
c2 = [float((rows[t][0]/rows[t][1] - 2 + 2*rows[t][2]/rows[t][1] - (4 - 6*rows[t][2]/rows[t][1])*t))/t**2 for t in (0.005, 0.0025)]
report(f'5. v166 Theorem 158 for d259: orders 1, 1, 2, 2, 3, 3, 4, 4 within 0.2; Corollary 33: the remainder over t^2 is {c2[0]:.0f}, {c2[1]:.0f} (v166: 139, 134)',
       all(abs(o - (J//2 + 1)) < 0.2 for J, o in enumerate(orders)) and abs(c2[0] - 139) < 2 and abs(c2[1] - 134) < 2)
# ---------- 6. Lemma P160 (c)
mp.dps = 30
hmax = max((lambda u: -u*u + (mpi**2/6 - polylog(2, mp.e**(-2*u)))/4)(mpf(k)/2000) for k in range(1, 2000))
ok = abs(polylog(2, 1/((1 + msqrt(5))/2)) - (mpi**2/10 - mlog((1 + msqrt(5))/2)**2)) < 1e-25 and hmax <= mpi**2/60 + 1e-20 and abs(hmax - mpi**2/60) < 1e-6
t = 0.01; ctx.prec = 300; q = -arb(-t).exp(); worst = 0; mqv = arb(1)
for n in range(0, 2000):
    if n: mqv *= 1 + q**n
    u = n*t; h = -u*u + (math.pi**2/6 - float(polylog(2, math.exp(-2*u))))/4
    for e in (0, 2, 4):
        lt = float((abs(q**(n*n + e*n//2)/mqv)).log())     # compare in logarithms (the terms underflow a float)
        worst = max(worst, math.exp(lt - math.log(4/t) - h/t))
report(f'6. v166 Lemma P160 (c): max over n, e = 0, 2, 4 of |T_n(e)|/((4/t) e^(h(nt)/t)) at t = 0.01: {worst:.4f} <= 1; max h = pi^2/60; Li2(1/phi) = pi^2/10 - log^2 phi', ok and worst <= 1)
# ---------- 7. M44 (a)
def sigma_r_at(zeta, r, rho, prec=500):                   # terms near e^100 cancel near rho = 1: 300 bits are not enough
    ctx.prec = prec; q = acb(rho)*zeta; s = acb(0); mqv = acb(1); qm = acb(1)
    for m in range(0, 20000):
        if m: mqv *= 1 + q**m
        term = q**(r*m + m*(m - 1)//2)/mqv; s += term
        if m > 50 and abs(term) < arb(2)**(-120): break
    return complex(s)
ok = True; worst = 0
for (h, N2) in ((1, 2), (1, 4), (1, 6), (3, 8)):
    ctx.prec = 500; zeta = acb(arb(2*h)/N2).exp_pi_i(); zc = complex(zeta); M = N2//2
    for r in (1, 2):
        lim = rich([sigma_r_at(zeta, r, 1 - d_) for d_ in (0.004, 0.002, 0.001)], None, 2)
        term = -2*sum(np.prod([1 + zc**l for l in range(1, j)])*zc**(j*(1 - r)) for j in range(1, M + 1))
        worst = max(worst, abs(lim - term)/abs(term))
zi = 1j
ok &= abs(-2*sum(np.prod([1 + zi**l for l in range(1, j)])*zi**(j*0) for j in range(1, 3)) - (-4 - 2j)) < 1e-12
ok &= abs(-2*sum(np.prod([1 + zi**l for l in range(1, j)])*zi**(-j) for j in range(1, 3)) - (2 + 4j)) < 1e-12
report(f'7. v166 M44 (a) (1 - rho = 0.004, 0.002, 0.001, two Richardson steps): radial limits of sigma_1, sigma_2 at e(1/2), e(1/4), e(1/6), e(3/8) = the terminating sums (largest relative difference {worst:.1e}); sigma(i) = -4 - 2i, sigma_2(i) = 2 + 4i',
       ok and worst < 1.1e-2)
# ---------- 8. v167 Theorem 159
t = 0.01; prec = 300 + int(2.5/t); q = neg_setup(t, prec)
rows[0.01] = (dbl_r(q, t, prec, 1, 1, 2, 1, 1, 1, 0), Phi_r(q, 0, t, prec), Phi_r(q, 2, t, prec))
xs = math.exp(-math.log(PHI)/2); ok = True
ctx.prec = 200; q = -arb(-0.01).exp(); mqv = [arb(1)]
for n in range(1, 400): mqv.append(mqv[-1]*(1 + q**n))
for p in range(100):
    a0 = abs(q**((2*p)**2)/mqv[2*p]); a1 = abs(q**((2*p + 1)**2)/mqv[2*p + 1]); x = math.exp(-(2*p + 1)*0.01)
    ok &= abs(float(a1/a0) - math.exp(0.01)*x*x/(1 - x)) < 1e-12*float(a1/a0)
rho = [float(rows[t][2]/rows[t][1]) for t in (0.01, 0.005, 0.0025)]
siz = [float(abs(rows[t][1]))*math.sqrt(t)*math.exp(-math.pi**2/(60*t)) for t in (0.01, 0.005, 0.0025)]
ex = rich(rho, (0.01, 0.005, 0.0025), 2)
report(f'8. v167 Lemma P161 (c); Theorem 159: f1/f0 = {[round(r_, 5) for r_ in rho]}, extrapolated {ex:.5f} (-phi = {-PHI:.5f}); f0 < 0; |f0| t^(1/2) e^(-pi^2/60t) = {[round(s_, 3) for s_ in siz]}',
       ok and abs(ex + PHI) < 1e-4 and all(rows[t][1] < 0 for t in rows) and all(abs(s_ - 0.932) < 2e-3 for s_ in siz))
# ---------- 9. Corollary 34
lam = {-2: -PHI**2, 0: 1, 2: -PHI, 4: 1/PHI, 6: -1}
funcs = {259: ('B', 1, 0), 287: ('B', 1, 2), 316: ('B', 1, 4), 346: ('B', 3, 0), 376: ('B', 3, 2), 404: ('B', 3, 4),
         61: ('A', 1, 0), 81: ('A', 1, 2), 101: ('A', 1, 4), 124: ('A', 3, 0), 147: ('A', 3, 2), 170: ('A', 3, 4)}
ok = True; worst = 0
for i, (cl, d, e) in funcs.items():
    x = C[i]; ok &= (x['a'], x['b'], x['c'], x['s1'], x['s2'], x['d'], x['e']) == ((1, 1, 2, 1, 1, d, e) if cl == 'B' else (1, -1, 2, -1, 1, d, e))
    vals = []
    for t in (0.01, 0.005, 0.0025):
        prec = 300 + int(2.5/t); q = neg_setup(t, prec)
        F = dbl_r(q, t, prec, 1, 1 if cl == 'B' else -1, 2, 1 if cl == 'B' else -1, 1, d, e)
        vals.append(float(F/rows[t][1]))
    r = (d + 1)//2
    limit = 2*(-1)**r*lam[e - 2] if cl == 'B' else 2*(-1)**(r - 1)*lam[e + 2]
    worst = max(worst, abs(rich(vals, None, 2) - limit)/abs(limit))
report(f'9. v167 Corollary 34: the twelve ratios F/f0 from the double sums, two Richardson steps, against 2(-1)^r lambda(e-2), 2(-1)^(k0-1) lambda(e+2): largest relative difference {worst:.1e}', ok and worst < 1e-3)

# ---------- 10. v168 Lambda_e and Observation M45
def Lam(zeta, N2, e):
    x = PHI**(-1/N2); s = 0; den = 1
    for c in range(N2):
        if c: den *= 1 + zeta*x*zeta**(c - 1)          # (-zeta x; zeta)_c
        s += zeta**(c*c + e*c//2)*x**(2*c + e/2)/den
    return s
def lam_all(zeta, N2, lo=-40, hi=40):
    L_ = {e: Lam(zeta, N2, e) for e in range(0, hi + 5, 2)}
    for e in range(-2, lo - 1, -2): L_[e] = zeta**(1 + e//2)*L_[e + 4] - L_[e + 2]
    return L_
roots = [(h, N2) for N2 in range(2, 25, 2) for h in range(1, N2) if math.gcd(h, N2) == 1]
okA = len(roots) == 63; okid = True
for h, N2 in roots:
    z = cmath.exp(2j*math.pi*h/N2); l0, l2 = Lam(z, N2, 0), Lam(z, N2, 2)
    zero0, zero2 = abs(l0) < 1e-9, abs(l2) < 1e-9
    if N2 % 5 == 0: okA &= zero0 != zero2
    else: okA &= not zero0 and not zero2 and min(abs(abs(l2/l0) - PHI), abs(abs(l2/l0) - 1/PHI)) < 1e-9
    for e in (0, 2, 4): okid &= abs(Lam(z, N2, e) + Lam(z, N2, e + 2) - z**(1 + e//2)*Lam(z, N2, e + 4)) < 1e-9
tabv = {(1, 2): (-1.8901, 3.0582), (1, 4): (4.4429 + 0.1333j, -0.0824 + 2.7459j), (1, 6): (-2.0773 + 5.0883j, 3.3653 - 0.4605j),
        (1, 8): (1.6615 - 3.5738j, 2.1879 + 5.9899j), (1, 10): (3.7160 + 7.5401j, 0), (3, 10): (0, 6.3822 - 5.4707j), (1, 12): (-4.7329 - 1.0622j, 5.7727 + 5.3173j)}
oktab = all(abs(Lam(cmath.exp(2j*math.pi*h/N2), N2, 0) - v[0]) < 1e-4 and abs(Lam(cmath.exp(2j*math.pi*h/N2), N2, 2) - v[1]) < 1e-4 for (h, N2), v in tabv.items())
oktab &= abs(Lam(-1, 2, 2)/Lam(-1, 2, 0) + PHI) < 1e-12 and abs(Lam(1j, 4, 2)/Lam(1j, 4, 0) - 1j/PHI) < 1e-12
report(f'10. v168 M45 (a): {len(roots)} primitive roots of even order <= 24: Lambda0 Lambda2 = 0 exactly for 5 | N (one of them), else |Lambda2/Lambda0| = phi or 1/phi; the table of §5; Lambda_e + Lambda_(e+2) = zeta^(1+e/2) Lambda_(e+4)',
       okA and okid and oktab)
def consts(z, N2):
    M = N2//2; l = lam_all(z, N2); out = {}
    mz = lambda j: np.prod([1 + z**k for k in range(1, j)])
    for i, (cl, d, e) in funcs.items():
        r = (d + 1)//2
        if cl == 'B': out[i] = -2*sum(mz(j)*z**(j*(1 - r))*l[e - 2*j] for j in range(1, M + 1))
        else: out[i] = 2*sum((-1)**(j - 1)*mz(j)*z**(j*(1 - r))*l[e + 2*j] for j in range(1, M + 1))
    return out
mins = []
for N2 in range(2, 21, 2):
    mins.append(min(abs(v) for h in range(1, N2) if math.gcd(h, N2) == 1 for v in consts(cmath.exp(2j*math.pi*h/N2), N2).values()))
ok = all(abs(a - b) < 0.006*b for a, b in zip(mins, (2.34, 6.46, 13.2, 20.8, 13.8, 17.6, 20.1, 7.55, 20.9, 8.90)))
cm1 = consts(-1, 2); l0 = Lam(-1, 2, 0)
lim167 = {i: (2*(-1)**((d + 1)//2)*lam[e - 2] if cl == 'B' else 2*(-1)**((d + 1)//2 - 1)*lam[e + 2]) for i, (cl, d, e) in funcs.items()}
ok &= all(abs(cm1[i]/l0 - lim167[i]) < 1e-9 for i in funcs)
report(f'    (b) the twelve constants of Corollary 35: smallest modulus for N = 2..20: {[round(m_, 2) for m_ in mins]} (as in v168 §5); at zeta = -1 they are those of v167 times Lambda0', ok)
# ---------- 11. Theorem 161 at zeta = i (mpmath: in python-flint the radius of (-q)_n grows to the size of the value by n = 2000 here)
from mpmath import mpc, exp as mexp, mpf as MF
mp.dps = 60
def qpow(t, k):                                            # q^k for q = i e^{-t}, exactly as i^k e^{-tk}
    return (1, 1j, -1, -1j)[k % 4]*mexp(-MF(t)*k)
t = 0.0005; mqv = mpc(1); Ev = mpc(0); Ph = {0: mpc(0), 2: mpc(0), 4: mpc(0)}
for n in range(0, 4000):
    if n: mqv *= 1 + qpow(t, n)
    T0 = qpow(t, n*n)/mqv
    if n % 4 == 0: Ev += T0
    for e in Ph: Ph[e] += T0*qpow(t, e*n//2)
mx = max(abs(Lam(1j, 4, e)) for e in (0, 2, 4))
dif = [abs(complex(Ph[e]/Ev) - Lam(1j, 4, e))/mx for e in (0, 2, 4)]
report(f'11. v168 Theorem 161 at zeta = i, t = 0.0005: |Phi(e)/E - Lambda_e| / max|Lambda| = {[f"{d_:.1e}" for d_ in dif]} (e = 0, 2, 4; v168: up to 4e-4, linear in t)', max(dif) < 1e-3)
# ---------- 12. Corollary 35 at zeta = i from the double sums (mpmath)
def dbl_c(t, a, b, c, s1, s2, d, e, MX):
    mq_ = [mpc(1)]
    for j_ in range(1, MX + 1): mq_.append(mq_[-1]*(1 + qpow(t, j_)))
    imq_ = [1/v for v in mq_]
    tt = MF(t); ph = (1, 1j, -1, -1j); s = mpc(0)
    for m in range(MX):
        for n in range(MX):
            E2 = a*m*m + 2*b*m*n + c*n*n + d*m + e*n; E = E2//2
            if t*E > 300:
                if n > m: break
                continue
            s += (s1**m)*(s2**n)*ph[E % 4]*mexp(-tt*E)*imq_[m]*imq_[n]
    Ev = mpc(0)
    for n_ in range(0, MX, 4): Ev += qpow(t, n_*n_)*imq_[n_]
    return complex(s/Ev)
ci = consts(1j, 4); ok = True; out = []
for i, args, tabval in ((259, (1, 1, 2, 1, 1, 1, 0), {0.002: -14.856 - 0.451j, 0.001: -14.607 - 0.441j}),
                        (61, (1, -1, 2, -1, 1, 1, 0), {0.002: -14.890 + 8.541j, 0.001: -14.766 + 8.497j})):
    vals = {t: dbl_c(t, *args, MX=int(2.2*math.sqrt(300/(t*0.29)))) for t in (0.004, 0.002, 0.001)}
    ok &= all(abs(vals[t] - v) < 2e-3 for t, v in tabval.items())
    ex_ = rich([vals[0.004], vals[0.002], vals[0.001]], None, 2)
    out.append((i, ex_, ci[i], vals[0.002], vals[0.001])); ok &= abs(ex_ - ci[i])/abs(ci[i]) < 2e-3
for i, a, b, v2, v1 in out: print(f'    d{i}: t = 0.002: {v2:.4f}, 0.001: {v1:.4f}, extrapolated {a:.4f}, constant {b:.4f}')
report('12. v168 Corollary 35 at zeta = i for d259 and d61 from the double sums: the table values at t = 0.002, 0.001, and the extrapolation (t = 0.004, 0.002, 0.001) against the constants', ok)
print('ALL OK' if ok_all else 'SOME FAILED')
