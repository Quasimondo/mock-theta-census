"""Independent check of addenda v163 and v164, Claude Opus 5.5, 7 Dec 2026. Own code from the texts; nothing from
classes_ab.py or minus1.py.
v163 (exact series below q^P, Laurent with an offset where needed):
  1. Lemma P158 (i) for r <= 10; (ii) for -6 <= k <= 10 (Laurent series); (iii) Rogers' false theta series for pi;
     the formula sigma = 1 + sum (-1)^n q^(n+1) (q)_n.
  2. Theorem 154, both formulas, against the double sums, for the six census members of class B (ids from cands2.json,
     and their first census coefficients).
  3. Theorem 155 for e = 0, 2, 4 against the double sums (d61, d81, d101), and C_0 = (1 + theta_4^2)/2.
  4. Remark 2: the rearrangement of the fourth class through the z-family F(z; q), for its six census members; F(1) = psi_1,
     q F(q) = psi_0 (fifth order, Ramanujan's definitions).
  5. Remark 6 (i): for each of the twelve census functions of classes A and B, no relation with f0, f1, sigma, pi, 1 and
     polynomial multipliers of degree <= 8 (exact rank on 260 coefficients).
v164 (ball arithmetic):
  6. d259 at q = -e^{-t} from its double sum (not from Theorem 154), and f0; the table of v164 §1 at four values of t,
     Theorem 154 at q = -e^{-t} (the product and the remainder from their definitions), the fits, and X/f0 -> 3 + sqrt 5
     (extrapolated from smaller t than v164 used).
"""
import json, math
from flint import fmpz_poly, fmpq_mat, arb, ctx
P = 270; OFF = 40
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
L = P + OFF
def tr(p, n=L): c = p.coeffs()[:n]; return fmpz_poly(c) if c else fmpz_poly(0)
def mono(e): return fmpz_poly([0]*e + [1]) if 0 <= e < L else fmpz_poly(0)
def inv(p):
    c = p.coeffs(); out = [0]*L; out[0] = 1
    for k in range(1, L): out[k] = -sum(c[i]*out[k - i] for i in range(1, min(k, len(c) - 1) + 1))
    return fmpz_poly(out)
MM = 50
mq = [fmpz_poly([1])]; qq = [fmpz_poly([1])]; q2 = [fmpz_poly([1])]
for m in range(1, MM + 30):
    mq.append(tr(mq[-1]*(1 + mono(m)))); qq.append(tr(qq[-1]*(1 - mono(m)))); q2.append(tr(q2[-1]*(1 - mono(2*m))))
imq = [inv(p) for p in mq]; iqq = [inv(p) for p in qq]; iq2 = [inv(p) for p in q2]
ONE = mono(OFF)
def sh(p, k):                                             # q^k p for offset series
    if k >= 0: return tr(mono(k)*p)
    c = p.coeffs(); assert all(x == 0 for x in c[:-k]), 'negative powers'; return fmpz_poly(c[-k:])
def cut(p): return tr(p, P)
def Phi1(s, e):                                           # sum_m s^m q^{(m^2 + e m)/2}/(-q)_m, offset series
    acc = fmpz_poly(0)
    for m in range(MM):
        E = (m*m + e*m)//2 + OFF
        if E < L: assert E >= 0; acc += (s**m)*tr(mono(E)*imq[m])
    return acc
sigma = Phi1(1, 1); pi_ = Phi1(-1, 1)
Q = [fmpz_poly(0)]
for j in range(1, MM): Q.append(Q[-1] + ((-1)**(j - 1))*qq[j - 1])
ok = all(cut(tr(qq[r - 1]*Phi1(1, 2*r - 1))) == cut(((-1)**(r - 1))*(sigma - 2*sh(Q[r - 1], OFF))) for r in range(1, 11))
ok &= all(cut(Phi1(-1, 2*k - 3)) == cut(2*ONE - Phi1(-1, 2*k - 1) - sh(Phi1(-1, 2*k - 1), k - 1)) for k in range(-6, 11))
rog = sum((tr(mono(k*(3*k + 1)//2 + OFF)*(1 - mono(2*k + 1))) for k in range(20)), fmpz_poly(0))
ok &= cut(pi_) == cut(rog)
qqL = [fmpz_poly([1])]
for m in range(1, L): qqL.append(tr(qqL[-1]*(1 - mono(m))))
adh = ONE + sum((((-1)**n)*sh(qqL[n], n + 1 + OFF) for n in range(L)), fmpz_poly(0))   # the terms decay only linearly: n up to the order
ok &= cut(sigma) == cut(adh)
report(f'1. Lemma P158 (i) r <= 10, (ii) -6 <= k <= 10, (iii) pi = Rogers\' false theta series; sigma = 1 + sum (-1)^n q^(n+1)(q)_n; below q^{P - OFF}', ok)
def dbl(a, b, c, s1, s2, d, e, F1='1/(-q)'):
    acc = fmpz_poly(0)
    for m in range(MM):
        for n in range(MM):
            E = (a*m*m + 2*b*m*n + c*n*n + d*m + e*n)//2 + OFF
            if E < L: assert E >= 0; acc += (s1**m)*(s2**n)*tr(mono(E)*tr((imq[m] if F1 == '1/(-q)' else mq[m])*imq[n]))
    return acc
C = {x['id']: x for x in json.load(open('../../census2/cands2.json'))}
def canon(cf):                                           # the census stores coefficients up to constant, monomial factor, sign and q -> -q
    a = [int(v) for v in cf[1:]]; v = next(i for i, x in enumerate(a) if x); a = a[v:v + 25]
    if a[0] < 0: a = [-x for x in a]
    b2 = [x*(-1)**i for i, x in enumerate(a)]
    if b2[0] < 0: b2 = [-x for x in b2]
    return list(min(a, b2))
def census_ok(i, a, b, c, s1, s2, d, e, F1, val):
    x = C[i]
    return ((x['a'], x['b'], x['c'], x['s1'], x['s2'], x['d'], x['e'], x['f1'], x['f2'], x['cp']) == (a, b, c, s1, s2, d, e, F1, '1/(-q)', '')
            and canon((val.coeffs() + [0]*L)[OFF:OFF + 60])[:15] == x['coeffs'])
# 2. Theorem 154
ok = True
for i, d, e in ((259, 1, 0), (287, 1, 2), (316, 1, 4), (346, 3, 0), (376, 3, 2), (404, 3, 4)):
    Xv = dbl(1, 1, 2, 1, 1, d, e); r = (d + 1)//2
    ok &= census_ok(i, 1, 1, 2, 1, 1, d, e, '1/(-q)', Xv)
    f1st = sum((((-1)**(r + n - 1))*tr(tr(mono(n*n + e*n//2)*(sigma - 2*sh(Q[r + n - 1], OFF)))*tr(imq[n]*iqq[r + n - 1])) for n in range(MM - 10)), fmpz_poly(0))
    ok &= cut(Xv) == cut(f1st)
    if d == 1:
        prod = fmpz_poly([1])
        for j in range(0, L):
            if 1 + e//2 + 2*j < L: prod = tr(prod*(1 - mono(1 + e//2 + 2*j)))
        rem = sum((((-1)**n)*tr(mono(n*n + e*n//2 + OFF)*tr(Q[n]*iq2[n])) for n in range(1, MM)), fmpz_poly(0))
        ok &= cut(Xv) == cut(tr(prod*sigma) - 2*rem)
report('2. Theorem 154: both formulas for d259, d287, d316 (and the first for d346, d376, d404) against the double sums; ids and census coefficients', ok)
# 3. Theorem 155
rt = [fmpz_poly(0)]
for n in range(1, MM): rt.append(2*mono(n*(n - 1)//2) - tr((1 + mono(n - 1))*rt[-1]))
ok = True
for i, e in ((61, 0), (81, 2), (101, 4)):
    Xv = dbl(1, -1, 2, -1, 1, 1, e)
    ok &= census_ok(i, 1, -1, 2, -1, 1, 1, e, '1/(-q)', Xv)
    Ce = mono(0) + 2*sum((((-1)**n)*tr(mono(n*(n + 1 + e)//2)*inv(1 + mono(n))) for n in range(1, MM)), fmpz_poly(0))
    rhs = tr(Ce*pi_) + sum((tr(mono(n*(n + 1 + e)//2 + OFF)*tr(rt[n]*imq[n])) for n in range(1, MM)), fmpz_poly(0))
    ok &= cut(Xv) == cut(rhs)
    if e == 0:
        th4 = sum((((-1)**(abs(k) % 2))*mono(k*k) for k in range(-17, 18)), fmpz_poly(0))
        ok &= tr(2*Ce, P) == tr(1 + th4*th4, P)
report('3. Theorem 155 for d61, d81, d101 (e = 0, 2, 4) against the double sums; C_0 = (1 + theta_4^2)/2', ok)
# 4. Remark 2, the fourth class
def Fz(k):                                                # F(q^k; q) as offset series
    acc = fmpz_poly(0)
    for m in range(MM):
        E = k*m + m*(m + 1)//2 + OFF
        if E < L: assert E >= 0; acc += tr(mono(E)*mq[m])
    return acc
psi1 = Phi1(1, 1) * 0
psi1 = sum((tr(mono(m*(m + 1)//2 + OFF)*mq[m]) for m in range(MM)), fmpz_poly(0))      # Ramanujan: psi_1 = sum q^{n(n+1)/2}(-q)_n
psi0 = sum((tr(mono((m + 1)*(m + 2)//2 + OFF)*mq[m]) for m in range(MM)), fmpz_poly(0))  # psi_0 = sum q^{(n+1)(n+2)/2}(-q)_n
ok = Fz(0) == psi1 and sh(Fz(1), 1) == psi0
for i in (262, 290, 319, 349, 379, 407):
    x = C[i]; d, e = x['d'], x['e']
    Xv = dbl(1, 1, 2, 1, 1, d, e, F1='(-q)')
    ok &= census_ok(i, 1, 1, 2, 1, 1, d, e, '(-q)', Xv)
    rhs = sum((sh(tr(mono(n*n + e*n//2)*tr(imq[n]*Fz(n + (d - 1)//2))), 0) for n in range(MM - 5)), fmpz_poly(0))
    ok &= cut(Xv) == cut(rhs)
report('4. Remark 2: the six members of the fourth class = sum_n q^(n^2 + en/2)/(-q)_n F(q^(n + (d-1)/2)); F(1) = psi_1, qF(q) = psi_0', ok)
# 5. Remark 6 (i)
f0 = Phi1(1, 0) * 0
f0 = sum((tr(mono(n*n + OFF)*imq[n]) for n in range(MM)), fmpz_poly(0)); f1 = sum((tr(mono(n*n + n + OFF)*imq[n]) for n in range(MM)), fmpz_poly(0))
NC = 260; ranks = []
targets = [dbl(1, 1, 2, 1, 1, d, e) for d in (1, 3) for e in (0, 2, 4)] + [dbl(1, -1, 2, -1, 1, d, e) for d in (1, 3) for e in (0, 2, 4)]
for G in targets:
    cols = []
    for g in (G, f0, f1, sigma, pi_, ONE):
        for k in range(9): cols.append((tr(mono(k)*g).coeffs() + [0]*L)[OFF:OFF + NC])
    M = fmpq_mat(NC, len(cols), [cols[j][r] for r in range(NC) for j in range(len(cols))])
    ranks.append(M.rank())
report(f'5. Remark 6 (i): each of the twelve with f0, f1, sigma, pi, 1, multipliers of degree <= 8: ranks {sorted(set(ranks))} of 54 on {NC} coefficients (no relation)', all(r == 54 for r in ranks))

# 6. v164
def at(t, prec):
    ctx.prec = prec
    q = -arb(-t).exp()
    MX = int(math.sqrt(2*(prec*0.7 + 50)/t)) + 20
    qp = [arb(1)]
    for j in range(1, 2*MX + 2): qp.append(qp[-1]*q)
    mqv = [arb(1)]
    for m in range(1, MX + 1): mqv.append(mqv[-1]*(1 + qp[m]))
    X = arb(0)
    for m in range(MX):
        for n in range(MX):
            E = (m*m + 2*m*n + 2*n*n + m)//2
            if E > 0.7*prec/t*0 + (prec*0.7 + 50)/t: break
            X += q**E/(mqv[m]*mqv[n])
    f0v = sum((q**(n*n)/mqv[n] for n in range(MX)), arb(0))
    qqv = [arb(1)]
    for k in range(1, 4*MX): qqv.append(qqv[-1]*(1 - q**k))
    sig = sum((q**(m*(m + 1)//2)/mqv[m] for m in range(MX)), arb(0))          # sigma by its definition (quadratic decay)
    KP = int(math.sqrt(2*(prec*0.7 + 50)/(3*t))) + 10    # (q;q^2)inf = (q;q)inf/(q^2;q^2)inf by Euler's pentagonal series (the product converges only like e^{-tj})
    eul = lambda x: sum((((-1)**(abs(k) % 2))*x**(k*(3*k - 1)//2) for k in range(-KP, KP + 1)), arb(0))
    prodv = eul(q)/eul(q*q)
    Qv = [arb(0)]
    for j in range(1, MX + 1): Qv.append(Qv[-1] + ((-1)**(j - 1))*qqv[j - 1])
    q2v = [arb(1)]
    for n in range(1, MX + 1): q2v.append(q2v[-1]*(1 - q**(2*n)))
    rem = sum((((-1)**n)*q**(n*n)*Qv[n]/q2v[n] for n in range(1, MX)), arb(0))
    return X, f0v, sig, prodv, rem
rows = {}
for t, prec in ((0.0125, 1200), (0.0065, 1500), (0.003, 2400), (0.002, 3400)):
    X, f0v, sig, prodv, rem = at(t, prec)
    rows[t] = (X, f0v, sig, prodv, rem)
    print(f'   t = {t}: X = {float(X):.4e}, sigma = {float(sig):.4f}, (q;q^2)inf = {float(prodv):.4e}, 2 Rem = {float(2*rem):.4e}, X/f0 = {float(X/f0v):.5f}; '
          f'Theorem 154: |X - (prod sigma - 2 Rem)|/|prod sigma| = {float(abs(X - (prodv*sig - 2*rem))/abs(prodv*sig)):.1e}', flush=True)
tab = {0.0125: (-2.353e7, -2.080, 1.939e14, -4.032e14, 5.441), 0.0065: (-6.033e12, -2.040, 2.994e27, -6.109e27, 5.336), 0.003: (-5.838e25, -2.018, 3.405e59, -6.872e59, 5.280)}
ok = all(abs(float(rows[t][0])/v[0] - 1) < 1e-3 and abs(float(rows[t][2]) - v[1]) < 1e-3 and abs(float(rows[t][3])/v[2] - 1) < 1e-3
         and abs(float(2*rows[t][4])/v[3] - 1) < 1e-3 and abs(float(rows[t][0]/rows[t][1]) - v[4]) < 1e-3 for t, v in tab.items())
ok &= all(float(abs(rows[t][0] - (rows[t][3]*rows[t][2] - 2*rows[t][4]))/abs(rows[t][3]*rows[t][2])) < 1e-60 for t in rows)
report('6. v164: X = d259 from its double sum, sigma, (q;q^2)inf, 2 Rem, X/f0 as in the table at t = 0.0125, 0.0065, 0.003; Theorem 154 holds at q = -e^{-t}', ok)
ts = (0.0065, 0.003, 0.002)
def fit(vals):
    import numpy as np
    A = np.array([[1/t, math.log(t), 1] for t in ts]); return np.linalg.solve(A, np.array(vals))
cX = fit([float(abs(rows[t][0]).log()) for t in ts]); cf = fit([float(abs(rows[t][1]).log()) for t in ts]); cp = fit([float(abs(rows[t][3]*rows[t][2]).log()) for t in ts])
print(f'   fits from t = 0.0065, 0.003, 0.002: X: c = {cX[0]:.5f}, b = {cX[1]:.3f}; f0: c = {cf[0]:.5f}, b = {cf[1]:.3f}; (q;q^2)sigma: c = {cp[0]:.5f}; pi^2/60 = {math.pi**2/60:.5f}, pi^2/24 = {math.pi**2/24:.5f}')
r3 = [float(rows[t][0]/rows[t][1]) for t in (0.0065, 0.003, 0.002)]
import numpy as np
A = np.array([[1, t, t*t] for t in (0.0065, 0.003, 0.002)]); ex = np.linalg.solve(A, np.array(r3))[0]
print(f'   X/f0 at t = 0.0065, 0.003, 0.002: {r3}; quadratic extrapolation to t = 0: {ex:.5f}; 3 + sqrt 5 = {3 + math.sqrt(5):.5f}')
report('   M42: exponents pi^2/60 (X, f0, within 2e-4), pi^2/24 (the product form, within 5e-4), X/f0 -> 3 + sqrt 5 (within 2e-3), X < 0',
       abs(cX[0] - math.pi**2/60) < 2e-4 and abs(cf[0] - math.pi**2/60) < 2e-4 and abs(cp[0] - math.pi**2/24) < 5e-4 and abs(ex - 3 - math.sqrt(5)) < 2e-3
       and all(rows[t][0] < 0 for t in rows))
print('ALL OK' if ok_all else 'SOME FAILED')
