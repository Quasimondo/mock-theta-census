"""Independent check of addenda v109, v110, v111 (the parts without the off-lattice solutions of v86), Claude Opus 5.5, 6 Dec 2026.
Own code from the texts; nothing from double.py, family.py, factor.py, special.py, series.py, average.py.
  1. Lemma P89 (v109): H_n(2, l; 0; q) against the bilinear forms in E, O of omega, as power series in q^(1/4), n <= 10, below q^60.
  2. Phi_b: the inversion relation (v110) at three points; the residue formula of Phi_b at four poles (limit (y - p) Phi_b(y)).
  3. Theorem 120 (M17): the integral of F over C(0; theta1, theta2), computed by quadrature with my own Phi_b, against the
     closed form, at two new points (x, u) not used in v109-v111.
  4. Lemma P90 (i) at 300 random (v, q).
  5. F on a shifted lattice (v110 §3): the product formula against F(p) evaluated directly, a = 1/2, c = 0 and a = 0, c = 1/2.
  6. Lemma P92 (i), (ii) (v111) at a numeric nome; (iii): the values of Y, Y~ at u_{j,N}.
  7. Lemma P93 (v111), the relations used: N = 1 for k = 2 (D_e = 2 - chi1 - X1, D_o = Q~^(-1/4)(X - chi)); k = 3 at W = +-p^(-3/2);
     k = 1 at W = +-i p^(1/2); and Observation M19 (the four false theta formulas), exact to q^200.
Controls: 3 with the sign of O.O~ flipped; 7 (M19) with one exponent changed.
"""
import random
from mpmath import mp, mpf, mpc, exp, pi, sqrt, quad, inf, nstr, fabs, log
from flint import fmpz_poly
mp.dps = 32
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= ok; print(('ok   ' if ok else 'FAIL ') + name, flush=True)
e = lambda z: exp(2j*pi*z)

# ---------- 1. Lemma P89, exact, in t = q^(1/4)
N1 = 240                                               # in t
def tm(k): return fmpz_poly([0]*k + [1])
def trc(p, n=N1): c = p.coeffs()[:n]; return fmpz_poly(c) if c else fmpz_poly(0)
def inv(p, n=N1):
    c = p.coeffs(); out = [0]*n; out[0] = 1
    for m in range(1, n):
        out[m] = -sum(c[i]*out[m - i] for i in range(1, min(m, len(c) - 1) + 1) if c[i])
    return fmpz_poly(out)
def poch_t(m, step=4, start=4, sign=1):                # prod_{i<m} (1 - sign t^(start + step i))
    p = fmpz_poly([1])
    for i in range(m):
        if start + step*i < N1: p = trc(p*(1 - sign*tm(start + step*i)))
    return p
def gauss_t(n, k):
    if k < 0 or k > n: return fmpz_poly(0)
    num = fmpz_poly([1]); den = fmpz_poly([1])
    for i in range(k): num *= (1 - tm(4*(n - i))); den *= (1 - tm(4*(i + 1)))
    q_, r_ = divmod(num, den); assert r_ == 0
    return q_
iqs = {}
def iq(m):
    if m not in iqs: iqs[m] = inv(poch_t(m))
    return iqs[m]
def omega_parts(Yt, Ysign):                            # E, O of omega(Y) with Y = Ysign * t^Yt, nome q = t^4: series in t
    E_ = fmpz_poly(0); O_ = fmpz_poly(0)
    for s in range(0, 40):
        ex = s*s + Yt*s
        if ex >= N1: break
        term = trc(tm(ex)*iq(s))*(Ysign**s)
        if s % 2: O_ += term
        else: E_ += term
    return trc(E_), trc(O_)
ok = True
for n in range(0, 11):
    for l in (1, 2):
        chi = l - 1
        H = fmpz_poly(0)                                   # H_n(2,l;0;q) = sum_m q^{m^2+m}[n+m+chi; 2m+chi]
        for m in range(0, n + 1):
            H += trc(tm(4*(m*m + m))*gauss_t(n + m + chi, 2*m + chi))
        H = trc(H)
        Er, Or = omega_parts(2, 1)                         # omega(r), r = q^{1/2} = t^2
        Em, Om = omega_parts(4*(n + 1), -1)                # omega(-q^{n+1})
        E1, O1 = omega_parts(0, 1)                         # omega(1)
        if l == 1:
            ok &= H == trc(Er*Em + Or*Om)
        else:
            ok &= trc(tm(1)*H) == trc(O1*Em + E1*Om)
report('1. Lemma P89 (v109): H_n(2,l;0;q) bilinear in E, O of omega, n <= 10, below q^%d' % (N1//4), ok)

# ---------- Phi_b
def qp(v, q):                                          # (v; q)_inf, numerically
    p = mpc(1); n = 0
    while True:
        t = v*q**n
        p *= 1 - t
        n += 1
        if fabs(t) < mpf(10)**(-mp.dps - 5) and n > 3: break
        if n > 4000: break
    return p
class Fad:
    def __init__(s, x):
        s.x = mpc(x); s.b = sqrt(s.x); s.q = e(s.x); s.qt = e(-1/s.x)
        s.qh = e(s.x/2); s.qth = e(-1/(2*s.x)); s.cb = 1j*(s.b + 1/s.b)/2
        s.qinf = qp(s.q, s.q); s.qtinf = qp(s.qt, s.qt)
    def phi(s, y):
        return qp(-s.qh*exp(2*pi*s.b*y), s.q)/qp(-s.qth*exp(2*pi*y/s.b), s.qt)
ok = True
for x in (mpc('0.7', '0.6'), mpc('-0.4', '0.9')):
    Fb = Fad(x)
    for y in (mpc('0.13', '0.21'), mpc('-0.3', '0.05'), mpc('0.2', '-0.4')):
        lhs = Fb.phi(y)*Fb.phi(-y); rhs = Fb.phi(mpc(0))**2*exp(1j*pi*y*y)
        ok &= fabs(lhs/rhs - 1) < mpf(10)**-25
report('2a. inversion relation Phi_b(y) Phi_b(-y) = Phi_b(0)^2 e^{pi i y^2} at 6 points', ok)
ok = True
Fb = Fad(mpc('0.7', '0.6'))
for m, n in ((0, 0), (1, 0), (0, 2), (2, 1)):
    p = Fb.cb + 1j*(m*Fb.b + n/Fb.b)
    eps = mpf(10)**-14
    lim = eps*Fb.phi(p + eps)
    qm = qp(Fb.q, Fb.q)/qp(Fb.q**(m + 1), Fb.q); qtn = qp(Fb.qt, Fb.qt)/qp(Fb.qt**(n + 1), Fb.qt)
    form = -(Fb.b/(2*pi))*(Fb.qinf/Fb.qtinf)*(-1)**n*Fb.qt**(n*(n + 1)//2)/(qm*qtn)
    ok &= fabs(lim/form - 1) < mpf(10)**-12
report('2b. residue formula of Phi_b at (m,n) = (0,0), (1,0), (0,2), (2,1)', ok)

# ---------- 3. Theorem 120
def omega_num(Y, q, qq4):                              # E, O at nome q, with q^{s^2/4} = qq4(s)
    E_ = mpc(0); O_ = mpc(0); pq = mpc(1)
    for s in range(0, 200):
        if s > 0: pq *= 1 - q**s
        t = qq4(s)*Y**s/pq
        if s % 2: O_ += t
        else: E_ += t
        if s > 10 and fabs(t) < mpf(10)**-40: break
    return E_, O_
def thm120(x, u, flip=False):
    Fb = Fad(x); b = Fb.b; beta = mp.arg(b)
    F = lambda y: Fb.phi(y)*exp(-1j*pi*y*y/2 + 2j*pi*u*y)
    th2 = (pi/2 - beta)/2; th1 = pi - (pi/2 - beta)/2
    d1, d2 = exp(1j*th1), exp(1j*th2)
    I = -quad(lambda r: F(r*d1)*d1, [0, 1, 2, 4, 8]) + quad(lambda r: F(r*d2)*d2, [0, 1, 2, 4, 8])
    Y = 1j*e(x/4)*exp(-2*pi*u*b); Yt = -1j*e(-1/(4*x))*exp(-2*pi*u/b)
    E_, O_ = omega_num(Y, Fb.q, lambda s: e(x*s*s/4))
    Et, Ot = omega_num(Yt, Fb.qt, lambda s: e(-s*s/(4*x)))
    br = E_*Et + E_*Ot + O_*Et + (1 if flip else -1)*O_*Ot
    cf = -1j*b*exp(-1j*pi*Fb.cb**2/2 + 2j*pi*u*Fb.cb)*(Fb.qinf/Fb.qtinf)*br
    return I, cf
ok = True; okc = True
for x, u in ((mpc('0.7', '0.6'), mpc('0.1', '-0.2')), (mpc('-0.5', '0.8'), mpc('-0.25', '0.05'))):
    I, cf = thm120(x, u)
    print('   x = %s, u = %s: integral %s, closed form %s, difference %s' % (nstr(x, 3), nstr(u, 3), nstr(I, 12), nstr(cf, 12), nstr(fabs(I - cf), 3)))
    ok &= fabs(I - cf) < mpf(10)**-20
    I2, cf2 = thm120(x, u, flip=True); okc &= fabs(I2 - cf2) > mpf(10)**-6
report('3. Theorem 120 (v110): the integral by quadrature = the closed form, two new (x, u), to 1e-20', ok)
report('3 control: with +O.O~ it fails', okc)

# ---------- 4. Lemma P90 (i)
random.seed(7)
ok = True; worst = mpf(10)**9
mp.dps = 20
for _ in range(300):
    rq = mpf(random.uniform(0.05, 0.8)); q = rq*exp(2j*pi*random.random())
    v = mpf(10)**random.uniform(-1, 4)*exp(2j*pi*random.random())
    lhs = fabs(qp(v, q))
    dl = min([mpf(1)] + [fabs(1 - v*q**n) for n in range(0, 400)])
    rhs = dl**2*fabs(q)**0.5*fabs(qp(fabs(q), fabs(q)))**2*exp(max(0, log(fabs(v)))**2/(2*log(1/fabs(q))))
    worst = min(worst, lhs/rhs); ok &= lhs >= rhs
mp.dps = 32
report('4. Lemma P90 (i) at 300 random (v, q): least ratio %s' % nstr(worst, 4), ok)

# ---------- 5. F on the shifted lattices
ok = True
x = mpc('0.7', '0.6'); u = mpc('0.1', '-0.2'); Fb = Fad(x); b = Fb.b
for a, c in ((mpf(1)/2, 0), (0, mpf(1)/2)):
    for m, n in ((0, 0), (1, 2), (2, 1)):
        p = Fb.cb + 1j*((m + a)*b + (n + c)/b)
        direct = Fb.phi(p)*exp(-1j*pi*p*p/2 + 2j*pi*u*p)
        M = m + a + mpf(1)/2; Np = n + c + mpf(1)/2
        epa, epc = e(a), e(c)
        form = (e(x*M*M/4)*exp(1j*pi*M*Np)*e(Np*Np/(4*x))*exp(-2*pi*u*(b*M + Np/b))
                *qp(epc*e(x*(m + a + 1)), Fb.q)/qp(epa*e((n + c)/x), Fb.qt))    # e(x*t), not the principal power q**t
        ok &= fabs(direct/form - 1) < mpf(10)**-20
report('5. F on the shifted lattices (v110 §3), (a, c) = (1/2, 0), (0, 1/2), three points each', ok)

# ---------- 6. Lemma P92
ok = True
x = mpc('0.6', '0.7'); q = e(x); q4 = lambda k: e(x*k/4)
def om(Y): Ee, Oo = omega_num(Y, q, lambda s: e(x*s*s/4)); return Ee + Oo
for Y in (mpc('0.3', '0.2'), mpc('-0.7', '0.1'), q4(2), -q4(-2)):
    ok &= fabs(om(Y) - om(Y*q) - q4(1)*Y*om(Y*q4(2))) < mpf(10)**-25
for epsn in (1, -1):
    a0 = epsn*q4(2); a1 = epsn*q4(-2)
    ok &= fabs(om(a0)*om(-a1) - om(-a0)*om(a1) + 2*epsn*q4(-1)) < mpf(10)**-25
b = sqrt(x)
for j in (-1, 0, 1, 2):
    for Nn in (0, 1):
        uu = 1j*(1 - 4*Nn)/(4*b) + 1j*(2*j + 1)*b/4
        Y = 1j*e(x/4)*exp(-2*pi*uu*b); Yt = -1j*e(-1/(4*x))*exp(-2*pi*uu/b)
        ok &= fabs(Y - e(-x*j/2)) < mpf(10)**-25 and fabs(Yt - (-1)**(j + 1)*e(-(mpf(1)/2 - Nn)/x)) < mpf(10)**-25
report('6. Lemma P92 (i), (ii), (iii) (v111) at a numeric nome and at the special points u_{j,N}', ok)

# ---------- 7. Lemma P93 relations and Observation M19, exact (in q, or p for k = 1, 3)
NQ = 200
def tq(k): return fmpz_poly([0]*k + [1])
def tr2(p): c = p.coeffs()[:NQ]; return fmpz_poly(c) if c else fmpz_poly(0)
def inv2(p): return inv(p, NQ)
def pochq(m, start, step, sign):                      # prod_{i<m} (1 - sign q^{start + step i})
    p = fmpz_poly([1])
    for i in range(m):
        if start + step*i < NQ: p = tr2(p*(1 - sign*tq(start + step*i)))
    return p
def ssum(f, top=60):
    acc = fmpz_poly(0)
    for n in range(top):
        ex, den, sg = f(n)
        if ex >= NQ: continue
        acc += sg*tr2(tq(ex)*inv2(den))
    return tr2(acc)
mq = lambda m: pochq(m, 1, 1, -1)                     # (-q; q)_m
X_ = ssum(lambda n: (n*n, mq(2*n), (-1)**n))
chi_ = ssum(lambda n: ((n + 1)**2, mq(2*n + 1), (-1)**n))
X1 = ssum(lambda n: (n*n + n, mq(2*n), (-1)**n))
chi1 = ssum(lambda n: (n*n + n, mq(2*n + 1), (-1)**n))
De1 = ssum(lambda l: (l*l - l, mq(2*l), (-1)**l))
Do1 = ssum(lambda l: (l*l, mq(2*l + 1), (-1)**l))      # times q^{-1/4}
ok = De1 == tr2(2 - chi1 - X1) and Do1 == tr2(X_ - chi_)
report('7a. Lemma P93, k = 2, N = 1: D_e = 2 - chi1 - X1, D_o = Q~^(-1/4)(X - chi), to q^%d' % NQ, ok)
pp = lambda m: pochq(m, 1, 2, 1)                      # (p; p^2)_m in variable p
phi_ = ssum(lambda n: (n*(n + 1)//2, pp(n + 1), 1)); psi_ = ssum(lambda n: ((n + 1)*(n + 2)//2, pp(n + 1), 1))
phib = ssum(lambda n: (n*(n + 1)//2, pp(n + 1), (-1)**(n + 1))); psib = ssum(lambda n: ((n + 1)*(n + 2)//2, pp(n + 1), (-1)**(n + 1)))
# Phi+(W) = sum_{nu>=1} p^{nu^2/2} W^nu/(p;p^2)_nu ; at W = +-p^{-3/2}: exponent nu(nu-3)/2 (can be -1 at nu = 1, 2): use p * Phi+
pPhi = lambda sg: ssum(lambda nu: (nu*(nu - 3)//2 + 1, pp(nu), sg**nu) if nu >= 1 else (NQ, fmpz_poly([1]), 0))
ok = pPhi(1) == tr2(1 + phi_ + psi_) and pPhi(-1) == tr2(psib - 1 - phib)
report('7b. Lemma P93, k = 3: Phi+(+-p^(-3/2)) = (1 + phi + psi)/p, (psi^b - 1 - phib)/p, to p^%d' % NQ, ok)
# k = 1: (1 +- i) Phi-(+-i p^{1/2}) = psi(-p) +- i psi^b(-p), Phi-(W) = sum p^{nu^2/2} W^nu/(-p;p^2)_nu; at W = i p^{1/2}: i^nu p^{nu(nu+1)/2}
mpp = lambda m: pochq(m, 1, 2, -1)                    # (-p; p^2)_m
def gauss_series(sg):                                  # returns (real, imag) of (1 + sg i) Phi-(sg i p^{1/2})
    re = fmpz_poly(0); im = fmpz_poly(0)
    for nu in range(1, 40):
        ex = nu*(nu + 1)//2
        if ex >= NQ: break
        base = tr2(tq(ex)*inv2(mpp(nu)))
        z = (1j*sg)**nu*(1 + 1j*sg)                     # Gaussian integer
        re += int(round(z.real))*base; im += int(round(z.imag))*base
    return tr2(re), tr2(im)
neg = lambda f: fmpz_poly([c*(-1)**i for i, c in enumerate(f.coeffs())])   # f(-p)
ok = True
for sg in (1, -1):
    re, im = gauss_series(sg)
    ok &= re == tr2(neg(psi_)) and im == tr2(sg*neg(psib))
report('7c. Lemma P93, k = 1: (1 +- i) Phi-(+-i p^(1/2)) = psi(-p) +- i psi^b(-p), to p^%d' % NQ, ok)
def fts(terms):
    acc = fmpz_poly(0)
    for ex, sg in terms:
        if 0 <= ex < NQ: acc += sg*tq(ex)
    return acc
R = range(0, 40)
m19 = [(X1, fts([(n*(5*n + 1)//2, 1) for n in R] + [(n*(5*n - 1)//2, -1) for n in R if n >= 1])),
       (chi1, fts([(n*(5*n + 3)//2, 1) for n in R] + [(n*(5*n - 3)//2, -1) for n in R if n >= 1])),
       (psib, fts([(5*n*n - 6*n + 2, (-1)**n) for n in R if n >= 1] + [(5*n*n - 4*n + 1, (-1)**n) for n in R if n >= 1])),
       (phib, fts([(5*n*n + 2*n, (-1)**(n + 1)) for n in R] + [(5*n*n + 8*n + 3, (-1)**(n + 1)) for n in R]))]
report('7d. Observation M19 (v111): the four false theta formulas, to q^%d' % NQ, all(a == tr2(b) for a, b in m19))
bad = fts([(n*(5*n + 1)//2, 1) for n in R] + [(n*(5*n + 1)//2 + 1, -1) for n in R if n >= 1])
report('7d control: X1 against a wrong false theta series fails', X1 != tr2(bad))
print('ALL OK' if ok_all else 'SOME FAILED')
