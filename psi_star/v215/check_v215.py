"""Independent check of docs/addendum-v215.md (Claude Opus).
Own code (mpmath; python-flint acb_poly for the recipe (R4) in ball arithmetic); nothing from fourth.py.
Parts:
  A  Lemma P256: (a) exact for m < 400; (b) the decomposition; (c) the integral
  B  Lemma P257: (a) the product identity; (b) the main terms; (c) the Bernoulli terms, R_K against the term K
  C  Lemma P258 on grids
  D  the recipe (R4) (own implementation), b^+-_1, b^+-_2, d^+-_0 closed forms, d^+-_j/d^+-_0 against the closed forms of v48
  E  Lemma P259 (a): G_c against its expansion, J <= 4; (b) at sigma < 0
  F  Theorem 227 / Corollary 77: O(i e^{-t}) against the two sums; Theorem 227 (a) at sigma = 1
"""
import sys, time, math
import mpmath as mp
from flint import acb, arb, acb_poly, ctx
T0 = time.time()
ALL = []
def report(name, ok, extra=''):
    ALL.append(bool(ok)); print(('OK   ' if ok else 'FAIL ') + name + ('  ' + extra if extra else '')); sys.stdout.flush()
mp.mp.dps = 40
V = mp.clsin(2, mp.pi/3); LAM = mp.sqrt(15)
z = mp.expj(mp.pi/4)
def O_series(q, tol=mp.mpf(10)**-35):
    s = 0; term = mp.mpc(1); m = 0; q2 = q*q; q2m = mp.mpc(1)
    while True:
        s += term
        if m > 5 and abs(term) < tol*max(1, abs(s)): return s
        m += 1; q2m *= q2; term = term*q**m/(1 - q2m)
def G(c, tau, tol=mp.mpf(10)**-35):
    Q = mp.exp(-2*tau); s = 0; term = mp.mpc(1); m = 0; mQm = mp.mpc(1); e = mp.exp(-tau)
    while True:
        s += term
        if m > 5 and abs(term) < tol*max(1, abs(s)): return s
        m += 1; mQm *= -Q; term = term*c*e**m/(1 - mQm)
# ---------------------------------------------------------------- A
print('Part A. Lemma P256')
ok = all(abs(1j**((m*(m + 1)//2) % 4) - (z**(3*m) if m % 2 == 0 else z**(m + 1))) < 1e-30 for m in range(400))
report('P256 (a): i^{m(m+1)/2} = z^{3m} (m even), z^{m+1} (m odd), m < 400', ok)
ok = True
for tau in (mp.mpc('0.1', '0'), mp.mpc('0.05', '0.07'), mp.mpc('0.04', '-0.1')):
    lhs = O_series(1j*mp.exp(-tau))
    rhs = (z*G(z, tau) + G(z**3, tau) - z*G(-z, tau) + G(-z**3, tau))/2
    ok &= abs(lhs - rhs) < 1e-30*abs(lhs)
    ok &= abs(O_series(-1j*mp.exp(-tau)) - mp.conj(O_series(1j*mp.exp(-mp.conj(tau))))) < 1e-30*abs(lhs)
    ok &= abs(G(z**3, tau) - mp.conj(G(-z, mp.conj(tau)))) < 1e-30*abs(lhs) and abs(G(-z**3, tau) - mp.conj(G(z, mp.conj(tau)))) < 1e-30*abs(lhs)
report('P256 (b), (d): the decomposition and the conjugations, three tau', ok)
def qp(w, Q):     # (w; Q)_inf
    p = mp.mpc(1); Qn = mp.mpc(1)
    while True:
        p *= (1 - w*Qn); Qn *= Q
        if abs(Qn) < mp.mpf(10)**-38: return p
mp.mp.dps = 25
ok = True
for c, tau in ((z, mp.mpc('0.1', '0.05')), (-z, mp.mpc('0.08', '-0.04'))):
    Q = mp.exp(-2*tau)
    I = mp.quad(lambda u: mp.exp(-u*u/(2*tau))/qp(c*mp.exp(-tau/2 + 1j*u), -Q), mp.linspace(-4, 4, 17))
    val = (2*mp.pi*tau)**-0.5*I
    ok &= abs(val - G(c, tau)) < 1e-15*abs(val)
report('P256 (c): G_c = (2 pi tau)^{-1/2} int e^{-u^2/(2 tau)}/(c e^{-tau/2+iu}; -Q) du, two (c, tau)', ok)
mp.mp.dps = 40
# ---------------------------------------------------------------- B
print('Part B. Lemma P257')
ok = True
for w, tau in ((mp.mpc('0.3', '0.5'), mp.mpc('0.05', '0.02')), (mp.expj(0.7)*0.99, mp.mpc('0.03', '0'))):
    Q = mp.exp(-2*tau)
    ok &= abs(qp(w, -Q) - qp(w, Q*Q)*qp(-w*Q, Q*Q)) < 1e-30 and abs(qp(-w, Q) - qp(-w, Q*Q)*qp(-w*Q, Q*Q)) < 1e-30
report('P257 (a): (w; -Q) = (w; Q^2)(-wQ; Q^2), (-w; Q) = (-w; Q^2)(-wQ; Q^2)', ok)
def LiN(n, w): return mp.polylog(n, w)
def R4K(w, tau, K):
    Q = mp.exp(-2*tau)
    lg = 0; Qn = mp.mpc(1)          # log 1/(w; -Q) as the sum of principal logarithms of the factors
    while True:
        lg -= mp.log(1 - w*Qn); Qn *= -Q
        if abs(Qn) < mp.mpf(10)**-38: break
    exact = lg - mp.polylog(2, w*w)/(8*tau) + mp.log(1 - w)/2
    ser = sum(mp.bernoulli(2*k)/mp.factorial(2*k)*((4*tau)**(2*k - 1)*LiN(2 - 2*k, w) - (4**(2*k - 1) - 2**(2*k - 1))*tau**(2*k - 1)*LiN(2 - 2*k, -w)) for k in range(1, K))
    nxt = mp.bernoulli(2*K)/mp.factorial(2*K)*((4*tau)**(2*K - 1)*LiN(2 - 2*K, w) - (4**(2*K - 1) - 2**(2*K - 1))*tau**(2*K - 1)*LiN(2 - 2*K, -w))
    return (exact - ser)/nxt - 1
worst = 0
for w in (mp.mpc('0.4', '0.3'), mp.expj(mp.pi/6), -mp.expj(mp.pi/6), mp.mpc('-0.2', '0.6')):
    for sg in (0, 1, -2):
        for t in (mp.mpf('0.004'), mp.mpf('0.002')):
            tau = t*(1 + 1j*sg)
            for K in (1, 2, 3):
                r = R4K(w, tau, K); worst = max(worst, abs(r)/abs(tau))
report(f'P257 (b), (c): log 1/(w; -Q) = Li2(w^2)/(8 tau) - log(1-w)/2 + Bernoulli terms; R_K = (term K)(1 + r), |r| <= {mp.nstr(worst, 3)} |tau| (K <= 3, four w, two on |w| = 1)', worst < 1)
# ---------------------------------------------------------------- C
print('Part C. Lemma P258')
Phi_i = lambda u: -u**2/2 + mp.polylog(2, 1j*mp.expj(u))/2
P4 = lambda u: -u**2/2 + mp.polylog(2, 1j*mp.expj(2*u))/8
u0 = -mp.pi/12
ok = abs(P4(u0) - 1j*V/8) < 1e-30 and abs(mp.diff(P4, u0)) < 1e-25 and abs(mp.diff(P4, u0, 2) + mp.sqrt(3)/2*mp.expj(mp.pi/6)) < 1e-25
mx = -1
for x in mp.linspace(-6, 6, 1201):
    P = P4(x); ok &= abs(P - Phi_i(2*x)/4) < 1e-30
    ok &= mp.re(P) <= -mp.mpf(3)/8*(x - u0)**2 + 1e-30
    if -mp.pi/4 <= x <= 3*mp.pi/4: ok &= abs(mp.re(P) + mp.mpf(3)/8*(x - u0)**2) < 1e-25
    ok &= abs(mp.im(P) - mp.clsin(2, 2*x + mp.pi/2)/8) < 1e-25 and abs(mp.im(P)) <= V/8 + 1e-30
    for s in mp.linspace(0, LAM, 16):
        mx = max(mx, (mp.re(P) - s*mp.im(P))/(1 + s*s))
report(f'P258 (a), (b): saddle, value iV/8, Phi\'\'; Re <= -(3/8)(u + pi/12)^2 (= on [-pi/4, 3pi/4]); Im = Cl2(2u + pi/2)/8; max (Re - s Im)/(1 + s^2) = {mp.nstr(mx, 3)} <= V/32 = {mp.nstr(V/32, 3)}',
       ok and mx <= V/32)
# ---------------------------------------------------------------- D
print('Part D. the recipe (R4)')
ctx.prec = 400
mp.mp.dps = 130
def ppolys(N):
    P = [[0, 1]]
    for _ in range(N):
        p = P[-1]; der = [i*p[i] for i in range(1, len(p))]
        new = [0]*(len(der) + 2)
        for i, c in enumerate(der): new[i+1] += c; new[i+2] += c
        P.append(new)
    return P
PP = ppolys(60)
def Lineg(n, w):        # Li_{-n}(w) = p_n(w/(1-w)), n >= 0
    y = w/(1 - w); s = acb(0); yp = acb(1)
    for c in PP[n]: s += yp*c; yp *= y
    return s
def Li(n, w): return Lineg(-n, w)   # n <= 0
def bern(n): return arb(mp.nstr(mp.bernoulli(n), 120))
def recipe4(w0, J):
    W = 2*J; S = [dict() for _ in range(W + 1)]
    def add(n, d, v):
        if 1 <= n <= W: S[n][d] = S[n].get(d, acb(0)) + v
    for m in range(3, W + 3): add(m - 2, m, Li(2 - m, w0*w0)*2**(m - 3)/math.factorial(m))
    add(1, 1, acb(arb(1)/2))
    for m in range(1, W + 1): add(m, m, Li(1 - m, w0)/(2*math.factorial(m)))
    add(2, 0, acb(arb(1)/8))
    k = 1
    while 2*(2*k - 1) <= W:
        for m in range(0, W - 2*(2*k - 1) + 1):
            add(2*(2*k - 1) + m, m, bern(2*k)/math.factorial(2*k)*(Li(2 - 2*k - m, w0)*4**(2*k - 1) - Li(2 - 2*k - m, -w0)*(4**(2*k - 1) - 2**(2*k - 1)))/math.factorial(m))
        k += 1
    Sp = [acb_poly([S[n].get(d, acb(0)) for d in range(max(S[n]) + 1)]) if S[n] else acb_poly([]) for n in range(W + 1)]
    E = [acb_poly([1])]
    for n in range(1, W + 1):
        acc = acb_poly([])
        for kk in range(1, n + 1):
            if Sp[kk].degree() >= 0: acc += Sp[kk]*E[n - kk]*kk
        E.append(acc*acb(arb(1)/n))
    Phi2 = -1 - Li(0, w0*w0)/2
    out = []
    for j in range(J + 1):
        c = E[2*j].coeffs(); s = acb(0); df = arb(1); Pp = acb(1)
        for m in range(0, len(c), 2):
            if m > 0: df *= (m - 1); Pp *= Phi2
            s += c[m]*df/Pp
        out.append(s)
    return out
def a2m(x): return mp.mpc(mp.mpf(x.real.mid().str(80, radius=False)), mp.mpf(x.imag.mid().str(80, radius=False)))
pi6 = acb(0, arb.pi()/6).exp()
JD = 6
bp = [a2m(x) for x in recipe4(pi6, JD)]; bm = [a2m(x) for x in recipe4(-pi6, JD)]
mp.mp.dps = 60
z = mp.expj(mp.pi/4)
wp, wm = mp.expj(mp.pi/6), -mp.expj(mp.pi/6)
cp = (2/mp.sqrt(3))**0.5*mp.expj(-mp.pi/8)*(1 - wp)**-0.5; cm = (2/mp.sqrt(3))**0.5*mp.expj(-mp.pi/8)*(1 - wm)**-0.5
dp = [z/2*(cp*bp[j] - cm*bm[j]) for j in range(JD + 1)]; dm = [mp.conj(cp*bm[j] + cm*bm[j])/2 for j in range(JD + 1)]
dm = [mp.conj(cp*bp[j] + cm*bm[j])/2 for j in range(JD + 1)]
ok = abs(bp[1] - mp.mpc('0.1220085', '-0.4954356')) < 1e-7 and abs(bp[2] - mp.mpc('-2.2428075', '-0.6329962')) < 1e-7
ok &= abs(bm[1] - mp.mpc('-0.4553418', '-0.1621022')) < 1e-7 and abs(bm[2] - mp.mpc('-0.5134296', '2.3623741')) < 1e-7
report('D: b^+_1, b^+_2, b^-_1, b^-_2 of my recipe (R4) are those of the table', ok, f'b+_1 = {mp.nstr(bp[1], 8)}')
ok = abs(dp[0] - 1j*(3*(2 + mp.sqrt(3)))**-0.25) < 1e-50 and abs(dm[0] - (3*(2 - mp.sqrt(3)))**-0.25) < 1e-50
report('Cor 77: d+_0 = i (3(2+sqrt3))^{-1/4}, d-_0 = (3(2-sqrt3))^{-1/4} (to 1e-50)', ok, f'{mp.nstr(dp[0], 12)}, {mp.nstr(dm[0], 12)}')
s3 = mp.sqrt(3)
v48 = {1: lambda sg: -(mp.mpf(1)/3 + sg*77*s3/216)*1j, 2: lambda sg: -mp.mpf(89449)/31104 - sg*647*s3/648,
       3: lambda sg: (mp.mpf(1281421)/93312 + sg*1342779241*s3/100776960)*1j}
errs = []
for sg, d in ((1, dp), (-1, dm)):
    for j in (1, 2, 3):
        errs.append(abs(d[j]/d[0] - v48[j](sg)))
report(f'D: d^+-_j/d^+-_0 (j = 1, 2, 3) equal the closed forms of v48 sec. 3 (upper sign for +iV/8): max difference {mp.nstr(max(errs), 3)}', max(errs) < 1e-50)
# ---------------------------------------------------------------- E, F
print('Part E, F. Lemma P259, Theorem 227, Corollary 77')
mp.mp.dps = 40
V = mp.clsin(2, mp.pi/3)
worst = 0
for c, b, cc in ((z, bp, cp), (-z, bm, cm)):
    for sg in (0, 0.5, 1, 2, 3.8):
        for t in (mp.mpf('0.02'), mp.mpf('0.01')):
            tau = t*(1 + 1j*sg)
            val = G(c, tau)*mp.exp(-1j*V/(8*tau))/cc
            for J in range(1, 5):
                r = (val - mp.fsum(b[j]*tau**j for j in range(J)))/(b[J]*tau**J) - 1
                worst = max(worst, abs(r)/abs(tau))
report(f'P259 (a): G_c e^(-iV/(8 tau))/c_+- = sum_(j<J) b_j tau^j + b_J tau^J (1 + r), |r| <= {mp.nstr(worst, 3)} |tau| (c = +-z, five sigma, t = 0.02, 0.01, J <= 4)', worst < 60)
mxl = -1
for c in (z, -z):
    for sg in (-0.3, -1, -2, -3.8):
        for t in (mp.mpf('0.02'), mp.mpf('0.01'), mp.mpf('0.005')):
            mxl = max(mxl, t*mp.log(abs(G(c, t*(1 + 1j*sg)))))
report(f'P259 (b): max t log|G_c| at sigma < 0 = {mp.nstr(mxl, 3)} <= V/32 = {mp.nstr(V/32, 3)} (not sharp)', mxl < V/32)
rows = []; ok = True
for t in (mp.mpf('0.04'), mp.mpf('0.02'), mp.mpf('0.01')):
    val = O_series(1j*mp.exp(-t))
    for J in range(1, 6):
        approx = mp.exp(1j*V/(8*t))*mp.fsum(dp[j]*t**j for j in range(J)) + mp.exp(-1j*V/(8*t))*mp.fsum(dm[j]*t**j for j in range(J))
        q = abs(val - approx)/((abs(dp[J]) + abs(dm[J]))*t**J)
        rows.append(q); ok &= q < 1.2
    if t == mp.mpf('0.01'): v01 = val
report(f'Cor 77: |O(i e^-t) - two sums| / ((|d+_J| + |d-_J|) t^J) in [{mp.nstr(min(rows), 2)}, {mp.nstr(max(rows), 2)}] (J <= 5, t = 0.04, 0.02, 0.01); O(i e^-0.01) = {mp.nstr(v01, 7)}',
       ok and abs(v01 - mp.mpc('0.988208', '0.419232')) < 1e-6)
# Theorem 227 (a) at sigma = 1: the e^{iV/(8 tau)} part dominates the error term e^{V/(32t)}
ok = True
for t in (mp.mpf('0.02'), mp.mpf('0.01')):
    tau = t*(1 + 1j)
    val = O_series(1j*mp.exp(-tau))
    main = mp.exp(1j*V/(8*tau))*mp.fsum(dp[j]*tau**j for j in range(4))
    rest = abs(val - main)
    ok &= rest < abs(dp[4]*tau**4*mp.exp(1j*V/(8*tau)))*3 + 10*mp.exp(V/(32*t))
    print(f'    t = {t}, sigma = 1: |O - main| = {mp.nstr(rest, 3)}, |main| = {mp.nstr(abs(main), 3)}, e^(V/(32t)) = {mp.nstr(mp.exp(V/(32*t)), 3)}')
report('Thm 227 (a) at sigma = 1: O(i e^{-tau}) = e^{iV/(8 tau)} (4 terms) + O(|tau|^4 e^{...}) + O(e^{V/(32t)})', ok)

print(f'\n{sum(ALL)}/{len(ALL)} checks passed; {time.time()-T0:.0f} s')
print('ALL OK' if all(ALL) else 'SOME FAILED')
