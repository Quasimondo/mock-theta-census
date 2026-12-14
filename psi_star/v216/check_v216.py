"""Independent check of docs/addendum-v216.md (Claude Opus).
Own code: the recipe (R_N') implemented from section 4 in ball arithmetic (python-flint acb_poly, with X = sqrt(tau) x),
mpmath for the functions. Nothing from orders36.py. My exact recipe (R) (psi_star/v190/check_v190.py) and my recipe (R4)
(psi_star/v215/check_v215.py) serve as references for N' = 1, 2.
"""
import sys, time, math, io, contextlib
from fractions import Fraction as Fr
import mpmath as mp
from flint import acb, arb, acb_poly, ctx
T0 = time.time()
ALL = []
def report(name, ok, extra=''):
    ALL.append(bool(ok)); print(('OK   ' if ok else 'FAIL ') + name + ('  ' + extra if extra else '')); sys.stdout.flush()
mp.mp.dps = 50
ctx.prec = 300
V = mp.clsin(2, mp.pi/3); LAM = mp.sqrt(15); phi = (1 + mp.sqrt(5))/2; L = mp.log(phi)
w = mp.expj(2*mp.pi/3)
def O_series(q, tol=mp.mpf(10)**-45):
    s = 0; term = mp.mpc(1); m = 0; q2 = q*q; q2m = mp.mpc(1)
    while True:
        s += term
        if m > 5 and abs(term) < tol*max(1, abs(s)): return s
        m += 1; q2m *= q2; term = term*q**m/(1 - q2m)
def G(xi, c, tau, tol=mp.mpf(10)**-45):
    Q = mp.exp(-2*tau); s = 0; term = mp.mpc(1); m = 0; xQm = mp.mpc(1); e = mp.exp(-tau)
    while True:
        s += term
        if m > 5 and abs(term) < tol*max(1, abs(s)): return s
        m += 1; xQm *= xi*Q; term = term*c*e**m/(1 - xQm)
# ---------------------------------------------------------------- A. Lemma P261
print('Part A. Lemma P261')
a = [(2 + w)/3, (2 + w)/3, (1 + 2*w**2)/3]
ap = [(2 + w**2)/3, (1 + 2*w)/3, (2 + w**2)/3]
zeta = mp.expj(mp.pi/3)
ok = all(abs(w**((m*(m + 1)//2) % 3) - sum(a[k]*w**(k*m) for k in range(3))) < 1e-40 for m in range(300))
ok &= all(abs(zeta**((m*(m + 1)//2) % 6) - sum((1 + s)/2*ap[k]*(s*w**k)**m for s in (1j, -1j) for k in range(3))) < 1e-40 for m in range(300))
report('P261 (a), (b): the characters at the orders 3 and 6, m < 300', ok)
ok = True
for tau in (mp.mpc('0.1', '0'), mp.mpc('0.06', '0.05'), mp.mpc('0.05', '-0.09')):
    lhs = O_series(w*mp.exp(-tau)); rhs = sum(a[k]*G(w**2, w**k, tau) for k in range(3))
    ok &= abs(lhs - rhs) < 1e-40*abs(lhs)
    lhs = O_series(zeta*mp.exp(-tau))
    rhs = (1 - 1j)/2*sum(ap[k]*G(w, -1j*w**k, tau) for k in range(3)) + (1 + 1j)/2*sum(ap[k]*G(w, 1j*w**k, tau) for k in range(3))
    ok &= abs(lhs - rhs) < 1e-40*abs(lhs)
    ok &= abs(O_series(mp.conj(zeta)*mp.exp(-tau)) - mp.conj(O_series(zeta*mp.exp(-mp.conj(tau))))) < 1e-40*abs(lhs)
    ok &= abs(G(w**2, -1j*w**2, tau) - mp.conj(G(w, 1j*w, mp.conj(tau)))) < 1e-40*abs(lhs)
report('P261 (a), (b), (d): the decompositions of O(omega e^-tau), O(e^{i pi/3} e^-tau) and the conjugations, three tau', ok)
def qp(x, Q):
    p = mp.mpc(1); Qn = mp.mpc(1)
    while True:
        p *= (1 - x*Qn); Qn *= Q
        if abs(Qn) < mp.mpf(10)**-45: return p
mp.mp.dps = 25
ok = True
for xi, c, tau in ((w**2, w, mp.mpc('0.1', '0.05')), (w, -1j*w**2, mp.mpc('0.08', '-0.03'))):
    Q = mp.exp(-2*tau)
    I = mp.quad(lambda u: mp.exp(-u*u/(2*tau))/qp(c*mp.exp(-tau/2 + 1j*u), xi*Q), mp.linspace(-4, 4, 17))
    ok &= abs((2*mp.pi*tau)**-0.5*I - G(xi, c, tau)) < 1e-15*abs(I)
report('P261 (c): the integral, two (xi, c, tau)', ok)
mp.mp.dps = 50
# ---------------------------------------------------------------- B. Lemma P260
print('Part B. Lemma P260')
ok = True
for xi in (w, w**2, mp.expj(2*mp.pi/5)):
    N = 3 if xi != mp.expj(2*mp.pi/5) else 5
    for x, tau in ((mp.mpc('0.3', '0.5'), mp.mpc('0.05', '0.02')), (0.99*mp.expj(1.1), mp.mpc('0.03', '-0.01'))):
        Q = mp.exp(-2*tau)
        rhs = 1
        for r in range(N): rhs *= qp(x*xi**r*Q**r, Q**N)
        ok &= abs(qp(x, xi*Q) - rhs) < 1e-40
report('P260 (a): (w; xi Q) = prod_r (w xi^r Q^r; Q^N\'), orders 3 and 5', ok)
def logprod_sum(x, base):
    lg = 0; bn = mp.mpc(1)
    while True:
        lg -= mp.log(1 - x*bn); bn *= base
        if abs(bn) < mp.mpf(10)**-45: return lg
worst = 0
for xi in (w, w**2):
    for x in (mp.expj(mp.mpf('0.7')), mp.mpc('0.3', '-0.4')):
        for sg in ((0, 1, -2) if abs(x) == 1 else (0, 1, -2, 3.8)):
            for t in (mp.mpf('0.002'), mp.mpf('0.001')):
                tau = t*(1 + 1j*sg); Q = mp.exp(-2*tau)
                exact = logprod_sum(x, xi*Q)
                zr = [x*xi**r*Q**r for r in range(3)]
                main = sum(mp.polylog(2, z)/(6*tau) - mp.log(1 - z)/2 for z in zr)
                for K in (1, 2, 3):
                    ser = sum(mp.bernoulli(2*k)*(6*tau)**(2*k - 1)*mp.polylog(2 - 2*k, z)/mp.factorial(2*k) for z in zr for k in range(1, K))
                    nxt = sum(mp.bernoulli(2*K)*(6*tau)**(2*K - 1)*mp.polylog(2 - 2*K, z)/mp.factorial(2*K) for z in zr)
                    worst = max(worst, abs((exact - main - ser)/nxt - 1)/abs(tau))
report(f'P260 (b), (c): the remainder after K - 1 Bernoulli terms is the term K times 1 + r, |r| <= {mp.nstr(worst, 3)} |tau| (K <= 3, xi = omega, omega^2, a point on and one inside the circle)', worst < 10)
# (d): sum_r Li2(z_r)/(2N tau) = Li2(w^N)/(2 N^2 tau) + sum_r (r/N) log(1 - w xi^r) + O(tau)
ok = True
for xi in (w, w**2):
    x = mp.mpc('0.4', '0.3')
    errs = []
    for t in (mp.mpf('1e-3'), mp.mpf('5e-4')):
        tau = t*(1 + 0.5j); Q = mp.exp(-2*tau)
        lhs = sum(mp.polylog(2, x*xi**r*Q**r) for r in range(3))/(6*tau)
        rhs = mp.polylog(2, x**3)/(18*tau) + sum(mp.mpf(r)/3*mp.log(1 - x*xi**r) for r in range(3))
        errs.append(abs(lhs - rhs))
    ok &= errs[1] < 0.6*errs[0] and errs[0] < 1e-2
report('P260 (d): sum_r Li2(z_r)/(6 tau) = Li2(w^3)/(18 tau) + sum_r (r/3) log(1 - w xi^r) + O(|tau|)', ok)
# ---------------------------------------------------------------- C. Lemma P262
print('Part C. Lemma P262')
mp.mp.dps = 30
P3 = lambda kap, u: -u**2/2 + mp.polylog(2, kap*mp.expj(3*u))/18
ok = abs(P3(1j, -mp.pi/18) - 1j*V/18) < 1e-25 and abs(mp.diff(lambda u: P3(1j, u), -mp.pi/18)) < 1e-20 and abs(mp.diff(lambda u: P3(1j, u), -mp.pi/18, 2) + mp.sqrt(3)/2*mp.expj(mp.pi/6)) < 1e-18
ok &= abs(P3(1, 1j*L/3) - mp.pi**2/180) < 1e-25 and abs(mp.diff(lambda u: P3(1, u), 1j*L/3)) < 1e-20 and abs(mp.diff(lambda u: P3(1, u), 1j*L/3, 2) + 1 + phi/2) < 1e-18
mxA = -1; okb = True; mxC = -1
for x in mp.linspace(-6, 6, 721):
    P = P3(1j, x)
    ok &= mp.re(P) <= -mp.mpf(3)/8*(x + mp.pi/18)**2 + 1e-25 and mp.im(P) <= V/18 + 1e-25
    if -mp.pi/6 <= x <= mp.pi/2: ok &= abs(mp.re(P) + mp.mpf(3)/8*(x + mp.pi/18)**2) < 1e-20
    for s in mp.linspace(0, LAM, 9): mxA = max(mxA, (mp.re(P) - s*mp.im(P))/(1 + s*s))
    P1 = P3(1, x)
    for s in (1, -1, 2, -2, 3, -3, LAM, -LAM):
        val = mp.re(P1) - s*mp.im(P1)
        if abs(x) <= 2*mp.pi/3: mxC = max(mxC, val/(1 + s*s))
        else: okb &= val <= -x*x/4
for v in mp.linspace(-4, 4, 801):
    Pv = P3(1, v + 1j*L/3)
    for s in (-1, -0.5, 0, 0.5, 1):
        F = mp.re(Pv) - s*mp.im(Pv)
        if abs(v) <= mp.mpf(1)/3: okb &= F <= mp.pi**2/180 - 0.14*v*v + 1e-25
        elif abs(v) <= 1: okb &= F <= mp.pi**2/180 - 0.026
        else: okb &= F <= mp.pi**2/180 - v*v/4
report(f'P262 (a): saddle, iV/18, Phi\'\'; Re, Im bounds; max (Re - s Im)/(1+s^2) = {mp.nstr(mxA, 3)} <= V/72 = {mp.nstr(V/72, 3)}', ok and mxA <= V/72)
report(f'P262 (b), (c): the three bounds for F on the line Im = L/3; for 1 <= |s| <= lambda the max of (Re - s Im)/(1+s^2) on |u| <= 2pi/3 is {mp.nstr(mxC, 4)} <= 0.483/9 = {0.483/9:.4f}; -u^2/4 beyond', okb and mxC <= 0.483/9)
# ---------------------------------------------------------------- D. the recipe (R_N')
print('Part D. the recipe (R_N\')')
mp.mp.dps = 120
V = mp.clsin(2, mp.pi/3); phi = (1 + mp.sqrt(5))/2; L = mp.log(phi); w = mp.expj(2*mp.pi/3); zeta = mp.expj(mp.pi/3)
a = [(2 + w)/3, (2 + w)/3, (1 + 2*w**2)/3]; ap = [(2 + w**2)/3, (1 + 2*w)/3, (2 + w**2)/3]
def ppolys(Nn):
    P = [[0, 1]]
    for _ in range(Nn):
        p = P[-1]; der = [i*p[i] for i in range(1, len(p))]
        new = [0]*(len(der) + 2)
        for i, c in enumerate(der): new[i+1] += c; new[i+2] += c
        P.append(new)
    return P
PP = ppolys(50)
def Li(n, x):         # acb; n <= 2
    if n == 2: return x.polylog(2)
    if n == 1: return -(1 - x).log()
    y = x/(1 - x); s = acb(0); yp = acb(1)
    for c in PP[-n]: s += yp*c; yp *= y
    return s
def m2a(z): z = mp.mpc(z); return acb(arb(mp.nstr(z.real, 110)), arb(mp.nstr(z.imag, 110)))
def a2m(x): return mp.mpc(mp.mpf(x.real.mid().str(100, radius=False)), mp.mpf(x.imag.mid().str(100, radius=False)))
def bern(n): return arb(mp.nstr(mp.bernoulli(n), 110))
def recipeN(Np, xi, w0, u0, J):
    """returns (c_j for j <= J, E, frak c, saddle residual); xi, w0, u0 as acb"""
    W = 2*J; S = [dict() for _ in range(W + 1)]; consts = acb(0); x2 = acb(arb(1)/2); lin = acb(0, 1)*u0
    def add(n, d, v):
        nonlocal consts, x2, lin
        if n == 0 and d == 0: consts += v
        elif n == 0 and d == 2: x2 += v
        elif n == -1 and d == 1: lin += v
        elif n == -2: pass
        elif 1 <= n <= W: S[n][d] = S[n].get(d, acb(0)) + v
    add(1, 1, acb(arb(1)/2)); add(2, 0, acb(arb(1)/8))
    for r in range(Np):
        xr = w0*xi**r
        # f(Y) expansions: Li_n(xr e^Y) = sum_m Li_{n-m}(xr) Y^m/m!, Y = sqrt(tau) x - 2 r tau
        def expand(nn, coeff, taupow):
            # coeff * tau^taupow * sum_m Li_{nn-m}(xr)/m! * sum_k C(m,k) (sqrt tau x)^{m-k} (-2 r tau)^k
            for m in range(0, W + 6):
                for k in range(0, m + 1):
                    if k > 0 and r == 0: break
                    n_half = (m - k) + 2*k + 2*taupow
                    if n_half > W: continue
                    add(n_half, m - k, coeff*Li(nn - m, xr)*math.comb(m, k)*(-2*r)**k/math.factorial(m))
        expand(2, acb(arb(1)/(2*Np)), -1)
        expand(1, acb(arb(1)/2), 0)
        k = 1
        while 2*(2*k - 1) <= W:
            expand(2 - 2*k, bern(2*k)*(2*Np)**(2*k - 1)/math.factorial(2*k), 2*k - 1)
            k += 1
    Phi2 = -2*x2            # x^2 coefficient at weight 0 is -Phi''/2
    Sp = [acb_poly([S[n].get(d, acb(0)) for d in range(max(S[n]) + 1)]) if S[n] else acb_poly([]) for n in range(W + 1)]
    E_ = [acb_poly([1])]
    for n in range(1, W + 1):
        acc = acb_poly([])
        for kk in range(1, n + 1):
            if Sp[kk].degree() >= 0: acc += Sp[kk]*E_[n - kk]*kk
        E_.append(acc*acb(arb(1)/n))
    out = []
    for j in range(J + 1):
        c = E_[2*j].coeffs(); s = acb(0); df = arb(1); Pp = acb(1)
        for m in range(0, len(c), 2):
            if m > 0: df *= (m - 1); Pp *= Phi2
            s += c[m]*df/Pp
        out.append(s)
    Eval = -u0*u0/2 + Li(2, w0**Np)/(2*Np*Np)
    frc = (-Phi2)**(-0.5) if False else (1/(-Phi2).sqrt())
    frc *= (acb(0, 1)*u0/2).exp()
    for r in range(Np):
        frc *= ((1 - w0*xi**r).log()*(acb(r)/Np - acb(arb(1)/2))).exp()
    return out, Eval, frc, lin, Phi2
# N' = 1 and 2 against the references
ns = {'__name__': 'v190'}
src = open('../v190/check_v190.py').read()
with contextlib.redirect_stdout(io.StringIO()): exec('\n'.join(src.split('\n')[:118]), ns)
QD, recipeR = ns['QD'], ns['recipe']
aR = recipeR(QD(Fr(1, 2), Fr(1, 2), 5), 4); bR = recipeR(QD(Fr(-1, 2), Fr(1, 2), -3), 4)
c1, E1, f1, lin1, _ = recipeN(1, acb(1), m2a(1/phi), m2a(1j*L), 4)
cb, Eb, fb, linb, _ = recipeN(1, acb(1), m2a(mp.expj(mp.pi/3)), m2a(-mp.pi/6), 4)
ok = all(abs(a2m(c1[j]) - aR[j].c()) < 1e-80 and abs(a2m(cb[j]) - bR[j].c()) < 1e-80 for j in range(5))
ok &= abs(a2m(E1) - mp.pi**2/20) < 1e-80 and abs(a2m(Eb) - 1j*V/2) < 1e-80 and abs(a2m(f1) - mp.sqrt(2/mp.sqrt(5))) < 1e-80 and abs(a2m(fb) - mp.sqrt(2/mp.sqrt(3))) < 1e-80
ok &= abs(a2m(lin1)) < 1e-80 and abs(a2m(linb)) < 1e-80
report("D: (R_N') for N' = 1 gives the recipe (R) of v190 (a_j, b_j, j <= 4), E = pi^2/20, iV/2, the constants, and the saddle equation", ok)
src215 = open('../v215/check_v215.py').read()
b215 = {}
for sgn in (1, -1):
    cc, Ec, fc, linc, _ = recipeN(2, acb(-1), m2a(sgn*mp.expj(mp.pi/6)), m2a(-mp.pi/12), 3)
    b215[sgn] = ([a2m(x) for x in cc], a2m(Ec), a2m(fc), a2m(linc))
ok = abs(b215[1][0][1] - mp.mpc('0.1220085', '-0.4954356')) < 1e-7 and abs(b215[1][0][2] - mp.mpc('-2.2428075', '-0.6329962')) < 1e-7
ok &= abs(b215[-1][0][1] - mp.mpc('-0.4553418', '-0.1621022')) < 1e-7 and abs(b215[-1][0][2] - mp.mpc('-0.5134296', '2.3623741')) < 1e-7
ok &= all(abs(b215[s][1] - 1j*V/8) < 1e-80 and abs(b215[s][3]) < 1e-80 for s in (1, -1))
cpm = {s: (2/mp.sqrt(3))**0.5*mp.expj(-mp.pi/8)*(1 - s*mp.expj(mp.pi/6))**-0.5 for s in (1, -1)}
ok &= all(abs(b215[s][2] - cpm[s]) < 1e-80 for s in (1, -1))
report("D: (R_N') for N' = 2, xi = -1, w0 = +-e^{i pi/6}: E = iV/8, the constants c_+- and b^+-_1, b^+-_2 of v215", ok)
# order 3
JJ = 5
w2a = m2a(w**2); wa = m2a(w)
d = [acb(0)]*(JJ + 1); bset3 = {}
for k in range(3):
    c = m2a(w**k)
    cc, Ec, fc, linc, _ = recipeN(3, w2a, c*m2a(phi**(-mp.mpf(1)/3)), m2a(1j*L/3), JJ)
    assert abs(a2m(linc)) < 1e-80 and abs(a2m(Ec) - mp.pi**2/180) < 1e-80
    bset3[k] = ([a2m(x) for x in cc], a2m(fc))
    for j in range(JJ + 1): d[j] += m2a(a[k])*fc*cc[j]
d = [a2m(x) for x in d]
s5, s3, s15 = mp.sqrt(5), mp.sqrt(3), mp.sqrt(15)
ok = abs(d[0]**2 - (mp.mpf(3)/2 - s5/10 + 1j*(s3/2 + s15/10))) < 1e-80 and abs(d[1]/d[0] - (-11*s5/40 - 1j*s3/20)) < 1e-80
ok &= abs(d[2]/d[0] - (mp.mpf(4089)/3200 + 17j*s15/160)) < 1e-80 and abs(d[0] - mp.mpc('1.2379918', '0.5061922')) < 1e-7
report('Cor 78: d0^2, d1/d0, d2/d0 at the order 3 equal the closed forms (to 1e-80); d0 = 1.2379918 + 0.5061922i; saddle equation and E = pi^2/180 for the three c', ok)
# order 6
dp = [acb(0)]*(JJ + 1); dm = [acb(0)]*(JJ + 1); bset6 = {}
for k in range(3):
    c = -1j*w**k
    cc, Ec, fc, linc, _ = recipeN(3, wa, m2a(c*mp.expj(-mp.pi/18)), m2a(-mp.pi/18), JJ)
    assert abs(a2m(linc)) < 1e-80 and abs(a2m(Ec) - 1j*V/18) < 1e-80
    bset6[('w', k)] = ([a2m(x) for x in cc], a2m(fc))
    for j in range(JJ + 1): dp[j] += m2a((1 - 1j)/2*ap[k])*fc*cc[j]
    c2 = -1j*w**(-k)
    cc2, Ec2, fc2, linc2, _ = recipeN(3, w2a, m2a(c2*mp.expj(-mp.pi/18)), m2a(-mp.pi/18), JJ)
    assert abs(a2m(linc2)) < 1e-80
    bset6[('w2', k)] = ([a2m(x) for x in cc2], a2m(fc2))
    for j in range(JJ + 1): dm[j] += m2a((1 + 1j)/2*ap[k])*(fc2*cc2[j]).conjugate()
dp = [a2m(x) for x in dp]; dm = [a2m(x) for x in dm]
ok = abs(dp[0]) < 1e-80 and abs(dp[1] - mp.expj(mp.pi/4)*3**(mp.mpf(1)/12)) < 1e-80 and abs(dm[0] - mp.expj(mp.pi/4)*3**(-mp.mpf(1)/12)) < 1e-80
report(f'Cor 79: d+_0 = 0 (|d+_0| = {mp.nstr(abs(dp[0]), 3)}); d+_1 = e^(i pi/4) 3^(1/12), d-_0 = e^(i pi/4) 3^(-1/12)', ok)
# the trigonometric identity of the proof
aa, bb, cc_ = 2*mp.sin(mp.pi/18), 2*mp.sin(5*mp.pi/18), 2*mp.sin(7*mp.pi/18)
ok = abs(aa*bb*cc_ - 1) < 1e-100 and abs(aa*bb - (bb - 1)) < 1e-100 and abs(aa**(mp.mpf(1)/3)*cc_**(mp.mpf(2)/3) + aa**(mp.mpf(2)/3)*bb**(mp.mpf(1)/3) - bb**(mp.mpf(2)/3)*cc_**(mp.mpf(1)/3)) < 1e-100
report('Cor 79, proof: abc = 1, ab = b - 1, a^(1/3)c^(2/3) + a^(2/3)b^(1/3) - b^(2/3)c^(1/3) = 0', ok)
# ---------------------------------------------------------------- E. the expansions against the functions
print('Part E. Lemmas P263, P264, Theorems 228, 229')
mp.mp.dps = 40
V = mp.clsin(2, mp.pi/3)
worst3 = 0
for k in range(3):
    b, fc = bset3[k]
    for sg in (0, 0.5, -0.5, 1, -1):
        for t in (mp.mpf('0.02'), mp.mpf('0.01')):
            tau = t*(1 + 1j*sg)
            val = G(w**2, w**k, tau)*mp.exp(-mp.pi**2/(180*tau))/fc
            for J in range(1, 5):
                worst3 = max(worst3, abs((val - mp.fsum(b[j]*tau**j for j in range(J)))/(b[J]*tau**J) - 1)/abs(tau))
report(f'P264 (a): G e^(-pi^2/(180 tau))/c - sum b_j tau^j = b_J tau^J (1 + r), |r| <= {mp.nstr(worst3, 3)} |tau| (xi = omega^2, three c, |sigma| <= 1, t = 0.02, 0.01, J <= 4)', worst3 < 40)
mx = -1
for k in range(3):
    for sg in (1, -1, 1.5, -1.5, 2, -2, 3, -3, 3.8, -3.8):
        for t in (mp.mpf('0.02'), mp.mpf('0.01')):
            mx = max(mx, t*mp.log(abs(G(w**2, w**k, t*(1 + 1j*sg)))))
report(f'P264 (b): max t log|G| at 1 <= |sigma| <= lambda = {mp.nstr(mx, 3)} (bound 0.0537 + log terms)', mx < 0.0537)
t = mp.mpf('0.01')
val = O_series(w*mp.exp(-t))*mp.exp(-mp.pi**2/(180*t))
qs = [(val - mp.fsum(d[j]*t**j for j in range(J)))/(d[J]*t**J) for J in range(1, 5)]
report('Thm 228 on the radius, t = 0.01: quotients J = 1..4 ' + ', '.join(mp.nstr(q, 4) for q in qs), all(abs(q - 1) < 0.1 for q in qs))
worst6 = 0
for k in range(3):
    b, fc = bset6[('w', k)]
    for sg in (0, 0.5, 1, 2, 3.8):
        for t in (mp.mpf('0.02'), mp.mpf('0.01')):
            tau = t*(1 + 1j*sg)
            val = G(w, -1j*w**k, tau)*mp.exp(-1j*V/(18*tau))/fc
            for J in range(1, 5):
                worst6 = max(worst6, abs((val - mp.fsum(b[j]*tau**j for j in range(J)))/(b[J]*tau**J) - 1)/abs(tau))
report(f'P263 (a): the same at the order 6, |r| <= {mp.nstr(worst6, 3)} |tau| (xi = omega, c = -i omega^k, 0 <= sigma <= lambda, J <= 4)', worst6 < 80)
mx = -1
for k in range(3):
    for sg in (-0.3, -1, -2, -3.8):
        for t in (mp.mpf('0.02'), mp.mpf('0.01')):
            mx = max(mx, t*mp.log(abs(G(w, -1j*w**k, t*(1 + 1j*sg)))))
report(f'P263 (b): max t log|G| at sigma < 0 = {mp.nstr(mx, 3)} <= V/72 = {mp.nstr(V/72, 3)}', mx < V/72)
t = mp.mpf('0.01')
val = O_series(zeta*mp.exp(-t)); rows = []
for J in range(1, 5):
    approx = mp.exp(1j*V/(18*t))*mp.fsum(dp[j]*t**j for j in range(J)) + mp.exp(-1j*V/(18*t))*mp.fsum(dm[j]*t**j for j in range(J))
    rows.append(abs(val - approx)/((abs(dp[J]) + abs(dm[J]))*t**J))
report('Thm 229 (c) on the radius, t = 0.01: error / next terms for J = 1..4: ' + ', '.join(mp.nstr(r, 3) for r in rows), all(r < 1.3 for r in rows))
report('Cor 80: 0.0537 < pi^2/180 = %.4f; V/72 < V/36 = %.4f; pi^2/180, V/36 < V/16 = %.4f' % (float(mp.pi**2/180), float(V/36), float(V/16)),
       0.0537 < mp.pi**2/180 < V/16 and V/36 < V/16)

print(f'\n{sum(ALL)}/{len(ALL)} checks passed; {time.time()-T0:.0f} s')
print('ALL OK' if all(ALL) else 'SOME FAILED')
