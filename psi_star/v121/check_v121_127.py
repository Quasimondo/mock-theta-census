"""Independent check of addenda v121 to v127 (Theorem 124, Corollary 14, Lemma P103 and the four audits), Claude Opus 5.5,
6 Dec 2026. Own code from the texts (definitions of v113-v116 as restated in v121); nothing from ray.py, check_certificate.py,
constants.py, tail.py, step5.py or the script of ChatGPT.
  1. Theorem 124: G(+-1) = sum_{r,s} eps^r c_r w_s p^{-rs} at p = -p0 on the ray arg x = arctan 1/2, against
     A_eps exp(-i Cl2/t), |t| = 0.2, 0.1, 0.05, 0.025 (the relative error should fall like |t|); G'(+-1) at |t| = 0.1, 0.05.
  2. The amplitudes A_+-, their moduli; Cl2(pi/3).
  3. Lemma P102: g1(inf) = (pi^2/6) sin e, g2(inf) = -(pi^2/12) sin e by quadrature; (iii) max h = pi^2/10; (iv) the identity
     E(Y)E(q^(1/2)Y) - O(Y)O(q^(1/2)Y) = 1 at random nomes and Y.
  4. Every constant the proofs use, recomputed: v121 (0.90779, 0.68370, 0.7357, 0.8093, 0.3679, 2.942), v122/v126/v127
     (T, T*, the four tail exponents, lambda0, gamma), v123 (g(1), 0.03708, 3 ln2/(16 pi), 1.0452), v124 (A_beta bound on a grid,
     -lambda_70 = 0.83138, 0.37234, 0.18512, the bracket sum for Cl2), with the direction of each inequality.
  5. (I), (I'): Lambda and J1, J2 on grids (step 0.01 and 0.005) by the closed forms with the dilogarithm; the maxima
     (not a certificate; the certificate is Lemma P103, re-certified in ball arithmetic in stress round 13b).
"""
from mpmath import mp, mpf, mpc, exp, pi, sqrt, log, polylog, quad, atan, sin, cos, tanh, nstr, fabs, inf, clsin, re
mp.dps = 40
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= ok; print(('ok   ' if ok else 'FAIL ') + name, flush=True)

e1 = atan(mpf(1)/2); s1 = sin(e1); c1 = cos(e1)
Cl2 = clsin(2, pi/3)
kappa = sqrt(2)*mpf(3)**(-mpf(1)/4)
w6 = exp(-1j*pi/6)
Ap = kappa/2*(1/(1 - w6/2) - 1j/(1 + w6/2)); Am = kappa/2*(1/(1 + w6/2) - 1j/(1 - w6/2))
report('2. A+ = %s, A- = %s, |A+| = %s, |A-| = %s, Cl2 = %s' % (nstr(Ap, 6), nstr(Am, 6), nstr(abs(Ap), 5), nstr(abs(Am), 5), nstr(Cl2, 6)),
       fabs(Ap - mpc('0.85685', '-0.71368')) < 1e-5 and fabs(Am - mpc('0.01404', '-0.72989')) < 1e-5
       and fabs(abs(Ap) - mpf('1.1151')) < 1e-4 and fabs(abs(Am) - mpf('0.7300')) < 1e-4)

# ---------- 1. Theorem 124
def sums(rho, want_Gp=False):
    t = rho*(s1 - 1j*c1)                     # t = |t| t^, t^ = sin e - i cos e
    p0 = exp(-t/2); p = -p0
    R = int(17/rho) + 10                     # a = r|t|, b = s|t| up to 17: beyond, Lambda <= pi^2/(3 sin e) - gamma (a^2 + b^2) < -5
    c = [mpc(1)]; pr = mpc(1)
    for r in range(1, R + 1):
        pr *= 1 - p**(2*r + 1)               # (p^3; p^2)_r
        c.append(p**(r*r + r)/pr)
    w = [mpc(1)]; ps = mpc(1)
    for s in range(1, R + 1):
        ps *= 1 - p**(2*s)
        w.append(p**(s*(s + 1)//2)/ps)
    pinv = 1/p
    Gp = {1: mpc(0), -1: mpc(0)}
    for r in range(0, R + 1):
        a = mpc(0); x = mpc(1); f = pinv**r; absa = mpf(0)
        for s in range(0, R + 1):
            term = w[s]*x
            a += term; absa += fabs(term); x *= f               # a_{-r-1} = sum_s w_s p^{-rs}
            if s > 2*r + 20 and fabs(term) < mpf(10)**-60*absa: break
        Gp[1] += c[r]*a; Gp[-1] += (-1)**r*c[r]*a
        if r > 20 and fabs(c[r])*absa < mpf(10)**-40*fabs(Gp[1]): break
    res = {eps: Gp[eps] for eps in (1, -1)}
    if want_Gp:
        D = {}
        for eps in (1, -1):
            acc = mpc(0); poch = mpc(1); n = 0
            while True:
                if n > 0: poch *= 1 - p**(2*n - 1)    # (p; p^2)_n
                a = mpc(0); x = mpc(1); f = p**(n + 1)
                for s in range(0, R + 1):
                    a += w[s]*x; x *= f
                term = (-eps*p)**n*poch*a
                acc += term; n += 1
                if n > 50 and fabs(term) < mpf(10)**-30*fabs(acc): break
                if n > 40000: break
            D[eps] = -eps*(1 - p)*acc
        res['prime'] = D
    return t, res
errs = {1: [], -1: []}
for rho in (mpf('0.2'), mpf('0.1'), mpf('0.05'), mpf('0.025')):
    t, G = sums(rho)
    for eps, A in ((1, Ap), (-1, Am)):
        errs[eps].append(fabs(G[eps]/(A*exp(-1j*Cl2/t)) - 1))
print('   |G/(A exp(-i Cl2/t)) - 1| at |t| = 0.2, 0.1, 0.05, 0.025: eps = +1:', [nstr(x, 4) for x in errs[1]], ' eps = -1:', [nstr(x, 4) for x in errs[-1]])
okr = all(errs[eps][i + 1]/errs[eps][i] < 0.55 and errs[eps][i + 1]/errs[eps][i] > 0.45 for eps in (1, -1) for i in range(3))
report('1a. Theorem 124: G(+-1) ~ A_+- exp(-i Cl2/t) on the ray, relative error halving with |t| (O(|t|))', okr and errs[1][-1] < 0.02 and errs[-1][-1] < 0.02)
ok = True
for rho in (mpf('0.1'), mpf('0.05')):
    t, G = sums(rho, want_Gp=True)
    for eps, A in ((1, Ap), (-1, Am)):
        er = fabs(G['prime'][eps]/(A*exp(-1j*Cl2/t)) - 1)
        print('   |G\'(%+d)/(A exp(-i Cl2/t)) - 1| at |t| = %s: %s' % (eps, nstr(rho, 3), nstr(er, 4)))
        ok &= er < (0.13 if rho > 0.06 else 0.04)
report('1b. Theorem 124 for G\'(+-1) at |t| = 0.1, 0.05 (v121 §7: 0.0600, 0.0217 and 0.1173, 0.0331)', ok)

# ---------- 3. Lemma P102
z = s1 - 1j*c1
g1 = lambda b: (pi**2/6)*s1 - re(polylog(2, exp(-b*z))/z)
g2 = lambda a: -(pi**2/12)*s1 - re(polylog(2, -exp(-a*z))/z)
q1 = -quad(lambda u: log(fabs(1 - exp(-u*z))), [0, mpf(1)/1000, mpf(1)/10, 1, 5, 20, 60, inf]); q2 = -quad(lambda u: log(fabs(1 + exp(-u*z))), [0, mpf(1)/1000, mpf(1)/10, 1, 5, 20, 60, inf])
report('3a. Lemma P102 (i): g1(inf) = (pi^2/6) sin e, g2(inf) = -(pi^2/12) sin e by quadrature; closed forms agree at b = 2.3',
       fabs(q1 - pi**2/6*s1) < 1e-12 and fabs(q2 + pi**2/12*s1) < 1e-12
       and fabs(g1(mpf('2.3')) + quad(lambda u: log(fabs(1 - exp(-u*z))), [0, mpf('2.3')])) < 1e-15)
from mpmath import findroot, diff
h = lambda b: -b**2/4 + pi**2/6 - polylog(2, exp(-b))
bm = findroot(lambda b: diff(h, b), 1.0)
report('3b. Lemma P102 (iii): max h = pi^2/10 (at e^{-b/2} = (sqrt5 - 1)/2): %s' % nstr(h(bm), 25),
       fabs(h(bm) - pi**2/10) < mpf(10)**-30 and fabs(exp(-bm/2) - (sqrt(5) - 1)/2) < mpf(10)**-30)
def om(Y, q, qq4):
    E_ = mpc(0); O_ = mpc(0); pq = mpc(1)
    for s in range(0, 400):
        if s: pq *= 1 - q**s
        term = qq4(s)*Y**s/pq
        if s % 2: O_ += term
        else: E_ += term
        if s > 10 and fabs(term) < mpf(10)**-45: break
    return E_, O_
ok = True
for xx, Y in ((mpc('0.3', '0.5'), mpc('0.7', '-1.2')), (mpc('-0.8', '0.6'), mpc('-2.1', '0.4')), (mpc('0.05', '0.9'), mpc('3', '1'))):
    q = exp(2j*pi*xx); qq4 = lambda s, xx=xx: exp(2j*pi*xx*s*s/4)
    E1, O1 = om(Y, q, qq4); E2, O2 = om(exp(2j*pi*xx/2)*Y, q, qq4)
    ok &= fabs(E1*E2 - O1*O2 - 1) < mpf(10)**-30
report('3c. Lemma P102 (iv): E(Y)E(q^(1/2)Y) - O(Y)O(q^(1/2)Y) = 1 at three random (nome, Y)', ok)

# ---------- 4. the constants (each with the direction in which it is used)
lam0 = (3 - sqrt(5))/4; gam = lam0*s1/2
T = exp(-6*s1)/(s1*(1 - exp(-6*s1))); Ts = exp(-6*s1)/(1 - exp(-6*s1))
gg = lambda r: atan(sqrt(3)*tanh(r/2))
from mpmath import cot
checks = [
    ('Cl2 cos e1 = 0.90779 (> 0.9077)', Cl2*c1, Cl2*c1 > mpf('0.9077') and fabs(Cl2*c1 - mpf('0.90779')) < 5e-6),
    ('pi^2/(3 s) - gamma 12.5^2 = 0.683697 (< 0.684)', pi**2/(3*s1) - gam*12.5**2, pi**2/(3*s1) - gam*12.5**2 < mpf('0.684')),
    ('(pi^2/6) sin e1 < 0.7357', pi**2/6*s1, pi**2/6*s1 < mpf('0.7357')),
    ('(11 pi^2/60) sin e1 < 0.8093', 11*pi**2/60*s1, 11*pi**2/60*s1 < mpf('0.8093')),
    ('(pi^2/12) sin e1 < 0.3679', pi**2/12*s1, pi**2/12*s1 < mpf('0.3679')),
    ('(2 pi^2/3) sin e1 > 2.942', 2*pi**2/3*s1, 2*pi**2/3*s1 > mpf('2.942')),
    ('lambda0 root of x^2 - 3x/2 + 1/4 = 0.190983', lam0, fabs(lam0**2 - 1.5*lam0 + mpf(1)/4) < mpf(10)**-35),
    ('T = 0.16402, T* = 0.07335', T, fabs(T - mpf('0.1640184')) < 1e-7 and fabs(Ts - mpf('0.0733512')) < 1e-7),
    ('-18s + 2T = -7.7218 (< -7.72)', -18*s1 + 2*T, -18*s1 + 2*T < -7.72),
    ('-18s + (pi^2/4)s + 2T = -6.6183 (< -6.61)', -18*s1 + pi**2/4*s1 + 2*T, -18*s1 + pi**2/4*s1 + 2*T < -6.61),
    ('-18s + 2T* = -7.9031 (< -7.90)', -18*s1 + 2*Ts, -18*s1 + 2*Ts < -7.90),
    ('-18s + (pi^2/4)s + 2T* = -6.7997 (< -6.79)', -18*s1 + pi**2/4*s1 + 2*Ts, -18*s1 + pi**2/4*s1 + 2*Ts < -6.79),
    ('Li2(e^{-6s}) <= T* <= T', polylog(2, exp(-6*s1)), polylog(2, exp(-6*s1)) <= Ts <= T),
    ('v123: g(1) = 0.674991 (> 0.6749)', gg(1), gg(1) > mpf('0.6749')),
    ('v123: 0.2237^2/(4 0.3374) = 0.03708 (<= 0.0371)', mpf('0.2237')**2/(4*mpf('0.3374')), mpf('0.2237')**2/(4*mpf('0.3374')) <= mpf('0.0371')),
    ('v123: 3 ln2/(16 pi) = 0.041369 (>= 0.0413)', 3*log(2)/(16*pi), 3*log(2)/(16*pi) >= mpf('0.0413')),
    ('v123: (1 - e^-pi)^-1 = 1.0452 (<= 1.0452 rounded up)', 1/(1 - exp(-pi)), 1/(1 - exp(-pi)) <= mpf('1.0452') + 1e-4),
    ('v124: -lambda_70 = 0.83138 (< 0.832)', -log(1 - exp(-(pi/2)*cot(70*pi/180))), -log(1 - exp(-(pi/2)*cot(70*pi/180))) < mpf('0.832')),
    ('v124: (pi/2) cos 50 - 0.832 sin 50 = 0.37234 (> 0.372)', pi/2*cos(50*pi/180) - mpf('0.832')*sin(50*pi/180), pi/2*cos(50*pi/180) - mpf('0.832')*sin(50*pi/180) > mpf('0.372')),
    ('v124: (pi/2) cos 60 - ln2 sin 60 = 0.18512 (>= 0.185)', pi/2*cos(pi/3) - log(2)*sin(pi/3), pi/2*cos(pi/3) - log(2)*sin(pi/3) >= mpf('0.185')),
]
from fractions import Fraction as Fr
br = sum(Fr(1, (6*k + 1)**2) + Fr(1, (6*k + 2)**2) - Fr(1, (6*k + 4)**2) - Fr(1, (6*k + 5)**2) for k in range(4))
checks.append(('v124: first four brackets = 414173156523019011/353923048141062400 > 1.1702', br, br == Fr(414173156523019011, 353923048141062400) and br > Fr(11702, 10000)))
for name, val, good in checks:
    report('4. ' + name + ': ' + (nstr(val, 10) if not isinstance(val, Fr) else str(float(val))), good)
# v124: A_beta(t) >= (1/2) min(tan b, sin 2b) on a grid; and < (1/2) tan b somewhere for b > pi/4
okA = True; neg = False
for i in range(1, 90):
    b = pi/2*i/90
    for j in range(0, 41):
        tt = b*(2*j/mpf(40) - 1)
        A = (1 - cos(2*b)*cos(2*tt))/(2*sin(2*b))
        okA &= A >= min(tan_ := sin(b)/cos(b), sin(2*b))/2 - mpf(10)**-30
        if b > pi/4 and A < tan_/2: neg = True
report('4. v124: A_beta(t) >= min(tan b, sin 2b)/2 on a grid, and the old bound tan(b)/2 fails for b > pi/4', okA and neg)

# ---------- 5. (I), (I') on grids
mp.dps = 20
G1 = {}; G2 = {}
def g1c(b):
    if b == 0: return mpf(0)
    k = round(float(b)*1000)
    if k not in G1: G1[k] = g1(b)
    return G1[k]
def g2c(a):
    if a == 0: return mpf(0)
    k = round(float(a)*1000)
    if k not in G2: G2[k] = g2(a)
    return G2[k]
best = (-10, None)
for ia in range(40, 1252, 2):            # a from 0.40 to 12.51, step 0.02 (coarse), refined below
    a = mpf(ia)/100
    for ib in range(0, 1252, 2):
        b = mpf(ib)/100
        L = -(s1/2)*(a*a - a*b + b*b/2) + g2c(a) + g1c(b)
        if L > best[0]: best = (L, (float(a), float(b)))
a0, b0 = best[1]
for ia in range(int(a0*1000) - 20, int(a0*1000) + 21, 2):
    for ib in range(int(b0*1000) - 40, int(b0*1000) + 41, 2):
        a = mpf(ia)/1000; b = mpf(ib)/1000
        if a < 0.4: continue
        L = -(s1/2)*(a*a - a*b + b*b/2) + g2(a) + g1(b)
        if L > best[0]: best = (L, (float(a), float(b)))
report('5. (I): max Lambda on the grid = %s at %s (v121: 0.8114 at (0.400, 1.128); certified bound 0.8168 < 0.82)' % (nstr(best[0], 6), best[1]),
       best[0] < mpf('0.8168') and fabs(best[0] - mpf('0.8114')) < 2e-3)
J1 = max(-(s1/2)*(mpf(i)/200)**2 - g1c(mpf(i)/200) + g1c(mpf(2*i)/200) for i in range(1, 1202))
J2 = max(-(s1/2)*(mpf(i)/200)**2 - g2c(mpf(i)/200) + g1c(mpf(2*i)/200) for i in range(1, 1202))
report('5. (I\'): max J1 = %s, max J2 = %s on [0, 6] (v121: 0.2585, 1.4953; certified 0.2650, 1.5116)' % (nstr(J1, 6), nstr(J2, 6)),
       J1 < mpf('0.2650') and J2 < mpf('1.5116') and fabs(J1 - mpf('0.2585')) < 3e-3 and fabs(J2 - mpf('1.4953')) < 3e-3)
print('ALL OK' if ok_all else 'SOME FAILED')
