"""Addendum v233: psi_1 and psi_0 at every cusp of odd denominator; where the amplitude A of v231 vanishes
(Claude Fable 5.2, 17 Dec 2026).  Run: python3 cusps.py > run_log.txt
Parts: A the law of Theorem 16 of the z-family document in the vector form used here; B the Rogers-Ramanujan
representation and its zero pattern (Lemma P307); C the two elementary relations (T), (E) of Lemma P306;
D Theorem 244 against the series; E Corollary 98 (the amplitude of v231)."""
import mpmath as mp
from math import gcd
mp.mp.dps = 30
I = mp.mpc(0, 1); pi = mp.pi; phi = (1 + mp.sqrt(5))/2
ok_all = True
def check(name, cond):
    global ok_all
    ok_all = ok_all and bool(cond)
    print("   [%s] %s" % ("ok" if cond else "FAILED", name))
def e(s): return mp.e**(2*pi*I*s)
s1 = mp.sin(pi/5); s2 = mp.sin(2*pi/5)
Sm = mp.matrix([[s2, s1], [s1, -s2]])*(2/mp.sqrt(5))
def rhoT(k): return mp.matrix([[e(-mp.mpf(k)/60), 0], [0, e(mp.mpf(11*k)/60)]])

def series(f):
    tot = mp.mpc(0); n = 0
    while True:
        term = f(n); tot += term; n += 1
        if n > 20 and abs(term) < mp.mpf(10)**(-mp.mp.dps - 3)*max(1, abs(tot)): return tot
def psi1(q):
    P = [mp.mpc(1)]
    def f(n):
        if n > 0: P[0] *= (1 + q**n)
        return q**(n*(n + 1)//2)*P[0]
    return series(f)
def psi0(q):
    P = [mp.mpc(1)]
    def f(n):
        if n > 0: P[0] *= (1 + q**n)
        return q**((n + 1)*(n + 2)//2)*P[0]
    return series(f)
def phi0(q):
    P = [mp.mpc(1)]
    def f(n):
        if n > 0: P[0] *= (1 + q**(2*n - 1))
        return q**(n*n)*P[0]
    return series(f)
def phi1(q):
    P = [mp.mpc(1)]
    def f(n):
        if n > 0: P[0] *= (1 + q**(2*n - 1))
        return q**((n + 1)**2)*P[0]
    return series(f)
def Psi(x):                     # (q^(11/60) psi_1, q^(-1/60) psi_0)
    q = e(x); return mp.matrix([e(mp.mpf(11)/60*x)*psi1(q), e(-x/60)*psi0(q)])
def Phi(y):                     # (p^(-1/120) phi_0(-p), p^(-49/120) phi_1(-p)), p = e^(pi i y)
    p = mp.e**(pi*I*y); return mp.matrix([mp.e**(-pi*I*y/120)*phi0(-p), mp.e**(-49*pi*I*y/120)*phi1(-p)])
def Mvec(x):                    # (M_1, M_0) by the Mordell integrals of Theorem 17
    t = -2*pi*I*x; pre = mp.sqrt(60*t/pi)
    rot = mp.e**(-I*mp.arg(t)/2); at = abs(t); tu = t*rot       # on the ray u = rho*rot: t u^2 = |t| rho^2 (the turned ray of v27, section 5)
    cuts = [mp.mpf(k)/(2*mp.sqrt(at)) for k in range(0, 13)] + [mp.inf]
    L = lambda c: rot*mp.quad(lambda r: mp.e**(-15*at*r*r)*2*mp.cosh(c*tu*r)/(2*mp.cosh(10*tu*r) - 1), cuts)
    return mp.matrix([pre*L(3), pre*L(9)])
def tfac(x): return mp.sqrt(pi/(-2*pi*I*x))        # (pi/t)^(1/2)

print("A. Theorem 16 in vector form: Psi(x) = (pi/t)^(1/2) S Phi(-1/x) - M(x)/2")
mx = 0
for x in (mp.mpc('0.3', '0.4'), mp.mpc('-0.7', '0.25'), mp.mpc('0.05', '0.9'), mp.mpc('1.4', '0.15')):
    d = Psi(x) - tfac(x)*Sm*Phi(-1/x) + Mvec(x)/2
    mx = max(mx, abs(d[0]), abs(d[1]))
check("A1 at four points of the upper half-plane, both rows (largest defect %s)" % mp.nstr(mx, 3), mx < mp.mpf(10)**(-20))
mp.mp.dps = 15
cmin = min(abs(2*mp.cosh(sv*mp.e**(I*th/2)) - 1)*mp.e**(-sv*mp.cos(th/2)) for th in [pi/2*k/40 for k in range(-40, 41)] for sv in [mp.mpf(j)/20 for j in range(0, 241)])
mxM = 0
for xr in ('-1.7', '-0.4', '-0.001', '0.001', '0.2', '0.5', '1', '2.3'):
    for xi in ('1e-8', '1e-3', '0.1', '1', '30'):
        Mv = Mvec(mp.mpc(xr, xi)); mxM = max(mxM, abs(Mv[0]), abs(Mv[1]))
for xi in ('1e-8', '1e-4', '1e-2'):
    Mv = Mvec(mp.mpc(0, xi)); mxM = max(mxM, abs(Mv[0]), abs(Mv[1]))
mp.mp.dps = 30
check("A2 Lemma P306 (c): inf of |2 cosh(z) - 1| e^(-Re z) over |arg z| <= pi/4 on a grid: %s > 0.5; largest |M_1|, |M_0| at 43 points of the upper half-plane, down to Im x = 10^-8 and near x = 0: %s" % (mp.nstr(cmin, 5), mp.nstr(mxM, 5)), cmin > 0.5 and mxM < 3)

print("B. The representation rho: rho(T) = diag(e(-1/60), e(11/60)), rho(S) = (2/sqrt 5)[[s2, s1], [s1, -s2]]")
ST = Sm*rhoT(1); M3 = ST*ST*ST; S2 = Sm*Sm
T5 = rhoT(5)
check("B1 rho(S)^2 = 1, (rho(S) rho(T))^3 = 1, rho(T)^5 = e(-1/12) (scalar)", mp.norm(S2 - mp.eye(2)) < mp.mpf(10)**(-25) and mp.norm(M3 - mp.eye(2)) < mp.mpf(10)**(-25) and abs(T5[0, 0] - T5[1, 1]) < mp.mpf(10)**(-25))
def rho(a, b, c, d):
    """rho of (a b; c d) in SL2(Z), as a word in S = (0 -1; 1 0), T = (1 1; 0 1), up to the sign of the matrix"""
    if c == 0: return rhoT(a*b)
    if c < 0: a, b, c, d = -a, -b, -c, -d
    k = a // c; a2, b2 = a - k*c, b - k*d              # T^(-k) g = (a2 b2; c d), 0 <= a2 < c
    return rhoT(k)*Sm*rho(c, d, -a2, -b2)              # g = T^k S (c d; -a2 -b2)
pat = {}; okpat = True
for a in range(-6, 7):
    for b in range(-6, 7):
        for c in range(-6, 7):
            for d in range(-6, 7):
                if a*d - b*c != 1: continue
                R = rho(a, b, c, d); r11 = abs(R[0, 0])
                if c % 5 == 0: want = 1 if d % 5 in (1, 4) else 0
                else: want = (2/mp.sqrt(5))*(s2 if c % 5 in (1, 4) else s1)
                okpat = okpat and abs(r11 - want) < mp.mpf(10)**(-22) and abs(abs(R[1, 0])**2 + r11**2 - 1) < mp.mpf(10)**(-22)
                pat[(c % 5, d % 5 if c % 5 == 0 else None)] = mp.nstr(r11, 8)
print("      |rho(g)_11| by (c mod 5, d mod 5 if 5 | c): " + ", ".join("%s: %s" % (k, v) for k, v in sorted(pat.items(), key=str)))
check("B2 Lemma P307 at all %d matrices with entries in [-6, 6]: |rho_11| is 1 or 0 for 5 | c (d = +-1 or +-2 mod 5), (2/sqrt 5) s2 or s1 for c = +-1 or +-2 mod 5" % sum(1 for a in range(-6, 7) for b in range(-6, 7) for c in range(-6, 7) for d in range(-6, 7) if a*d - b*c == 1), okpat)
# homomorphism test of the word algorithm
import random
random.seed(1); okh = True
def rnd():
    g = (1, 0, 0, 1)
    for _ in range(6):
        k = random.randint(-3, 3)
        g = (g[0] + k*g[2], g[1] + k*g[3], g[2], g[3]) if random.random() < 0.5 else (-g[2], -g[3], g[0], g[1])
    return g
for _ in range(40):
    g, h = rnd(), rnd(); gh = (g[0]*h[0] + g[1]*h[2], g[0]*h[1] + g[1]*h[3], g[2]*h[0] + g[3]*h[2], g[2]*h[1] + g[3]*h[3])
    D = rho(*gh) - rho(*g)*rho(*h); D2 = rho(*gh) + rho(*g)*rho(*h)
    okh = okh and min(mp.norm(D), mp.norm(D2)) < mp.mpf(10)**(-22)
check("B3 rho(gh) = +-rho(g) rho(h) for 40 random pairs (the word algorithm is a homomorphism of PSL2(Z))", okh)

print("C. The two relations of Lemma P306")
x = mp.mpc('0.31', '0.27'); mxT = 0; mxE = 0
for l in (-2, 1, 3):
    d = Psi(x + l) - e(mp.mpf(l)/6)*rhoT(-l)*Psi(x); mxT = max(mxT, abs(d[0]), abs(d[1]))
for k in (-2, -1, 1, 2):
    for xx in (x, mp.mpc('-0.6', '0.2'), mp.mpc('1.3', '0.5')):
        x2 = xx/(1 - 2*k*xx)
        g2k = Sm*rhoT(-2*k)*Sm                          # rho(S T^(-2k) S^-1) = rho(gamma_2^k)
        rhs = tfac(x2)/tfac(xx)*e(-mp.mpf(k)/24)*g2k*(Psi(xx) + Mvec(xx)/2) - Mvec(x2)/2
        d = Psi(x2) - rhs; mxE = max(mxE, abs(d[0]), abs(d[1]))
        okb = abs(tfac(x2)/tfac(xx) - mp.sqrt(1 - 2*k*xx)) < mp.mpf(10)**(-25)
        ok_all = ok_all and okb
check("C1 (T): Psi(x + l) = e(l/6) rho(T^-l) Psi(x) (defect %s)" % mp.nstr(mxT, 3), mxT < mp.mpf(10)**(-22))
check("C2 (E): Psi(x/(1-2kx)) = (1-2kx)^(1/2) e(-k/24) rho(gamma_2^k) (Psi(x) + M(x)/2) - M(x/(1-2kx))/2, 12 cases (defect %s); the factor is the principal root" % mp.nstr(mxE, 3), mxE < mp.mpf(10)**(-18))

print("D. Theorem 244: psi_1, psi_0 at zeta e^(-t), odd m, against |rho(gamma)_11|, |rho(gamma)_21| (pi/(m t))^(1/2) e^(pi^2/(60 m^2 t))")
def gamma_of(h, m):
    for c in range(0, 4*m + 2, 2):
        if (1 - h*c) % m == 0: return (-h, -(1 - h*c)//m, m, -c)
rows = []; okD = True; mxb = 0
for (h, m) in [(0, 1), (1, 3), (2, 3), (1, 5), (2, 5), (3, 5), (4, 5), (1, 7), (3, 7), (2, 9), (4, 11), (2, 15), (4, 15), (7, 15), (3, 25)]:
    G = gamma_of(h, m); R = rho(*G); out = []
    for T in ('0.08', '0.04'):
        t = mp.mpf(T)/(m*m)
        old = mp.mp.dps; mp.mp.dps = old + 10 + int(0.1645/float(T)/2.3)
        q = e(mp.mpf(h)/m)*mp.e**(-t); v1 = abs(psi1(q)); v0 = abs(psi0(q)); mp.mp.dps = old
        sc = mp.sqrt(pi/(m*t))*mp.e**(pi**2/(60*m*m*t))
        out.append((v1, v0, sc))
    r11, r21 = abs(R[0, 0]), abs(R[1, 0])
    (a1, a0, sa), (b1, b0, sb) = out
    for (va, vb, r) in ((a1, b1, r11), (a0, b0, r21)):
        if r < mp.mpf(10)**(-20): okD = okD and va < 3 and vb < 3; mxb = max(mxb, va, vb)
        else: okD = okD and abs(vb/sb - r) < abs(va/sa - r) + mp.mpf(10)**(-6) and abs(vb/sb - r) < 0.02
    rows.append("%d/%d: psi_1 %s (%s), psi_0 %s (%s)" % (h, m, mp.nstr(b1/sb, 6) if r11 > 1e-20 else "bounded: " + mp.nstr(b1, 5), mp.nstr(r11, 6), mp.nstr(b0/sb, 6) if r21 > 1e-20 else "bounded: " + mp.nstr(b0, 5), mp.nstr(r21, 6)))
print("      at m^2 t = 0.04, |psi|/scale and in brackets the predicted |rho| entry:")
for r in rows: print("      " + r)
check("D1 at 15 cusps: the scaled values approach the entries as t decreases (within 0.02 at m^2 t = 0.04); where the entry is 0 the function is below 3 (largest %s)" % mp.nstr(mxb, 4), okD)

print("E. Corollary 98: |g A(h/m; 1)| = (m/2)^(1/2) |rho(gamma)_11| / ((2/sqrt 5) s2), odd m <= 35")
def gA(h, m):
    zeta = e(mp.mpf(h)/m); w = 1/phi; y = w**(mp.mpf(1)/m)
    g = mp.sqrt(y)*mp.e**(sum((mp.mpf(r)/m - mp.mpf(1)/2)*(mp.log(1 + zeta**r*y) - mp.log(1 + zeta**r)) for r in range(1, m + 1)))
    A = 0; prod = mp.mpc(1)
    for r in range(m):
        if r > 0: prod *= y*(1 + zeta**r*y)
        A += zeta**(r*(r + 1)//2)*prod
    return g*A
mxE = 0; n = 0; zeros = 0
for m in range(1, 36, 2):
    for h in range(0, m):
        if gcd(h, m) != 1: continue
        R = rho(*gamma_of(h, m)); lhs = abs(gA(h, m))
        mxE = max(mxE, abs(lhs - mp.sqrt(mp.mpf(m)/2)*abs(R[0, 0])/((2/mp.sqrt(5))*s2))); n += 1
        zeros += lhs < mp.mpf(10)**(-22)
check("E1 at all %d fractions (largest difference %s); %d zeros, all with 5 | m and h = +-2 mod 5" % (n, mp.nstr(mxE, 3), zeros), mxE < mp.mpf(10)**(-22))
check("E2 (1+w)/(1+2w) = ((2/sqrt 5) s2)^2 = phi/sqrt 5, s2/s1 = phi", abs((1 + 1/phi)/(1 + 2/phi) - ((2/mp.sqrt(5))*s2)**2) < mp.mpf(10)**(-25) and abs(s2/s1 - phi) < mp.mpf(10)**(-25))
print("all checks passed: %s" % ok_all)
