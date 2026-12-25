# Independent check of Part II, Sections 7-11 (Claude Opus 5.5, 25 Dec 2026). Own code: it reuses the functions of
# check_sections_2_6_opus.py (also mine), nothing from anc/.
#  1. Theorem 7.3 (i) for g = (3 2; 4 3) with the word T Sigma_2 T: J(g.P) = Lambda_g J(P) Omega_g.
#  2. Remark 7.6 (a) / Theorem 7.5: the two words T Sigma_1 T and T^2 Sigma_1 T Sigma_2 T of gamma give the same Omega,
#     above and below the real axis.
#  3. Lemma 8.1: tr A(z)A(zq0)...A(zq0^{k-1}) is constant in z, tr of the product of C_b^{-1} is a non-constant polynomial in T.
#  4. Theorem 11.2 (i): the law of (phi_0, phi_1) with N(tau) the pair of kernel integrals over a line between -ib and 0,
#     and the matrix identity D_1 S D S D_1 = e^{-pi i/4} S of the proof of (ii).
import sys
sys.argv = ['x']
exec(open('check_sections_2_6_opus.py').read().split('res = []')[0])
from mpmath import mp, mpc, mpf, exp, pi, sqrt, sin, quad, matrix, inverse, mnorm, conj
mp.dps = 25
res = []
def rep(name, v, tol):
    ok = v < tol; res.append(ok); print(('ok  ' if ok else 'FAIL'), name, mp.nstr(v, 3))
rel = lambda A, B: mnorm(A - B, 1)/mnorm(B, 1)
E = lambda m: matrix([[1, 0, 0], [0, 1, 0], [0, 0, (-1)**m]])
Theta = matrix([[1, 0, 0], [0, (1+I1)/2, (1-I1)/2], [0, (1-I1)/2, (1+I1)/2]])
def Dl(P):
    d = frames(P[0], P[1])[2]; return matrix([[1, 0, 0], [0, d, 0], [0, 0, d]])
def word_OL(word, P, want_L=True):
    # word: list of letters, rightmost acting first: ('T', n) or ('Sig', m); returns Omega, Lambda, image point
    Om = matrix([[1, 0, 0], [0, 1, 0], [0, 0, 1]]); La = matrix([[1, 0, 0], [0, 1, 0], [0, 0, 1]]) if want_L else None
    for kind, n in reversed(word):
        a, x = P
        if kind == 'T':
            P = (a, x + n)
            if want_L: La = Theta**n*La if n >= 0 else inverse(Theta)**(-n)*La
        else:
            Pp = (a/(2*n*x - 1), -x/(2*n*x - 1))
            Om = Om*inverse(S(a, x))*Sc(Pp[0], Pp[1])
            if want_L: La = inverse(Dl(Pp))*E(n)*Dl(P)*La
            P = Pp
    return Om, La, P
# 1.
a, x = mpc(0.21, 0.07), mpc(-0.7, 0.12)          # near -D/C = -3/4 so that g.x is not too close to the axis
Om, La, Pg = word_OL([('T', 1), ('Sig', 2), ('T', 1)], (a, x))
gx = (3*x + 2)/(4*x + 3); ga = a/(4*x + 3)
rep('Thm 7.3 (i): image point of T Sigma_2 T is g.(a,x)', abs(Pg[1] - gx) + abs(Pg[0] - ga), 1e-20)
rep('Thm 7.3 (i): J(g.P) = Lambda_g J(P) Omega_g for g = (3 2; 4 3)', rel(frames(ga, gx)[0], La*frames(a, x)[0]*Om), 1e-15)
# 2.
for x in [mpc(-0.3, 0.35), mpc(0.2, -0.45)]:
    a = mpc(0.17, 0.05)
    O1 = word_OL([('T', 1), ('Sig', 1), ('T', 1)], (a, x), False)[0]
    O2, _, P2 = word_OL([('T', 2), ('Sig', 1), ('T', 1), ('Sig', 2), ('T', 1)], (a, x), False)
    rep('Thm 7.5 / Rem 7.6 (a): two words of gamma, same Omega, x = %s' % mp.nstr(x, 3), rel(O2, O1), 1e-12)
# 3.
import random
random.seed(8)
for (h, k) in [(1, 3), (2, 5), (3, 7)]:
    x0 = -mpf(h)/k; q0 = exp(2*pi*I1*x0); p0 = exp(-pi*I1/x0)
    trs = []
    for _ in range(3):
        z = mpc(random.uniform(-2, 2), random.uniform(-2, 2)); M = matrix([[1, 0], [0, 1]])
        for j in range(k): M = M*matrix([[0, 1/(z*q0**(j)*q0**2)], [1, -1/q0]])
        trs.append(M[0, 0] + M[1, 1])
    rep('Lemma 8.1: tr of the A-product constant at x0 = -%d/%d' % (h, k), max(abs(t - trs[0]) for t in trs), 1e-18)
    vals = []
    for T in [mpc(0.3, 0.1), mpc(-1.1, 0.4)]:
        M = matrix([[1, 0], [0, 1]])
        for j in range(1, h + 1): M = M*matrix([[0, -1], [-T*p0**(2*j)/p0, -T*p0**(2*j)]])
        vals.append(M[0, 0] + M[1, 1])
    rep('Lemma 8.1: tr of the C-product depends on T at x0 = -%d/%d' % (h, k), 1/abs(vals[0] - vals[1]), 1e6)
# 4. phi law
def phi01(r, N=200):
    f0, f1, pr = mpc(0), mpc(0), mpc(1)
    for n in range(N):
        f0 += r**(n*n)*pr; f1 += r**((n+1)**2)*pr; pr *= 1 + r**(2*n+1)
    return f0, f1
s1, s2 = sin(pi/5), sin(2*pi/5)
Sm = 2/sqrt(5)*matrix([[s2, s1], [s1, -s2]])
for tau in [mpc(0.15, 0.9), mpc(-0.3, 0.7)]:
    b = sqrt(tau); q = exp(2*pi*I1*tau); r = exp(pi*I1*tau); rt = exp(-pi*I1/tau)
    Pt = lambda t, rr: (lambda f: matrix([rr**(-mpf(1)/120)*f[0], rr**(-mpf(49)/120)*f[1]]))(phi01(rr))
    Phit = lambda t: None
    f = phi01(r); ft = phi01(rt)
    Ph = matrix([exp(-pi*I1*tau/120)*f[0], exp(-pi*I1*tau*49/120)*f[1]])
    Pm = matrix([exp(pi*I1/(tau*120))*ft[0], exp(pi*I1*49/(tau*120))*ft[1]])   # r^alpha at -1/tau: e^{pi i (-1/tau) alpha}
    d0 = (pi/2 - abs(mp.arg(b)))/2; e = exp(-I1*d0); sst = -I1*b/2
    def J0(v):
        return quad(lambda t: exp(-pi*I1*(sst + t*e)**2 + 2*pi*v*(sst + t*e))/(Phi(sst + t*e, tau)*(1 - exp(2*pi*(sst + t*e)/b)))*e, [-9, -3, 0, 3, 9])
    N = I1/b*exp(pi*I1/(24*tau))*matrix([exp(2*pi*I1*tau/60)*J0(1/b), exp(2*pi*I1*tau*19/60)*J0(b + 1/b)])
    rhs = (-I1*tau)**(-mpf(1)/2)*(Sm*Pm) + N
    rep('Thm 11.2 (i): phi law with the kernel integrals, tau = %s' % mp.nstr(tau, 3), mnorm(Ph - rhs, 1)/mnorm(Ph, 1), 1e-15)
D = matrix([[exp(-11*pi*I1/30), 0], [0, exp(pi*I1/30)]]); D1 = matrix([[exp(pi*I1/120), 0], [0, exp(49*pi*I1/120)]])
rep('Thm 11.2 proof of (ii): D1 S D S D1 = e^{-pi i/4} S', mnorm(D1*Sm*D*Sm*D1 - exp(-pi*I1/4)*Sm, 1), 1e-20)
rep('S^2 = 1', mnorm(Sm*Sm - matrix([[1, 0], [0, 1]]), 1), 1e-20)
print('all pass' if all(res) else '%d FAIL' % res.count(False))
