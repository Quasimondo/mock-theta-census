"""Independent check of addendum v204 (Claude Opus, 10 Dec 2026). Own code; nothing from maass2.py. H_n(k, l; b; q) is the
definition typed in for my psi_star/literature/check_blr_full.py (taken from there by name); the rest is written here.
 A. The positive halves (literature, Proposition 3.2): 2F2(k, l; q) = N+_(2k, beta), F4(k, l; q) = -N+_(0, beta) at q = 0.23 and
    q = -0.31, k <= 3, every l (F2 as the average of consecutive partial sums, n up to 55; F4 with (q^2;q^2)_{n-1}), 30 digits.
 B. Lemma P225 (i): the cones, no lattice point on an edge, Q(r) != 0, the exponents in Q(a) + 2Z, e(B(r, b)) = (-1)^{n+nu} e(B(a, b)),
    on the box |n|, |nu| <= 40, k <= 6, every pair (alpha, beta), exact; (iii) the congruences of gamma_M, B(a, (1, 1)), a1 +- a2,
    k <= 8, exact.
 C. Observation M82 for k = 1, 2 (every pair) at tau = 0.3 + 0.9i and -0.4 + 1.1i, with Phi written from the definition
    (weight 1/2 on edges, sgn(0) = 0, the signs in exact arithmetic), double precision (scipy's K0).
 D. Section 4: u_(2,1)(-1/(32 tau)) = conjugate of u_(2,1)(tau) at three tau with Im tau = 0.15 to 0.2.
 E. Corollary 67: the entries of its table against Corollary 63 of v200 and Theorem 214 of v202 (the identities; a reading check)."""
import os, ast, itertools
from fractions import Fraction as Fr
import numpy as np
from scipy.special import k0
import mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
mp.mp.dps = 30
src = open(os.path.join(HERE, '..', 'literature', 'check_blr_full.py')).read()
ns = {'mp': mp, 'mpf': mp.mpf}
for node in ast.parse(src).body:
    if isinstance(node, ast.FunctionDef) and node.name in ('qp', 'gb', 'H'):
        exec(compile(ast.Module([node], []), 'blr', 'exec'), ns)
qp, H = ns['qp'], ns['H']
# ---------- A
def Nplus(k, al, be, q, R=40):
    p, pp = 2*k + 2, 2*k + 1; tot = mp.mpf(0)
    for n in range(-R, R + 1):
        X = 2*p*n + al
        for nu in range(-R, R + 1):
            Y = 2*pp*nu + be
            if pp*abs(X) > p*abs(Y):
                e = Fr(pp*X*X - p*Y*Y - pp*al*al + p*be*be, 8*p*pp)
                assert e.denominator == 1
                tot += (-1)**((n + nu) % 2)*q**int(e)
    return tot
okA = True; worst = 0
for q in (mp.mpf('0.23'), mp.mpf('-0.31')):
    for k in range(1, 4):
        for l in range(1, k + 1):
            be = 2*k + 1 - 2*l
            NN = 56
            Hs = [H(n, k, l, 0, q) for n in range(0, NN)]
            ps = []; s_ = mp.mpf(0)
            for n in range(0, NN):
                s_ += (-1)**n*qp(q**2, q**2, n)*Hs[n]; ps.append(s_)
            F2 = (ps[-1] + ps[-2])/2
            F4 = 2*sum(qp(q**2, q**2, n - 1)*(-q)**n*H(n, k, l, 1, q) for n in range(1, NN))
            d1 = abs(2*F2 - Nplus(k, 2*k, be, q)); d2 = abs(F4 + Nplus(k, 0, be, q))
            worst = max(worst, d1, d2); okA &= d1 < mp.mpf(10)**-18 and d2 < mp.mpf(10)**-18
report(f'A. 2F2 = N+_(2k,beta), F4 = -N+_(0,beta), k <= 3, every l, q = 0.23 and -0.31 (largest difference {mp.nstr(worst, 3)})', okA)
# ---------- B
def sgn(x): return (x > 0) - (x < 0)
okB = True
for k in range(1, 7):
    p, pp = 2*k + 2, 2*k + 1; M = 4*k + 3
    assert M - 1 == 2*pp and M + 1 == 2*p
    for al in range(0, 2*k + 1, 2):
        for be in range(1, 2*k, 2):
            a = (Fr(al, 2*p), Fr(be, 2*pp)); b = (Fr(1, 4*p), Fr(1, 4*pp))
            Bf = lambda r, s: 2*p*r[0]*s[0] - 2*pp*r[1]*s[1]
            Qa = Fr(al*al, 4*p) - Fr(be*be, 4*pp)
            c1, c2 = (-(M - 1), M + 1), (M - 1, M + 1); c1p, c2p = (1, -1), (1, 1)
            okB &= Bf(c1, c1p) == 0 and Bf(c2, c2p) == 0 and Fr(p - pp) == 1
            for n in range(-40, 41):
                for nu in range(-40, 41):
                    r = (a[0] + n, a[1] + nu); X, Y = 2*p*n + al, 2*pp*nu + be
                    rhoA = Fr(1, 2)*(1 - sgn(Bf(r, c1)*Bf(r, c2))); rhoP = Fr(1, 2)*(1 - sgn(Bf(r, c1p)*Bf(r, c2p)))
                    Qr = Fr(1, 2)*Bf(r, r)
                    okB &= rhoA == (1 if pp*abs(X) > p*abs(Y) else 0) and rhoP == (1 if abs(X) < abs(Y) else 0)
                    okB &= Qr != 0 and (Qr - Qa) % 2 == 0 and ((Bf(r, b) - Bf(a, b)) - Fr(n - nu, 2)) % 2 == 0
report('B. Lemma P225 (i), (ii): the cones of rho_A, rho_A^perp, no edge points, Q(r) != 0, Q(r) in Q(a) + 2Z, e(B(r,b)) = (-1)^(n+nu) e(B(a,b)); k <= 6, all pairs, box |n|, |nu| <= 40', okB)
okC = True
for k in range(1, 9):
    p, pp = 2*k + 2, 2*k + 1; M = 4*k + 3
    gm = lambda v: (M*v[0] + (M - 1)*v[1], (M + 1)*v[0] + M*v[1])
    md = lambda v, w: ((v[0] - w[0]).denominator == 1 and (v[1] - w[1]).denominator == 1)
    Bf = lambda r, s: 2*p*r[0]*s[0] - 2*pp*r[1]*s[1]
    b = (Fr(1, 4*p), Fr(1, 4*pp)); bs = (-b[0], b[1])
    okC &= md(gm(b), bs) and md(gm(bs), b)
    for al in range(0, 2*k + 1, 2):
        for be in range(1, 2*k, 2):
            a = (Fr(al, 2*p), Fr(be, 2*pp)); as_ = (-a[0], a[1])
            okC &= md(gm(a), as_) and md(gm(as_), a)
            okC &= Bf(a, (1, 1)).denominator == 1 and Bf(as_, (1, 1)).denominator == 1
            okC &= a != (0, 0) and (a[0] + a[1]).denominator != 1 and (a[0] - a[1]).denominator != 1
report('B. Lemma P225 (iii): gamma_M a = a*, gamma_M a* = a, gamma_M b = b*, gamma_M b* = b mod Z^2, B(a,(1,1)), B(a*,(1,1)) integers, a1 +- a2 not integers; k <= 8', okC)
# ---------- C, D: Phi from the definition (double precision)
def Phi(k, a, b, tau, cutQ=10.0):
    p, pp = 2*k + 2, 2*k + 1
    u, v = tau.real, tau.imag
    a0, a1 = float(a[0]), float(a[1]); b0, b1 = float(b[0]), float(b[1])
    R1 = int(np.sqrt(cutQ/1.0)) + 3; R2 = int(np.sqrt(cutQ*p/pp)*1 + np.sqrt(cutQ)) + 6
    tot = 0j
    for n in range(-R1 - 2*R2, R1 + 2*R2 + 1):
        r1 = a0 + n; R1x = a[0] + n                      # floats for the terms, Fractions for the signs (edges exactly)
        for nu in range(-2*R2 - R1, 2*R2 + R1 + 1):
            r2 = a1 + nu; R2x = a[1] + nu
            s1 = sgn(R1x*R1x - R2x*R2x)                       # rho_A = 1/2 (1 - sgn(r2^2 - r1^2)) = 1/2 (1 + sgn(r1^2 - r2^2))
            s2 = sgn((2*p*R1x)**2 - (2*pp*R2x)**2)
            w = 0.5*(1 + s1) + 0.5*(1 - s2)
            if w == 0: continue
            Qr = p*r1*r1 - pp*r2*r2
            if abs(Qr) > cutQ: continue
            Bb = 2*p*r1*b0 - 2*pp*r2*b1
            tot += w*np.exp(2j*np.pi*Bb)*k0(2*np.pi*abs(Qr)*v)*np.exp(2j*np.pi*Qr*u)
    return np.sqrt(v)*tot
okM = True; worstM = 0
for k in (1, 2):
    p, pp = 2*k + 2, 2*k + 1
    b = (Fr(1, 4*p), Fr(1, 4*pp))
    for tau in (0.3 + 0.9j, -0.4 + 1.1j):
        for al in range(0, 2*k + 1, 2):
            for be in range(1, 2*k, 2):
                a = (Fr(al, 2*p), Fr(be, 2*pp))
                Bab = float(2*p*a[0]*b[0] - 2*pp*a[1]*b[1])
                lhs = Phi(k, a, b, -1/tau)
                rhs = sum(Phi(k, (Fr(j, 4*p), Fr(l_, 4*pp)), a, tau) for j in range(1, 4*p, 2) for l_ in range(1, 4*pp, 2))
                rhs *= np.exp(2j*np.pi*Bab)/np.sqrt(4*p*pp)
                d = abs(lhs - rhs); worstM = max(worstM, d); okM &= d < 1e-12 and abs(lhs) > 1e-3
report(f'C. Observation M82, k = 1, 2, every pair, two tau: Phi_(a,b)(-1/tau) = e(B(a,b))/sqrt(4pp\') sum_a\' Phi_(a\',a)(tau) (largest difference {worstM:.1e})', okM)
k = 1; p, pp = 4, 3
a = (Fr(2, 8), Fr(1, 6)); b = (Fr(1, 16), Fr(1, 12))
Bab = float(2*p*a[0]*b[0] - 2*pp*a[1]*b[1])
u21 = lambda tau: np.exp(-2j*np.pi*Bab)*Phi(1, a, b, tau, cutQ=40.0)
worstD = 0
for tau in (0.1 + 0.15j, -0.12 + 0.13j, 0.05 + 0.17j):
    t2 = -1/(32*tau)
    worstD = max(worstD, abs(u21(t2) - np.conj(u21(tau))))
report(f'D. u_(2,1)(-1/(32 tau)) = conj u_(2,1)(tau) at three tau (Im tau 0.13 to 0.17, Im of the image 0.13 to 0.2): largest difference {worstD:.1e}', worstD < 1e-10)
print('E. Corollary 67: its table is Lemma P225 (ii) with Corollary 63 of v200 (rule(F2) = -1/2 N-_(2k,beta), rule(F4) = N-_(0,beta);')
print('   checked in check_v200.py) and Theorem 214 of v202 (2 rule(B2_r) = -N-_(2k+2-2r,beta) + 2 gamma~_{r-l}; checked in check_v202.py): read, consistent.')
print('ALL OK' if ok_all else 'SOME FAILED')
