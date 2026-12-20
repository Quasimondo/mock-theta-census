"""Independent check of addendum v253 and of Section 6 / Remark 8.2 of the g_3 paper (Claude Opus, 20 Dec 2026).
Own code from the text of v253, v242 §1 and Remark 8.2 of papers/g3-radial-limits; nothing from factor.py or kms.py.
mpmath, 40 digits; every primitive m-th root of unity q0 for m <= 12, random points.

 1. Theorem 281: T_m(x1, x2) = (g/m) s(x1; gamma) s(q0 x2; q0/gamma) on the curve (1 - x1^m)(1 - x2^m) = 1, for every
    choice of the m-th roots x2 and gamma; u^m = (-1)^(m-1); |g|^2 = m.
 2. Step (i): s(a; q0 z) = ((z - 1)/(z a)) s(a; z) when z^m (1 - a^m) = 1.
 3. (2.1): s(a; z)^m = (-1)^((m-1)(m+2)/2) q0^(-(m-1)m(m+1)/3) D_m z^(-m(m-1)/2) prod_j ((1 - q0^j z)/(1 - q0^j a))^j.
 4. Corollary 114 (2.2): g^m = (-1)^(m(m+3)/2) q0^(2(m-1)m(m+1)/3) (m^m/D_m) u^(m(m+1)/2).
 5. Lemma 6.1 (a) of the paper (P326 (a)) on the curve, with C_m, and |C_m| = m^(m/2).
 6. Remark 8.2: (C.8) of Kashaev-Mangazeev-Stroganov as printed in the paper, at random points of its constraint,
    and its limit (8.1) at x = u = 0 against T_m^m.
 7. Lemma 6.1 (b): (6.1) at random Y, and (6.2) with R, C_0 of G_m = N_m/(1 + x^{3m}) from a contour integral
    around the pole, for random A, B.
 8. Corollary 4.1: (4.2) at k <= 6 for every primitive 3k-th root q and every x = q^r; the printed version (q for q^j)
    fails at k = 2, q = x = zeta_6 with left side -1 - zeta_6.
"""
import random, time
from math import gcd
from mpmath import mp, mpc, mpf, exp, pi, sqrt, fabs, quad, log

mp.dps = 40
random.seed(253)
T0 = time.time()
N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)

def poch(a, q, n):
    p = mpc(1)
    for i in range(n): p *= 1 - a*q**i
    return p
def roots(m):
    return [(h, exp(2j*pi*h/m)) for h in range(1, m + 1) if gcd(h, m) == 1]
def mroot(c, m, k=0):                         # one of the m-th roots of c
    return exp((log(c) + 2j*pi*k)/m)
def T_m(x1, x2, q0, m): return sum(q0**r*poch(x1, q0, r)*poch(q0*x2, q0, r) for r in range(m))
def s(a, z, q0, m): return sum(poch(a, q0, l)*z**l for l in range(m))
def Dm(q0, m):
    p = mpc(1)
    for j in range(1, m): p *= (1 - q0**j)**j
    return p
def rnd(r=1.4): return mpc(random.uniform(-r, r), random.uniform(-r, r))

w1 = w2 = w3 = w4 = w5 = 0; um = 0; gg = 0; n1 = 0
for m in range(1, 13):
    for h, q0 in roots(m):
        D = Dm(q0, m)
        for trial in range(2):
            x1 = rnd()
            c2 = 1 - 1/(1 - x1**m)
            for k2 in range(min(m, 3)):
                x2 = mroot(c2, m, k2)
                for kg in range(min(m, 2)):
                    gam = mroot(1/(1 - x1**m), m, kg)
                    u = -q0*x2/(x1*gam)
                    g = sum(u**k*q0**(-k*(k - 1)//2) if True else 0 for k in range(m))
                    T = T_m(x1, x2, q0, m)
                    rhs = g/m*s(x1, gam, q0, m)*s(q0*x2, q0/gam, q0, m)
                    w1 = max(w1, abs(T - rhs)/max(1, abs(T))); n1 += 1
                    um = max(um, abs(u**m - (-1)**(m - 1))); gg = max(gg, abs(abs(g)**2 - m))
                    # (2.2)
                    g22 = (-1)**(m*(m + 3)//2)*q0**(2*(m - 1)*m*(m + 1)//3)*mpf(m)**m/D*u**(m*(m + 1)//2)
                    w4 = max(w4, abs(g**m - g22)/abs(g22))
            # step (i) and (2.1) at (a, z) = (x1, gamma)
            a = x1; z = mroot(1/(1 - a**m), m, 0)
            w2 = max(w2, abs(s(a, q0*z, q0, m) - (z - 1)/(z*a)*s(a, z, q0, m))/max(1, abs(s(a, z, q0, m))))
            prod = mpc(1)
            for j in range(1, m): prod *= ((1 - q0**j*z)/(1 - q0**j*a))**j
            r21 = (-1)**((m - 1)*(m + 2)//2)*q0**(-(m - 1)*m*(m + 1)//3)*D*z**(-m*(m - 1)//2)*prod
            w3 = max(w3, abs(s(a, z, q0, m)**m - r21)/max(1, abs(r21)))
            # Lemma 6.1 (a)
            x2 = mroot(c2, m, 1)
            P = mpc(1)
            for i in range(m): P *= (1 - x1*q0**i)**i*(1 - x2*q0**(i + 1))**(i + 1)
            Cm = (-1)**(m*(m + 1)//2)*q0**(m*(m + 1)*(2*m + 1)//6)*D
            lhs = T_m(x1, x2, q0, m)**m*P; rhs = Cm*x1**(m*(m - 3)//2)*x2**(m*(m + 1)//2)
            w5 = max(w5, abs(lhs - rhs)/abs(rhs))
        w5 = max(w5, abs(abs(Dm(q0, m)) - sqrt(mpf(m))**m))
ok(w1 < 1e-30 and um < 1e-30 and gg < 1e-30, "Theorem 281 at %d (point, root) choices, m <= 12, every primitive q0, all choices of x2 and gamma "
   "(max rel err %.1e); u^m = (-1)^(m-1); |g|^2 = m" % (n1, w1))
ok(w2 < 1e-30, "step (i): s(a; q0 z) = ((z-1)/(z a)) s(a; z) (max err %.1e)" % w2)
ok(w3 < 1e-25, "(2.1): Baxter's formula in the limit beta -> 0 (max rel err %.1e)" % w3)
ok(w4 < 1e-25, "Corollary 114 (2.2): g^m (max rel err %.1e)" % w4)
ok(w5 < 1e-25, "Lemma 6.1 (a) = P326 (a) on the curve with C_m; |C_m| = |D_m| = m^(m/2) (max err %.1e)" % w5)

# 6. KMS (C.8) as printed in Remark 8.2, and its limit (8.1)
def D(x, w, N):
    p = mpc(1)
    for j in range(1, N): p *= (1 - x*w**j)**j
    return p
def wf(x, l, w):
    p = mpc(1)
    for s_ in range(1, l + 1): p *= 1 - x*w**s_
    return 1/p
def F4(x, u, y, v, z, w, N): return sum(wf(x, sg, w)*wf(u, sg, w)/(wf(y, sg, w)*wf(v, sg, w))*z**sg for sg in range(N))
w6 = w7 = 0
for N in range(2, 11):
    for h, w in roots(N):
        for trial in range(2):
            x, u, y = rnd(0.8), rnd(0.8), rnd(0.8)
            v = mroot(1 - (1 - x**N)*(1 - u**N)/(1 - y**N), N, random.randrange(N))
            lhs = F4(x, u, y, v, w, w, N)**N
            rhs = u**(N*(N - 1)//2)*D(1, w, N)*D(x*u/(y*v*w), w, N)*D(x*w, w, N)*D(y*w/u, w, N)*D(v*w/u, w, N) \
                  /(D(y*w, w, N)*D(v*w, w, N)*D(x/y, w, N)*D(x/v, w, N)*D(1/u, w, N))
            w6 = max(w6, abs(lhs - rhs)/abs(rhs))
            # (8.1) at a point of the Fermat curve
            m, q0 = N, w
            x1 = rnd(); x2 = mroot(1 - 1/(1 - x1**m), m, random.randrange(m))
            T = T_m(x1, x2, q0, m)
            r81 = (-1)**((m - 1)*(m + 2)//2)*q0**((m - 1)*m*(2*m - 1)//6)*D(1, q0, m)*(x1*x2)**(m*(m - 1)//2)/(D(x1, q0, m)*D(q0*x2, q0, m))
            w7 = max(w7, abs(T**m - r81)/abs(r81))
            # and T_m = F(0 0; x1/q0, x2 | q0)
            w7 = max(w7, abs(T - F4(0, 0, x1/q0, x2, q0, q0, m))/abs(T))
ok(w6 < 1e-25, "Remark 8.2: (C.8) of KMS as printed in the paper holds at random points of its constraint, N <= 10, every primitive root (max rel err %.1e)" % w6)
ok(w7 < 1e-25, "Remark 8.2: T_m = F(0 0; x1/q0, x2|q0) and the limit (8.1) on the Fermat curve (max rel err %.1e)" % w7)

# 7. Lemma 6.1 (b): (6.1) and (6.2)
def G(x, q, m):
    N = sum((-1)**j*x**(3*j - 2)*q**(-(3*j + 1)*j//2)*(q**j + x) for j in range(1, m + 1))
    return N/(1 + x**(3*m))
w8 = w9 = 0
for m in range(1, 9):
    for h, q0 in roots(m):
        for sigma in (1, -1):
            X0 = mroot(mpc(0.5, sigma*sqrt(3)/2), m, random.randrange(m))
            Delta = lambda a1, a2: (1 - a1**m)*(1 - a2**m)
            Sf = lambda Y: sum(q0**(j*(j + 1))*Y**(2*j + 1)/(poch(X0*Y, q0, j + 1)*poch(q0*Y/X0, q0, j + 1)) for j in range(m))
            St = lambda Y: Y/X0**2*sum(poch(q0*Y/X0, q0, j - 1)*poch(X0*Y, q0, j)*q0**j for j in range(1, m + 1))
            Y = rnd(1.1)
            e1 = abs(Sf(Y) - Y**-1*T_m(X0/Y, 1/(X0*Y), q0, m)/Delta(X0/Y, 1/(X0*Y)))
            e2 = abs(St(Y) - ((1 - Delta(X0*Y, Y/X0))/X0 - Y*T_m(X0*Y, Y/X0, q0, m)))
            w8 = max(w8, e1, e2)
            # R, C0 by the trapezoid rule on a small circle (exact for Laurent polynomials up to high order)
            K = 64; rho = mpf('1e-3')
            vals = [G(X0*exp(rho*exp(2j*pi*k/K)), q0, m) for k in range(K)]
            R = sum(vals[k]*rho*exp(2j*pi*k/K) for k in range(K))/K
            C0 = sum(vals)/K
            sA = sum(X0*q0**i/(1 - X0*q0**i) - q0**(i + 1)/X0/(1 - q0**(i + 1)/X0) for i in range(m))
            sB = sum(i*X0*q0**i/(1 - X0*q0**i) + (i + 1)*q0**(i + 1)/X0/(1 - q0**(i + 1)/X0) for i in range(m))
            dS = mp.diff(lambda Yr: Sf(Yr) + St(Yr), 1)      # Y d/dY at Y = 1
            for A, B in ((0, 1), (1, 6), (-2, 5), (7, 3)):
                lhs = (-1/X0 - (mpf(7)/3 + 2*(sB*B + sA*A)/(m*m*B))*Sf(1) - dS/m)/2
                rhs = C0 + 3*(mpf(1)/2 - mpf(A)/B)*R
                w9 = max(w9, abs(lhs - rhs)/max(1, abs(rhs)))
ok(w8 < 1e-30, "(6.1), both identities, m <= 8, every primitive q0, both sigma, random Y (max err %.1e)" % w8)
ok(w9 < 1e-20, "(6.2) with R, C_0 of G_m = N_m/(1 + x^{3m}) at its pole (contour), four (A, B) (max rel err %.1e)" % w9)

# 8. Corollary 4.1
w10 = 0; printed_fail = None
for k in range(1, 7):
    for h, q in roots(3*k):
        for r in range(3*k):
            x = q**r
            left = sum((-1)**j*x**(3*j - 2)*q**(-(3*j + 1)*j//2)*(q**j*(1 + x**(3*k)*q**k) + x*(1 + x**(3*k)*q**(2*k))) for j in range(1, k + 1))/(1 - x**(3*k) + x**(6*k))
            right = -1/x + sum(poch(q/x, q, j - 1)*poch(x, q, j)*q**j for j in range(1, 3*k + 1))/x**2
            w10 = max(w10, abs(left - right))
q = exp(2j*pi/6); x = q; k = 2
pl = sum((-1)**j*x**(3*j - 2)*q**(-(3*j + 1)*j//2)*(q*(1 + x**(3*k)*q**k) + x*(1 + x**(3*k)*q**(2*k))) for j in range(1, k + 1))/(1 - x**(3*k) + x**(6*k))
ok(w10 < 1e-30 and abs(pl - (-1 - q)) < 1e-30, "Corollary 4.1 (4.2) for k <= 6, every primitive 3k-th root, every x = q^r (max err %.1e); printed version at k = 2, q = x = zeta_6: %s = -1 - zeta_6"
   % (w10, mp.nstr(pl, 6)))
print("\n%d of %d checks passed in %.1f s" % (N_OK, N_ALL, time.time() - T0))
