"""Checks for docs/addendum-v259.md (Claude Fable 5.2, 22 Dec 2026): the state integral I(u) on the lattice b Z + Z/b.

  1. The four identities of Rogers-Ramanujan type, as power series with integer coefficients to order 240.
  2. The modular behaviour of g = q^{-1/60} G, h = q^{11/60} H under S and T, and the matrix of
     gamma = S T^-2 S T^-1 (tau -> (tau - 1)/(2 tau - 1)) against its closed form.
  3. Lemma P352: the four D's of v18 Theorem Z against kappa * B, B = h(w) g(w + 1/2) + e(-1/10) g(w) h(w + 1/2).
  4. Theorem 289 from the q- and p-series of v18 Theorem Z at four points x with Im x > 0:
     I(1/b)/I(0), I(b)/I(0), I(b + 1/b)/I(0).
  5. Theorem 289 at real x = 1/X by quadrature (state integrals from psi_star/v254/faddeev.py, imported unchanged).
  6. Theorem 290: the lattice coefficients lambda_{m,n} against the series of Theorem Z at a generic x, |m|, |n| <= 3.
  7. Corollary 123: c_X(k/X)/I(0) = phi j_k - l_k from the recurrence at q = e^{2 pi i/X}; its zeros for odd
     X <= 75, 0 <= k < X; and against quadrature at a few (X, k).  (7b also tests I(1/b)/I(0) at x = 1/X, which
     enters l_k; the direct quadrature of I(1/b) on the line through 0 is not accurate.)
  8. Ramanujan's identity G(q) H(-q) + G(-q) H(q) = 2/(q^2;q^4)^2, exactly to order 240; and
     (q;q^2)(p;p^2) = sqrt2 q^{1/24} p^{1/24}.
  9. Theorem 289 (0): I(0) = e^{-pi i/4} e^{-pi i (x + 1/x)/30}/(2 sin(pi/5)), from c D(0) with the series of
     Theorem Z (four points) and by quadrature at x = 1/X.
  10. Corollary 123 without the kernel integral J: psi_1 + f_1/2 and e^{pi i x} psi_0/q + e^{-pi i x} f_0/2 against
      i P I(0) [...] and i P I(b) [...] with Ramanujan's phi_0, phi_1, F_0, F_1 at -p and p (three points x).
Run: python3 lattice.py   (under a minute)
"""
import sys, os, math, cmath, time
import mpmath as mp
T0 = time.time(); N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)

# ---------------------------------------------------------------- 1. the four identities, exactly
N = 240
def mul(a, b):
    c = [0]*N
    for i, x in enumerate(a):
        if x:
            for j in range(N - i):
                if b[j]: c[i + j] += x*b[j]
    return c
def inv1m(a, k):            # a / (1 - q^k)
    a = a[:]
    for i in range(k, N): a[i] += a[i - k]
    return a
def mul1(a, k, sgn):        # a * (1 + sgn q^k)
    c = a[:]
    for i in range(k, N): c[i] += sgn*a[i - k]
    return c
def mono(k): 
    a = [0]*N
    if k < N: a[k] = 1
    return a
def Gser(step=1, sign=1):   # G(sign q^step), H(sign q^step)
    G = [0]*N; H = [0]*N; n = 0
    while n*n*step < N:
        t = mono(n*n*step); u = mono((n*n + n)*step)
        for k in range(1, n + 1): t = inv1m(t, k*step) if True else t; 
        for k in range(1, n + 1): u = inv1m(u, k*step)
        sg = sign**(n*n); sh = sign**(n*n + n)
        # 1/(Q;Q)_n with Q = sign q^step: factors 1 - sign^k q^{k step}; redo with signs
        t = mono(n*n*step); u = mono((n*n + n)*step)
        for k in range(1, n + 1):
            s = sign**k
            if s == 1: t = inv1m(t, k*step); u = inv1m(u, k*step)
            else:
                # 1/(1 + q^m) = (1 - q^m)/(1 - q^{2m})
                t = inv1m(mul1(t, k*step, -1), 2*k*step); u = inv1m(mul1(u, k*step, -1), 2*k*step)
        G = [x + sg*y for x, y in zip(G, t)]; H = [x + sh*y for x, y in zip(H, u)]; n += 1
    return G, H
def prod_inf(step, start, sgn):     # prod_{k>=0} (1 + sgn q^{start + k step})
    a = mono(0); k = start
    while k < N: a = mul1(a, k, sgn); k += step
    return a
qq2 = prod_inf(2, 1, -1)            # (q;q^2)_inf
mq2 = prod_inf(2, 2, +1)            # (-q^2;q^2)_inf
A = [0]*N; Bq = [0]*N; j = 0
while j*j + j < N:
    t = mono(j*j + j); u = mono(j*j + 2*j)
    for k in range(1, 2*j + 1): t = inv1m(t, k)
    for k in range(1, 2*j + 2): u = inv1m(u, k)
    A = [x + y for x, y in zip(A, t)]; Bq = [x + y for x, y in zip(Bq, u)]; j += 1
C = [0]*N; Dq = [0]*N; n = 0
while n*n < N:
    t = mono(n*n); u = mono(n*n + 2*n)
    for k in range(1, n + 1): t = inv1m(t, 4*k); u = inv1m(u, 4*k)
    C = [x + y for x, y in zip(C, t)]; Dq = [x + y for x, y in zip(Dq, u)]; n += 1
Gm, Hm = Gser(1, -1); G4, H4 = Gser(4, 1); G1, H1 = Gser(1, 1)
ok(mul(A, qq2) == Gm and mul(Bq, qq2) == H4 and mul(C, mq2) == G1 and mul(Dq, mq2) == H1,
   "1. sum q^(j^2+j)/(q)_2j = G(-q)/(q;q^2), sum q^(j^2+2j)/(q)_(2j+1) = H(q^4)/(q;q^2), sum q^(n^2)/(q^4;q^4)_n = G(q)/(-q^2;q^2), sum q^(n^2+2n)/(q^4;q^4)_n = H(q)/(-q^2;q^2): exact to order %d" % N)

# ---------------------------------------------------------------- 2. S, T, gamma
mp.mp.dps = 34
e = lambda t: mp.expjpi(2*t)
PHI = (1 + mp.sqrt(5))/2; s1 = mp.sin(mp.pi/5); s2 = mp.sin(2*mp.pi/5); c5 = 2/mp.sqrt(5)
def GH(Q):
    G = mp.mpc(0); H = mp.mpc(0); poch = mp.mpc(1); n = 0
    while True:
        tg = Q**(n*n)/poch; G += tg; H += tg*Q**n
        if abs(tg) < mp.mpf(10)**(-40): break
        n += 1; poch *= 1 - Q**n
    return G, H
def v(tau):
    G, H = GH(e(tau)); return mp.matrix([e(-tau/60)*G, e(11*tau/60)*H])
tau = mp.mpc("0.13", "0.9")
S = c5*mp.matrix([[s2, s1], [s1, -s2]])
dS = mp.norm(v(-1/tau) - S*v(tau)); vT = v(tau + 1); v0 = v(tau)
dT = abs(vT[0] - e(-mp.mpf(1)/60)*v0[0]) + abs(vT[1] - e(mp.mpf(11)/60)*v0[1])
Gam = c5*mp.matrix([[s1, s2*e(-mp.mpf(1)/10)], [s2*e(mp.mpf(1)/10), -s1]])
dG = mp.norm(v((tau - 1)/(2*tau - 1)) - Gam*v(tau))
ok(max(dS, dT, dG) < mp.mpf(10)**(-28), "2. (g, h) under S, T and gamma: %s, %s, %s; 2 c s1 s2 - 1 = %s, s2/s1 - phi = %s"
   % (mp.nstr(dS, 2), mp.nstr(dT, 2), mp.nstr(dG, 2), mp.nstr(2*c5*s1*s2 - 1, 2), mp.nstr(s2/s1 - PHI, 2)))

# ---------------------------------------------------------------- 3, 4. the D's and Theorem 289 from the series
def Hser(y, Q, sq):          # H(y; Q) = sum y^m Q^{m^2/4}/(Q;Q)_m, sq = Q^{1/4}
    s = mp.mpc(0); poch = mp.mpc(1); Qm = mp.mpc(1); m = 0
    while True:
        s += y**m*sq**(m*m)/poch
        if m > 20 and abs(sq)**(m*m)*max(1, abs(y))**m < mp.mpf(10)**(-45): break
        m += 1; Qm *= Q; poch *= 1 - Qm
    return s
def Dser(m, n, x):           # D(u) of v18 Theorem Z at u = m b + n/b, i.e. a = m x + n
    q = e(x); q4 = mp.expjpi(x/2); r = mp.expjpi(-1/(2*x)); p = r*r
    a = m*x + n; z = mp.expjpi(a); zt = mp.expjpi(a/x)
    He = (Hser(z, q, q4) + Hser(-z, q, q4))/2; Ho = (Hser(z, q, q4) - Hser(-z, q, q4))/2
    return He*Hser(-zt*p, p*p, r) + Ho*Hser(zt*p, p*p, r)
def Irel(m, n, x):           # I(m b + n/b)/I(0) = e^{-pi i a^2/(2x)} D(a/b)/D(0)
    a = m*x + n
    return mp.expjpi(-a*a/(2*x))*Dser(m, n, x)/Dser(0, 0, x)
def poch_inf(a, Q):
    r = mp.mpc(1); t = a
    while abs(t) > mp.mpf(10)**(-45): r *= 1 - t; t *= Q
    return r
pts = [mp.mpc("0.3", "0.2"), mp.mpc("-0.41", "0.35"), mp.mpc("1.7", "0.5"), mp.mpc("0.02", "0.9")]
w3 = w4 = 0
for x in pts:
    w = -1/(4*x); sg = 4*x; q = e(x); r = e(w)
    g, h = v(w); g2, h2 = v(w + mp.mpf(1)/2)
    B = h*g2 + e(-mp.mpf(1)/10)*g*h2; P0 = poch_inf(q, q*q)*poch_inf(-r*r, r*r)
    k = [e(sg/60 - 11*w/60 - mp.mpf(11)/120)*c5*s2*e(mp.mpf(1)/10), e(sg/60 + w/60 + mp.mpf(1)/120)*c5*s1,
         e(sg/240 - 11*w/60 + mp.mpf(1)/120)*c5*s1, e(sg/240 + w/60 + mp.mpf(1)/120)*c5*s2]
    for (m, n), kk in zip(((0, 0), (0, 1), (1, 0), (1, 1)), k):
        w3 = max(w3, abs(Dser(m, n, x)*P0/(kk*B) - 1))
    pr = [e(-3/(10*x))/PHI, e(-3*x/10)/PHI, -e(-3*(x + 1/x)/10)]
    for (m, n), p_ in zip(((0, 1), (1, 0), (1, 1)), pr): w4 = max(w4, abs(Irel(m, n, x)/p_ - 1))
ok(w3 < mp.mpf(10)**(-28), "3. Lemma P352: D(0), D(1/b), D(b), D(b + 1/b) are the stated multiples of B/((q;q^2)(-r^2;r^2)), four points x (max rel err %s)" % mp.nstr(w3, 2))
ok(w4 < mp.mpf(10)**(-28), "4. Theorem 289 from the series: I(1/b) = e^{-3 pi i/(5x)} I(0)/phi, I(b) = e^{-3 pi i x/5} I(0)/phi, I(b + 1/b) = -e^{-3 pi i (x + 1/x)/5} I(0), four points x (max rel err %s)" % mp.nstr(w4, 2))

# ---------------------------------------------------------------- 6. the lattice
def lam(m, n, x):
    """I(m b + n/b)/I(0) from Theorem 289 and the two recurrences (B1) of v12"""
    q = e(x); qh = mp.expjpi(x); pinv = mp.expjpi(1/x); 
    f = e(-3*x/10); ft = e(-3/(10*x))
    # rows n = 0, 1 in m by  X_{m+2} = q^{-1/2} (q^{-1/2-m} X_m - X_{m+1}),  X_{m} = q^{m+1/2} (X_{m+1} + q^{1/2} X_{m+2})
    def row_m(x0, x1, M):
        d = {0: x0, 1: x1}
        for mm in range(0, abs(M) + 2): d[mm + 2] = (d[mm]/(qh*q**mm) - d[mm + 1])/qh
        for mm in range(-1, -abs(M) - 3, -1): d[mm] = qh*q**mm*(d[mm + 1] + qh*d[mm + 2])
        return d
    r0 = row_m(mp.mpc(1), f/PHI, m); r1 = row_m(ft/PHI, -f*ft, m)
    # column m in n by (B1), first form, at u = m b + n/b:  Y_n = p^{-1-2n} e^{2 pi i m} (Y_{n+1} + p^{-1} Y_{n+2})
    y = {0: r0[m], 1: r1[m]}
    for nn in range(0, abs(n) + 2): y[nn + 2] = (y[nn]/pinv**(1 + 2*nn) - y[nn + 1])/pinv
    for nn in range(-1, -abs(n) - 3, -1): y[nn] = pinv**(1 + 2*nn)*(y[nn + 1] + pinv*y[nn + 2])
    return y[n]
x = mp.mpc("0.3", "0.2"); w6 = 0
for m in range(-3, 4):
    for n in range(-3, 4):
        w6 = max(w6, abs(lam(m, n, x)/Irel(m, n, x) - 1))
ok(w6 < mp.mpf(10)**(-22), "6. Theorem 290: lambda_{m,n} from the recurrences = I(m b + n/b)/I(0) from the series, |m|, |n| <= 3 at x = 0.3 + 0.2i (max rel err %s)" % mp.nstr(w6, 2))

# ---------------------------------------------------------------- 7. the coefficient c_X(k/X) at q = e^{2 pi i/X}
def ctab(X):
    x = mp.mpf(1)/X; q = e(x); qh = mp.expjpi(x); f = e(-3*x/10); ft = e(-mp.mpf(3)*X/10)
    j = [mp.mpc(1), f/PHI]; l = [ft/PHI, -f*ft]
    for mm in range(0, X):
        j.append((j[mm]/(qh*q**mm) - j[mm + 1])/qh); l.append((l[mm]/(qh*q**mm) - l[mm + 1])/qh)
    return [(PHI*j[k] - l[k], abs(PHI*j[k]) + abs(l[k])) for k in range(X)]
zeros = []; small = (9, None)
for X in range(1, 76, 2):
    for k, (cv, sc) in enumerate(ctab(X)):
        nrm = abs(cv)/sc
        if nrm < mp.mpf(10)**(-20): zeros.append((X, k))
        elif nrm < small[0]: small = (nrm, (X, k))
print("   zeros of c_X(k/X), odd X <= 75, 0 <= k < X: %s" % zeros)
print("   smallest nonzero normalised value |c|/(phi |j_k| + |l_k|): %s at (X, k) = %s" % (mp.nstr(small[0], 4), small[1]))
ok(zeros == [(X, 1) for X in range(5, 76, 10)], "7a. Corollary 123: among a = k/X the coefficient c_X vanishes exactly at k = 1, 5 | X (odd X <= 75)")

# ---------------------------------------------------------------- 5, 7b. quadrature at x = 1/X
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v254"))
import warnings; warnings.filterwarnings("ignore")
from faddeev import logI, saddles
w5 = 0.0; PI = math.pi; ph = (1 + 5**0.5)/2
for X in (5, 7, 9, 15, 25):
    l00 = logI(0.0, X); a = 1.0/X; w0, w1, wp = saddles(a)
    l10 = logI(a, X, w1); l11 = logI(a + 1, X, wp)
    d = [abs(cmath.exp(l10 - l00)/(cmath.exp(-3j*PI/(5*X))/ph) - 1), abs(cmath.exp(l11 - l00)/(-cmath.exp(-3j*PI*(X + 1.0/X)/5)) - 1),
         abs(cmath.exp(l00)/(cmath.exp(-1j*PI/4 - 1j*PI*(X + 1.0/X)/30)/(2*math.sin(PI/5))) - 1)]
    w5 = max(w5, max(d)); print("     X = %2d: rel err of I(b)/I(0), I(b + 1/b)/I(0), I(0): %.1e %.1e %.1e" % (X, d[0], d[1], d[2]), flush=True)
ok(w5 < 1e-9, "5, 9b. Theorem 289 (0), (2), (3) at x = 1/X by quadrature, X = 5, 7, 9, 15, 25 (max rel err %.1e)" % w5)
w7 = 0.0
for X, k in ((7, 2), (7, 3), (9, 2), (9, 4), (15, 2), (15, 3)):
    a = k/X; w0, w1, wp = saddles(a); l00 = logI(0.0, X)
    zX = 1.0; lm = logI(a - 1, X, w0); l0 = logI(a, X, w1)
    cq = (-cmath.exp(lm - l00) + cmath.exp(l0 - l00)/ph)          # c_X(k/X)/I(0), first form (Y_+ = phi, z^X = 1)
    cv, sc = ctab(X)[k]; d = abs(complex(cv) - cq)/abs(cq); w7 = max(w7, d)
    print("     X = %2d, k = %d: c_X(k/X)/I(0) = %.8f%+.8fi (recurrence), rel distance to quadrature %.1e" % (X, k, complex(cv).real, complex(cv).imag, d), flush=True)
ok(w7 < 1e-7, "7b. c_X(k/X)/I(0) from the recurrence against quadrature, six cases (max rel err %.1e)" % w7)
# ---------------------------------------------------------------- 8, 9. Ramanujan's identity, the eta quotient, I(0)
lhs = [x_ + y_ for x_, y_ in zip(mul(G1, Hm), mul(Gm, H1))]
rhs = [2*x_ for x_ in mul(mq2, mq2)]          # 2/(q^2;q^4)^2 = 2 (-q^2;q^2)^2
w8 = 0; w9 = 0
for x in pts:
    q = e(x); p = e(-1/(2*x))
    w8 = max(w8, abs(poch_inf(q, q*q)*poch_inf(p, p*p)/(mp.sqrt(2)*e(x/24)*e(-1/(48*x))) - 1))
    cc = e(-mp.mpf(1)/8)/mp.sqrt(2)*e(-x/24)*e(-1/(24*x))      # c of v12, with q~ = e^{-2 pi i/x}
    I0 = cc*Dser(0, 0, x)
    w9 = max(w9, abs(I0/(e(-mp.mpf(1)/8)*e(-(x + 1/x)/60)/(2*s1)) - 1))
ok(lhs == rhs and w8 < mp.mpf(10)**(-28), "8. G(q)H(-q) + G(-q)H(q) = 2/(q^2;q^4)^2 exactly to order %d; (q;q^2)(p;p^2) = sqrt2 q^{1/24} p^{1/24} (max rel err %s)" % (N, mp.nstr(w8, 2)))
ok(w9 < mp.mpf(10)**(-28), "9a. Theorem 289 (0): c D(0) = e^{-pi i/4} e^{-pi i (x + 1/x)/30}/(2 sin(pi/5)) from the series, four points x (max rel err %s)" % mp.nstr(w9, 2))
# ---------------------------------------------------------------- 10. the fifth-order functions, J eliminated
def fifth(q):
    """psi_0, psi_1, f_0, f_1, phi_0, phi_1, F_0, F_1 at q (Ramanujan's fifth-order mock theta functions)"""
    tol = mp.mpf(10)**(-40)
    psi0 = psi1 = f0 = f1 = ph0 = ph1 = F0 = F1 = mp.mpc(0)
    a = mp.mpc(1); b_ = mp.mpc(1); d = mp.mpc(1)     # (-q;q)_n, (-q;q^2)_n, (q;q^2)_n
    n = 0
    while True:
        t = q**(n*(n + 1)//2)
        psi1 += t*a; psi0 += q**((n + 1)*(n + 2)//2)*a
        f0 += q**(n*n)/a; f1 += q**(n*n + n)/a
        ph0 += q**(n*n)*b_; ph1 += q**((n + 1)**2)*b_
        F0 += q**(2*n*n)/d; F1 += q**(2*n*n + 2*n)/(d*(1 - q**(2*n + 1)))
        if n > 10 and abs(t)*abs(a) < tol and abs(q)**(n*n)*abs(b_) < tol: break
        n += 1; a *= 1 + q**n; b_ *= 1 + q**(2*n - 1); d *= 1 - q**(2*n - 1)
    return psi0, psi1, f0, f1, ph0, ph1, F0, F1
w10 = 0
for x in (mp.mpc("0.3", "0.2"), mp.mpc("-0.2", "0.4"), mp.mpc("0.6", "0.3")):
    q = e(x); p = e(-1/(2*x)); bb = mp.sqrt(x)
    P = poch_inf(-q, q)/(bb*e(x/8)*poch_inf(p, p*p))
    I0 = e(-mp.mpf(1)/8)*e(-(x + 1/x)/60)/(2*s1); Ib = e(-3*x/10)*I0/PHI
    psi0, psi1, f0, f1 = fifth(q)[:4]
    ph0, ph1 = fifth(-p)[4:6]; F0, F1 = fifth(p)[6:8]
    E2 = e(1/(5*x)); E3 = e(-3/(10*x))
    lhs1 = psi1 + f1/2; rhs1 = 1j*P*I0*(ph0 - 1 + F0 + (E2*ph1 - E3*F1)/PHI)
    lhs2 = mp.expjpi(x)*psi0/q + mp.expjpi(-x)*f0/2; rhs2 = 1j*P*Ib*(ph0 - 1 + F0 - PHI*(E2*ph1 - E3*F1))
    w10 = max(w10, abs(lhs1/rhs1 - 1), abs(lhs2/rhs2 - 1))
ok(w10 < mp.mpf(10)**(-26), "10. Corollary 123 with J eliminated: psi_1 + f_1/2 and e^{pi i x} psi_0/q + e^{-pi i x} f_0/2, three points x (max rel err %s)" % mp.nstr(w10, 2))
print("%d of %d checks passed in %.0f s" % (N_OK, N_ALL, time.time() - T0))
