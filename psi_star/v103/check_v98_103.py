"""Independent spot check of addenda v98-v103 (Claude Opus, 2 Dec 2026). Own code from the text; nothing from expansions.py,
family.py, search.py, chain.py, contour.py, quadrant.py, split.py, appell.py, tilt_positive.py.
A. v98 Theorem 106 at zeta = 1 and -1: P1(zeta e^-s) from the cone sums at small s against the formal series of -G(-1; zeta^-1 e^s)
   truncated at s^K: the difference must fall like s^(K+1) as K grows.
B. v98 Corollary 5: (a) D1+(-k), D2+(-k) from the formal series (exact rationals); (b) N L_{k+1}(k+1) for k = 2, 3 from the series
   coefficients summed directly (both halves), against the right side.
C. v99 Theorem 108 for k = 2: the six K0-series of Lemma P79 (iii) from my own lattice enumeration, U(-1/tau) = W_2 U(tau) at two tau
   (30 digits), W_2^2 = 1; control with the weights 1/2 on the boundary replaced by 1.
D. v101 Observation M11 for k = 2, F1, l = 1, 2: R from the lattice values u_j = G^(-Q^j) of Theorem 94 (b) of v92, against
   T = -Q^{Q(a)} N_a^- from the cone, exactly to Q^150 (modulo a 31-bit prime). Observation M12 exactly to q^400.
E. v102: Kronecker's identity at x = y (two points); Theorem 110, u_j as the contour integral, against the double sums, j = 0, -1, 2.
Not checked: Theorem 109, Corollary 6 (roots of unity for k >= 2), v100's negative searches, v103's M14 (the split), the proofs."""
from mpmath import mp, mpf, mpc, exp, pi, nstr, expj, sqrt, cos, besselk, taylor, factorial, matrix, quad, identify
from fractions import Fraction
import time
mp.dps = 30; t0 = time.time()
def lagr_coeffs(ts, ys, K):                   # first K Taylor coefficients of the interpolating polynomial at 0
    from mpmath import lu_solve
    n = len(ts); A = matrix(n, n); y = matrix(n, 1)
    for i in range(n):
        for j in range(n): A[i, j] = ts[i]**j
        y[i] = ys[i]
    c = lu_solve(A, y); return [c[k] for k in range(K)]
# ---------- series helpers
def cone_int(alpha, beta, p, pp, E):           # 2 x Q^{Q(a)} N_a^-: weights 2 inside |X| < |Y|, 1 on |X| = |Y|; exponent -[n(alpha+pn) - nu(beta+pp nu)]/2
    S = [0]*(E + 1); R = int((8*pp*E)**0.5) + 40
    for n in range(-R//(2*p) - 3, R//(2*p) + 4):
        X = abs(2*p*n + alpha)
        for nu in range(-R//(2*pp) - 3, R//(2*pp) + 4):
            Y = abs(2*pp*nu + beta)
            if X > Y: continue
            e2 = -(n*(alpha + p*n) - nu*(beta + pp*nu))
            assert e2 % 2 == 0
            e = e2//2
            if 0 <= e <= E: S[e] += (2 if X < Y else 1)*(-1)**((n + nu) % 2)
    return S
def evalser(c, z, scale=1):
    s = mpc(0); zk = mpc(1)
    for k, ck in enumerate(c):
        if ck: s += ck*zk
        zk *= z
        if k > 50 and abs(zk) < mpf(10)**-34: break
    return s/scale
# ---------- A
print('A. Theorem 106 (v98): P1(zeta e^-s) against the formal -G(-1; zeta^-1 e^s) to s^K', flush=True)
E = 30000
P1x2 = cone_int(3, 1, 5, 3, E)
for zeta, smax, nn in [(1, mpf('0.025'), 14), (-1, mpf('0.0063'), 26)]:
    import mpmath
    form = lambda s: -sum((-1)**n*(zeta*exp(s))**(n*(n + 1)//2)*mpmath.qp(zeta*exp(s), zeta*exp(s), n) for n in range(nn))
    fc = taylor(form, 0, 8)
    ts = [smax*(1 + mpf(j)/4)/2 for j in range(5)]
    vals = [evalser(P1x2, zeta*exp(-s), 2) for s in ts]
    r = lambda K: max(abs(v - sum(fc[k]*t**k for k in range(K + 1))) for t, v in zip(ts, vals))
    print(f'   zeta = {zeta:+d}: formal coefficients {[nstr(c, 8) for c in fc[:5]]} ...;  max over s in [{nstr(smax/2, 3)}, {nstr(smax, 3)}] of |P1 - formal to s^K|:',
          ', '.join(f'K={K}: {nstr(r(K), 3)}' for K in (0, 2, 4, 6, 8)), f'({time.time() - t0:.0f} s)', flush=True)
# ---------- B
print('B. Corollary 5 (v98)', flush=True)
mp.dps = 50
def G(z, q, nmax=30): return sum(z**n*q**(n*(n + 1)//2)*__import__('mpmath').qp(q, q, n) for n in range(nmax))
D1 = taylor(lambda t: exp(-11*t/60)*G(-1, exp(-t)), 0, 4); D2 = taylor(lambda t: exp(-59*t/60)*G(-exp(-t), exp(-t)), 0, 4)
D1p = [D1[k]*factorial(k)*(-1)**k for k in range(5)]; D2p = [D2[k]*factorial(k)*(-1)**k for k in range(5)]
print('   D1+(-k):', [str(Fraction(str(nstr(v*60**k, 40))).limit_denominator(10)/60**k) for k, v in enumerate(D1p)])
print('   D2+(-k):', [str(Fraction(str(nstr(v*60**k, 40))).limit_denominator(10)/60**k) for k, v in enumerate(D2p)])
mp.dps = 30
Eb = 30000
def gser(shift, E):
    S = [0]*(E + 1); poch = [1] + [0]*E; n = 0
    while n*shift + n*(n + 1)//2 <= E:
        e = n*shift + n*(n + 1)//2
        for t in range(E + 1 - e):
            if poch[t]: S[e + t] += (-1)**n*poch[t]
        n += 1
        for k in range(E, n - 1, -1): poch[k] -= poch[k - n]
    return S
G1s, G3s = gser(0, Eb), gser(1, Eb)
P3x2 = cone_int(1, 1, 5, 3, Eb)
s1, s2 = mp.sin(pi/5), mp.sin(2*pi/5); Nm = (2/sqrt(5))*matrix([[-s2, s1], [s1, s2]])
for k in (2, 3):
    s = k + 1; eps = s % 2                    # L_eps(s) = D+ + (-1)^eps D-
    Dp1 = sum(mpf(c)*(m + mpf(11)/60)**-s for m, c in enumerate(G1s) if c)
    Dp2 = sum(mpf(c)*(m + mpf(59)/60)**-s for m, c in enumerate(G3s) if c)
    Dm1 = sum(mpf(c)/2*(m - mpf(11)/60)**-s for m, c in enumerate(P1x2[:Eb + 1]) if c and m >= 1)
    Dm2 = sum(mpf(c)/2*(m + mpf(1)/60)**-s for m, c in enumerate(P3x2) if c)
    L = matrix([Dp1 + (-1)**eps*Dm1, Dp2 + (-1)**eps*Dm2])
    rhs = (-1)**(k + 1)*(2*pi)**(2*k + 2)/(2*factorial(k)**2)*matrix([D1p[k], D2p[k]])
    print(f'   (b) k = {k}: N L_{eps}({s}) = {[nstr(v, 10) for v in Nm*L]}, right side {[nstr(v, 10) for v in rhs]}, |diff| = {nstr(mp.norm(Nm*L - rhs), 3)} (series to q^{Eb}; tail ~ {Eb}^-{s - mpf(1)/2})', flush=True)
# ---------- C
print('C. Theorem 108 (v99), k = 2', flush=True)
p, pp = 7, 5
comps = [(al, be) for al in (1, 3, 5) for be in (1, 3)]
def lattice(al, be, half=True, Mmax=40):
    pts = []                                   # (Q(r), weight*sign)
    for n in range(-30, 31):
        r1 = n + mpf(al)/(2*p); X = 2*p*n + al
        for nu in range(-40, 41):
            r2 = nu + mpf(be)/(2*pp); Y = 2*pp*nu + be
            Qr = (p*r1**2 - pp*r2**2)/2
            if abs(Qr) > Mmax: continue
            if pp*abs(X) > p*abs(Y): w = 1
            elif abs(X) < abs(Y): w = 1
            elif abs(X) == abs(Y): w = mpf(1)/2 if half else 1
            else: w = 0
            if w: pts.append((Qr, w*(-1)**((n + nu) % 2)))
    return pts
def Uvec(tau, half=True):
    u, v = tau.real, tau.imag
    return matrix([sqrt(v)*sum(c*besselk(0, 2*pi*abs(Qr)*v)*expj(2*pi*Qr*u) for Qr, c in lattice(al, be, half)) for al, be in comps])
W = matrix(6, 6)
for i, (al, be) in enumerate(comps):
    for j, (al2, be2) in enumerate(comps):
        W[i, j] = 4/sqrt(p*pp)*cos(pi*al*al2/(2*p))*cos(pi*be*be2/(2*pp))
print('   |W^2 - 1| =', nstr(mp.norm(W*W - mp.eye(6)), 3))
for tau in [mpc('0.2', '1.15'), mpc('-0.35', '0.9')]:
    a, b = Uvec(-1/tau), W*Uvec(tau)
    ac, bc = Uvec(-1/tau, False), W*Uvec(tau, False)
    print(f'   tau = {nstr(tau, 3)}: |U(-1/tau) - W U(tau)| = {nstr(mp.norm(a - b), 3)} (|U| = {nstr(mp.norm(b), 3)}); control, boundary weight 1: {nstr(mp.norm(ac - bc), 3)}  ({time.time() - t0:.0f} s)', flush=True)
# ---------- D
print('D. Observation M11 (v101), k = 2, F1; Observation M12', flush=True)
import numpy as np
PR = 2147483629                                # exact identities checked modulo this prime (the coefficients exceed 64 bits)
N = 150; NN = N + 300; MARG = 1100; NT = NN + MARG   # offset arrays truncated at Q^NN; NN - N covers the negative shifts Q^{j(j+1)/2 - mj} >= Q^{-m^2/2}
inv_poch = [np.zeros(NT + 1, dtype=np.int64)]; inv_poch[0][0] = 1
for n in range(1, NT + 3):
    pq = inv_poch[-1].copy()
    if n <= NT:
        for kk in range(n, NT + 1): pq[kk] = (pq[kk] + pq[kk - n]) % PR
    inv_poch.append(pq)
qinf = np.zeros(NT + 1, dtype=np.int64); qinf[0] = 1
for i in range(1, NT + 1): qinf[i:] = (qinf[i:] - qinf[:NT + 1 - i]) % PR
def addsh(S, ex, arr, w):                      # S[MARG + ex + t] += w*arr[t] for ex + t <= N
    L = NN - ex + 1
    if L <= 0: return
    assert ex >= -MARG, ex
    S[MARG + ex: MARG + ex + L] = (S[MARG + ex: MARG + ex + L] + w*arr[:L]) % PR
def mul(A, B):                                 # product of two offset arrays, truncated
    C = np.zeros(NT + 1, dtype=object)
    ia = np.nonzero(A)[0]
    Bo = B.astype(object)
    for i in ia:
        ex = i - MARG
        L = NN - ex + MARG + 1                  # indices j of B with (i - MARG) + (j - MARG) <= N
        L = min(L, NT + 1)
        if L <= 0: continue
        lo = max(0, MARG - i)                  # result index i + j - MARG >= 0
        if lo >= L: continue
        C[i + lo - MARG: i + L - MARG] += int(A[i])*Bo[lo:L]
    return np.array([int(x) % PR for x in C], dtype=np.int64)
def u2(k):                                     # 2 G^(-Q^k) mod PR, Theorem 94 (b) of v92
    S = np.zeros(NT + 1, dtype=np.int64)
    if k >= 0:
        for a in range(1, NT + 2):
            for b in range(max(1 - a, min(a, a + 1 - 2*k)), NT + 2):
                ex = k*(a - 1) + a*b
                if ex > NN: break
                w = (b >= a) + (b >= a + 1 - 2*k)
                if w: addsh(S, ex, inv_poch[a + b - 1], w)
    else:
        for a in range(1, NT + 2):
            if k*(a - 1) + a*a > NN: break
            for b in range(a, NT + 2):
                ex = k*(a - 1) + a*b
                if ex > NN: break
                addsh(S, ex, inv_poch[a + b - 1], 2)
        for a in range(k, NT + 2):
            for b in range(a, a - 2*k + 1):
                if a + b - 1 < 0: continue
                ex = k*(a - 1) + a*b
                if ex <= NN: addsh(S, ex, inv_poch[a + b - 1], -1)
    q = np.zeros(NT + 1, dtype=np.int64); q[MARG] = 1
    qq = np.zeros(NT + 1, dtype=np.int64); qq[MARG:] = qinf[:NN + 1]
    return mul(S, qq)
def qbinom(A, B):
    if B < 0 or B > A: return []
    num = [1]
    for i in range(B):
        new = [0]*(len(num) + A - i)
        for k, v in enumerate(num): new[k] += v; new[k + A - i] -= v
        num = new
    for i in range(1, B + 1):
        for k in range(i, len(num)): num[k] += num[k - i]
    while num and num[-1] == 0: num.pop()
    return num
U = {}
def val(A):
    nz = np.nonzero(A)[0]; return (nz[0] - MARG) if len(nz) else 10**9
for l in (1, 2):
    chi = l - 1; R = np.zeros(NT + 1, dtype=np.int64); m = 0; over = 0
    while over < 3:
        c = 2*m + chi
        inner = np.zeros(NT + 1, dtype=np.int64)
        for j in range(c + 1):
            if (j - c) not in U: U[j - c] = u2(j - c)
            sh = j*(j + 1)//2 - m*j
            coef = np.zeros(NT + 1, dtype=np.int64)
            for ex, v in enumerate(qbinom(c, j)):
                if v and -MARG <= ex + sh <= NN: coef[MARG + ex + sh] = ((-1)**j*v) % PR
            inner = (inner + mul(coef, U[j - c])) % PR
        e0 = m*m + (chi - 1)*m
        pref = np.zeros(NT + 1, dtype=np.int64)
        if e0 <= NN: pref[MARG + e0:] = inv_poch[c][:NT + 1 - MARG - e0] if e0 >= 0 else 0
        term = mul(pref, inner)
        over = over + 1 if val(term) > N and val(inner) + e0 > N else 0
        R = (R + term) % PR
        m += 1
    T2 = cone_int(5, 5 - 2*l, 7, 5, N)
    ok = all(int(R[MARG + e]) == (-T2[e]) % PR for e in range(N + 1)) and not np.any(R[:MARG])
    print(f'   l = {l}: R (= 2x, from u_j) against -2 Q^Q(a) N^- (cone), modulo {PR}, to Q^{N}: {ok} (m up to {m - 1}, u_j down to j = {min(U)}); T starts {[mpf(-x)/2 for x in T2[:8]]}  ({time.time() - t0:.0f} s)', flush=True)
Ns = 400                                      # M12: sigma*(q) = -2 sum_{n>=0} q^{n+1}(q^2;q^2)_n = -2 (q)_inf sum_{c,d>=1} q^{c(2d-1)}/(q)_{c+d-1}
lhs = [0]*(Ns + 1); poch = [1] + [0]*Ns
for n in range(0, Ns):
    for t in range(Ns - n):
        if poch[t]: lhs[t + n + 1] -= 2*poch[t]
    for k in range(Ns, 2*(n + 1) - 1, -1): poch[k] -= poch[k - 2*(n + 1)]
ip = [[1] + [0]*Ns]
for n in range(1, Ns + 2):
    pq = ip[-1][:]
    for kk in range(n, Ns + 1): pq[kk] += pq[kk - n]
    ip.append(pq)
S = [0]*(Ns + 1)
for c in range(1, Ns + 1):
    for d in range(1, Ns + 1):
        ex = c*(2*d - 1)
        if ex > Ns: break
        for t in range(Ns + 1 - ex): S[ex + t] += ip[c + d - 1][t]
qi = [1] + [0]*Ns
for i in range(1, Ns + 1):
    for kk in range(Ns, i - 1, -1): qi[kk] -= qi[kk - i]
rhs = [0]*(Ns + 1)
for i, x in enumerate(qi):
    if x:
        for j in range(Ns + 1 - i): rhs[i + j] -= 2*x*S[j]
print(f'   M12: sigma*(q) = -2 (q)_inf sum q^(c(2d-1))/(q)_(c+d-1) exactly to q^{Ns}:', lhs == rhs, ' (sigma* starts', lhs[:8], ')', flush=True)
# ---------- E
print('E. v102: Kronecker; Theorem 110', flush=True)
Qn = mpc('0.25', '0.15')
def qpinf(x):
    r = mpc(1)
    for i in range(300): r *= 1 - x*Qn**i
    return r
th = lambda x: qpinf(x)*qpinf(Qn/x)
Qi = qpinf(Qn)
for x in [mpc('0.5', '0.3'), mpc('-0.3', '0.6')]:
    lhs = sum(Qn**(a*b)*x**(a + b) for a in range(0, 200) for b in range(0, 200) if abs(Qn)**(a*b)*abs(x)**(a + b) > mpf(10)**-34) \
        - sum(Qn**(a*b)*x**(-a - b) for a in range(1, 200) for b in range(1, 200) if abs(Qn)**(a*b)*abs(x)**(-a - b) > mpf(10)**-34)
    print(f'   Kronecker at x = y = {nstr(x, 3)}: {nstr(abs(lhs - Qi**2*th(x*x)/th(x)**2), 3)}')
def u_num(k):                                  # G^(-Q^k) from Theorem 94 (b), numerically
    P = [mpc(1)]
    for n in range(1, 400): P.append(P[-1]*(1 - Qn**n))
    tot = mpc(0)
    if k >= 0:
        for a in range(1, 120):
            for b in range(max(1 - a, min(a, a + 1 - 2*k)), 200):
                term = Qn**(k*(a - 1) + a*b)
                if abs(term) < mpf(10)**-34 and b > a: break
                w = (b >= a) + (b >= a + 1 - 2*k)
                if w: tot += w*term/P[a + b - 1]
    else:
        for a in range(1, 120):
            for b in range(a, 200):
                term = Qn**(k*(a - 1) + a*b)
                if abs(term) < mpf(10)**-34: break
                tot += 2*term/P[a + b - 1]
        for a in range(k, 120):
            for b in range(a, a - 2*k + 1):
                if a + b - 1 < 0: continue
                tot -= Qn**(k*(a - 1) + a*b)/P[a + b - 1]
    return Qi*tot/2
r = mpf('0.6')
for j in (0, -1, 2):
    Phi = lambda t: -Qn**(-j)*Qi**3*t**j*th(t*t)/(2*th(t)**2*qpinf(t))
    I = quad(lambda ph: Phi(r*expj(ph))*1j*r*expj(ph), [0, pi/2, pi, 3*pi/2, 2*pi])/(2j*pi)
    print(f'   u_{j}: contour integral against the double sums: {nstr(abs(I - u_num(j)), 3)} (|u| = {nstr(abs(I), 3)})  ({time.time() - t0:.0f} s)', flush=True)
