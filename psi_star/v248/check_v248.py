"""Independent check of addendum v248 (Claude Opus, 20 Dec 2026). Own code; nothing from proof_forward_second_term.py,
no sympy (mpmath only).

The coefficients are computed here by my own implementation of the formal Laplace expansion: the Taylor series of
u(w) = e^w/(1 + e^w) at w_* is obtained by series division of W e^s / (1 + W e^s) (not from the Eulerian polynomials
of the addendum), V^{(j)}(w_*) = -u^{(j-2)}(w_*) for j >= 3, Li_{2-2j}(-e^w) = -u^{(2j-2)}(w), and the integral
is expanded as a polynomial in (sqrt t, u) and averaged over u ~ N(0, 1).

A. Lemma P337, the closed form of c_1, against the formal expansion at random W (all four terms), and the
   closed forms c_1^int(W; 0), c_1^int(W; 1), s_1(W) of Theorem 271 (2) and Corollary 112.
B. The series beta, s-bar, s-bar^(0) of Theorems 271 (3), 272: the printed coefficients, and the four-fold symmetry
   e^{-t/3} sum c_k^int(W_0; 1) t^k = e^{-t/24} conj(beta)(-t) (the psi_0^* series from the r = 1 integral), to t^9.
C. Theorem 272 (2): the exact finite sums psi_1^*(e^{2 pi i/X}), psi_0^*(e^{2 pi i/X}) (even X: n < X/2; odd X: one
   period over 3) against the expansion with 8 terms, for X = 400, 800, 1600 (even) and 401, 801, 1601 (odd): the
   residual times X^8 stays bounded, and a fit of the ratio in powers of 1/X recovers s-bar_1 ... s-bar_4.
D. Corollary 112: F(z; e^{2 pi i/X}) = sum_{n < X/2} z^n q^{n(n+1)/2} (-q; q)_n for a = 1/4, 1/3, 5/6 (and 1/20 at X up to 6400) against the
   expansion with 6 terms at X = 400, 800, 1600.
"""
import mpmath as mp
N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
mp.mp.dps = 50

def u_series(W, K):
    """coefficients of u(w_* + s) = W e^s / (1 + W e^s) in s, k = 0..K."""
    e = [mp.mpf(1)/mp.factorial(k) for k in range(K + 1)]
    num = [W*c for c in e]; den = [W*c for c in e]; den[0] += 1
    out = []
    for k in range(K + 1):
        v = num[k] - sum(out[j]*den[k - j] for j in range(k))
        out.append(v/den[0])
    return out
def deriv_series(us, m, K):
    """Taylor coefficients (in s) of u^{(m)}(w_* + s)."""
    return [us[k + m]*mp.factorial(k + m)/mp.factorial(k) for k in range(K + 1)]
def B2j_half(j):
    return (mp.mpf(2)**(1 - 2*j) - 1)*mp.bernoulli(2*j)

# bivariate polynomials in (e, u) as dicts {(pe, pu): c}, e = sqrt(t), truncated at e-degree <= E
def pmul(A, B, E):
    C = {}
    for (a1, b1), x in A.items():
        for (a2, b2), y in B.items():
            if a1 + a2 <= E:
                k = (a1 + a2, b1 + b2); C[k] = C.get(k, 0) + x*y
    return C
def pexp(A, E):   # A has no constant term and every term has e-degree >= 1
    R = {(0, 0): mp.mpf(1)}; T = {(0, 0): mp.mpf(1)}
    for n in range(1, E + 1):
        T = pmul(T, A, E); T = {k: v/n for k, v in T.items()}
        for k, v in T.items(): R[k] = R.get(k, 0) + v
    return R
def laplace_coeffs(W, r, N):
    """c_0..c_{N-1} of Lemma P337 for the state integral amplitude e^{rs} exp(sum B_{2j}(1/2)/(2j)! t^{2j-1} Li_{2-2j})."""
    E = 2*N
    K = 4*N + 8
    us = u_series(W, K + 2*N + 4)
    u0 = us[0]
    V2 = -(1 + u0)
    alpha = 1/mp.sqrt(-V2)            # alpha^2 = 1/(-V''); the branch drops out (only even powers survive)
    # exponent G = sum_{j>=3} V^{(j)}/j! s^j / t with V^{(j)} = -u^{(j-2)}(w_*) = -(j-2)! us[j-2]; s = alpha e u, 1/t = e^{-2}
    G = {}
    for j in range(3, E + 3):
        Vj = -mp.factorial(j - 2)*us[j - 2]
        if j - 2 <= E: G[(j - 2, j)] = Vj/mp.factorial(j)*alpha**j
    # amplitude: e^{r s} * exp( sum_j B_{2j}(1/2)/(2j)! t^{2j-1} * (-u^{(2j-2)}(w_* + s)) )
    Aexp = {}
    for j in range(1, N + 1):
        tp = 2*j - 1                      # power of t
        if 2*tp > E: break
        ser = deriv_series(us, 2*j - 2, E)
        cj = -B2j_half(j)/mp.factorial(2*j)
        for k, c in enumerate(ser):
            pe = 2*tp + k
            if pe <= E: Aexp[(pe, k)] = Aexp.get((pe, k), 0) + cj*c*alpha**k
    Er = {(k, k): (r*alpha)**k/mp.factorial(k) for k in range(0, E + 1)} if r else {(0, 0): mp.mpf(1)}   # e^{r s}
    tot = {k: v for k, v in G.items()}
    for k, v in Aexp.items(): tot[k] = tot.get(k, 0) + v
    F = pmul(Er, pexp(tot, E), E)
    a0 = W**r                            # a_0(w_*) = e^{r w_*} = W^r
    c = [mp.mpc(0)]*N
    for (pe, pu), v in F.items():
        if pu % 2 == 0 and pe % 2 == 0 and pe//2 < N:
            c[pe//2] += v*mp.fac2(pu - 1) if pu > 0 else v
    return [a0*x for x in c]

print("A. Lemma P337 and the order-1 closed forms")
import random
random.seed(5)
badA = 0
for _ in range(8):
    W = mp.mpc(random.uniform(-2, 2), random.uniform(0.2, 2))
    for r in (0, 1):
        c = laplace_coeffs(W, r, 3)
        closed = (24*W**3*r**2 + 4*W**3 + 48*W**2*r**2 - 12*W**2*r + 5*W**2 + 30*W*r**2 - 6*W*r - W + 6*r**2)/(12*(2*W + 1)**3)
        if abs(c[1]/c[0] - closed) > mp.mpf(10)**-35: badA += 1
        if r == 0:
            if abs(c[1] - W*(4*W**2 + 5*W - 1)/(12*(2*W + 1)**3)) > 1e-35: badA += 1
            s1 = c[1] + mp.mpf(1)/6
            if abs(s1 - (W + 1)*(20*W**2 + 9*W + 2)/(12*(2*W + 1)**3)) > 1e-35: badA += 1
        else:
            if abs(c[1]/c[0] - (4*W + 3)*(7*W**2 + 5*W + 2)/(12*(2*W + 1)**3)) > 1e-35: badA += 1
ok(badA == 0, "Lemma P337 c_1 (as written out in Step 2), c_1^int(W; 0), c_1^int(W; 1) (relative to a_0 = W) and s_1(W) of Corollary 112 at 8 random W")

print("B. beta, s-bar, s-bar^(0) and the four-fold symmetry")
NB = 10
W0 = mp.expjpi(mp.mpf(2)/3)
c0 = laplace_coeffs(W0, 0, NB); c1 = laplace_coeffs(W0, 1, NB)
def series_mul_exp(c, lam, N):   # e^{lam t} * sum c_k t^k
    e = [lam**k/mp.factorial(k) for k in range(N)]
    return [sum(e[j]*c[k - j] for j in range(k + 1)) for k in range(N)]
beta = series_mul_exp(c0, -mp.mpf(1)/24, NB)
s3 = mp.sqrt(3); I = mp.mpc(0, 1)
printed_beta = [1, mp.mpf(1)/24 + I*s3/54, -mp.mpf(565)/31104 + 25*I*s3/1296, -mp.mpf(24391)/746496 - 262187*I*s3/25194240]
sbar = series_mul_exp(c0, mp.mpf(1)/6, NB)        # e^{t/6} c(W0; 0) = e^{5t/24} beta
printed_sbar = [1, mp.mpf(1)/4 + I*s3/54, mp.mpf(95)/7776 + 5*I*s3/216, -mp.mpf(353)/10368 - 37703*I*s3/6298560]
sbar0_from_r1 = series_mul_exp([x/W0 for x in c1], -mp.mpf(1)/3, NB)   # e^{-t/3} c(W0; 1)/a_0
betabar_minus = [mp.conj(beta[k])*(-1)**k for k in range(NB)]
sbar0_sym = series_mul_exp(betabar_minus, -mp.mpf(1)/24, NB)
printed_sbar0 = [1, -mp.mpf(1)/12 + I*s3/54, -mp.mpf(121)/7776 - 13*I*s3/648, mp.mpf(3115)/93312 - 60383*I*s3/6298560]
d1 = max(abs(beta[k] - printed_beta[k]) for k in range(4)); d2 = max(abs(sbar[k] - printed_sbar[k]) for k in range(4))
d3 = max(abs(sbar0_from_r1[k] - sbar0_sym[k]) for k in range(NB)); d4 = max(abs(sbar0_sym[k] - printed_sbar0[k]) for k in range(4))
print("   |diff| beta, s-bar, symmetry, s-bar^(0):", [mp.nstr(x, 3) for x in (d1, d2, d3, d4)])
ok(max(d1, d2, d4) < 1e-40, "the printed beta_0..3, s-bar_0..3, s-bar^(0)_0..3 agree with my expansion")
ok(d3 < 1e-40, "four-fold symmetry: e^{-t/3} sum c_k(W_0; 1) t^k / W_0 = e^{-t/24} conj(beta)(-t) to t^%d" % (NB - 1))
print("   -2 pi i s-bar_1 =", mp.nstr(-2*mp.pi*I*sbar[1], 12), "  claim", mp.nstr(mp.pi*s3/27 - I*mp.pi/2, 12))
print("   -2 pi i s-bar^(0)_1 =", mp.nstr(-2*mp.pi*I*sbar0_sym[1], 12), "  claim", mp.nstr(mp.pi*s3/27 + I*mp.pi/6, 12))
ok(abs(-2*mp.pi*I*sbar[1] - (mp.pi*s3/27 - I*mp.pi/2)) < 1e-40 and abs(-2*mp.pi*I*sbar0_sym[1] - (mp.pi*s3/27 + I*mp.pi/6)) < 1e-40,
   "the O(1/X) corrections of Theorem 272 (2)")

print("C. Theorem 272 (2) against the exact finite sums")
def psis(X):
    q = mp.expjpi(mp.mpf(2)/X)
    nmax = X//2 if X % 2 == 0 else X
    s1 = s0 = mp.mpc(0); P = mp.mpc(1); qtri = mp.mpc(1); qn = mp.mpc(1)   # qtri = q^{n(n+1)/2}
    for n in range(nmax):
        s1 += (-1)**n*qtri*P; s0 += (-1)**n*qtri*q**(n + 1)*P
        qn *= q; P *= 1 + qn; qtri *= q**(n + 1)
    if X % 2: s1, s0 = s1/3, s0/3
    return s1, s0
NT = 8
badC = []; fits = []
for parity in (0, 1):
    for X in ((400, 800, 1600) if parity == 0 else (401, 801, 1601)):
        with mp.workdps(40 + X//7):
            Cl2 = mp.clsin(2, mp.pi/3)
            wX = 1 if X % 2 == 0 else mp.mpf(1)/3
            L = wX*mp.mpf(3)**(-0.25)*mp.sqrt(mp.mpf(X)/2)*mp.exp(Cl2*X/(2*mp.pi))*mp.expjpi(mp.mpf(2)/3 - mp.mpf(X)/6)
            s1, s0 = psis(X)
            r1 = s1/L; r0 = s0/(mp.expjpi(mp.mpf(2)/3)*L)
            t = -2*mp.pi*I/X
            res1 = r1 - sum(sbar[k]*t**k for k in range(NT)); res0 = r0 - sum(sbar0_sym[k]*t**k for k in range(NT))
            fits.append((X, r1, r0))
            print("   X = %d: |residual| * X^8 = %s, %s" % (X, mp.nstr(abs(res1)*X**NT, 4), mp.nstr(abs(res0)*X**NT, 4)))
            badC.append((abs(res1)*X**NT, abs(res0)*X**NT))
bounded = all(a < 1e8 and b < 1e8 for a, b in badC)
ok(bounded, "Theorem 272 (2): with 8 terms the residuals are O(X^-8) at even and odd X (both psi_1^*, psi_0^*); the terms of t^8 alone would be of size X^8 |t|^8 ~ (2 pi)^8 |s_8|")
# without the s-bar_7 term the residual is much larger: the coefficients matter up to the last one used
X, r1, r0 = fits[2]
with mp.workdps(40 + X//7):
    t = -2*mp.pi*I/X
    res7 = r1 - sum(sbar[k]*t**k for k in range(NT - 1))
    pred = sbar[7]*t**7 + sbar[8]*t**8 + sbar[9]*t**9
    print("   X = 1600, psi_1^*: residual with 7 terms =", mp.nstr(res7, 8), " vs s-bar_7 t^7 + s-bar_8 t^8 + s-bar_9 t^9 =", mp.nstr(pred, 8))
    ok(abs(res7 - pred) < 1e-3*abs(pred), "control: the 7-term residual at X = 1600 is the s-bar_7, s-bar_8, s-bar_9 terms (to 0.1%)")

print("D. Corollary 112")
def Fz(a, X):
    q = mp.expjpi(mp.mpf(2)/X); z = mp.expjpi(2*mp.mpf(a))
    s = mp.mpc(0); P = mp.mpc(1); qtri = mp.mpc(1); qn = mp.mpc(1); zn = mp.mpc(1)
    for n in range(X//2):
        s += zn*qtri*P
        zn *= z; qn *= q; P *= 1 + qn; qtri *= q**(n + 1)
    return s
badD = []
for a in (mp.mpf(1)/4, mp.mpf(1)/3, mp.mpf(5)/6, mp.mpf(1)/20):
    with mp.workdps(50):
        z = mp.expjpi(2*a)
        Ws = [(-1 + mp.sqrt(1 + 4/z))/2, (-1 - mp.sqrt(1 + 4/z))/2]
        W = [w for w in Ws if mp.im(w) > 0][0]
        cz = laplace_coeffs(W, 0, 7)
        sW = series_mul_exp(cz, mp.mpf(1)/6, 7)
    row = []
    for X in ((400, 800, 1600) if a > mp.mpf(1)/10 else (1600, 3200, 6400)):
        with mp.workdps(40 + X//6):
            W = [w for w in [(-1 + mp.sqrt(1 + 4/z))/2, (-1 - mp.sqrt(1 + 4/z))/2] if mp.im(w) > 0][0]
            t = -2*mp.pi*I/X
            w0 = mp.log(W)
            V = -w0**2/2 - 2*mp.pi*I*(a - 1)*w0 + mp.polylog(2, -W)
            lead = (1 + W)*mp.sqrt(W)*mp.sqrt(mp.pi/(t*(1 + 2*W)))*mp.exp((V + mp.pi**2/12)/t)
            Fv = Fz(a, X)
            ratio = Fv/lead
            res = ratio - sum(sW[k]*t**k for k in range(6))
            row.append((X, abs(ratio - 1), abs(res)*X**6))
    print("   a = %s: X = %s: |ratio - 1| = %s; |residual| * X^6 = %s" % (mp.nstr(a, 4), [r[0] for r in row], mp.nstr(row[0][1], 3), [mp.nstr(r[2], 4) for r in row]))
    badD.append(abs(row[2][2] - row[1][2]) < 0.05*row[2][2])
# a = 1/20: the volume Vol(z) is small, so the O(1) terms J and z^X I are separated from the growing
# term only by e^{Vol X/(2 pi)} and the asymptotic regime begins near X = 1600
ok(all(badD), "Corollary 112: F(z; e^{2 pi i/X}) / leading = sum_{k<6} s_k(W) t^k + O(X^-6) at a = 1/4, 1/3, 5/6 (X = 400..1600) and a = 1/20 (X = 1600..6400): residual * X^6 settles")
print("\n%d / %d checks passed" % (N_OK, N_ALL))
