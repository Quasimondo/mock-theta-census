"""Independent check of addendum v149, Claude Opus 5.5, 6 Dec 2026. Own code from the text (and v103, v148); nothing from proof.py.
Series in Q are fmpz_poly truncated below Q^N.
  1. Lemma P126: Theta from the product (not the triple product) against (i); (ii), (iii) for m <= 12, all j with N in range.
  2. (C) of Lemma P127 as an identity of polynomials, m, j <= 18.
  3. x_m from the definition (Theta coefficients from the product) against Lemma P127 (i), m <= 12; (ii) for m <= 60; (iii) for i <= 14.
  4. Lemma P128 (i) (q-Mehler) numerically at two points, 25 digits.
  5. Lemma P129 with symbolic-free random integer series v_0, v_1, c, kappa <= 16, both directions (a perturbed relation fails).
  6. Lemma P128 (ii) and the relation G_(i+2) + Q^(i+2) G_(i+1) - Q^(i+2) G_i = 2 Q^(i+2) (Q)_i with y~ = -2u from the cone sums, i <= 30.
  7. Lemma P130: the folding map, point by point: every term of the four rows with a >= b lands on a cone point with the right
     exponent, sign and weight; injective; every cone point below the exponent bound is hit.
  8. Theorem 144 through Corollary 24 (i) of v148 (double sums with tau), kappa <= 24, against the lattice values.
  9. Corollary 25 for kappa <= 12.
Controls: in 6 with 3 in place of 2; in 8 with the sign of tau(N-2) flipped; in 3 (ii) with 2 replaced by 1.
"""
import sys, random
from flint import fmpz_poly
from mpmath import mp, mpf, mpc, qp, exp, pi

N = int(sys.argv[1]) if len(sys.argv) > 1 else 160
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= ok; print(('ok   ' if ok else 'FAIL ') + name, flush=True)
def mono(e): return fmpz_poly([0]*e + [1]) if e >= 0 else None
def tr(p, n=None):
    n = N if n is None else n; c = p.coeffs()[:n]; return fmpz_poly(c) if c else fmpz_poly(0)
QB = {}
def gb(n, k):
    if k < 0 or k > n or n < 0: return fmpz_poly(0)
    if (n, k) not in QB:
        QB[(n, k)] = fmpz_poly([1]) if k in (0, n) else gb(n - 1, k - 1) + mono(k)*gb(n - 1, k)
    return QB[(n, k)]
def poch(e, m):                                       # (Q^e; Q)_m, e >= 0, exact polynomial
    p = fmpz_poly([1])
    for i in range(m): p = p*(1 - mono(e + i))
    return p
def inv(p):                                           # 1/p mod Q^N, p(0) = +-1
    c = p.coeffs(); c0 = c[0]; assert abs(c0) == 1
    out = [0]*N; out[0] = c0
    for n in range(1, N):
        s = sum(c[k]*out[n - k] for k in range(1, min(n, len(c) - 1) + 1)); out[n] = -s*c0
    return fmpz_poly(out)
qinf = tr(poch(1, N))
QN = [fmpz_poly([1])]
for i in range(1, N + 60): QN.append(tr(QN[-1]*(1 - mono(i))))
iQN = {}
def iq(n):                                            # 1/(Q)_n
    if n < 0: return fmpz_poly(0)
    if n not in iQN: iQN[n] = inv(QN[n]) if n < len(QN) else inv(poch(1, n))
    return iQN[n]
gam = lambda n: sum((mono(j*(n - 1 - j)) for j in range(n)), fmpz_poly(0)) if n >= 1 else fmpz_poly(0)

# ---------------------------------------------------------------- 1. Theta from the product
K = 2*int((2*N)**0.5) + 6                         # intermediate products need about twice the final range
KF = int((2*N)**0.5) + 2
TH = {0: fmpz_poly([1])}                              # coefficients of w^k, w = z^2
def mulw(D, e, sg):                                   # times (1 - Q^e w^sg)
    out = dict(D)
    for k, p in D.items():
        if e < N and abs(k + sg) <= K:
            out[k + sg] = out.get(k + sg, fmpz_poly(0)) - tr(mono(e)*p)
    return out
for i in range(N + 1):                                # (z^2; Q)_inf (z^-2; Q)_inf, then times (Q)_inf
    TH = mulw(TH, i, 1); TH = mulw(TH, i, -1)
TH = {k: tr(p*qinf) for k, p in TH.items()}
form = lambda k: tr(((-1)**(k % 2))*(mono(k*(k - 1)//2) + mono(k*(k + 1)//2)))      # Q^(k(k-1)/2)(1 + Q^k)
report(f'Lemma P126 (i): product = sum (-1)^k Q^(k(k-1)/2)(1+Q^k) z^(2k), |k| <= {KF}, below Q^{N}',
       all(TH.get(k, fmpz_poly(0)) == form(k) for k in range(-KF, KF + 1)))
def ctTHz(n):                                         # CT[Theta z^n]: coefficient of z^{-n}
    return fmpz_poly(0) if n % 2 or abs(n//2) > KF else TH.get(-n//2, fmpz_poly(0))
def e_mj(m, j):
    if j >= 0: return poch(j, m) + mono(j)*poch(j + 1, m)            # exact
    return fmpz_poly(0) if -m < j else None
ok = True; ok3 = True
for m in range(13):
    for j in range(-m + 1, 12):
        if j*(j - 1)//2 >= N: break
        ct = sum((gb(m, i)*ctTHz(m + 2*j - (m - 2*i)) for i in range(m + 1)), fmpz_poly(0))   # H_m z^{m+2j}
        want = tr(((-1)**(j % 2))*mono(j*(j - 1)//2)*e_mj(m, j)) if j >= 0 else fmpz_poly(0)
        ok &= tr(ct) == want
        if j >= 1: ok3 &= e_mj(m, j)*poch(1, j) == (1 - mono(m + 2*j))*poch(1, m + j - 1)
    ok &= all(sum((gb(m, i)*ctTHz(n - (m - 2*i)) for i in range(m + 1)), fmpz_poly(0)) == 0 for n in range(m + 1, m + 20, 2))
ok3 &= all(e_mj(m, 0) == poch(1, m) for m in range(1, 13)) and e_mj(0, 0) == 2
report('Lemma P126 (ii): CT[Theta H_m z^(m+2j)] from the product, m <= 12; zero for N of the other parity', ok)
report('Lemma P126 (iii): the product forms of e_(m,j)', ok3)

# ---------------------------------------------------------------- 2. (C)
ok = True
for m in range(19):
    for j in range(1, 19):
        lhs = (e_mj(m + 2, j - 1) if j - 1 >= 0 else 0) + mono(m + j)*e_mj(m, j)
        rhs = poch(1, m)*(gb(m + j - 1, j - 1) + mono(m + 3*j)*gb(m + j, j))
        ok &= lhs == rhs
report('(C): e_(m+2,j-1) + Q^(m+j) e_(m,j) = (Q)_m([m+j-1; j-1] + Q^(m+3j)[m+j; j]), m, j <= 18 (exact polynomials)', ok)

# ---------------------------------------------------------------- 3. x_m
def x_def(m):                                         # s^m CT[Theta H_m L(sz)] = sum_n gamma_n s^(m+n) CT[Theta H_m z^n]
    acc = fmpz_poly(0)
    for n in range(1, 2*N + 2):
        if (m + n) % 2: continue
        if (m + n)//2 >= N: break
        ct = sum((gb(m, i)*ctTHz(n + m - 2*i) for i in range(m + 1)), fmpz_poly(0))
        if ct != 0: acc += tr(mono((m + n)//2)*gam(n)*ct)
    return tr(acc)
def x_form(m):
    acc = fmpz_poly(0); j = 0
    while m + j*(j + 1)//2 < N:
        acc += ((-1)**(j % 2))*tr(mono(m + j*(j + 1)//2)*e_mj(m, j)*gam(m + 2*j)); j += 1
    return tr(acc)
report('Lemma P127 (i): x_m from the definition = Q^m sum_j (-1)^j Q^(j(j+1)/2) e_(m,j) gamma_(m+2j), m <= 12',
       all(x_def(m) == x_form(m) for m in range(13)))
def phi1(m):
    acc = fmpz_poly(0); j = 0
    while j*(j + 1)//2 < N:
        acc += ((-1)**(j % 2))*tr(mono(j*(j + 1)//2)*gb(m + j, j)); j += 1
    return tr(acc)
MX = 62
X = [x_form(m) for m in range(MX + 3)]; PH = [phi1(m) for m in range(MX + 40)]
okc = True
for c2 in (2, 1):
    r = all(X[m + 2] == tr(mono(m + 2)*X[m] + c2*mono(m + 2)*QN[m]*PH[m]) for m in range(MX + 1))
    if c2 == 2: report(f'Lemma P127 (ii): x_(m+2) = Q^(m+2) x_m + 2 Q^(m+2) (Q)_m phi_m(1), m <= {MX}, below Q^{N}', r)
    else: report('  control: 1 in place of 2 fails', not r)
ok = True
for i in range(15):
    acc = fmpz_poly(0)
    for m in range(i, N):
        acc += tr(gb(m, i)*mono(m)*(PH[m] if m < len(PH) else phi1(m)))
    ok &= tr(acc) == tr(mono(i))
report('Lemma P127 (iii): sum_(m>=i) [m; i] Q^m phi_m(1) = Q^i, i <= 14', ok)

# ---------------------------------------------------------------- 4. Mehler numerically
mp.dps = 30; ok = True
for (Qv, z, t, u) in ((mpf('0.3'), exp(1j*mpf('0.7')), mpf('0.35'), mpf('-0.25')), (mpf('0.5'), exp(1j*mpf('2.1')), mpf('0.2'), mpf('0.3'))):
    H = [mpc(1), z + 1/z]
    for k in range(1, 200): H.append((z + 1/z)*H[k] - (1 - Qv**k)*H[k - 1])
    h = [mpc(1), t + u]
    for k in range(1, 200): h.append((t + u)*h[k] - t*u*(1 - Qv**k)*h[k - 1])
    lhs = sum(H[k]*h[k]/qp(Qv, Qv, k) for k in range(200))
    rhs = qp(t*u, Qv)/(qp(t*z, Qv)*qp(t/z, Qv)*qp(u*z, Qv)*qp(u/z, Qv))
    ok &= abs(lhs - rhs) < mpf(10)**-25
report('Lemma P128 (i): q-Mehler at two points, 25 digits (H, h from their three-term relations)', ok)

# ---------------------------------------------------------------- 5. Lemma P129
random.seed(149); KK = 16; M5 = 60
def rs(): return fmpz_poly([random.randint(-3, 3) for _ in range(M5)])
def Bof(v): return [sum((gb(i, k)*((-1)**((i - k) % 2))*mono((i - k)*(i - k + 1)//2)*v[k] for k in range(i + 1)), fmpz_poly(0)) for i in range(len(v))]
ok = True; ctl = True
for trial in range(3):
    c = rs(); v = [rs(), rs()]
    for k in range(KK): v.append(mono(k + 2)*(v[k] - c) + mono(1)*v[k + 1])
    B = Bof(v)
    ok &= all(tr(B[i + 2] + mono(i + 2)*B[i + 1] - mono(i + 2)*B[i], M5) == tr(-c*mono(i + 2)*QN[i], M5) for i in range(KK))
    ok &= all(sum((gb(k, i)*mono(k - i)*B[i] for i in range(k + 1)), fmpz_poly(0)) == v[k] for k in range(KK + 2))
    w = list(v); w[5] += mono(30)                       # a sequence that breaks the relation at kappa = 3, 5
    Bw = Bof(w)
    ctl &= all(tr(Bw[i + 2] + mono(i + 2)*Bw[i + 1] - mono(i + 2)*Bw[i], M5) == tr(-c*mono(i + 2)*QN[i], M5) for i in range(KK))
report(f'Lemma P129: relation for v <=> relation for B, and the inverse formula, kappa <= {KK + 1}, three random cases', ok)
report('  control: a perturbed v breaks the relation for B', not ctl)

# ---------------------------------------------------------------- lattice values from the cone sums
def cone(alpha, beta, p, pp, P):                      # 2 x cone sum (v103), to Q^P
    S = [0]*(P + 1); R = int((24*pp*P)**0.5) + 40
    for n in range(-R//(2*p) - 3, R//(2*p) + 4):
        Xv = abs(2*p*n + alpha)
        for nu in range(-R//(2*pp) - 3, R//(2*pp) + 4):
            Yv = abs(2*pp*nu + beta)
            if Xv > Yv: continue
            e = -(n*(alpha + p*n) - nu*(beta + pp*nu))//2
            if 0 <= e <= P: S[e] += (2 if Xv < Yv else 1)*(-1)**((n + nu) % 2)
    return fmpz_poly(S)
KU = 40
U2 = [-cone(3, 1, 5, 3, N), -mono(1)*cone(1, 1, 5, 3, N)]      # 2u_0, 2u_{-1}
for k in range(KU): U2.append(tr(mono(k + 2)*(U2[k] - 2) + mono(1)*U2[k + 1]))
Y = [-u for u in U2]                                   # y~ = -2u

# ---------------------------------------------------------------- 6. Lemma P128 (ii) and the G relation
def x_all(M):                                         # x_m for m < M by Lemma P127 (i), poch built incrementally
    xs = [fmpz_poly(0)]*M; j = 0
    while j*(j + 1)//2 < N:
        pj = fmpz_poly([1]); pj1 = fmpz_poly([1])          # (Q^j)_m, (Q^{j+1})_m
        for m in range(M):
            if m + j*(j + 1)//2 >= N: break
            e = pj + mono(j)*pj1 if not (m == 0 and j == 0) else fmpz_poly([2])
            if m == 0 and j == 0: e = fmpz_poly([2])
            xs[m] += ((-1)**(j % 2))*tr(mono(m + j*(j + 1)//2)*e*gam(m + 2*j))
            pj = tr(pj*(1 - mono(j + m))); pj1 = tr(pj1*(1 - mono(j + 1 + m)))
        j += 1
    return [tr(x) for x in xs]
XA = x_all(N)
report('  x_m by the incremental form agrees with Lemma P127 (i) for m <= 12', all(XA[m] == X[m] for m in range(13)))
IM = 30
G = Bof(Y[:IM + 3])
ok = all(tr(sum((XA[i + l]*iq(l) for l in range(N - i)), fmpz_poly(0))) == tr(G[i]) for i in range(IM + 3))
report(f'Lemma P128 (ii): G_i = sum_l x_(i+l)/(Q)_l, y~ = -2u from the cone sums, i <= {IM + 2}, below Q^{N}', ok)
for c2 in (2, 3):
    r = all(tr(G[i + 2] + mono(i + 2)*G[i + 1] - mono(i + 2)*G[i]) == tr(c2*mono(i + 2)*QN[i]) for i in range(IM + 1))
    if c2 == 2: report(f'  G_(i+2) + Q^(i+2) G_(i+1) - Q^(i+2) G_i = 2 Q^(i+2) (Q)_i, i <= {IM}', r)
    else: report('  control: 3 in place of 2 fails', not r)

# ---------------------------------------------------------------- 7. Lemma P130: the folding, point by point
EB = 400*120
def tau_sign(M): return None if M % 3 == 2 else (-1)**((M//3) % 2)
ROWS = {  # row: (sum, alpha0, X(a,b), |Y|(a,b), M of tau, outer sign, half-shift)
    1: ('a', 3, lambda a, b: -(10*b + 7), lambda a, b: 2*a + 8*b + 7, lambda n: n, 1, 0),
    2: ('a', 3, lambda a, b: 10*b + 3, lambda a, b: 2*a + 8*b + 3, lambda n: n - 2, -1, 0),
    3: ('b', 1, lambda a, b: -(10*b + 9), lambda a, b: 2*a + 8*b + 9, lambda n: n + 1, 1, 1),
    4: ('b', 1, lambda a, b: 10*b + 1, lambda a, b: 2*a + 8*b + 1, lambda n: n - 3, -1, 1)}
hit = {'a': {}, 'b': {}}; ok = True; cnt = 0
for row, (sm, a0, Xf, Yf, Mf, osg, sh) in ROWS.items():
    for b in range(0, 200):
        for a in range(b, 400):
            n = a + b + 1; M = Mf(n); t = tau_sign(M)
            e120 = 120*a*b + 60*(n + sh) + 20*M*(M + 2)      # 120 x exponent of the term
            if e120 >= EB: break
            if t is None: continue
            Xv = Xf(a, b); Ya = Yf(a, b); Yv = Ya if Ya % 6 == 1 else -Ya
            ok &= Yv % 6 == 1 and Xv % 10 == a0 % 10
            nu = (Yv - 1)//6; npr = (Xv - a0)//10
            ok &= e120 == 5*Yv*Yv - 3*Xv*Xv + 3*a0*a0 - 5 + 120*sh           # cone exponent (+ the factor Q of (beta))
            ok &= osg*t == (-1)**((nu + npr) % 2)
            ok &= (abs(Xv) < abs(Yv)) == (a > b) and (abs(Xv) == abs(Yv)) == (a == b)
            key = (Xv, Yv); ok &= key not in hit[sm]; hit[sm][key] = row; cnt += 1
# every cone point below the bound is hit
for sm, a0, sh in (('a', 3, 0), ('b', 1, 1)):
    for npr in range(-60, 61):
        Xv = 10*npr + a0
        for nu in range(-200, 201):
            Yv = 6*nu + 1
            if abs(Xv) > abs(Yv): continue
            e120 = 5*Yv*Yv - 3*Xv*Xv + 3*a0*a0 - 5 + 120*sh
            if e120 < EB: ok &= (Xv, Yv) in hit[sm]
report(f'Lemma P130: the folding a >= b onto the cones, one to one, exponents, signs, weights; {cnt} points below Q^400', ok)

# ---------------------------------------------------------------- 8. Theorem 144 through the double sums
S2 = 2*N
def theta_s(M, flip=False):                           # theta_M = tau(M) - tau(M-2) as dict {s-exponent: coeff}
    d = {}
    for MM, sg in ((M, 1), (M - 2, -1 if not flip else 1)):
        t = tau_sign(MM)
        if t is not None:
            e = MM*(MM + 2)//3; d[e] = d.get(e, 0) + sg*t
    return d
GS = [None] + [gam(n).coeffs() for n in range(1, S2 + 2)]
def Tk(k, flip=False):                                # sum_n gamma_n s^n theta_(n+k), as list in s
    out = [0]*S2
    for n in range(1, S2):
        for e, cf in theta_s(n + k, flip).items():
            base = n + e
            if base >= S2 or e < 0: continue
            for i, g in enumerate(GS[n]):
                if base + 2*i >= S2: break
                out[base + 2*i] += cf*g
    return out
KT = 24
for flip in (False, True):
    TT = {k: Tk(k, flip) for k in range(-KT, KT + 1)}
    ok = True
    for kap in range(KT + 1):
        acc = [0]*S2
        for m in range(kap + 1):
            for i, g in enumerate(gb(kap, m).coeffs()):
                for e, v in enumerate(TT[kap - 2*m]):
                    E = kap + 2*i + e
                    if v and E < S2: acc[E] += g*v
        ok &= all(acc[E] == 0 for E in range(1, S2, 2))
        ok &= fmpz_poly([acc[2*i] for i in range(N)]) == tr(Y[kap])
    if not flip: report(f'Theorem 144: y~_k = Q^(k/2) sum_m [k; m] sum_(a,b) Q^(ab+n/2) theta_(n+k-2m) = -2u_(-k), k <= {KT}, below Q^{N}', ok)
    else: report('  control: tau(N-2) with the wrong sign fails', not ok)

# ---------------------------------------------------------------- 9. Corollary 25
ok = True
for kap in range(13):
    acc = fmpz_poly(0)
    for n in range(1, N):
        acc += tr(gam(n)*(mono(n)*iq(kap + n) - iq(kap - n)))
    ok &= tr(mono(kap)*qinf*acc) == tr(-Y[kap])
report(f'Corollary 25: Q^k (Q)_inf sum gamma_n (Q^n/(Q)_(k+n) - 1/(Q)_(k-n)) = -y~_k, k <= 12, below Q^{N}', ok)
print('ALL OK' if ok_all else 'SOME CHECK FAILED')
