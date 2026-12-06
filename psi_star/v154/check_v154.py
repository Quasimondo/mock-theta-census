"""Independent check of addendum v154, Claude Opus 5.5, 6 Dec 2026. Own code from the text (cone sums as in my
check of v147); nothing from moments.py.

Two methods, so that the check does not share the method of moments.py (Laurent series in z over Z[[s]]):
  (N) numerical: Q fixed (two values), the moments CT[1/2 Theta F H_k] computed by the trapezoid rule on |z| = 1
      (the integrands are analytic on an annulus around the circle), in double precision.
  (S) exact series in Q (fmpz_poly), truncated below Q^P.

  1. (N) y^(-1)_k = Q^k; Lemma P145 (i), (ii), (iii) from the definition of the moments, n <= 5, k <= 12.
  2. (S) (H1) to (H4); the Rogers-Szego form of delta (Step C) solves the homogeneous (R2), n <= 6.
  3. (S) Lemma P146 (ii) for the closed form v_k, k <= 40.
  4. (S) Lemma P147: v_0, v_1 against the double sums of Lemma P80 and against the cone sums of k = 1.
  5. (S) Theorem 149 in the closed form: v_k = 2u_(-k) + pi_k, k <= 40, lattice values from the cone sums.
  6. (N) Theorem 149 from the definition: Q^(k/2) CT[1/2 Theta E S H_k] against 2u_(-k) + pi_k evaluated at Q, k <= 12.
  7. (N) Corollary 29 (a) in the moment form, and Theorem 144: moments of 1/2 Theta E (L(sz) + L(s/z)) = -2u_(-k).
     Also pointwise: Pi(z) against E (S + L(sz) + L(s/z)) at points of |z| = 1 (Q small, where the series of Pi converges).
  8. (N) Remark 4: S(z) against the sum of simple fractions, pointwise.
  9. (N) Remark 3: the q-Gauss form of Lemma P145 (iii), pointwise.
 10. (S) Corollary 29 (b): the two formulas for P_1 and P_3.
Controls: 1 with rho_n = (Q)_inf/(Q)_n (one power); 5 with pi_k from the recurrence with h_k + 1 replaced by h_k;
6 with 2u replaced by u; 8 with w_i without the -1.
"""
import sys
import numpy as np
from flint import fmpz_poly

ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)

# ================================================================= exact series part
P = int(sys.argv[1]) if len(sys.argv) > 1 else 300
KS = int(sys.argv[2]) if len(sys.argv) > 2 else 40
def mono(e): return fmpz_poly([0]*e + [1])
def tr(p, n=None):
    n = P if n is None else n; c = p.coeffs()[:n]; return fmpz_poly(c) if c else fmpz_poly(0)
GB = {}
def gb(n, k):
    if k < 0 or k > n: return fmpz_poly(0)
    if (n, k) not in GB: GB[(n, k)] = fmpz_poly([1]) if k in (0, n) else tr(gb(n-1, k-1) + mono(k)*gb(n-1, k))   # truncated below Q^P
    return GB[(n, k)]
def inv(p):
    c = p.coeffs(); assert c[0] == 1
    out = [0]*P; out[0] = 1
    for n in range(1, P):
        out[n] = -sum(c[k]*out[n-k] for k in range(1, min(n, len(c)-1) + 1))
    return fmpz_poly(out)
QP = [fmpz_poly([1])]
for i in range(1, P + 5): QP.append(tr(QP[-1]*(1 - mono(i))))
qinf = QP[P]                                           # (Q)_inf mod Q^P
Hm = lambda m: sum((gb(m, j) for j in range(m + 1)), fmpz_poly(0))     # H_m(1)
hm = lambda m: sum((mono(j)*gb(m, j) for j in range(m + 1)), fmpz_poly(0))

# (H1)-(H4)
ok = all(Hm(m+1) == 2*Hm(m) - (1 - mono(m))*Hm(m-1) for m in range(1, 20))
ok &= all(Hm(m+1) - Hm(m) == hm(m) for m in range(20)) and all(hm(m+1) - hm(m) == mono(m+1)*Hm(m) for m in range(20))
iqinf = inv(qinf)
ok &= all(tr(hm(m), m + 1) == tr(iqinf, m + 1) for m in range(30))
report('(H1)-(H4), m < 20 (H4: m < 30)', ok)

# Step C: delta_k = Q^((1-n)k) sum_j [k;j] Q^(2n(k-j)) solves Q^(n-1) d_(k+1) = (1+Q^2n) d_k - Q^(n+1)(1-Q^k) d_(k-1)
# multiply through by Q^((n-1)(k+1)) to stay polynomial: D_k = sum_j [k;j] Q^(2n(k-j))
ok = True
for n in range(0, 7):
    D = [sum((gb(k, j)*mono(2*n*(k - j)) for j in range(k + 1)), fmpz_poly(0)) for k in range(16)]
    for k in range(1, 15):
        ok &= D[k+1] == (1 + mono(2*n))*D[k] - mono(2*n)*(1 - mono(k))*D[k-1]
    if n == 0: ok &= all(D[k] == Hm(k) for k in range(16))             # n = 0: delta = eta
report('Step C: Rogers-Szego delta solves the homogeneous (R2), n <= 6, k <= 14; n = 0 gives eta', ok)

# closed form v_k
def vk(k):
    s = fmpz_poly(0); l = 0
    while k + l + 1 <= P:
        s += tr(QP[l]*mono(l + 1)*Hm(k + l), P - k); l += 1
    return tr(mono(k)*s)
V = [vk(k) for k in range(KS + 3)]
ok = all(V[k+2] == tr(mono(k+2)*(V[k] + hm(k) - 1) + mono(1)*V[k+1]) for k in range(KS + 1))
report(f'Lemma P146 (ii) for the closed form, k <= {KS}, below Q^{P}', ok)

# cone sums (as in my check of v147, v103 conventions): 2u_0 = -2P_1, 2u_(-1) = -2 Q P_3
def cone(alpha, beta, p, pp, PP):
    S = [0]*(PP + 1); R = int((24*pp*PP)**0.5) + 40
    for n in range(-R//(2*p) - 3, R//(2*p) + 4):
        X = abs(2*p*n + alpha)
        for nu in range(-R//(2*pp) - 3, R//(2*pp) + 4):
            Y = abs(2*pp*nu + beta)
            if X > Y: continue
            e = -(n*(alpha + p*n) - nu*(beta + pp*nu))//2
            if 0 <= e <= PP: S[e] += (2 if X < Y else 1)*(-1)**((n + nu) % 2)
    return fmpz_poly(S)
twoP1 = tr(cone(3, 1, 5, 3, P)); twoP3 = tr(cone(1, 1, 5, 3, P))
U2 = [-twoP1, tr(-mono(1)*twoP3)]                       # U2[k] = 2u_(-k)
for k in range(KS + 1): U2.append(tr(mono(k+2)*(U2[k] - 2) + mono(1)*U2[k+1]))
# double sums of Lemma P80
iq = {}
def iQ(n):
    if n not in iq: iq[n] = inv(QP[n]) if n < len(QP) else inv(QP[-1])
    return iq[n]
d0 = fmpz_poly(0); d1 = fmpz_poly(0)
for a in range(1, P):
    for B in range(1, P//a + 1):
        if a*B >= P: break
        d0 += tr(mono(a*B)*iQ(a + B - 1)); d1 += tr(mono(a*B)*iQ(a + B))
d0 = tr(qinf*d0); d1 = tr(mono(1)*qinf*(d1 - 1))
report('Lemma P80 double sums = cone sums: 2u_0, 2u_(-1)', d0 == U2[0] and d1 == U2[1])
report('Lemma P147: v_0 = 2u_0, v_1 = 2u_(-1) + Q', V[0] == U2[0] and V[1] == tr(U2[1] + mono(1)))

def pis(variant=False):
    pi = [fmpz_poly(0), mono(1)]
    for k in range(KS + 1):
        pi.append(tr(mono(k+2)*pi[k] + mono(1)*pi[k+1] + mono(k+2)*((0 if variant else 1) + hm(k))))
    return pi
PI = pis(); PIbad = pis(True)
report(f'Theorem 149 (closed form): v_k = 2u_(-k) + pi_k, k <= {KS}, below Q^{P}',
       all(V[k] == tr(U2[k] + PI[k]) for k in range(KS + 1)))
report('  control: pi_k with h_k in place of 1 + h_k fails', not all(V[k] == tr(U2[k] + PIbad[k]) for k in range(KS + 1)))
lhs1 = sum((tr(QP[i+j]*QP[i+j]*mono(i+j+1)*iQ(i)*iQ(j)) for i in range(P) for j in range(P - i) if i + j + 1 < P), fmpz_poly(0))
lhs3 = sum((tr(QP[l]*mono(l+1)*Hm(l+1)) for l in range(P - 1)), fmpz_poly(0))
report('Corollary 29 (b): -2P_1 and 1 - 2P_3 as sums', tr(lhs1) == -twoP1 and tr(lhs3) == tr(1 - twoP3))

# ================================================================= numerical part
M = 512
th = 2*np.pi*np.arange(M)/M; Z = np.exp(1j*th)
def poch(x, n):                                         # (x; Q)_n elementwise, n = None: infinite
    out = np.ones_like(x, dtype=complex) if isinstance(x, np.ndarray) else 1.0
    i = 0
    while (n is None and i < 400) or (n is not None and i < n):
        out = out*(1 - x*Qn**i); i += 1
    return out
def ev(p): return sum(float(c)*Qn**i for i, c in enumerate(p.coeffs()))
def Hz(k, z): return sum(float(ev(gb(k, m)))*z**(k - 2*m) for m in range(k + 1))
def mom(F, k): return Qn**(k/2)*np.mean(0.5*Th*F*Hz(k, Z)).real
for Qn in (0.3, 0.15):
    s = Qn**0.5
    qi = np.prod([1 - Qn**i for i in range(1, 400)]); qn = lambda n: np.prod([1 - Qn**i for i in range(1, n + 1)])
    Th = qi*poch(Z**2, None)*poch(Z**-2, None)
    E = 1/(poch(s*Z, None)*poch(s/Z, None))
    cal = lambda n: E/(poch(s*Z, n + 1)*poch(s/Z, n + 1))          # script-E_n
    Hv = lambda m: ev(Hm(m))
    KN = 12; tol = 1e-11
    # 1.
    ok = all(abs(mom(E, k) - Qn**k) < tol for k in range(KN))
    report(f'[Q={Qn}] y^(-1)_k = Q^k, k < {KN}', ok)
    Y = {n: [mom(cal(n), k) for k in range(KN + 2)] for n in range(-1, 6)}
    ok = all(abs(Y[n-1][k] - ((1 + Qn**(2*n+1))*Y[n][k] - (Qn**(n+1)*(1 - Qn**k)*Y[n][k-1] if k else 0) - Qn**n*Y[n][k+1])) < tol
             for n in range(0, 6) for k in range(KN))
    report(f'[Q={Qn}] Lemma P145 (i), n <= 5, k < {KN}', ok)
    rho = lambda n: qi/qn(n)**2
    ok = all(abs(Qn**n*Y[n][k+1] - Y[n][k] + rho(n)*Qn**k*Hv(k)) < tol for n in range(6) for k in range(KN))
    bad = all(abs(Qn**n*Y[n][k+1] - Y[n][k] + qi/qn(n)*Qn**k*Hv(k)) < tol for n in range(1, 6) for k in range(KN))
    report(f'[Q={Qn}] Lemma P145 (ii), n <= 5, k < {KN}', ok); report('  control: rho_n with one power of (Q)_n fails', not bad)
    ok = all(abs(Y[n][k] - rho(n)*Qn**k*sum(Qn**((n+1)*l)*Hv(k + l) for l in range(150))) < tol for n in range(6) for k in range(KN))
    ok &= all(abs(Y[0][k] - (1 - qi*ev(hm(k)))/Qn) < tol for k in range(KN))
    report(f'[Q={Qn}] Lemma P145 (iii) and the case n = 0, n <= 5, k < {KN}', ok)
    # 6.
    S = sum(qn(n)*Qn**(n+1)/(poch(s*Z, n + 1)*poch(s/Z, n + 1)) for n in range(300))
    up = [mom(E*S, k) for k in range(KN)]
    ok = all(abs(up[k] - (ev(U2[k]) + ev(PI[k]))) < tol for k in range(KN))
    bad = all(abs(up[k] - (ev(U2[k])/2 + ev(PI[k]))) < tol for k in range(KN))
    report(f'[Q={Qn}] Theorem 149 from the definition of the moments, k < {KN}', ok); report('  control: u in place of 2u fails', not bad)
    # 7.
    gam = lambda n: sum(Qn**(j*(n - 1 - j)) for j in range(n))
    L = lambda x: sum(gam(n)*x**n for n in range(1, 500))
    LL = L(s*Z) + L(s/Z)
    report(f'[Q={Qn}] Theorem 144: moments of 1/2 Theta E (L(sz) + L(s/z)) = -2u_(-k), k < {KN}',
           all(abs(mom(E*LL, k) + ev(U2[k])) < tol for k in range(KN)))
    report(f'[Q={Qn}] Corollary 29 (a), moment form: moments of E (S + L + L) = pi_k, k < {KN}',
           all(abs(mom(E*(S + LL), k) - ev(PI[k])) < tol for k in range(KN)))
    # 8. Remark 4
    from mpmath import mp, mpf
    mp.dps = 400; Qm = mpf(Qn)                          # w_i: a tiny difference times Q^(-i(i+1)); exact enough in mpmath
    qim = mp.one
    for i in range(1, 3000): qim *= 1 - Qm**i
    def Pent(i): return sum((-1)**m*Qm**(m*(3*m - 1)//2) for m in range(-i, i + 1))
    def frac(wfun):
        return sum(wfun(i)*(1 - Qn**(2*i+1))/((1 - s*Qn**i*Z)*(1 - s*Qn**i/Z)) for i in range(16))
    # i < 16: w_i ~ Q^((i^2 + 3i + 2)/2), so the rest is below 1e-50; beyond that Q^(-i(i+1)) would exceed the precision
    W = [float(Qm**(-i*(i+1))*(Pent(i)/qim - 1)) for i in range(16)]
    w = lambda i: W[i]
    wbad = lambda i: float(Qm**(-i*(i+1))*Pent(i)/qim) if i < 4 else 0.0
    report(f'[Q={Qn}] Remark 4: S = sum of simple fractions on |z| = 1 (max error {np.max(np.abs(S - frac(w))):.1e})',
           np.max(np.abs(S - frac(w))) < 1e-9)
    report('  control: w_i without the -1 fails', np.max(np.abs(S - frac(wbad))) > 1e-3)
    # 9. Remark 3: q-Gauss form of P145 (iii)
    ok = True
    for n in range(5):
        lhs = 1/(poch(s*Z, n + 1)*poch(s/Z, n + 1))
        rhs = qi**2/(qn(n)*qn(n + 1))*E*sum(poch(s*Z, j)*poch(s/Z, j)*Qn**((n+1)*j)/(qn(j)*poch(Qn**(n+2), j)) for j in range(200))
        ok &= np.max(np.abs(lhs - rhs)) < 1e-10
    report(f'[Q={Qn}] Remark 3: the q-Gauss identity, n <= 4, on |z| = 1', ok)

# 7, pointwise: Pi(z) = sum_k H_k(z) Q^(-k/2) pi_k / (Q)_k at small Q, where it converges
Qn = 0.05; s = Qn**0.5
qi = np.prod([1 - Qn**i for i in range(1, 400)]); qn = lambda n: np.prod([1 - Qn**i for i in range(1, n + 1)])
Zp = np.exp(1j*np.array([0.3, 1.1, 2.0, 2.9]))
Ep = 1/(poch(s*Zp, None)*poch(s/Zp, None))
Sp = sum(qn(n)*Qn**(n+1)/(poch(s*Zp, n + 1)*poch(s/Zp, n + 1)) for n in range(300))
gam = lambda n: sum(Qn**(j*(n - 1 - j)) for j in range(n))
Lp = lambda x: sum(gam(n)*x**n for n in range(1, 500))
rhs = Ep*(Sp + Lp(s*Zp) + Lp(s/Zp))
terms = [Hz(k, Zp)*Qn**(-k/2)*ev(PI[k])/qn(k) for k in range(KS + 1)]
Pi = sum(terms)
print(f'   Pi(z) series: |last terms| {np.max(np.abs(terms[-1])):.1e}, {np.max(np.abs(terms[-2])):.1e}')
report(f'[Q={Qn}] Corollary 29 (a) pointwise at four points of |z| = 1 (max error {np.max(np.abs(Pi - rhs)):.1e})',
       np.max(np.abs(Pi - rhs)) < 1e-9)
print('ALL OK' if ok_all else 'SOME FAILED')
