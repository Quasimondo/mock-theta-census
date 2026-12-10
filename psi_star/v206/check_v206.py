"""Independent check of addendum v206 (Claude Opus, 10 Dec 2026). Own code (python-flint, exact rational series); nothing from quad.py.
All identities in Z[[Q]] or Q[[Q]], compared below Q^L.
 1. Lemma P227 (1 <= l <= 12) and T_0 = -sigma*(Q)/2; the recurrence (1 - Q^{2l}) Phi_l = Phi_{l-1} - Q^l of the coefficients of a^l.
 2. Lemma P228 and Theorem 216: Phi(a) (both forms) = R(a) = the sum-of-tails form, at a = 0, 2, 1/3, -5/2, -7, -1, -Q, Q^3 - 2.
 3. Lemma P229: W2(Q) = -2R(-1), L(Q) = R(-Q).
 4. Lemma P230 (I), (II) for -8 <= j <= 8 (Omega(M) oriented for M < 0; its relation Omega(M+1) = Q^{M+1}(Omega(M) + 2) checked first).
 5. Corollary 69: A_0 = -2W2, B_0 = 2L, B_1 = -2W2 - 2L, A_1 = Q(2 + 2W2 + 4L); the two sums of tails of item 5.
 6. The literature identities as used: LL(q) = L(-q), Lovejoy (2.11), (2.16); W1 = N+, W2 = N- for 2r1^2 - r2^2 (Remark 2).
 7. Observation M83: the summand of M3 at q = 1/Q (sympy, n <= 6) and N3 = 1/2 N- with the edge weight 1/2; M3 = 1/2 N+."""
import sympy as sp
from fractions import Fraction as Fr
from flint import fmpq_poly, fmpq
L = 150
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
def tr(p, n=L): return p.truncate(n)
def mono(e, c=1): return fmpq_poly([0]*e + [c]) if 0 <= e < L else fmpq_poly(0)
ONE = mono(0)
def mul(a, b): return tr(a*b)
def inv(a):                        # power series inverse below Q^L (a(0) != 0)
    c = [fmpq(x) for x in a.coeffs()] + [fmpq(0)]*L
    out = [fmpq(1)/c[0]]
    for n in range(1, L):
        s_ = sum((c[k]*out[n - k] for k in range(1, n + 1) if c[k] != 0), fmpq(0))
        out.append(-s_/c[0])
    return fmpq_poly(out)
def prod(fs):
    r = ONE
    for f in fs: r = mul(r, f)
    return r
def poch(a, e, base, n):            # prod_{i<n} (1 - a Q^{e + base*i}), a a rational number or a series
    a = a if isinstance(a, fmpq_poly) else fmpq_poly([a])
    return prod(ONE - mul(a, mono(e + base*i)) for i in range(n) if e + base*i < L or True)
def pinf(a, e, base): return poch(a, e, base, max(0, (L - e)//base + 2))
sig_star = tr(-2*sum((mul(mono(n + 1), poch(1, 2, 2, n)) for n in range(L)), fmpq_poly(0)))
def S(N): return sum((mono((N + 1 - d)*(2*d - 1)) for d in range(1, N + 1)), fmpq_poly(0))
SN = [S(N) for N in range(L + 2)]
Qinf = pinf(1, 1, 1)
# 1. Lemma P227
T = [tr(sum((mul(mul(pinf(1, N + 1, 1), mono(N*l)), SN[N]) for N in range(1, L)), fmpq_poly(0))) for l in range(0, 14)]
ok = T[0] == tr(-sig_star/2)
for l in range(1, 13): ok &= mul(ONE + mono(l), T[l]) == tr(T[l - 1] - mul(mono(l), poch(1, 1, 1, l - 1)))
Ph = [mul(T[l], inv(poch(1, 1, 1, l))) for l in range(13)]
ok2 = all(mul(ONE - mono(2*l), Ph[l]) == tr(Ph[l - 1] - mono(l)) for l in range(1, 13))
report('1. Lemma P227 (1 <= l <= 12), T_0 = -sigma*/2, and (1 - Q^{2l}) Phi_l = Phi_{l-1} - Q^l', ok and ok2)
# 2. Theorem 216, Lemma P228
def R(a):
    a = a if isinstance(a, fmpq_poly) else fmpq_poly([a])
    return tr(sum((mul(mul(mono(n + 1), poch(1, 2, 2, n)), inv(poch(a, 1, 2, n + 1))) for n in range(L)), fmpq_poly(0)))
def Phi1(a):
    a = a if isinstance(a, fmpq_poly) else fmpq_poly([a])
    return tr(sum((mul(mul(pinf(1, N + 1, 1), inv(pinf(a, N, 1))), SN[N]) for N in range(1, L)), fmpq_poly(0)))
def Phi2(a):
    a = a if isinstance(a, fmpq_poly) else fmpq_poly([a])
    tot = fmpq_poly(0)
    for c in range(1, L):
        for d in range(1, L):
            e = c*(2*d - 1)
            if e >= L: break
            tot += mul(mono(e), mul(poch(a, 0, 1, c + d - 1), inv(poch(1, 1, 1, c + d - 1))))
    return mul(mul(Qinf, inv(pinf(a, 0, 1))), tr(tot))
def Tails(a):
    a = a if isinstance(a, fmpq_poly) else fmpq_poly([a])
    tot = tr(-sig_star/2)*1
    tot = mul(tot, inv(pinf(a, 0, 2)))
    for i in range(L):
        if 2*i + 1 >= L + 2: break
        tot -= mul(mul(a, mono(2*i + 1)), inv(mul(ONE - mul(a, mono(2*i + 1)), poch(a, 0, 2, i + 1))))
    return tr(tot)
pts = [0, 2, Fr(1, 3), Fr(-5, 2), -7, -1, fmpq_poly([0, -1]), fmpq_poly([-2, 0, 0, 1])]
ok = True; ok28 = True
for a in pts:
    av = fmpq_poly([fmpq(a.numerator, a.denominator)]) if isinstance(a, Fr) else (a if isinstance(a, fmpq_poly) else fmpq_poly([a]))
    r = R(av)
    ok &= r == Phi1(av) == Phi2(av) == Tails(av)
    aQ2 = mul(av, mono(2))
    ok28 &= mul(ONE - av, r) == tr(R(aQ2) - mul(mul(av, mono(1)), inv(ONE - mul(av, mono(1)))))
report('2. Theorem 216: Phi(a) (sum over N; double sum) = R(a) = the sum-of-tails form, a = 0, 2, 1/3, -5/2, -7, -1, -Q, Q^3 - 2', ok)
report('2. Lemma P228 at the same eight a', ok28)
# 3. Lemma P229
W2 = tr(sum((mul(mul(poch(-1, 0, 2, n), mono(n, (-1)**n)), inv(poch(1, 1, 2, n))) for n in range(1, L)), fmpq_poly(0)))
Lq = tr(sum((mul(mul(poch(1, 2, 2, n - 1), mono(n)), inv(poch(-1, 2, 2, n))) for n in range(1, L)), fmpq_poly(0)))
report('3. Lemma P229: W2(Q) = -2R(-1) and L(Q) = R(-Q)', W2 == tr(-2*R(-1)) and Lq == R(fmpq_poly([0, -1])))
# 4. Lemma P230
def Om(M):
    if M >= 0: return sum((mono(m*(2*M + 1 - m)//2) for m in range(1, 2*M + 1)), fmpq_poly(0))
    return -sum((mono(m*(2*M + 1 - m)//2) for m in range(2*M + 1, 1)), fmpq_poly(0))
okO = all(tr(Om(M + 1)) == tr(mul(mono(M + 1) if M + 1 >= 0 else None, Om(M) + 2)) for M in range(-1, 20))
okOn = all(tr(mul(Om(M + 1), mono(-(M + 1)))) == tr(Om(M) + 2) for M in range(-12, -1))   # M + 1 < 0: Q^{-(M+1)} Omega(M+1) = Omega(M) + 2
tauN = [mul(pinf(1, N + 1, 1), inv(pinf(-1, N + 1, 1))) for N in range(L + 12)]
pref = mul(Qinf, inv(pinf(-1, 1, 1)))
wN = [mul(pref, mul(poch(-1, 0, 1, N), inv(poch(1, 1, 1, N)))) for N in range(L + 12)]
def A(j): return tr(sum((mul(wN[N], Om(N + j)) for N in range(0, L + 10)), fmpq_poly(0)))
def B(j): return tr(sum((mul(tauN[N], Om(N + j)) for N in range(0, L + 10)), fmpq_poly(0)))
Aj = {j: A(j) for j in range(-8, 10)}; Bj = {j: B(j) for j in range(-8, 10)}
LL_ = L - 12
c = lambda p: p.truncate(LL_)
okI = all(c(Bj[j] + Bj[j + 1]) == c(Aj[j]) for j in range(-8, 9))
okII = all(c(Aj[j + 1]) == c(mul(mono(j + 1), 2 + Bj[j] - Bj[j + 1])) for j in range(-1, 9))
okIIn = all(c(mul(Aj[j + 1], mono(-(j + 1)))) == c(2 + Bj[j] - Bj[j + 1]) for j in range(-8, -1))
report('4. Omega(M + 1) = Q^{M+1}(Omega(M) + 2) for -12 <= M <= 19 (the oriented convention for M < 0)', okO and okOn)
report('4. Lemma P230 (I), (II) for -8 <= j <= 8, below Q^138', okI and okII and okIIn)
# 5. Corollary 69 and the sums of tails
ok = Aj[0] == tr(-2*W2) and Bj[0] == tr(2*Lq) and c(Bj[1]) == c(-2*W2 - 2*Lq) and c(Aj[1]) == c(mul(mono(1), 2 + 2*W2 + 4*Lq))
report('5. Corollary 69: A0 = -2 W2, B0 = 2 L, B1 = -2 W2 - 2 L, A1 = Q(2 + 2 W2 + 4 L)', ok)
t1 = tr(-sig_star/2 + sum((mul(mono(2*i + 2), mul(pinf(-1, 2*i + 3, 2), inv(ONE + mono(2*i + 2)))) for i in range(L)), fmpq_poly(0)))
t2 = tr(sig_star/2 - sum((mul(mono(2*i + 1), mul(pinf(-1, 2*i + 2, 2), inv(ONE + mono(2*i + 1)))) for i in range(L)), fmpq_poly(0)))
report('5. the two sums of tails (item 5 of the summary)', mul(Lq, pinf(-1, 1, 2)) == t1 and mul(W2, pinf(-1, 2, 2)) == t2)
# 6. literature identities
def cone(cond, expo, sign, weight=lambda n, j: 1, R_=80):
    d = {}
    for n in range(-R_, R_ + 1):
        for j in range(-4*R_, 4*R_ + 1):
            if cond(n, j):
                e = expo(n, j)
                if 0 <= e < L: d[e] = d.get(e, 0) + Fr(sign(n, j))*weight(n, j)
    cs = [0]*L
    for e, v in d.items(): cs[e] = fmpq(v.numerator, v.denominator)
    return fmpq_poly(cs)
W1 = tr(sum((mul(mul(poch(1, 1, 1, n), mono(n*(n + 1)//2, (-1)**n)), inv(poch(-1, 1, 1, n))) for n in range(L)), fmpq_poly(0)))
LL = tr(sum((mul(mul(poch(1, 1, 1, n - 1), mono(n*(n + 1)//2, (-1)**n)), inv(poch(-1, 1, 1, n))) for n in range(1, L)), fmpq_poly(0)))
Lneg = fmpq_poly([x*(-1)**i for i, x in enumerate(Lq.coeffs())])
ok6 = LL == tr(Lneg)
LLcone = cone(lambda n, j: n >= 1 and -n < j <= n, lambda n, j: 2*n*n - j*j, lambda n, j: (-1)**(n + j + 1))
ok6 &= LL == LLcone
N1 = cone(lambda n, j: abs(4*n + 1) > 4*abs(j), lambda n, j: 2*n*n + n - j*j, lambda n, j: (-1)**(n + j))
N2 = cone(lambda n, j: abs(4*n + 1) < 2*abs(j), lambda n, j: j*j - 2*n*n - n, lambda n, j: (-1)**(n + j))
report('6. LL(q) = L(-q), Lovejoy (2.11), and W1 = N+, W2 = N- for 2 r1^2 - r2^2 (Remark 2)', ok6 and W1 == N1 and W2 == N2)
# 7. Observation M83
q, n_ = sp.symbols('q n')
Qs = sp.symbols('Q')
ok7 = True
for n in range(1, 7):
    summ = sp.Mul(*[(1 - q**(2*i)) for i in range(1, n)])*(-1)**n*q**(n*n + n)/sp.Mul(*[(1 + q**i) for i in range(1, 2*n + 1)])
    at = sp.simplify(summ.subs(q, 1/Qs))
    tgt = -Qs**n*sp.Mul(*[(1 - Qs**(2*i)) for i in range(1, n)])/sp.Mul(*[(1 + Qs**i) for i in range(1, 2*n + 1)])
    ok7 &= sp.simplify(at - tgt) == 0
N3 = tr(sum((mul(mul(mono(n), poch(1, 2, 2, n - 1)), inv(poch(-1, 1, 1, 2*n))) for n in range(1, L)), fmpq_poly(0)))
M3 = tr(sum((mul(mul(poch(1, 2, 2, n - 1), mono(n*n + n, (-1)**n)), inv(poch(-1, 1, 1, 2*n))) for n in range(1, L)), fmpq_poly(0)))
w_edge = lambda edge: (lambda n, j: Fr(1, 2)*(Fr(1, 2) if edge(n, j) else 1))
N3c = cone(lambda n, j: abs(j) > 3*abs(n) or (abs(j) == 3*abs(n) and n != 0), lambda n, j: j*j - 3*n*n, lambda n, j: (-1)**(n + j + 1), w_edge(lambda n, j: abs(j) == 3*abs(n)))
M3c = cone(lambda n, j: abs(j) < abs(n) or (abs(j) == abs(n) and n != 0), lambda n, j: 3*n*n - j*j, lambda n, j: (-1)**(n + j + 1), w_edge(lambda n, j: abs(j) == abs(n)))
M3L = cone(lambda n, j: n >= 1 and -n < j <= n, lambda n, j: 3*n*n - j*j, lambda n, j: (-1)**(n + j + 1))
report('7. Observation M83: the summand of M3 at q = 1/Q (n <= 6, sympy); N3 = 1/2 N- with edge weight 1/2; M3 = 1/2 N+; Lovejoy (2.16)',
       ok7 and N3 == N3c and M3 == M3c and M3 == M3L)
print('first coefficients of N3:', N3.coeffs()[:17])
print('ALL OK' if ok_all else 'SOME FAILED')
