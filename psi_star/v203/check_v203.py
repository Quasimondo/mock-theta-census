"""Independent check of addendum v203 (Claude Opus, 10 Dec 2026). Own code (sympy; python-flint for the constant terms); nothing
from weights.py.
 1. Lemma P223: the closed form against the recurrence psi~_{r+1} = Z~ psi~_r - Q^{-1} psi~_{r-1} of v202 (my own implementation of
    the recurrence, as in check_v202.py), r <= 14; the same in the variable q (the form after Corollary 66).
 2. Corollary 66 for r <= 14.
 3. Lemma P224 (i): (star) for W and for I, j, j' <= 4; T defined on the basis W_{J,0} reproduces T W_{j,j'} = I_{j,j'} for J <= 6.
    (ii): T(Z_q W_{j,j'}) = (1/x + qx) I_{j,j'} for j, j' <= 3, with T computed on the basis W_{J,0}.
 4. Corollary 65 (Observation M80): T psi_r = D_r for r <= 9.
 5. Observation M81: h_kappa = Q^{kappa/2} CT[Theta E H_kappa theta] from the definition (series in s = Q^{1/2}), kappa <= 8:
    h_{kappa+2} = (Q^2 + Q^{kappa+2}) h_kappa and the first terms of h_0, h_1, below Q^36."""
import sympy as sp
from flint import fmpq_poly, fmpq
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
Q, q, x = sp.symbols('Q q x')
# ---------- 1, 2. the weights
def psit(R):                       # psi~_r by the recurrence of v202 in Q: Z~ m = (x/Q + 1/x) m - (x/Q - Q/x) m(x/Q)
    ps = [sp.Integer(0), sp.Integer(1)]
    for r in range(1, R):
        m = ps[r]
        Zm = (x/Q + 1/x)*m - (x/Q - Q/x)*m.subs(x, x/Q)
        ps.append(sp.expand(Zm - ps[r - 1]/Q))
    return ps
PS = psit(15)
def gbin(n, t, B):
    if t < 0 or t > n: return sp.Integer(0)
    num = sp.Mul(*[(1 - B**(n - i)) for i in range(t)]); den = sp.Mul(*[(1 - B**(i + 1)) for i in range(t)])
    return sp.cancel(num/den)
def poch(a, base, n): return sp.Mul(*[(1 - a*base**i) for i in range(n)])
def closed(r):
    return sum((-1)**t*Q**(t*t)*poch(-Q, Q, r - 1 - 2*t)*gbin(r - 1 - t, t, Q**2)*x**(-(r - 1 - 2*t)) for t in range(0, (r - 1)//2 + 1))
report('1. Lemma P223: closed form = the recurrence of v202, r <= 14', all(sp.expand(sp.expand(closed(r)) - PS[r]) == 0 for r in range(1, 15)))
def closed_q(r):
    return sum((-1)**t*q**(t*(t + 1) - r*(r - 1)//2)*poch(-q, q, r - 1 - 2*t)*gbin(r - 1 - t, t, q**2)*x**(-(r - 1 - 2*t)) for t in range(0, (r - 1)//2 + 1))
report('1. the form in q (psi_r = psi~_r at Q = 1/q), r <= 12', all(sp.simplify(PS[r].subs(Q, 1/q) - closed_q(r)) == 0 for r in range(1, 13)))
gam = lambda r: sum(Q**(b*(2*r - 1 - b)//2) for b in range(r))
report('2. Corollary 66, r <= 14', all(sp.expand(closed(r).subs(x, 1) - gam(r)) == 0 for r in range(1, 15)))
# ---------- 3, 4. the map T
def qp(a, n): return sp.Mul(*[(1 - a*q**i) for i in range(n)])
def W(j, jp): return x**(-(j + jp))*sp.Mul(*[(1 - x*q**i) for i in range(1, j + 1)])*sp.Mul(*[(1 + x*q**i) for i in range(1, jp + 1)])
def Iimg(j, jp):
    J = j + jp
    return q**sp.Rational(J*(J + 1), 2)/sp.Mul(*[(1 + q**i) for i in range(1, J + 1)])*x**(-J)*sp.Mul(*[(1 - x*q**(1 - j + i)) for i in range(2*j)])*sp.Mul(*[(1 + x*q**(1 - jp + i)) for i in range(2*jp)])
okstar = all(sp.simplify(W(j, jp + 1) - W(j + 1, jp) - (q**(j + 1) + q**(jp + 1))*W(j, jp)) == 0 and
             sp.simplify(Iimg(j, jp + 1) - Iimg(j + 1, jp) - (q**(j + 1) + q**(jp + 1))*Iimg(j, jp)) == 0 for j in range(5) for jp in range(5))
def Tmap(poly):          # expand in the basis W_{J,0} (lowest power x^{-J} first) and apply T
    poly = sp.expand(poly); out = 0
    for _ in range(60):
        if poly == 0: break
        pl = sp.Poly(sp.expand(poly*x**40), x)
        J = 40 - min(m[0] for m in pl.monoms())
        b = sp.expand(W(J, 0)); cb = sp.Poly(sp.expand(b*x**40), x).coeff_monomial(x**(40 - J))
        fac = sp.cancel(pl.coeff_monomial(x**(40 - J))/cb)
        out += fac*Iimg(J, 0); poly = sp.expand(sp.cancel(sp.expand(poly - fac*b)))
    return sp.simplify(out)
okT = all(sp.simplify(Tmap(W(j, jp)) - Iimg(j, jp)) == 0 for j in range(0, 5) for jp in range(0, 5) if j + jp <= 6)
report('3. Lemma P224 (i): (star) for W and I (j, j\' <= 4); T on the basis W_{J,0} gives T W_{j,j\'} = I_{j,j\'} for j + j\' <= 6', okstar and okT)
Zq = lambda f: (q*x + 1/x)*f - (q*x - 1/(q*x))*f.subs(x, q*x)
ok2 = all(sp.simplify(Tmap(Zq(W(j, jp))) - (1/x + q*x)*Iimg(j, jp)) == 0 for j in range(4) for jp in range(4))
report('3. Lemma P224 (ii): T(Z_q W_{j,j\'}) = (1/x + qx) I_{j,j\'}, j, j\' <= 3', ok2)
D = lambda r: x**(1 - r)*sum((q*x*x)**t for t in range(r))
ok65 = all(sp.simplify(Tmap(sp.expand(PS[r].subs(Q, 1/q))) - D(r)) == 0 for r in range(1, 10))
report('4. Corollary 65 (Observation M80): T psi_r = D_r, r <= 9', ok65)
# ---------- 5. the constant terms h_kappa, series in s
S = 74                                                   # below s^S = Q^37
def tr(p, n=S): return p.truncate(n)
def smono(e, c=1): return fmpq_poly([0]*e + [c]) if 0 <= e < S else fmpq_poly(0)
def sinv(a):
    c = [fmpq(v) for v in a.coeffs()] + [fmpq(0)]*S
    out = [fmpq(1)/c[0]]
    for n in range(1, S):
        out.append(-sum((c[k]*out[n - k] for k in range(1, n + 1) if c[k] != 0), fmpq(0))/c[0])
    return fmpq_poly(out)
def Qp(n):                                               # (Q;Q)_n in s
    r = fmpq_poly([1])
    for i in range(1, n + 1): r = tr(r*(fmpq_poly([1]) - smono(2*i)))
    return r
iQp = [sinv(Qp(n)) for n in range(S)]
Edict = {}                                               # E = 1/((sz)(s/z)) = sum_{i,j} s^{i+j} z^{i-j}/((Q)_i (Q)_j)
for i in range(S):
    for j in range(S - i):
        Edict[i - j] = Edict.get(i - j, fmpq_poly(0)) + tr(smono(i + j)*tr(iQp[i]*iQp[j]))
def gbs(n, m):                                           # Gaussian binomial [n; m]_Q in s
    return tr(Qp(n)*tr(iQp[m]*iQp[n - m]))
def Theta():                                             # (1 - z^{-2}) sum_k (-1)^k Q^{k(k-1)/2} z^{2k}
    th = {}
    for k in range(-20, 21):
        e = k*(k - 1)
        if e >= S: continue
        for sh, sg in ((0, 1), (-2, -1)):
            th[2*k + sh] = th.get(2*k + sh, fmpq_poly(0)) + smono(e, (-1)**(k % 2)*sg)
    return th
TH = Theta()
def zmul(A, B):
    out = {}
    for a, ca in A.items():
        for b, cb in B.items():
            out[a + b] = tr(out.get(a + b, fmpq_poly(0)) + ca*cb)
    return out
def h(kap, extra):                                       # s^kap CT[Theta E H_kap * extra], extra = dict z^n -> series
    Hk = {kap - 2*m: gbs(kap, m) for m in range(kap + 1)}
    TH_H = zmul(TH, Hk)
    tot = fmpq_poly(0)
    for n, cn in extra.items():                          # coefficient of z^{-n} in Theta H E
        acc = fmpq_poly(0)
        for a, ca in TH_H.items():
            d = -n - a
            if d in Edict: acc += ca*Edict[d]
        tot += tr(tr(acc)*cn)
    return tr(smono(kap)*tr(tot))
vartheta = {n: smono(n*n) for n in range(-9, 10) if n*n < S}
hs = [h(kap, vartheta) for kap in range(0, 9)]
cut = S - 12
okr = all(tr(hs[k + 2], cut) == tr(tr((smono(4) + smono(2*k + 4))*hs[k]), cut) for k in range(0, 7))
h0 = [int(c) for c in hs[0].coeffs()[:12:2]]; h1 = [int(c) for c in hs[1].coeffs()[:12:2]]
report(f'5. Observation M81: h_(kappa+2) = (Q^2 + Q^(kappa+2)) h_kappa for kappa <= 6, h from the definition, below Q^{cut//2}; h0 = {h0}..., h1 = {h1}...', okr and h0[:6] == [2, 2, -2, 0, 0, -2] and h1[:3] == [0, 4, 0])
print('ALL OK' if ok_all else 'SOME FAILED')
