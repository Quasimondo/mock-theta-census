"""Independent check of addendum v199 (Claude Opus, 9 Dec 2026). Own code; the constant-term machinery (Theta from the triple
product, E as a double series, H_kappa, L~), the cone sums, X_L, C and the row sums are those of my psi_star/v198/check_v198.py
(exec'd from there, definitions only). Nothing from recur.py. Exact.
  1. (P1), (P2) and the relation (G4)_i = Delta_i + (Q^{i+1} - Q) Delta_{i-1} of the inhomogeneous terms, symbolically.
  2. x~_m from its definition Q^{m/2} CT[Theta H_m L~(sz)] against the sum over j; Lemma P212 for m <= 12.
  3. Lemma P213 for i <= 10 (G~_i from the x~).
  4. Theorem 209 for kappa <= 12 (y~ from the constant terms).
  5. Corollary 60 for k <= 4, all l, all rows r: W from the two cone sums of (4, 3) and the recurrence, against the cone sums of
     (2k+2, 2k+1); so without the lattice values V and without (H).
  6. (H1), (H2) in the explicit form against sigma(-Q), sigma*(Q^2); the literature statement sigma*(-q) on the positive cone."""
import os, sys
from fractions import Fraction as Fr
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__))
SRC198 = open(os.path.join(HERE, "..", "v198", "check_v198.py")).read()
exec(SRC198.split('# ---------- 1. Lemma P210')[0])
exec('# ---------- helpers in s' + SRC198.split('# ---------- helpers in s')[1].split('# ---------- 2. Lemma P211')[0])
exec('# ---------- 3.' + SRC198.split('# ---------- 3.')[1].split('yt = {}')[0])
exec('sig_star2 = [0]*LQ' + SRC198.split('sig_star2 = [0]*LQ')[1].split('c21 = cone2')[0])
fN = SRC198.split('def frakN_V(k, r, rho):')[1].split('ok = True; cnt = 0')[0]
exec('def frakN_W(WW, k, r, rho):' + fN.replace('Vs[kap]', 'WW[kap]'))
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
# ---------- 1.
X_, M_, Q_ = sp.symbols('X M Q')
S = lambda x: 1 + x - M_*x**2
c = (1 - M_*X_**2)/X_**2 - (1 - M_*X_)*(1 - Q_*M_*X_**2) - Q_*M_*X_**2*(1 - M_*X_)*(1 - Q_*M_*X_)*(1 - Q_**2*M_*X_**2)
d = (1 - M_*X_**2)/X_**2 + (1 - M_*X_)*(1 - Q_*M_*X_)*(1 - Q_**2*M_*X_**2)
P1 = sp.simplify(sp.expand(X_**2*c - (1 - X_)*S(X_) - Q_**2*M_**2*X_**5*(1 - M_*X_)*S(Q_*X_))) == 0
P2 = sp.simplify(sp.expand((1 - X_)*S(X_) - X_**2*d + 2*X_**2*(1 - M_*X_) - Q_*M_*X_**3*(1 - M_*X_)*S(Q_*X_))) == 0
# (G4) minus 2Q^2 delta = Delta_i + (Q^{i+1} - Q) Delta_{i-1} as an identity in G~_{i-1..i+2} and Q, q_i = Q^i, P_i = (Q)_i, (Q)_{i-1} = P_i/(1 - q_i)
g = sp.symbols('g0:4'); qi, Pi = sp.symbols('qi Pi')
D = lambda a, b, cc, qq, PP: cc + (Q_ + Q_**2*qq)*b - Q_**2*qq*a - 2*Q_**2*qq*PP
G4 = g[3] + (1 + Q_)*Q_*qi*g[2] + (Q_**2*qi**2 - Q_**2 - Q_**2*qi)*g[1] + Q_**2*qi*(1 - qi)*g[0]
rhs = D(g[1], g[2], g[3], qi, Pi) + (Q_*qi - Q_)*D(g[0], g[1], g[2], qi/Q_, Pi/(1 - qi))
G4ok = sp.simplify(sp.expand(G4 - rhs)) == 0
report('1. (P1), (P2) and (G4)_i = Delta_i + (Q^{i+1} - Q) Delta_{i-1} (i >= 1), symbolically', P1 and P2 and G4ok)
# ---------- 2. x~_m (in s, below s^S3)
def xt_def(m):
    HL = zmul(Hk(m), Lt); tot = fmpq_poly(0)
    for e, v in HL.items():
        if -e in Th: tot += tr(Th[-e]*v, S3)
    return tr(smono(m)*tot, S3)
def emj(m, j):                                     # e_{m,j} as an s-series
    if j == 0: return fmpq_poly([2]) if m == 0 else Qp(m, S3)
    return tr((1 - smono(2*(m + 2*j)))*tr(Qp(m + j - 1, S3)*iq(j, S3), S3), S3)
def xt_sum(m):
    tot = fmpq_poly(0)
    for j in range(0, 12):
        if j*(j + 1) >= S3: break
        tot += (-1)**j*tr(smono(j*(j + 1))*tr(emj(m, j)*gt(m + 2*j), S3), S3)
    return tr(smono(2*m)*tot, S3)
def phi1(m):                                       # phi_m(1) = sum_j (-1)^j Q^{j(j+1)/2} [m+j; j]
    tot = fmpq_poly(0)
    for j in range(0, 12):
        if j*(j + 1) >= S3: break
        tot += (-1)**j*tr(smono(j*(j + 1))*dQ(gb(m + j, j), S3), S3)
    return tot
XT = {m: xt_def(m) for m in range(0, 16)}
cut = S3 - 6
okd = all(tr(XT[m] - xt_sum(m), cut) == 0 for m in range(0, 14))
okr = all(tr(XT[m + 2] - smono(2*(m + 2))*XT[m] + smono(2)*XT[m + 1] - 2*tr(smono(2*(m + 2))*tr(Qp(m, S3)*phi1(m), S3), S3), cut) == 0 for m in range(0, 13))
report(f'2. x~_m: the definition (constant term) equals the sum over j, m <= 13; Lemma P212, m <= 12 (below s^{cut})', okd and okr)
# ---------- 3. Lemma P213
def Gt(i):
    return tr(sum((tr(XT[i + l]*iq(l, S3), S3) for l in range(0, 16 - i) if 2*(i + l) < S3 + 10), fmpq_poly(0)), S3)
GT = {i: Gt(i) for i in range(0, 13)}
# x~_m has order >= m (in Q), so G~_i is reliable below Q^(16) only; compare below s^(2*15)
c3 = 30
ok3 = all(tr(GT[i + 2] + (smono(2) + smono(2*(i + 2)))*GT[i + 1] - smono(2*(i + 2))*GT[i] - 2*tr(smono(2*(i + 2))*Qp(i, S3), S3), c3) == 0 for i in range(0, 11))
report(f'3. Lemma P213, i <= 10 (below s^{c3}, the order to which the sums over l are complete)', ok3)
# ---------- 4. Theorem 209
YT = {kap: ytilde(kap) for kap in range(0, 15)}
ok4 = all(tr(YT[k_ + 2] - (smono(4) + smono(2*k_ + 4))*YT[k_] - 2*smono(2*k_ + 4), cut) == 0 for k_ in range(0, 13))
report(f'4. Theorem 209: y~_(k+2) = (Q^2 + Q^(k+2)) y~_k + 2 Q^(k+2), k <= 12 (below s^{cut})', ok4)
# ---------- 5. Corollary 60
c21 = cone2(4, 3, 2, 1, B + 5); c01 = cone2(4, 3, 0, 1, B + 5)
W = {0: -frac_s(c21)*fmpq(1, 2), 1: -tr(smono(2)*frac_s(c01))*fmpq(1, 2)}
KAPW = SB + 6
for kap in range(0, KAPW):
    W[kap + 2] = tr((smono(4) + smono(2*kap + 4))*W[kap] - smono(2*kap + 4))
ok5 = True; cnt = 0
for k in range(1, 5):
    P = 2*k + 1; p = P + 1
    KAP = KAPW
    FN = {(r, rho): frakN_W(W, k, r, rho) for r in range(1, k + 2) for rho in range(1, k + 1)}
    for l in range(1, k + 1):
        be = P - 2*l
        Cl = {rho: tr(frac_s({Fr(e) + Fr((l - rho)**2 + l - 1, 2): (-1)**((l - rho) % 2)*v for e, v in Nk(k, rho, 2*l, B + 5).items()})*iq(SB)) for rho in range(1, k + 1)}
        for r in range(1, k + 2):
            lhs = tr(sum((tr(Cl[rho]*FN[(r, rho)]) for rho in range(1, k + 1)), fmpq_poly(0)))
            rhs = tr(frac_s({e + Fr(r - 1, 2): -Fr(1, 2)*v for e, v in cone2(p, P, 2*k + 2 - 2*r, be, B + 2).items()}))
            ok5 &= tr(lhs - rhs, SB - k - 4) == 0; cnt += 1
report(f'5. Corollary 60: W from the two cone sums of (4, 3) and the recurrence; sum_rho C N_(r,rho)[W] = -1/2 Q^((r-1)/2) N^-, k <= 4, all l, r ({cnt} identities), below about Q^{B - 4}', ok5)
# ---------- 6. (H1), (H2) explicit; the literature form on the positive cone
H1 = {}; H2 = {}; lit = {}
for nu in range(-40, 41):
    for n in range(-40, 41):
        if abs(8*n) < abs(6*nu + 1):
            e = nu*(3*nu + 1)//2 - 2*n*n
            if 0 <= e < 100: H1[e] = H1.get(e, 0) + (-1)**((nu + n) % 2)
        if abs(8*n + 2) < abs(6*nu + 1):
            e = nu*(3*nu + 1)//2 - n*(2*n + 1)
            if 0 <= e < 100: H2[e] = H2.get(e, 0) + (-1)**((nu + n) % 2)
for n in range(1, 40):
    for nu in range(-n, n):
        e = 2*n*n - nu*(3*nu + 1)//2
        if e < 100: lit[e] = lit.get(e, 0) + 2*(-1)**((n + nu) % 2)
sstar_m = [0]*100                                  # sigma*(-q) = -2 sum (-q)^{n+1} (q^2;q^2)_n
for n in range(0, 99):
    t = [1] + [0]*99
    for i in range(1, n + 1):
        e = 2*i
        t = [t[x] - (t[x - e] if x >= e else 0) for x in range(100)]
    for x in range(100 - n - 1): sstar_m[x + n + 1] += -2*(-1)**(n + 1)*t[x]
okH = all(H1.get(i, 0) == sigm[i] for i in range(100)) and all(H2.get(i, 0) == sig_star2[i] for i in range(100)) and all(lit.get(i, 0) == sstar_m[i] for i in range(100))
report('6. (H1) = sigma(-Q), (H2) = sigma*(Q^2) in the explicit forms; sigma*(-q) = 2 sum_{n>=1, -n<=nu<n} ... (literature), below Q^100', okH)
print('ALL OK' if ok_all else 'SOME FAILED')
