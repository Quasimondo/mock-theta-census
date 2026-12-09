"""Independent check of addendum v201 (Claude Opus, 9 Dec 2026): Theorem 103 of v96 by the recurrence, the size at large kappa and
one vanishing sum. Own code; Theta (triple product), E (double series), H_kappa, the double sums A'_j and the cone sums of my
psi_star/v198/check_v198.py (definitions exec'd). Nothing from first.py. Exact; series in s = Q^{1/2} below s^S3 (Q^30).
  1. Lemma P216: the Laurent coefficients of Theta E^2 against (z^-1 - z)(L(sz) - L(s/z))/(s (Q)_inf), |N| <= 16.
  2. Lemma P217 (a): sum_kappa y_kappa/(Q)_kappa = 0, all y_kappa from the constant terms (kappa < 30);
     (b): sum_kappa Q^kappa A'_{-kappa}/(Q)_kappa = 0, A' from its definition.
  3. Lemma P218 (N <= 14) and Theorem 212 (kappa <= 12); the size of -A'_{-kappa} (Lemma P207 (iii) of v195).
  4. H g* - G h* = -1 (the constant term is what the proof uses; the whole series is Remark 2).
  5. Theorem 213: y_kappa = -Q^kappa A'_{-kappa}, kappa <= 14; y_0 = 2 P1, y_1 = 2 Q P3 (Lemma P130 of v149) with the cone sums;
     so 2 P1 = -A'_0 and 2 P3 = -A'_-1 (Theorem 103).
  6. The recurrence y_{k+2} = Q^{k+2}(y_k + 2) + Q y_{k+1} used in the proof, k <= 12."""
import os, sys
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
SRC198 = open(os.path.join(HERE, "..", "v198", "check_v198.py")).read()
exec(SRC198.split('# ---------- 1. Lemma P210')[0])
exec('# ---------- helpers in s' + SRC198.split('# ---------- helpers in s')[1].split('# ---------- 2. Lemma P211')[0])
exec('# ---------- 3.' + SRC198.split('# ---------- 3.')[1].split('yt = {}')[0])
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
def ordS(p):
    c = p.coeffs(); return next((i for i, x in enumerate(c) if x != 0), 10**9)
def shiftdown(p, e):
    c = p.coeffs(); assert all(x == 0 for x in c[:e]), 'order'; return fmpq_poly(c[e:]) if len(c) > e else fmpq_poly(0)
Qinf = Qp(S3, S3)
gam = lambda n: sum((smono(2*b*(n - 1 - b)) for b in range(n)), fmpq_poly(0))      # gamma_n = sum_b Q^{b(n-1-b)}
Lz = {n: tr(gam(n)*smono(n), S3) for n in range(1, S3)}                           # L(sz): coefficient of z^n
# ---------- 1. Lemma P216
E2 = zmul(Ez, Ez); TE2 = zmul(Th, E2)
Lanti = {}
for n, v in Lz.items(): Lanti[n] = Lanti.get(n, fmpq_poly(0)) + v; Lanti[-n] = Lanti.get(-n, fmpq_poly(0)) - v
rhs = zmul({-1: fmpq_poly([1]), 1: fmpq_poly([-1])}, Lanti)
iQ = inv(Qinf, S3)
ok = True
for N in range(-16, 17):
    l = TE2.get(N, fmpq_poly(0)); r = tr(rhs.get(N, fmpq_poly(0))*iQ, S3 + 2)
    ok &= tr(tr(smono(1)*l, S3) - r, S3 - 2) == 0                                   # s Theta E^2 = (z^-1 - z)(...)/(Q)_inf
report('1. Lemma P216: s Theta E^2 = (z^-1 - z)(L(sz) - L(s/z))/(Q)_inf, coefficients of z^N, |N| <= 16', ok)
# ---------- y_kappa
def ycon(kap):
    HL = zmul(Hk(kap), Lz); tot = fmpq_poly(0)
    for e, v in HL.items():
        if -e in ThE: tot += tr(ThE[-e]*v, S3)
    return tr(smono(kap)*tot, S3)
Y = {kap: ycon(kap) for kap in range(0, 30)}
okr = all(tr(Y[k_ + 2] - smono(2*k_ + 4)*(Y[k_] + 2) - smono(2)*Y[k_ + 1], S3 - 4) == 0 for k_ in range(0, 13))
# ---------- 2. Lemma P217
sa = sum((tr(Y[k_]*iq(k_, S3), S3) for k_ in range(0, 30)), fmpq_poly(0))
sb = fmpq_poly(0)
for k_ in range(0, 30):
    sb += tr(smono(2*k_)*tr(from_q_list(A1(-k_), 0, S3)*iq(k_, S3), S3), S3)
sc = sum(((-1)**k_*tr(smono(2*k_)*tr(from_q_list(A1(-k_), 0, S3)*iq(k_, S3), S3), S3) for k_ in range(0, 30)), fmpq_poly(0))
report('2 control: at w = -1 the sum over the double sums is not 0 (Remark 3: 2Q - 2Q^2 + ...)', tr(sc, S3) != 0 and [int(c) for c in sc.coeffs()[:8]] == [0, 0, 2, 0, -2, 0, 2, 0])
report(f'2. Lemma P217 (a) sum y_k/(Q)_k = 0 and (b) sum Q^k A\'_(-k)/(Q)_k = 0, below Q^{S3//2}', tr(sa, S3) == 0 and tr(sb, S3) == 0)
# ---------- 3. sizes
D = sum((tr(smono(2*n)*inv(1 - smono(2*n), S3), S3) for n in range(1, S3//2 + 1)), fmpq_poly(0))
IQ2 = inv(tr(Qinf*Qinf, S3), S3); Q2 = tr(Qinf*Qinf, S3)
def fL(N):
    tot = fmpq_poly(0)
    for n in range(1, S3):
        if N - n in Ez: tot += tr(Lz[n]*Ez[N - n], S3)
    return tr(tot, S3)
ok3 = True; info = []
for N in range(1, 15):
    lim = S3 - 2*N
    phi = shiftdown(tr(Q2*fL(N), S3), N); o1 = ordS(phi - (2*N - 1) - D)
    psi = shiftdown(tr(Q2*fL(-N), S3), N); o2 = ordS(psi - D)
    ok3 &= min(o1, lim) >= min(2*N - 2, lim) and min(o2, lim) >= min(2*N + 4, lim); info.append((o1//2 if o1 < 10**8 else None))
o12 = []; o207 = []
for kap in range(1, 13):
    lim = S3 - 2*kap
    eta = shiftdown(Y[kap], 2*kap); o = ordS(eta - (2*kap - 1) + 2*D); o12.append(o//2 if o < 10**8 else None)
    ok3 &= min(o, lim) >= min(2*kap - 2, lim)
    a = -from_q_list(A1(-kap), 0, S3); oa = ordS(a - (2*kap - 1) + 2*D); o207.append(oa//2 if oa < 10**8 else None)
    ok3 &= min(oa, lim) >= min(2*kap - 2, lim)
report(f'3. Lemma P218 (phi_L: orders {info[:8]}...), Theorem 212 (orders {o12}), -A\'_(-k) = 2k - 1 - 2D + O(Q^(k-1)) (orders {o207})', ok3)
# ---------- 4. H g* - G h*
LQs = S3
g = [fmpq_poly(0), fmpq_poly([1])]; h = [fmpq_poly([1]), fmpq_poly(0)]
for k_ in range(0, 40):
    g.append(tr(g[-1] + smono(2*k_)*g[-2], S3)); h.append(tr(h[-1] + smono(2*k_)*h[-2], S3))
G = g[-1]; H = h[-1]
gs = sum((tr(smono(2*k_)*tr(g[k_]*iq(k_, S3), S3), S3) for k_ in range(0, 35)), fmpq_poly(0))
hs = sum((tr(smono(2*k_)*tr(h[k_]*iq(k_, S3), S3), S3) for k_ in range(0, 35)), fmpq_poly(0))
det = tr(H*gs - G*hs, S3)
RR_G = sum((tr(smono(2*n*n)*iq(n, S3), S3) for n in range(0, 6)), fmpq_poly(0))
report('4. H g* - G h* = -1 below Q^30 (constant term -1 is what the proof uses); G is the Rogers-Ramanujan series', det == fmpq_poly([-1]) and tr(G - RR_G, S3) == 0)
# ---------- 5. Theorem 213, Theorem 103
ok5 = all(tr(Y[k_] + tr(smono(2*k_)*from_q_list(A1(-k_), 0, S3), S3), S3) == 0 for k_ in range(0, 15))
P1 = frac_s(cone2(5, 3, 3, 1, 40)); P3 = frac_s(cone2(5, 3, 1, 1, 40))
ok5b = tr(Y[0] - 2*P1, S3) == 0 and tr(Y[1] - 2*tr(smono(2)*P3, S3), S3) == 0
ok5c = tr(2*P1 + from_q_list(A1(0), 0, S3), S3) == 0 and tr(2*P3 + from_q_list(A1(-1), 0, S3), S3) == 0
report('5. Theorem 213: y_k = -Q^k A\'_(-k), k <= 14; y_0 = 2 P1, y_1 = 2 Q P3 (cone sums); 2 P1 = -A\'_0, 2 P3 = -A\'_-1 (Theorem 103)', ok5 and ok5b and ok5c)
report('6. the recurrence y_(k+2) = Q^(k+2)(y_k + 2) + Q y_(k+1), k <= 12', okr)
# ---------- 7. Lemma P219 (added to v201 after the first check): r_k = (-1)^k Q^{k(k-1)/2} F(Q^k) = G h_k - H g_k, and the Durfee square
def Fx(kq):                                        # F(Q^k) = sum_n Q^{kn + n^2}/(Q)_n
    return sum((tr(smono(2*(kq*n + n*n))*iq(n, S3), S3) for n in range(0, 8) if kq*n + n*n < S3//2), fmpq_poly(0))
ok7 = all(tr((-1)**k_*tr(smono(k_*(k_ - 1))*Fx(k_), S3) - (tr(G*h[k_], S3) - tr(H*g[k_], S3)), S3) == 0 for k_ in range(0, 14))
durfee = tr(Qinf*sum((tr(smono(2*n*n)*tr(iq(n, S3)*iq(n, S3), S3), S3) for n in range(0, 6)), fmpq_poly(0)), S3)
report('7. Lemma P219: r_k = (-1)^k Q^(k(k-1)/2) F(Q^k) = G h_k - H g_k (k <= 13), (Q)_inf sum Q^(n^2)/(Q)_n^2 = 1, G h* - H g* = 1', ok7 and durfee == fmpq_poly([1]) and tr(G*hs - H*gs, S3) == fmpq_poly([1]))
print('ALL OK' if ok_all else 'SOME FAILED')
