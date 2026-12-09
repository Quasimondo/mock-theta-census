"""Independent check of addendum v200 (Claude Opus, 9 Dec 2026). Own code; E(z) as a double series, L~, Theta, H_kappa, the
constant terms, the lattice sums A_j and the cone sums are those of my psi_star/v198/check_v198.py (definitions exec'd). Nothing from
limit.py. Exact; series in s = Q^{1/2} below s^S3 (Q^30).
  1. Lemma P214 (i): E_i = E_-i = s^|i| S(|i|)/(Q)_inf^2, |i| <= 14.
  2. Lemma P214 (ii), (iii): phi(N) - N - R has order >= N, psi(N) - R order >= N + 2, N <= 14, from f = E L~(sz).
  3. Lemma P214 (iv), Lemma P215 (b), sum_i [1 - (Q^i)_inf] = D(Q).
  4. Lemma P215 (a), kappa <= 12, y~ from the constant terms.
  5. Theorem 210: eta_kappa - kappa + 2 D(Q^2) has order >= kappa, kappa <= 12.
  6. the sizes a_kappa = -A_{-kappa} = kappa - 2D(Q^2) + O(Q^{kappa-1}), kappa <= 12, A from its definition.
  7. Theorem 211: y~_kappa = -Q^kappa A_{-kappa}, kappa <= 12.
  8. Corollary 62: N^-_(2,1) = sigma*(Q^2), N^-_(0,1) = sigma(-Q) for (4, 3)."""
import os, sys
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
SRC198 = open(os.path.join(HERE, "..", "v198", "check_v198.py")).read()
exec(SRC198.split('# ---------- 1. Lemma P210')[0])
exec('# ---------- helpers in s' + SRC198.split('# ---------- helpers in s')[1].split('# ---------- 2. Lemma P211')[0])
exec('# ---------- 3.' + SRC198.split('# ---------- 3.')[1].split('yt = {}')[0])
exec('sig_star2 = [0]*LQ' + SRC198.split('sig_star2 = [0]*LQ')[1].split('c21 = cone2')[0])
def emj(m, j):                                     # e_{m,j} of v149 as an s-series
    if j == 0: return fmpq_poly([2]) if m == 0 else Qp(m, S3)
    return tr((1 - smono(2*(m + 2*j)))*tr(Qp(m + j - 1, S3)*iq(j, S3), S3), S3)
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
def ordS(p):                                        # order in s
    c = p.coeffs(); return next((i for i, x in enumerate(c) if x != 0), 10**9)
Qinf = Qp(S3, S3); IQ2 = inv(tr(Qinf*Qinf, S3), S3)
def S_(i):
    return sum((((-1)**j)*smono(j*(j + 1) + 2*j*i) for j in range(0, 12) if j*(j + 1) + 2*j*i < S3), fmpq_poly(0))
ok = all(tr(Ez[i] - tr(smono(abs(i))*tr(S_(abs(i))*IQ2, S3), S3), S3) == 0 and tr(Ez[i] - Ez[-i], S3) == 0 for i in range(-14, 15))
report('1. Lemma P214 (i): E_i = E_-i = s^|i| S(|i|)/(Q)_inf^2, |i| <= 14', ok)
# f_N = sum_n gamma~_n s^n E_{N-n}
def fN(N):
    tot = fmpq_poly(0)
    for n in range(1, S3):
        if N - n not in Ez: continue
        tot += tr(Lt[n]*Ez[N - n], S3)
    return tr(tot, S3)
Q2 = tr(Qinf*Qinf, S3)
R = sum((tr(smono(i*(i + 1))*inv(1 - smono(2*i), S3), S3) for i in range(1, 9)), fmpq_poly(0))
def shiftdown(p, e):                                # p * s^{-e}, p of order >= e
    c = p.coeffs(); assert all(x == 0 for x in c[:e]); return fmpq_poly(c[e:]) if len(c) > e else fmpq_poly(0)
oks = True; info = []
for N in range(1, 15):
    phi = shiftdown(tr(Q2*fN(N), S3), N); o1 = ordS(phi - N - R)
    psi = shiftdown(tr(Q2*fN(-N), S3), N); o2 = ordS(psi - R)
    lim = S3 - 2*N                                  # the shift by s^N costs N orders of s
    oks &= min(o1, lim) >= min(2*N, lim) and min(o2, lim) >= min(2*N + 4, lim); info.append((N, o1//2 if o1 < 10**8 else None, o2//2 if o2 < 10**8 else None))
psi0 = tr(Q2*fN(0), S3)
oks &= ordS(psi0 - R) >= 4
report(f'2. Lemma P214 (ii), (iii): ord_Q(phi(N) - N - R) >= N, ord_Q(psi(N) - R) >= N + 2, N <= 14 (orders found: {info[:6]} ...)', oks)
Dq = sum((tr(smono(2*n)*inv(1 - smono(2*n), S3), S3) for n in range(1, S3//2 + 1)), fmpq_poly(0))
Dq2 = sum((tr(smono(4*n)*inv(1 - smono(4*n), S3), S3) for n in range(1, S3//4 + 1)), fmpq_poly(0))
tails = sum((1 - tr(Qp(S3, S3)*iq(i - 1, S3), S3) for i in range(1, S3//2 + 1)), fmpq_poly(0))   # 1 - (Q^i)_inf, (Q^i)_inf = (Q)_inf/(Q)_{i-1}
b1 = sum((((-1)**j)*tr(smono(j*(j + 1))*iq(j, S3), S3) for j in range(0, 12)), fmpq_poly(0))
b2 = sum((((-1)**j)*j*tr(smono(j*(j + 1))*iq(j, S3), S3) for j in range(0, 12)), fmpq_poly(0))
report('3. Lemma P214 (iv) R = D(Q) - D(Q^2); sum_i [1 - (Q^i)_inf] = D(Q); Lemma P215 (b), both identities',
       tr(R - Dq + Dq2, S3) == 0 and tr(tails - Dq, S3) == 0 and tr(b1 - Qinf, S3) == 0 and tr(b2 + tr(Qinf*Dq, S3), S3) == 0)
YT = {kap: ytilde(kap) for kap in range(0, 14)}
ok4 = True; ok5 = True; ok6 = True; ok7 = True; o5 = []
for kap in range(1, 13):
    eta = shiftdown(YT[kap], 2*kap)                 # Q^{-kappa} y~_kappa
    lim = S3 - 2*kap - 2
    rhs = fmpq_poly(0)
    for j in range(0, 8):
        phipsi = shiftdown(tr(Q2*fN(kap + 2*j), S3 + 0), kap + 2*j) + shiftdown(tr(Q2*fN(-(kap + 2*j)), S3), kap + 2*j)
        rhs += ((-1)**j)*tr(smono(j*(j + 1))*tr(emj(kap, j)*phipsi, S3), S3)
    ok4 &= tr(tr(Q2*eta, S3) - rhs, S3 - (kap + 2*7) - 2*kap - 2) == 0   # the shifts by s^(kappa+2j) and s^(2 kappa) cost orders; j <= 7 has j(j+1) < S3
    d = eta - kap + 2*Dq2; od = ordS(d); o5.append(od//2 if od < 10**8 else None)
    ok5 &= min(od, lim) >= min(2*kap, lim)
    a = from_q_list([-x for x in A2(-kap)], 0, S3)
    oa = ordS(a - kap + 2*Dq2); ok6 &= min(oa, lim) >= min(2*kap - 2, lim)
    ok7 &= tr(YT[kap] + tr(smono(2*kap)*from_q_list(A2(-kap), 0, S3), S3), S3 - 4) == 0
ok7 &= tr(YT[0] + from_q_list(A2(0), 0, S3), S3 - 4) == 0
report('4. Lemma P215 (a), kappa <= 12 (below the order where the j-sum and the shifts are complete)', ok4)
report(f'5. Theorem 210: ord_Q(eta_kappa - kappa + 2 D(Q^2)) >= kappa, kappa <= 12 (orders {o5})', ok5)
report('6. a_kappa = -A_{-kappa} = kappa - 2 D(Q^2) + O(Q^{kappa-1}), kappa <= 12, A from its definition', ok6)
report('7. Theorem 211: y~_kappa = -Q^kappa A_{-kappa}, 0 <= kappa <= 12', ok7)
c21 = cone2(4, 3, 2, 1, 100); c01 = cone2(4, 3, 0, 1, 100)
report('8. Corollary 62: N^-_(2,1) = sigma*(Q^2), N^-_(0,1) = sigma(-Q), below Q^100',
       all(c21.get(Fr(i), 0) == sig_star2[i] for i in range(100)) and all(c01.get(Fr(i), 0) == sigm[i] for i in range(100)))
print('ALL OK' if ok_all else 'SOME FAILED')
