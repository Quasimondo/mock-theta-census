"""Independent check of addendum v148, Claude Opus 5.5, 6 Dec 2026. Own code from the text (and v103, v147); nothing from corr.py.
  1. Observation M34 (a) by a direct two-variable expansion (Theta, E, L(sz), H_k in s = Q^{1/2} and z), k <= KM, below Q^PM;
     M34 (b) in the moment form pi_k = Q^(k/2) CT[1/2 Theta E (S + L(sz) + L(s/z)) H_k], same range.
  2. Lemma P123 (ii): the coefficients of Theta*E against tau(N) - tau(N-2), |N| <= 20.
  3. Corollary 24: P_1 and Q*P_3 as double sums with tau, against the cone sums of k = 1, below Q^PC.
  4. Lemma P125 (gamma), k <= KM - 1, from the same expansion.
  5. Lemma P124 (i) (gamma_n recurrence) exactly; (ii) (Kronecker) numerically at two points.
  6. Section 4: pi = -c + pi~, pi~(1) = 2^k - F_{k+1}, lowest term k Q^k (k <= 60); the Mehler formula (i, j <= 10);
     Observation M35 (a), 12 <= r <= RM.
Controls: in 1, L(sz) with Q^{ab} replaced by Q^{ab+1} fails, and L(sz) - L(s/z) in place of the sum fails; in 3, tau without the sign fails; in 6, 7j -> 5j fails.
"""
import sys
from flint import fmpz_poly
import numpy as np
from scipy.signal import convolve2d
from mpmath import mp, mpf, qp as mqp

ok_all = True
def report(name, ok):
    global ok_all; ok_all &= ok; print(('ok   ' if ok else 'FAIL ') + name, flush=True)
QB = {}
def gb(n, k):
    if k < 0 or k > n or n < 0: return fmpz_poly(0)
    if (n, k) not in QB:
        if k == 0 or k == n: QB[(n, k)] = fmpz_poly([1])
        else: QB[(n, k)] = gb(n - 1, k - 1) + fmpz_poly([0]*k + [1])*gb(n - 1, k)
    return QB[(n, k)]
def mono(e): return fmpz_poly([0]*e + [1])
def trunc(p, n): return fmpz_poly(p.coeffs()[:n]) if n > 0 else fmpz_poly(0)
def shift_down(p, e):
    c = p.coeffs(); assert all(x == 0 for x in c[:e]); return fmpz_poly(c[e:])
def pinf(N):
    c = [0]*(N + 1)
    for m in range(-N - 2, N + 3):
        e = m*(3*m - 1)//2
        if 0 <= e <= N: c[e] += (-1)**(m % 2)
    return fmpz_poly(c)
def cone(alpha, beta, p, pp, P):                      # 2 x cone sum (v103), to Q^P
    S = [0]*(P + 1); R = int((24*pp*P)**0.5) + 40       # the boundary |X| = |Y| has exponent ~ Y^2/60
    for n in range(-R//(2*p) - 3, R//(2*p) + 4):
        X = abs(2*p*n + alpha)
        for nu in range(-R//(2*pp) - 3, R//(2*pp) + 4):
            Y = abs(2*pp*nu + beta)
            if X > Y: continue
            e = -(n*(alpha + p*n) - nu*(beta + pp*nu))//2
            if 0 <= e <= P: S[e] += (2 if X < Y else 1)*(-1)**((n + nu) % 2)
    return fmpz_poly(S)

# ---------------------------------------------------------------- the two-variable expansion
PM = 20; KM = 9
SN = 2*PM + KM + 2; ZR = SN + KM + 8
def zero(): return np.zeros((SN + 1, 2*ZR + 1), dtype=np.int64)
def mul(a, b): return convolve2d(a, b)[:SN + 1, ZR:3*ZR + 1].copy()
def one():
    a = zero(); a[0, ZR] = 1; return a
def term(se, ze, cf=1):
    a = zero()
    if se <= SN and abs(ze) <= ZR: a[se, ZR + ze] = cf
    return a
def inv_poch_inf(zsign):                              # 1/(s z^zsign; Q)_inf = sum_m (s z^zsign)^m/(Q)_m
    a = zero()
    for m in range(SN + 1):
        ser = [1] + [0]*(SN//2)
        for j in range(1, m + 1):
            for i in range(j, SN//2 + 1): ser[i] += ser[i - j]
        for e, cf in enumerate(ser):
            if m + 2*e <= SN and cf: a[m + 2*e, ZR + zsign*m] += cf
    return a
def poch_z2(sign):
    a = one()
    for n in range(SN//2 + 1): a = mul(a, one() - term(2*n, 2*sign))
    return a
qinf2 = one()
for n in range(1, SN//2 + 1): qinf2 = mul(qinf2, one() - term(2*n, 0))
TE = mul(mul(qinf2, mul(poch_z2(1), poch_z2(-1))), mul(inv_poch_inf(1), inv_poch_inf(-1)))   # Theta * E
def Lsz(extra=0):                                     # L(sz) = sum_{a,b>=0} Q^{ab+extra} (sz)^{a+b+1}
    a = zero()
    for A in range(SN + 1):
        for B in range(SN + 1):
            n = A + B + 1; se = n + 2*(A*B + extra)
            if se <= SN and n <= ZR: a[se, ZR + n] += 1
    return a
def H(k):
    a = zero()
    for m in range(k + 1):
        for e, cf in enumerate(gb(k, m).coeffs()):
            if 2*e <= SN and cf: a[2*e, ZR + k - 2*m] += cf
    return a
def ct_series(G, shift):                              # CT in z, times s^shift, as integer array in s
    ser = np.zeros(SN + 1 + shift, dtype=object); ser[shift:shift + SN + 1] = G[:, ZR].astype(object); return ser
PREC = 3*PM
U = [-cone(3, 1, 5, 3, PREC), -mono(1)*cone(1, 1, 5, 3, PREC)]        # 2u_0, 2u_{-1}
for k in range(KM + 2):
    U.append(trunc(mono(k + 2)*(U[k] - 2) + mono(1)*U[k + 1], PREC + 1))
W = mul(TE, Lsz()); Wbad = mul(TE, Lsz(1))
ok = True; ctl = True; halfint = True
for k in range(KM + 1):
    for w, isbad in ((W, False), (Wbad, True)):
        ser = ct_series(mul(w, H(k)), k)               # s^k CT[Theta E L H_k]; 2u = -s^k CT[...]
        if not isbad: halfint &= all(ser[i] == 0 for i in range(1, 2*PM, 2))
        lhs = fmpz_poly([int(-ser[2*i]) for i in range(PM)])
        if isbad: ctl &= lhs == trunc(U[k], PM)
        else: ok &= lhs == trunc(U[k], PM)
report(f'M34 (a): -Q^(k/2) CT[Theta E H_k L(sz)] = 2u_(-k), k <= {KM}, below Q^{PM} (direct expansion)', ok)
report('  only integer powers of Q', halfint)
report('  control: Q^(ab+1) in L fails', not ctl)

# ---------------------------------------------------------------- 1b. M34 (b) in moment form
def Sz():                                             # S = sum_n (Q)_n Q^{n+1}/((sz)_{n+1}(s/z)_{n+1})
    acc = zero()
    for n in range(SN//2):
        qn = fmpz_poly([1])
        for i in range(1, n + 1): qn *= (1 - mono(i))
        num = zero()
        for e, cf in enumerate(qn.coeffs()):
            if 2*(e + n + 1) <= SN and cf: num[2*(e + n + 1), ZR] += cf
        for zs in (1, -1):
            inv = zero()
            for m in range(SN + 1):
                for e, cf in enumerate(gb(n + m, m).coeffs()):
                    if m + 2*e <= SN and cf: inv[m + 2*e, ZR + zs*m] += cf
            num = mul(num, inv)
        acc += num
    return acc
Lp = Lsz(); Lm = Lp[:, ::-1].copy()                  # L(s/z): z -> 1/z
pi_rec = [fmpz_poly(0), mono(1)]
for k in range(KM):
    h = sum((gb(k, m)*mono(m) for m in range(k + 1)), fmpz_poly(0))
    pi_rec.append(mono(k + 2)*pi_rec[k] + mono(1)*pi_rec[k + 1] + mono(k + 2)*(1 + h))
V = mul(TE, Sz() + Lp + Lm); Vbad = mul(TE, Sz() + Lp - Lm)
ok = True; ctl = True
for k in range(KM + 1):
    for v, isbad in ((V, False), (Vbad, True)):
        ser = ct_series(mul(v, H(k)), k)               # 2 pi_k = s^k CT[Theta E (S + L + L') H_k]
        if not isbad: ok &= all(ser[i] == 0 for i in range(1, 2*PM, 2))
        lhs = fmpz_poly([int(ser[2*i]) for i in range(PM)])
        if isbad: ctl &= lhs == trunc(2*pi_rec[k], PM)
        else: ok &= lhs == trunc(2*pi_rec[k], PM)
report(f'M34 (b): pi_k = Q^(k/2) CT[1/2 Theta E (S + L(sz) + L(s/z)) H_k], k <= {KM}, below Q^{PM}', ok)
report('  control: L(sz) - L(s/z) in place of the sum fails', not ctl)

# ---------------------------------------------------------------- 2. Lemma P123 (ii)
def tau_s(N):                                         # tau(N) as (coefficient, exponent in s)
    if N % 3 == 2: return None
    return ((-1)**((N//3) % 2), N*(N + 2)//3)               # Q^{N(N+2)/6} = s^{N(N+2)/3}
ok = True
for N in range(-20, 21):
    want = np.zeros(SN + 1, dtype=np.int64)
    for M, sg in ((N, 1), (N - 2, -1)):
        t = tau_s(M)
        if t and 0 <= t[1] <= SN: want[t[1]] += sg*t[0]
    if abs(N) <= ZR: ok &= np.array_equal(TE[:, ZR - N], want)    # CT[TE z^N] = coefficient of z^{-N}
report('Lemma P123 (ii): CT[Theta E z^N] = tau(N) - tau(N-2), |N| <= 20, below s^%d' % SN, ok)

# ---------------------------------------------------------------- 3. Corollary 24 for P_1, Q P_3
PC = 600
def theta_q(N, sign=True):                            # theta_N as dict {exponent in s: coeff}
    d = {}
    for M, sg in ((N, 1), (N - 2, -1)):
        if M % 3 != 2:
            e = M*(M + 2)//3; d[e] = d.get(e, 0) + sg*((-1)**((M//3) % 2) if sign else 1)
    return d
def corollary(which, sign=True):                      # returns 2 P_1 or 2 Q P_3 as fmpz_poly to Q^PC (in s: exponents doubled)
    acc = {}
    for a in range(0, 2*PC + 1):
        bb = 0
        while 2*a*bb + a + bb + 1 <= 2*PC:          # theta exponents are >= 0
            n = a + bb + 1
            if which == 1: parts = [(n, theta_q(n, sign))]
            else: parts = [(n + 1, theta_q(n + 1, sign)), (n + 1, theta_q(n - 1, sign))]
            for sh, th in parts:
                for e, cf in th.items():
                    assert e >= 0
                    E2 = 2*a*bb + sh + e
                    if E2 <= 2*PC: acc[E2] = acc.get(E2, 0) + cf
            bb += 1
    assert all(v == 0 for e, v in acc.items() if e % 2), 'half-integer power'
    c = [0]*(PC + 1)
    for e, v in acc.items():
        if e % 2 == 0 and e//2 <= PC: c[e//2] += v
    return fmpz_poly(c)
P1x2 = cone(3, 1, 5, 3, PC); QP3x2 = mono(1)*cone(1, 1, 5, 3, PC)
report(f'Corollary 24: P_1 = 1/2 sum Q^(ab+n/2) theta_n, below Q^{PC}', corollary(1) == trunc(P1x2, PC + 1))
report(f'Corollary 24: Q P_3 = 1/2 sum Q^(ab+(n+1)/2)(theta_(n+1) + theta_(n-1)), below Q^{PC}', corollary(3) == trunc(QP3x2, PC + 1))
report('  control: tau without its sign fails', corollary(1, sign=False) != trunc(P1x2, PC + 1))

# ---------------------------------------------------------------- 4. Lemma P125 (gamma)
ok = True
zpz = term(0, 1) + term(0, -1)
for k in range(KM):
    G = mul(W, mul(zpz - term(1, 0), H(k + 1)) - H(k))
    ser = ct_series(G, 0)
    want = np.zeros(SN + 1, dtype=object); want[k + 2] = 2       # 2 Q s^k = 2 s^{k+2}
    ok &= all(ser[i] == want[i] for i in range(SN - 1))
report(f'Lemma P125 (gamma): CT[Theta E L(sz)((z+1/z-s)H_(k+1) - H_k)] = 2Q s^k, k < {KM}, below s^{SN-1}', ok)

# ---------------------------------------------------------------- 5. Lemma P124
gam = lambda n: sum((mono(j*(n - 1 - j)) for j in range(n)), fmpz_poly(0))
report('Lemma P124 (i): gamma_n = Q^(n-2) gamma_(n-2) + 2, n <= 40', all(gam(n) == mono(n - 2)*gam(n - 2) + 2 for n in range(3, 41)))
mp.dps = 30; ok = True
for Qv, x in ((mpf('0.3'), mpf('0.55')), (mpf('0.55'), mpf('0.8'))):
    L = lambda y: sum(y**(a + 1)/(1 - y*Qv**a) for a in range(4000))
    lhs = L(x) - L(Qv/x)
    rhs = x*mqp(Qv, Qv)**2*mqp(x**2, Qv)*mqp(Qv/x**2, Qv)/(mqp(x, Qv)*mqp(Qv/x, Qv))**2
    ok &= abs(lhs - rhs) < mpf(10)**-20*abs(rhs)
report('Lemma P124 (ii) (Kronecker): L(x) - L(Q/x) = product, at two points, 20 digits', ok)

# ---------------------------------------------------------------- 6. Section 4
K6 = 60
c = [fmpz_poly(0), fmpz_poly(0)]; pt = [fmpz_poly(0), mono(1)]; pi = [fmpz_poly(0), mono(1)]
for k in range(K6):
    h = sum((gb(k, m)*mono(m) for m in range(k + 1)), fmpz_poly(0))
    c.append(mono(k + 2)*c[k] + mono(1)*c[k + 1] - mono(k + 2))
    pt.append(mono(k + 2)*pt[k] + mono(1)*pt[k + 1] + mono(k + 2)*h)
    pi.append(mono(k + 2)*pi[k] + mono(1)*pi[k + 1] + mono(k + 2)*(1 + h))
fib = [0, 1]
for i in range(K6 + 3): fib.append(fib[-1] + fib[-2])
report(f'pi = -c + pi~, k <= {K6 + 1}', all(pi[k] == -c[k] + pt[k] for k in range(K6 + 2)))
report(f'pi~(1) = 2^k - F_(k+1), k <= {K6 + 1}', all(int(pt[k](1)) == 2**k - fib[k + 1] for k in range(K6 + 2)))
report(f'lowest term of pi~_k is k Q^k, 1 <= k <= {K6 + 1}', all(pt[k].coeffs()[:k + 1] == [0]*k + [k] for k in range(1, K6 + 2)))
# Mehler: sum_{i,j} h_{i+j} a^i b^j/((Q)_i (Q)_j) = (Q a b)_inf/((a)_inf (Qa)_inf (b)_inf (Qb)_inf), numerically
mp.dps = 25; Qv, a_, b_ = mpf('0.35'), mpf('0.4'), mpf('-0.3')
hv = lambda k: sum(mqp(Qv, Qv, k)/(mqp(Qv, Qv, m)*mqp(Qv, Qv, k - m))*Qv**m for m in range(k + 1))
lhs = sum(hv(i + j)*a_**i*b_**j/(mqp(Qv, Qv, i)*mqp(Qv, Qv, j)) for i in range(70) for j in range(70))
rhs = mqp(Qv*a_*b_, Qv)/(mqp(a_, Qv)*mqp(Qv*a_, Qv)*mqp(b_, Qv)*mqp(Qv*b_, Qv))
report('Mehler formula for h_k at one point, 20 digits', abs(lhs - rhs) < mpf(10)**-20)
# M35 (a)
RM = 61
def dual(x, K):
    xh = []
    for k in range(K + 1):
        v = shift_down(x[k], k//2)
        for r in range(k % 2, k, 2): v = v - xh[r]*gb(k, (k - r)//2)
        xh.append(v)
    return xh
pth = dual(pt, RM)
b_ = lambda r, j: j*r - (5*j*j + 7*j)//2
def B(r, J, N, lin=7):
    s = fmpz_poly(0)
    for j in range(J + 1):
        e = j*r - (5*j*j + lin*j)//2
        part = sum(((-1)**(n % 2)*mono(n*(3*n - 1)//2) for n in range(-j, j + 1)), fmpz_poly(0))
        s += (-1)**j*(mono(e) - mono(e + 2*j + 1))*part
    return trunc(-2*mono((r + 1)//2 - 1)*s, N)
ok = True; ctl = True; cnt = 0
for r in range(12, RM + 1):
    for J in range((2*r - 7)//10):
        mod = (r + 1)//2 - 1 + b_(r, J + 1)
        ok &= trunc(pth[r], mod) == B(r, J, mod); cnt += 1
        if J >= 1: ctl &= trunc(pth[r], mod) == B(r, J, mod, lin=5)
report(f'M35 (a): dual of pi~ with the partial pentagonal sums, 12 <= r <= {RM}: {cnt} cases', ok)
report('  control: 5j in place of 7j fails', not ctl)
print('ALL OK' if ok_all else 'SOME CHECK FAILED')
