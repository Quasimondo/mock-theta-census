"""Independent check of addendum v147 (Observations M32, M33), Claude Opus 5.5, 6 Dec 2026.
Own code from the text of v147 (and v103 for the lattice values); nothing from dual.py. Exact integer arithmetic.
  1. M32 (a), (c): the dual sequence of the remainder c_k, against A_r(J), r <= RMAX.
  2. M32 (b): the same for the lattice values u_{-k} (as 2u, from the cone sums of k = 1 and the three-term relation).
  3. M33: Q^{k/2} CT[ 1/2 Theta E S H_k ] = 2 u_{-k} + pi_k, k <= KM, below Q^PM, with a two-variable expansion in s = Q^{1/2}, z.
Controls: A_r(J) with 7j replaced by 5j fails; pi_k with a wrong recurrence (no Q-power sum) fails.
"""
import sys
from flint import fmpz_poly
import numpy as np
from scipy.signal import convolve2d

RMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 81
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= ok; print(('ok   ' if ok else 'FAIL ') + name, flush=True)

QB = {}
def gb(n, k):                                         # Gaussian binomial as fmpz_poly
    if k < 0 or k > n: return fmpz_poly(0)
    if (n, k) not in QB:
        if k == 0 or k == n: QB[(n, k)] = fmpz_poly([1])
        else: QB[(n, k)] = gb(n - 1, k - 1) + fmpz_poly([0]*k + [1])*gb(n - 1, k)
    return QB[(n, k)]
def mono(e): return fmpz_poly([0]*e + [1])
def trunc(p, n): return fmpz_poly(p.coeffs()[:n]) if n > 0 else fmpz_poly(0)
def shift_down(p, e):                                 # p / Q^e, p divisible
    c = p.coeffs(); assert all(x == 0 for x in c[:e]); return fmpz_poly(c[e:])
def dual(x, K, prec=None):                            # x[k] with ord >= floor(k/2); returns xhat[r]
    xh = []
    for k in range(K + 1):
        v = shift_down(x[k], k//2)
        for r in range(k % 2, k, 2): v = v - xh[r]*gb(k, (k - r)//2)
        if prec is not None: v = trunc(v, prec)
        xh.append(v)
    return xh
def pinf(N):                                          # (Q)_inf to Q^N (Euler's pentagonal series)
    c = [0]*(N + 1)
    for m in range(-N - 2, N + 3):
        e = m*(3*m - 1)//2
        if 0 <= e <= N: c[e] += (-1)**(m % 2)
    return fmpz_poly(c)
b = lambda r, j: j*r - (5*j*j + 7*j)//2
def A(r, J, N, lin=7):
    s = fmpz_poly(0)
    for j in range(J + 1):
        e = j*r - (5*j*j + lin*j)//2
        s += (-1)**j*(mono(e) - mono(e + 2*j + 1))
    return trunc(2*mono((r + 1)//2 - 1)*pinf(N)*s, N)

# ---------------------------------------------------------------- 1. M32 (a), (c)
c = [fmpz_poly(0), fmpz_poly(0)]
for k in range(RMAX):
    c.append(mono(k + 2)*c[k] + mono(1)*c[k + 1] - mono(k + 2))
ch = dual(c, RMAX)
ok = True; cnt = 0; ctl = True; ok_c = True; cnt_c = 0
for r in range(12, RMAX + 1):
    for J in range(0, (2*r - 7)//10):
        mod = (r + 1)//2 - 1 + b(r, J + 1)
        ok &= trunc(ch[r], mod) == A(r, J, mod - 1 + 1); cnt += 1
        if J >= 1: ctl &= trunc(ch[r], mod) == A(r, J, mod, lin=5)
    if r % 6 == 0:
        n = r//3 - 1; co = ch[r].coeffs()
        ok_c &= ch[r].degree() == r//2 + n*(3*n + 1)//2 and co[-1] == 2*(-1)**(n + 1); cnt_c += 1
report(f'M32 (a): c-hat_r = A_r(J) below the term J+1, 12 <= r <= {RMAX}: {cnt} cases', ok)
report('  control: 5j in place of 7j fails', not ctl)
report(f'M32 (c): degree r/2 + n(3n+1)/2 and leading coefficient 2(-1)^(n+1), r = 0 mod 6: {cnt_c} cases', ok_c)

# ---------------------------------------------------------------- 2. M32 (b): lattice values
UK = 30; PREC = 160
def cone(alpha, beta, p, pp, P):                      # 2 x cone sum (v103 conventions), as fmpz_poly to Q^P
    S = [0]*(P + 1); R = int((24*pp*P)**0.5) + 40       # wider (v148 check): the boundary |X| = |Y| has exponent ~ Y^2/60; same result at P = 160
    for n in range(-R//(2*p) - 3, R//(2*p) + 4):
        X = abs(2*p*n + alpha)
        for nu in range(-R//(2*pp) - 3, R//(2*pp) + 4):
            Y = abs(2*pp*nu + beta)
            if X > Y: continue
            e = -(n*(alpha + p*n) - nu*(beta + pp*nu))//2
            if 0 <= e <= P: S[e] += (2 if X < Y else 1)*(-1)**((n + nu) % 2)
    return fmpz_poly(S)
U = [-cone(3, 1, 5, 3, PREC), -mono(1)*cone(1, 1, 5, 3, PREC)]        # 2u_0 = -2P_1, 2u_{-1} = -2Q P_3
for k in range(UK):
    U.append(trunc(mono(k + 2)*(U[k] - 2) + mono(1)*U[k + 1], PREC + 1))
ok_ord = all(min([i for i, x in enumerate(U[k].coeffs()) if x] or [99]) >= k//2 for k in range(UK + 1))
report(f'ord 2u_(-k) >= floor(k/2), k <= {UK}', ok_ord)
uh = dual(U, UK, PREC + 1 - UK)
ok = True; cnt = 0
for r in range(12, UK + 1):
    for J in range(0, (2*r - 7)//10):
        mod = min((r + 1)//2 - 1 + b(r, J + 1), PREC - UK)
        ok &= trunc(uh[r], mod) == 2*A(r, J, mod); cnt += 1          # uh is the dual of 2u
report(f'M32 (b): u-hat_r = A_r(J) below the term J+1, 12 <= r <= {UK} (below Q^{PREC - UK}): {cnt} cases', ok)

# ---------------------------------------------------------------- 3. M33
PM = 22; KM = 8
SN = 2*PM + 2 + KM + 2                               # order in s
ZR = SN + KM + 6
def zero(): return np.zeros((SN + 1, 2*ZR + 1), dtype=np.int64)
def mul(a, b_):
    full = convolve2d(a, b_)                          # shapes (2SN+1, 4ZR+1)
    return full[:SN + 1, ZR:3*ZR + 1].copy()
def one():
    a = zero(); a[0, ZR] = 1; return a
def term(se, ze, cf=1):
    a = zero()
    if se <= SN and abs(ze) <= ZR: a[se, ZR + ze] = cf
    return a
def inv_poch(zsign, n):                              # 1/(s z^{zsign}; Q)_n  (n = None: infinite), s = Q^{1/2}
    # 1/(x;Q)_n = sum_m [n+m-1; m]_Q x^m ; infinite: sum_m x^m/(Q)_m. Coefficients in Q -> s^{2e}
    a = zero()
    for m in range(0, SN + 1):
        if n is None:
            # 1/(Q)_m as series
            ser = [1] + [0]*(SN//2)
            for j in range(1, m + 1):
                for i in range(j, SN//2 + 1): ser[i] += ser[i - j]
        else:
            ser = gb(n + m - 1, m).coeffs() if n >= 1 else ([1] if m == 0 else [])
        for e, cf in enumerate(ser):
            se = m + 2*e
            if se <= SN and cf: a[se, ZR + zsign*m] += cf
    return a
def poch_z2(sign):                                   # (z^{2 sign}; Q)_inf
    a = one()
    for n in range(0, SN//2 + 1):
        f = one() - term(2*n, 2*sign)
        a = mul(a, f)
    return a
qinf = one()
for n in range(1, SN//2 + 1): qinf = mul(qinf, one() - term(2*n, 0))
Theta = mul(qinf, mul(poch_z2(1), poch_z2(-1)))
E = mul(inv_poch(1, None), inv_poch(-1, None))
S = zero()
qn = one()
for n in range(0, SN//2 + 1):
    if n >= 1: qn = mul(qn, one() - term(2*n, 0))
    t = term(2*(n + 1), 0)                           # Q^{n+1}
    t = mul(t, qn)
    t = mul(t, mul(inv_poch(1, n + 1), inv_poch(-1, n + 1)))
    S = S + t
F = mul(Theta, mul(E, S))
def H(k):                                            # q-Hermite H_k(z) = sum_m [k;m] z^{k-2m}, Q = s^2
    a = zero()
    for m in range(k + 1):
        for e, cf in enumerate(gb(k, m).coeffs()):
            if 2*e <= SN and cf: a[2*e, ZR + k - 2*m] += cf
    return a
pi = [fmpz_poly(0), mono(1)]; pi_bad = [fmpz_poly(0), mono(1)]
for k in range(KM):
    sm = sum((gb(k, m)*mono(m) for m in range(k + 1)), fmpz_poly(0))
    pi.append(mono(k + 2)*pi[k] + mono(1)*pi[k + 1] + mono(k + 2)*(1 + sm))
    pi_bad.append(mono(k + 2)*pi_bad[k] + mono(1)*pi_bad[k + 1] + mono(k + 2)*2)
ok = True; ctl = True; odd_ok = True
for k in range(KM + 1):
    G = mul(F, H(k))
    ct = G[:, ZR]                                    # series in s
    # times s^k, halve
    ser = np.zeros(SN + 1 + k, dtype=np.int64); ser[k:k + SN + 1] = ct
    assert all(x % 2 == 0 for x in ser), 'odd coefficient'
    ser = ser//2
    odd_ok &= all(ser[i] == 0 for i in range(1, 2*PM, 2))
    lhs = fmpz_poly([int(ser[2*i]) for i in range(PM)])
    rhs = trunc(U[k] + pi[k], PM)
    ok &= lhs == rhs; ctl &= lhs == trunc(U[k] + pi_bad[k], PM) if k >= 2 else True
report(f'M33: Q^(k/2) CT[1/2 Theta E S H_k] = 2u_(-k) + pi_k, k <= {KM}, below Q^{PM}', ok)
report('  only integer powers of Q occur', odd_ok)
report('  control: pi_k with Q^(k+2)*2 in place of Q^(k+2)(1 + sum [k;m]Q^m) fails for some k >= 2', not ctl)
print('pi_2..4 =', [str(pi[k]) for k in (2, 3, 4)], '  pi_k(1) =', [int(pi[k](1)) for k in range(KM + 1)])
print('ALL OK' if ok_all else 'SOME CHECK FAILED')
