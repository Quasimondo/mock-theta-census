"""Checks for docs/addendum-v135.md (Lemma P108, Theorem 130: the eight pairings of Observation M26 (c)).

Exact power series in r (Q = r^2) with rational coefficients; every identity is compared to r^99.
 1. Lemma P108: the six sums D_a, V_a, H_a (weights in r) and S_a, E_a, K_a (weights in Q), for -7 <= a <= 7;
 2. Lemma P82 of v104 (the four expansions of a_kappa, b_kappa), kappa <= 23;
 3. the eight pairings from the definitions of v125 against the numerators N(rho, sigma).
Run time: about ten seconds.  python3 pairings.py > run_log.txt
"""
from flint import fmpq_series, ctx
CAP = 140; ctx.cap = CAP + 40
r = fmpq_series([0, 1]); Q = r * r; one = fmpq_series([1]); zero = fmpq_series([0])
def po(x, n):                                      # (x; Q)_n, n >= 0
    p = one
    for i in range(n): p = p * (1 - x * Q**i)
    return p
qf = {n: po(Q, n) for n in range(80)}
def iq(n): return None if n < 0 else 1 / qf[n]     # 1/(Q)_n, None if n < 0
def rp(e):                                         # r^e for e >= -40, as series times r^40 handled by caller
    return r**e
ok = True
eq = lambda u, v, lo=0: all(u[i] == v[i] for i in range(lo, CAP))
def rep(name, val):
    global ok; ok = ok and bool(val); print("%-92s %s" % (name, "true" if val else "FALSE"))
NI = 16
inf_r = po(-r, 90) / po(Q, 90)                     # (-r;Q)_inf/(Q)_inf
inf_Q = po(-Q, 90) / po(Q, 90)                     # (-Q;Q)_inf/(Q)_inf
SH = 40                                            # all identities are multiplied by r^SH to avoid negative powers
def ssum(term):                                    # sum over i of term(i) (None = 0)
    t = zero
    for i in range(NI):
        v = term(i)
        if v is not None: t = t + v
    return t
def two(i, a, b):                                  # 1/((Q)_{i-a} (Q)_{i+b})
    x, y = iq(i - a), iq(i + b)
    return None if x is None or y is None else x * y
print("1. Lemma P108, -7 <= a <= 7 (to r^%d)" % (CAP - 1 - SH))
res = {k: True for k in "DVHSEK"}
for a in range(-7, 8):
    f = lambda g: (lambda i: None if g(i) is None else g(i))
    D = ssum(lambda i: None if two(i, a, a) is None else r**(SH + i*i) * po(-r, i) * two(i, a, a))
    res["D"] &= eq(D, r**(SH + a*a) * inf_r)
    V = ssum(lambda i: None if two(i, a, a + 1) is None else r**(SH + i*i) * po(-r, i + 1) * two(i, a, a + 1))
    res["V"] &= eq(V, (r**(SH + a*a) + r**(SH + (a + 1)**2)) * inf_r)
    H = ssum(lambda i: None if two(i, a, a + 1) is None else r**(SH + i*i - 2*i) * (1 - Q**(2*i + 1)) * po(-r, i) * two(i, a, a + 1))
    res["H"] &= eq(H, sum((r**(SH - 1 + (a + d)**2) for d in (-1, 0, 1, 2)), zero) * inf_r)
    S = ssum(lambda i: None if two(i, a, a + 1) is None else r**SH * Q**(i*(i + 1)//2) * po(-Q, i) * two(i, a, a + 1))
    res["S"] &= eq(S, r**SH * Q**(a*(a + 1)//2) * inf_Q)
    E = ssum(lambda i: None if two(i, a, a) is None else r**SH * Q**(i*(i - 1)//2) * po(-Q, i) * two(i, a, a))
    res["E"] &= eq(E, r**SH * (Q**(a*(a - 1)//2) + Q**(a*(a + 1)//2)) * inf_Q)
    K = ssum(lambda i: None if two(i, a, a) is None else r**(SH + i*i - 3*i) * (1 - Q**i) * po(-Q, i) * two(i, a, a))
    res["K"] &= eq(K, sum((r**(SH - 2 + (a + d)*(a + d + 1)) for d in (-2, -1, 0, 1)), zero) * inf_Q)
rep("D_a = r^(a^2) (-r;Q)_inf/(Q)_inf", res["D"])
rep("V_a = (r^(a^2) + r^((a+1)^2)) (-r;Q)_inf/(Q)_inf", res["V"])
rep("H_a = r^-1 (r^((a-1)^2) + r^(a^2) + r^((a+1)^2) + r^((a+2)^2)) (-r;Q)_inf/(Q)_inf", res["H"])
rep("S_a = Q^(a(a+1)/2) (-Q;Q)_inf/(Q)_inf", res["S"])
rep("E_a = (Q^(a(a-1)/2) + Q^(a(a+1)/2)) (-Q;Q)_inf/(Q)_inf", res["E"])
rep("K_a = Q^-1 (Q^((a-1)(a-2)/2) + Q^(a(a-1)/2) + Q^(a(a+1)/2) + Q^((a+1)(a+2)/2)) (-Q;Q)_inf/(Q)_inf", res["K"])
print("\n2. Lemma P82 of v104")
KM = 24
e = [one, zero]; d = [zero, one]
for k in range(KM): e.append(e[k + 1] + Q**k * e[k]); d.append(d[k + 1] + Q**k * d[k])
A = [Q**k * e[k] for k in range(KM)]
Bq = [zero] + [Q**(k - 1) * d[k] for k in range(1, KM)]
def gb(L, m): return zero if m < 0 or m > L else qf[L] / (qf[m] * qf[L - m])
def exp82(i, pw, lin, m0, odd):
    L = 2 * i + odd
    return Q**pw * sum((Q**(10*j*j + lin*j) * (gb(L, i - 5*j - m0) - gb(L, i - 5*j - m0 - 1)) for j in range(-3, 4)), zero)
rep("(E1), (E2), (O1), (O2) for kappa <= %d" % (KM - 1), all(
    eq(A[2*i], exp82(i, i, 2, 0, 0)) and eq(Bq[2*i], exp82(i, i, 6, 1, 0)) and eq(A[2*i + 1], exp82(i, i + 2, 8, 1, 1)) and eq(Bq[2*i + 1], exp82(i, i, 4, 0, 1))
    for i in range(KM // 2)))
print("\n3. The eight pairings (to r^%d)" % (CAP - 1 - SH))
def N(rho, sig, shift):                            # r^(SH + shift) N(rho, sigma)
    t = zero
    for n in range(-3, 4):
        for sgn, ex in ((1, 45*n*n + (9*rho - 5*sig)*n), (-1, 45*n*n + (9*rho + 5*sig)*n + rho*sig)):
            if 0 <= SH + shift + ex < CAP + 40: t = t + sgn * r**(SH + shift + ex)
    return t
NP = 11
def U(x):  return sum((r**(SH + i*i - 2*i) * po(-r, i) * x[2*i] / qf[2*i] for i in range(NP)), zero)
def Uo(x): return sum((r**SH * Q**(i*(i - 1)//2) * po(-Q, i) * x[2*i + 1] / qf[2*i + 1] for i in range(NP)), zero)
def V_(x): return sum((r**(SH + i*i - 4*i) * po(-r, i) * x[2*i + 1] / qf[2*i] for i in range(NP)), zero)
def Vo(x): return sum((r**(SH + i*i - 5*i) * po(-Q, i - 1) * x[2*i] / qf[2*i - 1] for i in range(1, NP)), zero)
rep("U[a]  = (-r;Q)_inf/(Q)_inf N(1,1),      U[b]  = (-r;Q)_inf/(Q)_inf r N(3,1)", eq(U(A), inf_r * N(1, 1, 0)) and eq(U(Bq), inf_r * N(3, 1, 1)))
rep("U°[a] = (-Q;Q)_inf/(Q)_inf Q^3 N(4,1),  U°[b] = (-Q;Q)_inf/(Q)_inf N(2,1)", eq(Uo(A), inf_Q * N(4, 1, 6)) and eq(Uo(Bq), inf_Q * N(2, 1, 0)))
rep("V[a]  = (-r;Q)_inf/(Q)_inf r^3 N(4,4),  V[b]  = (-r;Q)_inf/(Q)_inf N(2,4)", eq(V_(A), inf_r * N(4, 4, 3)) and eq(V_(Bq), inf_r * N(2, 4, 0)))
rep("V°[a] = (-Q;Q)_inf/(Q)_inf N(1,4),      V°[b] = (-Q;Q)_inf/(Q)_inf Q^-1 N(3,4)", eq(Vo(A), inf_Q * N(1, 4, 0)) and eq(Vo(Bq), inf_Q * N(3, 4, -2)))
print("\nALL CHECKS PASS" if ok else "\nSOME CHECK FAILED")
