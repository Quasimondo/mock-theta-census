"""Independent spot check of addenda v115-v120 (Claude Opus, 4 Dec 2026). Own code from the text; nothing from the scripts there.
Exact (integer Laurent series in p, q = p^2, to p^P; series in T truncated at T^NT):
 v115 Lemma P96: the three forms of G'(eps) against the double sum of v114; the recurrence of a_n = omega0(p^(n+1)), n = -6..20.
 v117 Lemma P98: G'(eps) = -eps (1 - p) F(eps, p); (A), (B) at Y = p^m; the equation (F) for F1(T) = F(T, p) to T^NT.
 v118 Lemma P99 (i): omega0(Y) omega0(-pY) + omega0(-Y) omega0(pY) = 2 at Y = +-p^m, m = -4..4.
 v119 Lemma P100: U, V from (i) against the closed forms (ii), with [a, b] the Gaussian binomial in q.
Numerical (mpmath, 60 digits):
 v120 Corollary 13 (iii) at n = 0, -1: |omega0(+-p^(n+1))| at p = -e^(-t/2), x = r e^(i eps), t = -2 pi i x: log|omega0| |t| -> Cl2(pi/3) cos eps
   (fitted with A/|t| + B log|t| + C), and the ratio omega0(p^(n+1))/omega0(-p^(n+1)) -> (1 - s i)/(1 + s i), s = (-1)^(n+1).
 v115 Observation M22 at k = 2: log|G'(+-1)| |t| on a tilted ray against 2 Cl2 sin|alpha| / 4 (t, alpha as in v115: p = -e^-t, t = |t| e^-i alpha).
Not checked: Lemmas P97, P98 (iii), (iv), P100 (iii), (iv); Theorems 122, 123 and their proofs (Laplace's method on the integral of
Theorem 120, read only in outline), Observations M23, M24, Corollaries 11, 12; the constants kappa and the amplitudes."""
import time
t0 = time.time()
P = 220; LO = 60
Z = lambda: [0]*(P + LO + 1)
def mono(e, c=1):
    r = Z()
    if -LO <= e <= P: r[e + LO] = c
    return r
def add(*xs):
    r = Z()
    for x in xs:
        for i, v in enumerate(x): r[i] += v
    return r
def sc(a, c): return [c*v for v in a]
def mul(a, b):
    r = Z(); nb = [(j, v) for j, v in enumerate(b) if v]
    for i, x in enumerate(a):
        if x:
            for j, y in nb:
                k = i + j - LO
                if k > P + LO: break
                if k >= 0: r[k] += x*y
    return r
def inv(a):
    assert a[LO] in (1, -1) and not any(a[:LO])
    r = Z(); c0 = a[LO]
    for n in range(P + 1):
        s = (1 if n == 0 else 0) - sum(a[LO + k]*r[LO + n - k] for k in range(1, n + 1) if a[LO + k])
        r[LO + n] = s*c0
    return r
def poch(c, e, step, n):                       # (c p^e; p^step)_n
    r = mono(0)
    for i in range(n): r = mul(r, add(mono(0), mono(e + i*step, -c)))
    return r
IQ = {}
def invq(n):                                   # 1/(q; q)_n, q = p^2
    if n not in IQ: IQ[n] = inv(poch(1, 2, 2, n))
    return IQ[n]
def omega0(c, e):                              # omega0(c p^e) = sum p^{s(s+1)/2} (c p^e)^s/(q; q)_s
    r = Z()
    for s in range(0, 80):
        ex = s*(s + 1)//2 + e*s
        if ex > P:
            if s > -2*e + 4: break
            continue
        r = add(r, mul(mono(ex, c**s), invq(s)))
    return r
eq = lambda a, b, upto=P - 20: a[:upto + LO + 1] == b[:upto + LO + 1]
one_minus_p = add(mono(0), mono(1, -1))
# v114's G'
def Gprime(eps):
    s = Z()
    for s_ in range(0, 40):
        for k in range(1, 40):
            ex = s_*(s_ + 1)//2 + s_*k + k*(k - 1)
            if ex > P: break
            s = add(s, mul(mono(ex, eps**k), mul(invq(s_), inv(poch(-eps, s_ + 1, 2, k)))))
    return mul(sc(one_minus_p, -1), s)
G1, Gm1 = Gprime(1), Gprime(-1)
a = {n: omega0(1, n + 1) for n in range(-7, 24)}
ok = all(eq(a[n], add(a[n + 2], mul(mono(n + 2), a[n + 1])), P - 60) for n in range(-6, 20))
print('v115 Lemma P96: a_n = a_{n+2} + p^{n+2} a_{n+1}, n = -6..19:', ok, flush=True)
for eps, Gv in ((1, G1), (-1, Gm1)):
    f1 = Z()
    for n in range(0, P + 1):                  # the n-th term starts at p^n
        for s_ in range(0, 40):
            ex = n + s_*n + s_*(s_ + 3)//2
            if ex > P: break
            f1 = add(f1, mul(mono(ex, (-eps)**(n + 1)), mul(poch(1, 1, 2, n), invq(s_))))
    f1 = mul(one_minus_p, f1)
    f2 = Z()
    for n in range(0, P + 1):
        f2 = add(f2, mul(mono(n, (-eps)**(n + 1)), mul(poch(1, 1, 2, n), a[n] if n in a else omega0(1, n + 1))))
    f2 = mul(one_minus_p, f2)
    f3 = Z()
    pinf = poch(1, 1, 2, P//2 + 2)
    for s_ in range(0, 30):
        for j in range(0, P + 1):
            ex = s_*(s_ + 3)//2 + j
            if ex > P: break
            f3 = add(f3, mul(mono(ex), mul(mul(invq(s_), invq(j)), inv(add(mono(0), mono(s_ + 2*j + 1, eps))))))
    f3 = mul(sc(mul(one_minus_p, pinf), -eps), f3)
    print(f"v115 Lemma P96, eps = {eps:+d}: the three forms of G' equal v114's double sum:", eq(f1, Gv), eq(f2, Gv), eq(f3, Gv), f'({time.time() - t0:.0f} s)', flush=True)
# v117: F(T, Y) as {T-power: p-series}
NT = 8
def F(cY, eY, sgnT=1):                         # F(T, Y) = sum_n (-T)^n p^n (p; q)_n omega0(Y p^n); returns list over T^n
    return [mul(mono(n, (-sgnT)**n), mul(poch(1, 1, 2, n), omega0(cY, eY + n))) for n in range(NT + 1)]
def Tsub(Fl, c, e):                            # F(c p^e T): coefficient of T^n multiplied by c^n p^{en}
    return [mul(mono(e*n, c**n), x) for n, x in enumerate(Fl)]
def Tmul(Fl, c, e, k=1):                       # multiply by c p^e T^k
    return [Z()]*k + [mul(mono(e, c), x) for x in Fl[:NT + 1 - k]]
def Fadd(*xs): return [add(*[x[n] for x in xs]) for n in range(NT + 1)]
Feq = lambda A, B: all(eq(A[n], B[n], P - 60) for n in range(NT + 1))
okA = okB = True
for m in range(-2, 4):
    Fm = F(1, m)
    A_r = Fadd(F(1, m + 2), Tsub(Tmul(F(1, m + 1), 1, m + 1, 0), 1, 1))       # F(T, qY) + pY F(pT, pY), Y = p^m
    okA &= Feq(Fm, A_r)
    B_r = Fadd([omega0(1, m)] + [Z()]*NT, Tmul(F(1, m + 1), -1, 1), Tmul(Tsub(F(1, m + 1), 1, 2), 1, 2))  # omega0(Y) - pT F(T, pY) + p^2 T F(p^2 T, pY)
    okB &= Feq(Fm, B_r)
print(f'v117 Lemma P98 (i): (A) and (B) at Y = p^m, m = -2..3, to T^{NT}:', okA, okB, flush=True)
F1 = F(1, 1)
lhs = Fadd(F1, Tmul(F1, -1, 2, 2), Tmul(Tsub(F1, 1, 1), -1, 2), Tmul(Tsub(F1, 1, 2), 1, 3, 2), Tmul(Tsub(F1, 1, 2), 1, 5, 2),
           Tmul(Tsub(F1, 1, 3), 1, 3), Tmul(Tsub(F1, 1, 4), -1, 6, 2))
Om0, Om1 = omega0(1, 0), omega0(1, 1)
rhs = [Om1, add(mul(mono(2), Om0), mul(mono(1, -1), Om0))] + [Z()]*(NT - 1)
print(f'v117 Lemma P98 (ii): the equation (F) for F1(T) = F(T, p), to T^{NT}:', Feq(lhs, rhs), flush=True)
for eps, Gv in ((1, G1), (-1, Gm1)):          # G'(eps) = -eps (1 - p) F(eps, p): sum over all n (the T-series converges p-adically)
    tot = Z()
    for n in range(0, P + 1):
        if n > P: break
        tot = add(tot, mul(mono(n, (-eps)**n), mul(poch(1, 1, 2, n), omega0(1, n + 1))))
    print(f"v117 Lemma P98 (i): G'({eps:+d}) = -eps (1 - p) F(eps, p):", eq(mul(sc(one_minus_p, -eps), tot), Gv), flush=True)
ok = True
for c in (1, -1):
    for m in range(-4, 5):
        ok &= eq(add(mul(omega0(c, m), omega0(-c, m + 1)), mul(omega0(-c, m), omega0(c, m + 1))), mono(0, 2), P - 60)
print('v118 Lemma P99 (i): omega0(Y) omega0(-pY) + omega0(-Y) omega0(pY) = 2 at Y = +-p^m, m = -4..4:', ok, f'({time.time() - t0:.0f} s)', flush=True)
Fm1 = F(-1, 1, 1)                              # F(T, -p)
FmT = [sc(x, (-1)**n) for n, x in enumerate(Fm1)]      # F(-T, -p)
U = [sc(add(mul(omega0(-1, 0), F1[n]), mul(omega0(1, 0), FmT[n])), 1) for n in range(NT + 1)]
V = [add(mul(omega0(-1, 1), F1[n]), sc(mul(omega0(1, 1), FmT[n]), -1)) for n in range(NT + 1)]
from functools import lru_cache
@lru_cache(maxsize=None)
def gbq(A, B):                                 # Gaussian binomial in q = p^2, as a p-series tuple
    if B < 0 or B > A: return tuple(Z())
    if B == 0 or B == A: return tuple(mono(0))
    return tuple(add(list(gbq(A - 1, B - 1)), mul(mono(2*B), list(gbq(A - 1, B)))))
Uc = [Z() for _ in range(NT + 1)]; Vc = [Z() for _ in range(NT + 1)]
for r in range(0, NT + 1):
    for m in range(0, NT//2 + 1):
        if r + 2*m <= NT:
            Uc[r + 2*m] = add(Uc[r + 2*m], mul(mono(r*(r + 3)//2 + 2*m), mul(poch(1, 1, 2, r + 2*m), list(gbq(r + m, m)))))
        if r + 2*m + 1 <= NT:
            Vc[r + 2*m + 1] = add(Vc[r + 2*m + 1], mul(mono(r*(r + 5)//2 + 2*m + 1, -1), mul(poch(1, 1, 2, r + 2*m + 1), list(gbq(r + m, m)))))
print(f'v119 Lemma P100: 2U, 2V from (i) equal twice the closed forms (ii), to T^{NT}:', Feq(U, [sc(x, 2) for x in Uc]), Feq(V, [sc(x, 2) for x in Vc]), f'({time.time() - t0:.0f} s)', flush=True)
# ---------- numerics
from mpmath import mp, mpf, mpc, exp, pi, log, nstr, clsin, sin, cos, lu_solve, matrix
mp.dps = 60
Cl2 = clsin(2, pi/3)
def om0(Y, p, smax=4000):
    q = p*p; s = mpc(0); term = mpc(1); poch_ = mpc(1)
    for k in range(smax):
        if k > 0:
            poch_ *= (1 - q**k)
            term = p**(k*(k + 1)//2)*Y**k/poch_
        s += term
        if k > 30 and abs(term) < abs(s)*mpf(10)**-50: break
    return s
eps_ang = mpf('0.3')
for n in (0, -1):
    rows = []
    for r in [mpf('0.012'), mpf('0.009'), mpf('0.007'), mpf('0.0055'), mpf('0.0045')]:
        x = r*exp(1j*eps_ang); t = -2j*pi*x; p = -exp(-t/2)
        Y = p**(n + 1); v1, v2 = om0(Y, p), om0(-Y, p)
        rows.append((abs(t), log(abs(v1)), v1/v2))
    A = matrix([[1/a_, log(a_), 1] for a_, _, _ in rows]); b = matrix([lv for _, lv, _ in rows])
    c = lu_solve(A.T*A, A.T*b)
    s_ = (-1)**(n + 1)
    print(f'v120 Corollary 13 (iii), n = {n}: fitted log|omega0(p^(n+1))| = A/|t| + B log|t| + C with A = {nstr(c[0], 8)} against Cl2 cos eps = {nstr(Cl2*cos(eps_ang), 8)};'
          f' ratio omega0(p^(n+1))/omega0(-p^(n+1)) at the smallest |t|: {nstr(rows[-1][2], 8)} against {nstr((1 - s_*1j)/(1 + s_*1j), 3)}  ({time.time() - t0:.0f} s)', flush=True)
def Gp_num(eps, p):                            # third form of Lemma P96
    q = p*p; pinf = mpc(1); k = 0
    while True:
        f = p**(2*k + 1)
        if abs(f) < mpf(10)**-55: break
        pinf *= 1 - f; k += 1
    inv_q = [mpc(1)]
    for j in range(1, 6000):
        inv_q.append(inv_q[-1]/(1 - q**j))
        if abs(q**j) < mpf(10)**-55 and j > 50: break
    tot = mpc(0)
    for s_ in range(len(inv_q)):
        base = p**(s_*(s_ + 3)//2)*inv_q[s_]
        if abs(base) < mpf(10)**-40 and s_ > 40: break
        for j in range(len(inv_q)):
            term = base*p**j*inv_q[j]/(1 + eps*p**(s_ + 2*j + 1))
            tot += term
            if abs(p**j*inv_q[j]) < mpf(10)**-45 and j > 30: break
    return -eps*(1 - p)*pinf*tot
mp.dps = 30
al = mpf('1.2')
for eps in (1, -1):
    rows = []
    for tm in [mpf('0.06'), mpf('0.045'), mpf('0.035'), mpf('0.028')]:
        tt = tm*exp(-1j*al); p = -exp(-tt)
        rows.append((tm, log(abs(Gp_num(eps, p)))))
    A = matrix([[1/a_, log(a_), 1] for a_, _ in rows]); b = matrix([lv for _, lv in rows])
    c = lu_solve(A.T*A, A.T*b)
    print(f"v115 Observation M22 (k = 2, alpha = 1.2): fitted A for log|G'({eps:+d})| = {nstr(c[0], 6)} against max(2 Cl2 sin|alpha|, (pi^2/6) x cos alpha)/4 = {nstr(max(2*Cl2*sin(al), pi**2/6*cos(al))/4, 6)}  ({time.time() - t0:.0f} s)", flush=True)
