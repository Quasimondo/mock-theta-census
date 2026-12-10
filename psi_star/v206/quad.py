"""
addendum v206: the companions of sigma in Q(sqrt 2) and Q(sqrt 3), and the rule.

Series (literature):  W_1(q) = sum_{n>=0} (q)_n (-1)^n q^(n(n+1)/2)/(-q)_n,  W_2(q) = sum_{n>=1} (-1;q^2)_n (-q)^n/(q;q^2)_n
                      (Corson, Favero, Liesinger, Zubairy);
                      LL(q) = sum_{n>=1} (q)_(n-1) (-1)^n q^(n(n+1)/2)/(-q)_n (Lovejoy),  L(q) = sum_{n>=1} (q^2;q^2)_(n-1) q^n/(-q^2;q^2)_n;
                      M_3(q) = sum_{n>=1} (q^2;q^2)_(n-1) (-1)^n q^(n^2+n)/(-q)_(2n) (Lovejoy).
Here:  S_N = sum_{d=1}^N Q^((N+1-d)(2d-1)),  Omega(M) = sum_{m=1}^{2M} Q^(m(2M+1-m)/2) (oriented),
       T_l = sum_{N>=1} (Q^(N+1))_inf Q^(N l) S_N,
       Phi(a) = sum_{N>=1} (Q^(N+1))_inf/(a Q^N)_inf S_N,   R(a) = sum_{n>=0} Q^(n+1) (Q^2;Q^2)_n/(aQ;Q^2)_(n+1),
       A_j = sum_{N>=0} w_N Omega(N+j),  B_j = sum_{N>=0} tau_N Omega(N+j),
       tau_N = (Q^(N+1))_inf/(-Q^(N+1))_inf,  w_N = ((Q)_inf/(-Q)_inf) (-1;Q)_N/(Q)_N.

 1  Lemma P227: (1 + Q^l) T_l = T_(l-1) - Q^l (Q)_(l-1), 1 <= l <= 10
 2  Theorem 216 at five rational a: Phi(a) = R(a) = -sigma*(Q)/(2 (a;Q^2)_inf) - sum_i a Q^(2i+1)/((1 - a Q^(2i+1)) (a;Q^2)_(i+1)), below Q^40
 3  the same at a = -1 and a = -Q, below Q^LQ
 4  Lemma P229: W_2(Q) = -2 R(-1)
 5  Lemma P230: B_j + B_(j+1) = A_j and A_(j+1) = Q^(j+1) (2 + B_j - B_(j+1)), -6 <= j <= 6
 6  Corollary 69: A_0 = -2 W_2(Q), B_0 = 2 L(Q)
 7  literature: LL(q) = L(-q); LL = sum_{n>=1} sum_{-n<j<=n} (-1)^(n+j+1) q^(2n^2-j^2); W_1 = N+, W_2 = N- for 2 r1^2 - r2^2, r1 in 1/4 + Z
 8  Observation M83: N_3(Q) = sum_{n>=1} Q^n (Q^2;Q^2)_(n-1)/(-Q)_(2n) = (1/2) N- for 3n^2 - j^2 (weight 1/2 on |j| = 3|n|);
    M_3 = sum_{n>=1} sum_{-n<j<=n} (-1)^(n+j+1) q^(3n^2-j^2)

usage: python3 quad.py [LQ]      (default 160)
"""
import sys, time
from fractions import Fraction as Fr
from flint import fmpz_poly as Z
T0 = time.time(); ALL = []
def report(name, ok):
    ALL.append(bool(ok)); print("%-4s %s" % ("ok" if ok else "FAIL", name)); sys.stdout.flush()
LQ = int(sys.argv[1]) if len(sys.argv) > 1 else 160
sg = lambda n: 1 - 2 * (n % 2)
def tr(p):
    c = p.coeffs()
    return Z(c[:LQ]) if len(c) > LQ else p
def mono(e, c=1):
    assert e >= 0
    return Z([0]) if e >= LQ else Z([0] * e + [c])
def inv(p):
    c = [int(v) for v in p.coeffs()] + [0] * LQ
    assert c[0] == 1
    out = [0] * LQ; out[0] = 1
    nz = [i for i in range(1, LQ) if c[i]]
    for n in range(1, LQ):
        t = 0
        for i in nz:
            if i > n: break
            t += c[i] * out[n - i]
        out[n] = -t
    return Z(out)
def poch(e0, c, step, n=None):
    """(c Q^e0; Q^step)_n; n = None: infinite"""
    r = Z([1]); i = 0
    while (n is None or i < n) and e0 + step * i < LQ:
        r = tr(r * (1 - mono(e0 + step * i, c))); i += 1
    return r
def S(N):
    out = [0] * LQ
    for d in range(1, N + 1):
        e = (N + 1 - d) * (2 * d - 1)
        if e < LQ: out[e] += 1
    return Z(out)
def Omega(M):
    out = [0] * LQ
    rng, s = (range(1, 2 * M + 1), 1) if M >= 0 else (range(2 * M + 1, 1), -1)
    for m in rng:
        e2 = m * (2 * M + 1 - m); assert e2 % 2 == 0 and e2 >= 0
        if e2 // 2 < LQ: out[e2 // 2] += s
    return Z(out)
Qinf = poch(1, 1, 1); mQinf = poch(1, -1, 1); imQinf = inv(mQinf)
tails = {}                                              # (Q^(N+1))_inf
cur = Z([1])
for N in range(LQ, -1, -1):
    if N + 1 < LQ: cur = tr(cur * (1 - mono(N + 1)))
    tails[N] = cur
# ---------------------------------------------------------------- 1
def T(l):
    tot = Z([0])
    for N in range(1, LQ):
        if N * l + N >= LQ: break
        tot = tot + tr(tr(tails[N] * mono(N * l)) * S(N))
    return tot
Ts = [T(l) for l in range(0, 11)]
report("1  Lemma P227: (1 + Q^l) T_l = T_(l-1) - Q^l (Q)_(l-1), 1 <= l <= 10, below Q^%d" % LQ,
       all(tr((1 + mono(l)) * Ts[l]) == Ts[l - 1] - tr(mono(l) * poch(1, 1, 1, l - 1)) for l in range(1, 11)))
sigstar = Z([0]); num = Z([1])                           # sigma*(Q) = -2 sum Q^(n+1) (Q^2;Q^2)_n
for n in range(0, LQ - 1):
    sigstar = sigstar - 2 * tr(num * mono(n + 1)); num = tr(num * (1 - mono(2 * n + 2))) if 2 * n + 2 < LQ else num
report("   T_0 = -sigma*(Q)/2 (Theorem 205 (b) of v195)", 2 * Ts[0] == -sigstar)
# ---------------------------------------------------------------- 2: rational a, exact fractions, below Q^LF
LF = 40
def fmul(a, b):
    c = [Fr(0)] * LF
    for i, x in enumerate(a):
        if x:
            for j in range(LF - i):
                if b[j]: c[i + j] += x * b[j]
    return c
def finv(a):
    b = [Fr(0)] * LF; b[0] = 1 / a[0]
    for n in range(1, LF): b[n] = -sum(a[k] * b[n - k] for k in range(1, n + 1)) / a[0]
    return b
def fone(): return [Fr(1)] + [Fr(0)] * (LF - 1)
def ffac(e, c):
    f = fone()
    if e < LF: f[e] -= c
    return f
def fpoch(e0, c, step, n=None):
    r = fone(); i = 0
    while (n is None or i < n) and e0 + step * i < LF:
        r = fmul(r, ffac(e0 + step * i, c)); i += 1
    return r
def fS(N):
    out = [Fr(0)] * LF
    for d in range(1, N + 1):
        e = (N + 1 - d) * (2 * d - 1)
        if e < LF: out[e] += 1
    return out
def fPhi(a):
    tot = [Fr(0)] * LF
    for N in range(1, LF):
        w = fmul(fpoch(N + 1, 1, 1), finv(fpoch(N, a, 1)))
        tot = [x + y for x, y in zip(tot, fmul(w, fS(N)))]
    return tot
def fR(a):
    tot = [Fr(0)] * LF; nu = fone(); de = fone()
    for n in range(0, LF - 1):
        de = fmul(de, ffac(2 * n + 1, a))
        t = fmul(nu, finv(de)); tot = [x + (t[i - n - 1] if i >= n + 1 else 0) for i, x in enumerate(tot)]
        nu = fmul(nu, ffac(2 * n + 2, 1))
    return tot
def ftails(a):
    ss = [Fr(int(c)) for c in (sigstar.coeffs() + [0] * LF)[:LF]]
    out = [-x / 2 for x in fmul(ss, finv(fpoch(0, a, 2)))]
    for i in range(0, LF):
        if 2 * i + 1 >= LF: break
        t = finv(fmul(ffac(2 * i + 1, a), fpoch(0, a, 2, i + 1)))
        out = [x - a * (t[k - 2 * i - 1] if k >= 2 * i + 1 else 0) for k, x in enumerate(out)]
    return out
ok = True
for a in (Fr(0), Fr(2), Fr(1, 3), Fr(-5, 2), Fr(-7)):
    p = fPhi(a); ok = ok and p == fR(a) and p == ftails(a)
report("2  Theorem 216 at a = 0, 2, 1/3, -5/2, -7: the double sum, the single series and the form with sigma* agree below Q^%d" % LF, ok)
# ---------------------------------------------------------------- 3: a = -1, -Q exactly
def Phi_int(e):                                          # a = -Q^e
    tot = Z([0])
    for N in range(1, LQ):
        tot = tot + tr(tr(tails[N] * inv(poch(N + e, -1, 1))) * S(N))
    return tot
def R_int(e):
    tot = Z([0]); nu = Z([1]); de = Z([1])
    for n in range(0, LQ - 1):
        de = tr(de * (1 + mono(2 * n + 1 + e))) if 2 * n + 1 + e < LQ else de
        tot = tot + tr(tr(nu * inv(de)) * mono(n + 1))
        nu = tr(nu * (1 - mono(2 * n + 2))) if 2 * n + 2 < LQ else nu
    return tot
def tails_int(e):                                        # (a;Q^2)_inf * [form with sigma*] times 2, to stay in integers: see below
    a_inf = poch(e, -1, 2)                               # (a;Q^2)_inf, a = -Q^e
    out = -sigstar                                       # 2 (a;Q^2)_inf Phi(a) = -sigma* - 2 sum_i a Q^(2i+1) (a Q^(2i+2);Q^2)_inf/(1 - a Q^(2i+1))
    for i in range(0, LQ):
        if 2 * i + 1 + e >= LQ: break
        out = out + 2 * tr(tr(mono(2 * i + 1 + e) * poch(e + 2 * i + 2, -1, 2)) * inv(1 + mono(2 * i + 1 + e)))
    return out, a_inf
ok = True
for e in (0, 1):
    p = Phi_int(e); t, ainf = tails_int(e)
    ok = ok and p == R_int(e) and tr(2 * ainf * p) == t
report("3  Theorem 216 at a = -1 and a = -Q, all three forms, below Q^%d" % LQ, ok)
# ---------------------------------------------------------------- the series of the literature
def W1():
    tot = Z([0]); nu = Z([1]); de = Z([1]); n = 0
    while n * (n + 1) // 2 < LQ:
        tot = tot + tr(tr(nu * inv(de)) * mono(n * (n + 1) // 2, sg(n))); n += 1
        nu = tr(nu * (1 - mono(n))); de = tr(de * (1 + mono(n)))
    return tot
def W2():
    tot = Z([0]); nu = Z([1]); de = Z([1])
    for n in range(1, LQ):
        nu = tr(nu * (1 + mono(2 * (n - 1)))) if 2 * (n - 1) < LQ else nu
        de = tr(de * (1 - mono(2 * n - 1))) if 2 * n - 1 < LQ else de
        tot = tot + tr(tr(nu * inv(de)) * mono(n, sg(n)))
    return tot
def LLs():
    tot = Z([0]); nu = Z([1]); de = Z([1]); n = 1
    while n * (n + 1) // 2 < LQ:
        de = tr(de * (1 + mono(n)))
        tot = tot + tr(tr(nu * inv(de)) * mono(n * (n + 1) // 2, sg(n)))
        nu = tr(nu * (1 - mono(n))); n += 1
    return tot
def Ls():
    tot = Z([0]); nu = Z([1]); de = Z([1])
    for n in range(1, LQ):
        de = tr(de * (1 + mono(2 * n))) if 2 * n < LQ else de
        tot = tot + tr(tr(nu * inv(de)) * mono(n))
        nu = tr(nu * (1 - mono(2 * n))) if 2 * n < LQ else nu
    return tot
w1, w2, ll, ls = W1(), W2(), LLs(), Ls()
report("4  Lemma P229: W_2(Q) = -2 sum_n Q^(n+1) (Q^2;Q^2)_n/(-Q;Q^2)_(n+1), below Q^%d" % LQ, w2 == -2 * R_int(0))
# ---------------------------------------------------------------- 5, 6: the lattice
ratio = tr(Qinf * imQinf)
def lattice(j, e):                                       # e = 0: A_j (weights w_N); e = 1: B_j (weights tau_N)
    tot = Z([0]); nu = Z([1]); de = Z([1])
    for N in range(0, LQ + abs(j) + 2):
        tot = tot + tr(tr(tr(nu * inv(de)) * ratio) * Omega(N + j))
        if N + 1 >= LQ: break
        nu = tr(nu * (1 + mono(e + N))); de = tr(de * (1 - mono(N + 1)))
    return tot
A = {j: lattice(j, 0) for j in range(-6, 8)}; B = {j: lattice(j, 1) for j in range(-6, 8)}
cut = lambda p: Z(p.coeffs()[:LQ - 10])                 # for j < 0 the terms N >= LQ - 1 of the lattice sums are cut off: compare below Q^(LQ-10)
ok = True
for j in range(-6, 7):
    ok = ok and cut(B[j] + B[j + 1]) == cut(A[j])
    if j + 1 >= 0: ok = ok and cut(A[j + 1]) == cut(tr(mono(j + 1) * (2 + B[j] - B[j + 1])))
    else: ok = ok and cut(tr(mono(-j - 1) * A[j + 1])) == cut(2 + B[j] - B[j + 1])
report("5  Lemma P230: B_j + B_(j+1) = A_j and A_(j+1) = Q^(j+1) (2 + B_j - B_(j+1)), -6 <= j <= 6, below Q^%d" % (LQ - 10), ok)
report("6  Corollary 69: A_0 = -2 W_2(Q) and B_0 = 2 L(Q), below Q^%d" % LQ, A[0] == -2 * w2 and B[0] == 2 * ls)
print("     A_0 =", [int(c) for c in A[0].coeffs()[:12]], " B_0 =", [int(c) for c in B[0].coeffs()[:12]])
# ---------------------------------------------------------------- 7
c = (ls.coeffs() + [0] * LQ)[:LQ]
ok = Z([sg(i) * int(c[i]) for i in range(LQ)]) == ll
h = [0] * LQ
n = 1
while n * n < LQ:
    for j in range(-n + 1, n + 1):
        e = 2 * n * n - j * j
        if e < LQ: h[e] += sg(n + j + 1)
    n += 1
ok = ok and Z(h) == ll
cp = [0] * LQ; cm = [0] * LQ; Rg = int(LQ ** 0.5) + 6
for n in range(-4 * Rg, 4 * Rg + 1):
    for v in range(-4 * Rg, 4 * Rg + 1):
        e = 2 * n * n + n - v * v
        assert abs(4 * n + 1) != 4 * abs(v) and abs(4 * n + 1) != 2 * abs(v)
        if abs(4 * n + 1) > 4 * abs(v) and 0 <= e < LQ: cp[e] += sg(n + v)
        if abs(4 * n + 1) < 2 * abs(v) and 0 <= -e < LQ: cm[-e] += sg(n + v)
report("7  LL(q) = L(-q); Lovejoy's double sum for LL; W_1 = N+ and W_2 = N- for 2 r1^2 - r2^2, below q^%d" % LQ, ok and Z(cp) == w1 and Z(cm) == w2)
# ---------------------------------------------------------------- 8: Q(sqrt 3)
def M3():
    tot = Z([0]); nu = Z([1]); de = Z([1]); n = 1
    while n * n + n < LQ:
        de = tr(tr(de * (1 + mono(2 * n - 1))) * (1 + mono(2 * n)))
        tot = tot + tr(tr(nu * inv(de)) * mono(n * n + n, sg(n)))
        nu = tr(nu * (1 - mono(2 * n))); n += 1
    return tot
def N3():
    tot = Z([0]); nu = Z([1]); de = Z([1])
    for n in range(1, LQ):
        if 2 * n - 1 < LQ: de = tr(de * (1 + mono(2 * n - 1)))
        if 2 * n < LQ: de = tr(de * (1 + mono(2 * n)))
        tot = tot + tr(tr(nu * inv(de)) * mono(n))
        if 2 * n < LQ: nu = tr(nu * (1 - mono(2 * n)))
    return tot
m3, n3 = M3(), N3()
h = [0] * LQ; n = 1
while 2 * n * n < LQ:
    for j in range(-n + 1, n + 1):
        e = 3 * n * n - j * j
        if e < LQ: h[e] += sg(n + j + 1)
    n += 1
neg2 = [0] * LQ                                          # 2 * N- (weights doubled to stay in integers)
for n in range(-Rg, Rg + 1):
    for j in range(-4 * Rg, 4 * Rg + 1):
        e = j * j - 3 * n * n
        if e <= 0 or e >= LQ: continue
        if abs(j) > 3 * abs(n): neg2[e] += 2 * sg(n + j + 1)
        elif abs(j) == 3 * abs(n): neg2[e] += sg(n + j + 1)
report("8  Lovejoy's double sum for M_3; Observation M83: 4 N_3(Q) = 2 N- (cone |j| > 3|n|, weight 1/2 on the edge), below Q^%d" % LQ, Z(h) == m3 and 4 * n3 == Z(neg2))
print("     N_3 =", [int(c) for c in n3.coeffs()[:26]])
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", all(ALL))
