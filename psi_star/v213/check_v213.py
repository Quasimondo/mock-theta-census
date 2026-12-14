"""Independent check of docs/addendum-v213.md (Claude Opus).
Own implementation of the recipe (S) from the notation paragraph of v213 (graded exponential, exact arithmetic in Q,
Q(sqrt5), Q(sqrt-3)); nothing from recipes.py, v45/formal.py or v190/recipe.py. The recipe (R) is my own code from
psi_star/v190/check_v190.py (executed from its source). The alpha_j, beta_j printed in psi_star/v45/run_log.txt
(6 digits, the output of formal.py) are read as data only, to test that (S) as written is what formal.py computes.
"""
import sys, time, math, io, contextlib, ast
from fractions import Fraction as Fr
import mpmath as mp
T0 = time.time()
ALL = []
def report(name, ok, extra=''):
    ALL.append(bool(ok)); print(('OK   ' if ok else 'FAIL ') + name + ('  ' + extra if extra else '')); sys.stdout.flush()
src = open('../v190/check_v190.py').read()
ns = {'__name__': 'v190', '__file__': '../v190/check_v190.py'}
with contextlib.redirect_stdout(io.StringIO()):
    exec('\n'.join(src.split('\n')[:118]), ns)      # QD, bernoulli, recipe (R)
QD, bernoulli, recipeR = ns['QD'], ns['bernoulli'], ns['recipe']

def ppolys(N):
    """p_n(y) as coefficient lists over Z: p_0 = y, p_{n+1} = y(1+y) p_n'"""
    P = [[0, 1]]
    for _ in range(N):
        p = P[-1]; der = [i*p[i] for i in range(1, len(p))]
        new = [0]*(len(der) + 2)
        for i, c in enumerate(der): new[i+1] += c; new[i+2] += c
        P.append(new)
    return P
PP = ppolys(60)
BN = bernoulli(60)

def recipeS(A, B, y, J, one):
    """a_j(A, B; y), j <= J, of the recipe (S); 'one' is the unit of the field (Fraction(1) or QD(1, 0, d))."""
    zero = one*0
    def pv(n):
        s = zero; yp = one
        for c in PP[n]:
            s = s + yp*c; yp = yp*y
        return s
    W2 = 2*J
    S = {}
    def add(key, val):
        S[key] = S.get(key, zero) + val
    for m in range(3, W2 + 3):                     # (1/h) phi_m t^m/m!, weight m - 2
        add((-1, m), -pv(m - 2)*Fr(1, math.factorial(m)))
    add((0, 1), one*B + y*Fr(1, 2))                # l_1 = B + y/2
    for m in range(2, W2 + 1):
        add((0, m), pv(m - 1)*Fr(1, 2*math.factorial(m)))
    add((1, 0), one*Fr(-1, 24))
    k = 1
    while 2*(2*k - 1) <= W2:
        for m in range(0, W2 - 2*(2*k - 1) + 1):
            add((2*k - 1, m), -pv(2*k + m - 2)*(BN[2*k]/math.factorial(2*k)/math.factorial(m)))
        k += 1
    Sw = {}
    for (a, b), v in S.items():
        w = 2*a + b
        assert w >= 1
        if w <= W2: Sw.setdefault(w, []).append(((a, b), v))
    E = {0: {(0, 0): one}}
    for w in range(1, W2 + 1):
        acc = {}
        for u in range(1, w + 1):
            for (a1, b1), v1 in Sw.get(u, []):
                for (a2, b2), v2 in E[w - u].items():
                    key = (a1 + a2, b1 + b2); acc[key] = acc.get(key, zero) + v1*v2*u
        E[w] = {kk: vv*Fr(1, w) for kk, vv in acc.items()}
    D = one*A + y
    Dinv = (1/D) if isinstance(D, Fr) else D.inv()
    out = []
    for j in range(J + 1):
        c = zero
        for (a, b), v in E[2*j].items():
            if b % 2: continue
            df = 1
            for i in range(b - 1, 0, -2): df *= i
            p = one
            for _ in range(b//2): p = p*Dinv
            c = c + v*df*p
        out.append(c)
    return out

# ---------------------------------------------------------------- A. Theorem 226 at rational points and at the two points of the note
print('Part A. Theorem 226')
ok = True
for y0 in [Fr(1, 2), Fr(1), Fr(3, 2), Fr(2), Fr(5), Fr(1, 7), Fr(7, 3), Fr(-3), Fr(-1, 3), Fr(-5, 2), Fr(9, 4)]:
    cR = recipeR(QD(y0, 0, 5), 10)
    aS = recipeS(Fr(1, 2), Fr(1, 4), 1/y0, 10, Fr(1))
    ok &= all(cR[j].b == 0 and cR[j].a == 2**j*aS[j] for j in range(11))
    if y0 == Fr(1, 2): ex = (cR[1].a, cR[2].a)
report(f'Thm 226: c_j(y0) = 2^j a_j(1/2, 1/4; 1/y0), exact, j <= 10, at 11 rational y0 (c_1, c_2 at y0 = 1/2: {ex[0]}, {ex[1]})', ok and ex == (Fr(-19, 600), Fr(25997, 3600000)))
cm = recipeR(QD(Fr(-1, 3), 0, 5), 2)
report('Thm 226 table: c_1, c_2 at y0 = -1/3 are 19/600, 25997/3600000', (cm[1].a, cm[2].a) == (Fr(19, 600), Fr(25997, 3600000)))
JJ = 14
aR = recipeR(QD(Fr(1, 2), Fr(1, 2), 5), JJ)                 # y0 = phi
bR = recipeR(QD(Fr(-1, 2), Fr(1, 2), -3), JJ)               # y0 = e^{2 pi i/3}
alS = recipeS(Fr(1, 2), Fr(1, 4), QD(Fr(-1, 2), Fr(1, 2), 5), JJ, QD(1, 0, 5))     # y = (sqrt5 - 1)/2
beS = recipeS(Fr(1, 2), Fr(1, 4), QD(Fr(-1, 2), Fr(-1, 2), -3), JJ, QD(1, 0, -3))  # y = e^{-2 pi i/3}
ok = all(aR[j] == alS[j]*2**j for j in range(JJ + 1)) and all(bR[j] == beS[j]*2**j for j in range(JJ + 1))
report(f'Thm 226 at the two points: a_j = alpha_j = 2^j a_j(1/2, 1/4; (sqrt5-1)/2) and b_j = beta_j, exact, j <= {JJ}', ok)
# (S) as written is what formal.py computes: against the alpha_j, beta_j printed in v45/run_log.txt (data)
import ast as _ast
lines = open('../v45/run_log.txt').read().split('\n')
al = [float(x) for x in _ast.literal_eval([l for l in lines if l.startswith('alpha_j:')][0][len('alpha_j:'):].strip())]
be = [complex(x.replace(' ', '')) for x in _ast.literal_eval([l for l in lines if l.startswith('beta_j:')][0][len('beta_j:'):].strip())]
dev = max(max(abs(complex(2**j*alS[j].c()) - al[j])/abs(al[j]) for j in range(min(15, len(al)))),
          max(abs(complex(2**j*beS[j].c()) - be[j])/abs(be[j]) for j in range(min(15, len(be)))))
report(f'Recipe (S) as written in v213 reproduces the alpha_j, beta_j printed by v45 (formal.py), j <= 14', dev < 1e-5, f'max rel. dev. {dev:.1e} (6 printed digits)')

# ---------------------------------------------------------------- B. Lemmas P251, P252, P253 numerically
print('Part B. Lemmas P251, P252 (b), P253 numerically')
mp.mp.dps = 50
def F(s, A, B, h):
    Q = mp.exp(-h); tot = 0; term = mp.mpf(1); m = 0; Qm = mp.mpf(1); best = 0
    while True:
        tot += term
        best = max(best, abs(term))
        if m > 10 and abs(term) < mp.mpf(10)**-45*best: return tot
        m += 1; Qm *= Q
        term = term*s*Q**(A*(2*m - 1)/2 + B)/(1 - Qm)
def lead(s, A, B):
    X = mp.findroot(lambda X: 1 - X - s*X**A, mp.mpf('0.5')) if A > 0 else 1 - s
    mu = -mp.log(X)
    Psi = mu*mp.log(s) - A*mu**2/2 + mp.pi**2/6 - mp.polylog(2, X)
    const = X**B*(X + A*(1 - X))**-0.5
    return Psi, const, X/(1 - X)
okb = True; rowsb = []
for A, B, yv in ((Fr(1, 2), Fr(1, 4), Fr(2)), (Fr(1, 2), Fr(1, 4), Fr(1, 2)), (Fr(1), Fr(-1, 3), Fr(3, 2)), (Fr(2), Fr(1, 5), Fr(1, 3))):
    X = yv/(1 + yv)
    s = mp.mpf((1 - X).numerator)/(1 - X).denominator/(mp.mpf(X.numerator)/X.denominator)**(mp.mpf(A.numerator)/A.denominator)
    aj = recipeS(A, B, yv, 5, Fr(1))
    Psi, const, ychk = lead(s, mp.mpf(A.numerator)/A.denominator, mp.mpf(B.numerator)/B.denominator)
    qs = []
    for h in (mp.mpf('0.04'), mp.mpf('0.02')):
        val = F(s, mp.mpf(A.numerator)/A.denominator, mp.mpf(B.numerator)/B.denominator, h)*mp.exp(-Psi/h)/const
        qs.append([(val - mp.fsum(mp.mpf(aj[i].numerator)/aj[i].denominator*h**i for i in range(J)))/(mp.mpf(aj[J].numerator)/aj[J].denominator*h**J) for J in range(1, 5)])
    rowsb.append((A, B, yv, qs))
    okb &= abs(ychk - mp.mpf(yv.numerator)/yv.denominator) < 1e-30 and all(abs(q - 1) < 0.06 for q in qs[1]) and all(abs(q2 - 1) <= abs(q1 - 1) + 1e-3 for q1, q2 in zip(qs[0], qs[1]))
for A, B, yv, qs in rowsb:
    print(f'    A = {A}, B = {B}, y = {yv}: quotients J = 1..4 at h = 0.04: ' + ', '.join(mp.nstr(q, 5) for q in qs[0]) + ';  h = 0.02: ' + ', '.join(mp.nstr(q, 5) for q in qs[1]))
report('P252 (b): F_s(e^{-h}) e^{-Psi/h}/const = sum a_j h^j + a_J h^J (1 + O(h)), J = 1..4, at four (A, B, y), two of them outside A = 1/2', okb)
# P252 (a)
ok = True; mx = -1e9
for A, B, s in ((0.5, 0.25, 0.7), (1.0, -0.3, 2.0), (0.0, 0.4, 0.6), (2.0, 1.0, 5.0)):
    for h in (0.2, 0.05):
        Q = mp.exp(-h); logterm = mp.mpf(0); lp = 0
        for m in range(0, int(12/h)):
            if m > 0: lp += mp.log(1 - Q**m)
            lt = m*mp.log(s) - h*(A*m*m/2 + B*m) - lp
            mu = h*m
            Psi = mu*mp.log(s) - A*mu**2/2 + mp.pi**2/6 - (mp.polylog(2, mp.exp(-mu)) if m > 0 else mp.pi**2/6)
            bnd = Psi/h - B*h*m
            mx = max(mx, lt - bnd); ok &= lt <= bnd + 1e-25
report(f'P252 (a): log(term) <= Psi(hm)/h - B hm for four (A, B, s), h = 0.2, 0.05, all m < 12/h (largest difference {mp.nstr(mx, 3)})', ok)
# P251 at s with rational y0 (y0 = 1: s = 2^{-1/2}; y0 = 1/2: s = 6^{-1/2}) against the recipe (R)
ok = True; rows = []
for y0, s in ((Fr(1), 1/mp.sqrt(2)), (Fr(1, 2), 1/mp.sqrt(6))):
    y0f = mp.mpf(y0.numerator)/y0.denominator; w0 = y0f/(1 + y0f); L = -mp.log(1 - w0)/2
    cR = recipeR(QD(y0, 0, 5), 5)
    for t in (mp.mpf('0.02'),):
        g = F(s, mp.mpf(1)/2, mp.mpf(1)/4, 2*t)
        val = g*mp.exp(-(L**2 + mp.polylog(2, w0))/(2*t))/((1 - w0)**0.25*(1 - w0/2)**-0.5)
        qs = [(val - mp.fsum(mp.mpf(cR[i].a.numerator)/cR[i].a.denominator*t**i for i in range(J)))/(mp.mpf(cR[J].a.numerator)/cR[J].a.denominator*t**J) for J in range(1, 5)]
        rows.append((y0, qs)); ok &= all(abs(q - 1) < 0.06 for q in qs)
for y0, qs in rows: print(f'    P251, y0 = {y0}, t = 0.02: quotients J = 1..4: ' + ', '.join(mp.nstr(q, 5) for q in qs))
report('P251 with P253: g_s(t) against the recipe (R) at s = 2^{-1/2}, 6^{-1/2} (y0 = 1, 1/2), four orders', ok)
# P253: dictionary
ok = True
for s in (mp.mpf('0.3'), mp.mpf('0.8'), mp.mpf(1)):
    w0 = mp.findroot(lambda w: w*w - s*s*(1 - w), mp.mpf('0.5')); L = -mp.log(1 - w0)/2; y0 = w0/(1 - w0)
    Psi, const, yy = lead(s, mp.mpf(1)/2, mp.mpf(1)/4)
    ok &= abs(Psi - (L**2 + mp.polylog(2, w0))) < 1e-40 and abs(yy - 1/y0) < 1e-40 and abs(const - (1 - w0)**0.25*(1 - w0/2)**-0.5) < 1e-40
report('P253: Psi(mu*) = L^2 + Li2(w0), y = 1/y0, the constants agree (s = 0.3, 0.8, 1)', ok)

# ---------------------------------------------------------------- C. Corollary 74 (A = B = 0)
print('Part C. Corollary 74')
ok = True
for yv in (Fr(2), Fr(1, 3), Fr(5), Fr(1), Fr(7, 2), Fr(-4), Fr(2, 9)):
    s = 1/(1 + yv)                     # y = (1 - s)/s
    aS = recipeS(Fr(0), Fr(0), yv, 10, Fr(1))
    # e_j(s): exp(sum_k B_2k h^{2k-1} Li_{2-2k}(s)/(2k)!), Li_{-n}(s) = p_n(s/(1-s))
    ys = s/(1 - s)
    Li = lambda n: sum(c*ys**i for i, c in enumerate(PP[n]))
    ser = [Fr(0)]*11
    for k in range(1, 7):
        if 2*k - 1 <= 10: ser[2*k - 1] += BN[2*k]*Li(2*k - 2)/math.factorial(2*k)
    E = [Fr(1)] + [Fr(0)]*10
    for n in range(1, 11):   # E' = ser' E
        E[n] = sum(i*ser[i]*E[n - i] for i in range(1, n + 1))/n
    ok &= all(aS[j] == E[j] for j in range(11))
report('Cor 74 (Observation M85 for all orders): a_j(0, 0; (1-s)/s) = e_j(s), exact, j <= 10, seven points (incl. s = 1/3, 3/4, 1/6 of v212 and points outside (0,1))', ok)

# ---------------------------------------------------------------- D. Lemma P254 and Corollary 76
print('Part D. Lemma P254, Corollary 76')
ok = True
for A, B in ((Fr(1, 2), Fr(1, 4)), (Fr(2), Fr(0)), (Fr(1), Fr(1, 3)), (Fr(1, 3), Fr(-2)), (Fr(0), Fr(0)), (Fr(5, 2), Fr(7, 4))):
    for yv in (Fr(2), Fr(1, 3), Fr(-5, 3), Fr(4, 7)):
        if A + yv == 0 or (1 - A) + (-1 - yv) == 0: continue
        a1 = recipeS(A, B, yv, 8, Fr(1)); a2 = recipeS(1 - A, Fr(1, 2) - B, -1 - yv, 8, Fr(1))
        ok &= all(a2[j] == (-1)**j*a1[j] for j in range(9))
report('P254: a_j(1-A, 1/2-B; -1-y) = (-1)^j a_j(A, B; y), exact, j <= 8, 24 cases', ok)
ok = all((aR[j].b == 0) if j % 2 == 0 else (aR[j].a == 0) for j in range(JJ + 1)) and all((bR[j].b == 0) if j % 2 == 0 else (bR[j].a == 0) for j in range(JJ + 1))
ok &= all(recipeR(QD(y0, 0, 5), 6)[j].a == (-1)**j*recipeR(QD(-y0/(1 + y0), 0, 5), 6)[j].a for y0 in (Fr(1, 2), Fr(3)) for j in range(7))
report(f'Cor 76: alpha_j rational for even j, in Q sqrt5 for odd j; beta_j in Q resp. Q sqrt-3 (j <= {JJ}); c_j(-y0/(1+y0)) = (-1)^j c_j(y0) (two y0, j <= 6)', ok)

print(f'\n{sum(ALL)}/{len(ALL)} checks passed; {time.time()-T0:.0f} s')
print('ALL OK' if all(ALL) else 'SOME FAILED')
