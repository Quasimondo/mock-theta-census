"""Independent spot check of addenda v104-v106 (Claude Opus, 3 Dec 2026). Own code from the text; nothing from collapse.py,
theta_identities.py, components.py, alpha3.py, ternary.py, m14.py.
A. Lemma P83 exactly to Q^N1.
B. Theorems 116, 117 exactly to Q^N1: (Q)_inf A*, (Q)_inf B* for the six components of k = 2, computed from the collapsed forms of
   Theorems 111 (v104) and 114 (v105) with a_k, b_k of v103 in place of u_{-k}, against the theta series f(a) of the tables.
C. The collapsed forms with the lattice values themselves (u_j from the double sums of Theorem 94 (b) of v92) against the negative
   cone sums N^- of all six components of k = 2 (my own lattice enumeration), exactly to Q^N2 modulo a 31-bit prime. For F1 this is
   M11 again (checked in v103's folder from the double sum R); for F3 and alpha = 3 it is M11/M15 in the form of Theorems 111, 114.
D. Theorems 112, 115 (the twelve sums with a_k, b_k are the characters N(r, s) of M(5,7) over (Q)_inf) exactly to Q^1088; then the
   twelve identities of Theorems 116, 117 with these characters and Rogers' series summed as q-series, exactly to Q^18500 modulo two
   31-bit primes (python-flint). The bound of the valence formula, (1/12)[PSL2(Z) : Gamma(840)]/840 = 18432 in Q, recomputed by hand.
Not checked: Theorem 113 and Corollary 9, M15 for k = 3, 4, the ternary space (§5 of v105), the proofs of Theorems 111, 112
(read only), and the classical theorems quoted from memory in v106 (Schoeneberg's theorem, the valence formula)."""
import time
t0 = time.time()
N1 = 1500
OFF = 4                                        # Laurent offset for the few negative powers
def zero(): return [0]*(N1 + OFF + 1)
def sh(a, e):                                  # multiply by Q^e
    r = zero()
    for i, v in enumerate(a):
        j = i + e
        if v and 0 <= j <= N1 + OFF: r[j] += v
    return r
def mul(a, b):                                 # offset-aware product: index i means exponent i - OFF
    r = zero(); nz = [(i, v) for i, v in enumerate(a) if v]
    for i, v in nz:
        for j in range(max(0, OFF - i), N1 + 2*OFF + 1 - i):
            if j < len(b) and b[j]: r[i + j - OFF] += v*b[j]
    return r
def add(*xs):
    r = zero()
    for x in xs:
        for i, v in enumerate(x): r[i] += v
    return r
def neg(a): return [-v for v in a]
def mono(e, c=1): r = zero(); r[e + OFF] = c; return r
inv_poch = [mono(0)]                           # 1/(Q)_n
for n in range(1, 120):
    p = inv_poch[-1][:]
    for k in range(OFF + n, N1 + OFF + 1): p[k] += p[k - n]
    inv_poch.append(p)
qinf = mono(0)
for i in range(1, N1 + 1):
    for k in range(N1 + OFF, OFF + i - 1, -1): qinf[k] -= qinf[k - i]
def ser(gen):                                  # sum of monomial*inv_poch terms: gen yields (exponent, n, sign)
    r = zero()
    for e, n, s in gen:
        if e > N1: continue
        src = inv_poch[n]
        for k in range(OFF, N1 + OFF + 1 - e):
            if src[k]: r[k + e] += s*src[k]
    return r
z00 = ser((j*j, 2*j, 1) for j in range(40)); z01 = ser((j*j + j, 2*j + 1, 1) for j in range(40))
z10 = ser((j*j + j, 2*j, 1) for j in range(40)); z11 = ser((j*j + 2*j, 2*j + 1, 1) for j in range(40))
lemma = add(mul(z00, z10), neg(sh(mul(z01, z11), 1)))
print(f'A. Lemma P83, z00 z10 - Q z01 z11 = 1 exactly to Q^{N1}:', lemma == mono(0), f'({time.time() - t0:.0f} s)', flush=True)
# a_k, b_k of v103 as polynomials (lists with offset), k <= K
K = 70
a = [mono(0), zero()]; b = [zero(), mono(0)]
for k in range(K):
    a.append(add(sh(a[k], k + 2), sh(a[k + 1], 1))); b.append(add(sh(b[k], k + 2), sh(b[k + 1], 1)))
def wsum(x, terms):                            # sum over (exponent, kappa, n) of Q^e x_kappa/(Q)_n
    r = zero()
    for e, kap, n in terms:
        if e > N1 or kap > K + 1: continue
        r = add(r, sh(mul(x[kap], inv_poch[n]), e))
    return r
I = range(0, 34)
U_p = lambda x: wsum(x, ((i*i - i, 2*i, 2*i) for i in I))
U_m = lambda x: wsum(x, ((i*i, 2*i + 1, 2*i + 1) for i in I))
V_p = lambda x: wsum(x, (((i - 1)*(i - 2), 2*i, 2*i - 1) for i in range(1, 34)))
V_m = lambda x: wsum(x, (((i - 1)**2, 2*i + 1, 2*i) for i in I))
W_p = lambda x: wsum(x, ((i*i - 2*i, 2*i, 2*i) for i in I))
W_m = lambda x: wsum(x, ((i*i - i, 2*i + 1, 2*i + 1) for i in I))
forms = {                                      # name: function of the sums (dict) -> series
 'F1, l=1': lambda S: add(mul(z00, S['U+']), neg(mul(z01, S['U-']))),
 'F1, l=2': lambda S: add(mul(z10, S['U-']), neg(sh(mul(z11, S['U+']), 1))),
 'F3, l=1': lambda S: sh(neg(add(mul(z00, S['V+']), neg(mul(z01, S['V-'])))), -2),
 'F3, l=2': lambda S: sh(add(sh(mul(z11, S['V+']), 1), neg(mul(z10, S['V-']))), -2),
 'A3, l=1': lambda S: add(mul(z01, S['W+']), neg(sh(mul(z00, S['W-']), -1))),
 'A3, l=2': lambda S: add(neg(mul(z10, S['W+'])), mul(z11, S['W-'])),
}
def f(av):
    r = zero(); s = -80
    for s in range(-80, 81):
        e2 = 35*s*s + av*s
        if e2 % 2 == 0 and -OFF <= e2//2 <= N1: r[e2//2 + OFF] += (-1)**(s % 2)
    return r
F = lambda *terms: add(*[sh(f(av)if c > 0 else neg(f(av)), e) for c, e, av in terms])   # (sign, power of Q, a)
tables = {'F1, l=1': (F((1, 0, 1), (1, 3, 29)), F((-1, 0, 15))), 'F1, l=2': (F((-1, 1, 15)), F((1, 0, 13), (-1, 2, 27))),
          'F3, l=1': (F((-1, 0, 11), (1, 3, 31)), F((1, 1, 25))), 'F3, l=2': (F((1, 2, 25)), F((-1, -1, 3), (1, 0, 17))),
          'A3, l=1': (F((1, 0, 9), (1, 1, 19)), F((-1, -1, 5))), 'A3, l=2': (F((-1, 0, 5)), F((1, 1, 23), (1, 3, 33)))}
SA = {'U+': U_p(a), 'U-': U_m(a), 'V+': V_p(a), 'V-': V_m(a), 'W+': W_p(a), 'W-': W_m(a)}
SB = {'U+': U_p(b), 'U-': U_m(b), 'V+': V_p(b), 'V-': V_m(b), 'W+': W_p(b), 'W-': W_m(b)}
NC = 33*33 - 1                                 # the i-sums stop at i = 33; the term i starts at Q^(i^2 + i) (a_k, b_k start near Q^k)
for name, fn in forms.items():
    Astar, Bstar = mul(qinf, fn(SA)), mul(qinf, fn(SB))
    ta, tb = tables[name]
    okA = Astar[:NC + OFF] == ta[:NC + OFF]; okB = Bstar[:NC + OFF] == tb[:NC + OFF]
    print(f'B. {name}: (Q)inf A* = table: {okA}, (Q)inf B* = table: {okB}  (to Q^{NC})', flush=True)
print(f'   ({time.time() - t0:.0f} s)', flush=True)
# ---------- C: with the lattice values, mod p
import numpy as np
PR = 2147483629
N = 150; NN = N + 300; MARG = 1100; NT = NN + MARG
ip = [np.zeros(NT + 1, dtype=np.int64)]; ip[0][0] = 1
for n in range(1, NT + 3):
    pq = ip[-1].copy()
    if n <= NT:
        for kk in range(n, NT + 1): pq[kk] = (pq[kk] + pq[kk - n]) % PR
    ip.append(pq)
qi = np.zeros(NT + 1, dtype=np.int64); qi[0] = 1
for i in range(1, NT + 1): qi[i:] = (qi[i:] - qi[:NT + 1 - i]) % PR
def addsh(S, ex, arr, w):
    L = NN - ex + 1
    if L <= 0: return
    S[MARG + ex: MARG + ex + L] = (S[MARG + ex: MARG + ex + L] + w*arr[:L]) % PR
def pm(A, B):
    C = np.zeros(NT + 1, dtype=object); Bo = B.astype(object)
    for i in np.nonzero(A)[0]:
        L = min(NN - (i - MARG) + MARG + 1, NT + 1); lo = max(0, MARG - i)
        if L <= lo: continue
        C[i + lo - MARG: i + L - MARG] += int(A[i])*Bo[lo:L]
    return np.array([int(x) % PR for x in C], dtype=np.int64)
def u2(k):                                     # 2 G^(-Q^k), Theorem 94 (b) of v92, k <= 0
    S = np.zeros(NT + 1, dtype=np.int64)
    for aa in range(1, NT + 2):
        if k*(aa - 1) + aa*aa > NN: break
        for bb in range(aa, NT + 2):
            ex = k*(aa - 1) + aa*bb
            if ex > NN: break
            addsh(S, ex, ip[aa + bb - 1], 2)
    for aa in range(k, NT + 2):
        for bb in range(aa, aa - 2*k + 1):
            if aa + bb - 1 < 0: continue
            ex = k*(aa - 1) + aa*bb
            if ex <= NN: addsh(S, ex, ip[aa + bb - 1], -1)
    qq = np.zeros(NT + 1, dtype=np.int64); qq[MARG:] = qi[:NN + 1]
    return pm(S, qq)
def tomod(x):                                  # offset-OFF integer list -> offset-MARG array mod PR
    r = np.zeros(NT + 1, dtype=np.int64)
    for i, v in enumerate(x[:NN + OFF + 1]):
        if v: r[MARG + i - OFF] = v % PR
    return r
Ms = {k: tomod(v) for k, v in dict(z00=z00, z01=z01, z10=z10, z11=z11).items()}
U = {}
def uw(terms):                                 # sum Q^e u_{-kappa}/(Q)_n, mod PR
    r = np.zeros(NT + 1, dtype=np.int64)
    for e, kap, n in terms:
        if -kap not in U: U[-kap] = u2(-kap)
        pref = np.zeros(NT + 1, dtype=np.int64)
        if e <= NN: pref[MARG + e:] = ip[n][:NT + 1 - MARG - e]
        r = (r + pm(pref, U[-kap])) % PR
    return r
I2 = range(0, 20)
SU = {'U+': uw((i*i - i, 2*i, 2*i) for i in I2), 'U-': uw((i*i, 2*i + 1, 2*i + 1) for i in I2),
      'V+': uw(((i - 1)*(i - 2), 2*i, 2*i - 1) for i in range(1, 20)), 'V-': uw(((i - 1)**2, 2*i + 1, 2*i) for i in I2),
      'W+': uw((i*i - 2*i, 2*i, 2*i) for i in I2), 'W-': uw((i*i - i, 2*i + 1, 2*i + 1) for i in I2)}
def shm(A, e):
    r = np.zeros(NT + 1, dtype=np.int64)
    if e >= 0: r[e:] = A[:NT + 1 - e]
    else: r[:e] = A[-e:]
    return r
mz = lambda n, S: pm(Ms[n], S)
formsm = {
 'F1, l=1': lambda S: (mz('z00', S['U+']) - mz('z01', S['U-'])) % PR,
 'F1, l=2': lambda S: (mz('z10', S['U-']) - shm(mz('z11', S['U+']), 1)) % PR,
 'F3, l=1': lambda S: shm((-(mz('z00', S['V+']) - mz('z01', S['V-']))) % PR, -2),
 'F3, l=2': lambda S: shm((shm(mz('z11', S['V+']), 1) - mz('z10', S['V-'])) % PR, -2),
 'A3, l=1': lambda S: (mz('z01', S['W+']) - shm(mz('z00', S['W-']), -1)) % PR,
 'A3, l=2': lambda S: (-mz('z10', S['W+']) + mz('z11', S['W-'])) % PR,
}
def cone2(alpha, beta, p=7, pp=5, E=N):        # 2 x N^-(Q) of the component (alpha, beta), integer exponents
    S = [0]*(E + 1); R = int((8*pp*E)**0.5) + 40
    for n in range(-R//(2*p) - 3, R//(2*p) + 4):
        X = abs(2*p*n + alpha)
        for nu in range(-R//(2*pp) - 3, R//(2*pp) + 4):
            Y = abs(2*pp*nu + beta)
            if X > Y: continue
            e = ((pp*nu*nu + beta*nu) - (p*n*n + alpha*n))//2
            if 0 <= e <= E: S[e] += (2 if X < Y else 1)*(-1)**((n + nu) % 2)
    return S
targets = {'F1, l=1': (-1, 5, 3), 'F1, l=2': (-1, 5, 1), 'F3, l=1': (1, 1, 3), 'F3, l=2': (1, 1, 1), 'A3, l=1': (1, 3, 3), 'A3, l=2': (1, 3, 1)}
for name, fn in formsm.items():
    sg, al, be = targets[name]
    lhs2 = fn(SU) % PR                         # u2 is already 2u
    c = cone2(al, be)
    bad = [e for e in range(-5, N + 1) if int(lhs2[MARG + e]) != ((sg*c[e]) % PR if e >= 0 else 0)]
    ok = not bad and not np.any(lhs2[:MARG - 5])
    if bad: print('      first differences at', bad[:6], [(int(lhs2[MARG+e]) if lhs2[MARG+e] < PR//2 else int(lhs2[MARG+e]) - PR, sg*c[e] if e >= 0 else 0) for e in bad[:6]])
    print(f'C. {name}: collapsed form with u_j = {"-" if sg < 0 else "+"}N^-({al},{be}) from the cone, mod p, to Q^{N}: {ok}  ({time.time() - t0:.0f} s)', flush=True)
# ---------- D: Theorems 112, 115 at low order, then the twelve theta identities to Q^18500 (python-flint, two primes)
def Nrs(r, s, E=N1):
    out = zero()
    for n in range(-200, 201):
        for e in (35*n*n + (7*r - 5*s)*n, -(35*n*n + (7*r + 5*s)*n + r*s)):
            pass
        e1 = 35*n*n + (7*r - 5*s)*n; e2 = 35*n*n + (7*r + 5*s)*n + r*s
        if 0 <= e1 <= E: out[e1 + OFF] += 1
        if 0 <= e2 <= E: out[e2 + OFF] -= 1
    return out
chars = {('U+', 'a'): (0, 1, 1), ('U+', 'b'): (1, 3, 1), ('U-', 'a'): (4, 4, 1), ('U-', 'b'): (0, 2, 1),
         ('V+', 'a'): (2, 1, 3), ('V+', 'b'): (1, 2, 4), ('V-', 'a'): (3, 1, 4), ('V-', 'b'): (1, 2, 3),
         ('W+', 'a'): (0, 1, 2), ('W+', 'b'): (0, 3, 2), ('W-', 'a'): (3, 4, 2), ('W-', 'b'): (0, 2, 2)}
okc = []
for (nm, x), (e, r, s_) in chars.items():
    lhs = mul(qinf, (SA if x == 'a' else SB)[nm])
    okc.append(lhs[:NC + OFF] == sh(Nrs(r, s_), e)[:NC + OFF])
print(f'D. Theorems 112, 115: the twelve sums with a_k, b_k times (Q)inf equal Q^e N(r, s), exactly to Q^{NC}:', all(okc), okc.count(True), 'of', len(okc), flush=True)
from flint import nmod_poly
NB = 18500                                     # above the bound Q^18432 of the valence formula on Gamma(840) quoted in v106
# Each identity written without negative powers: G = Q^2 (theta combination of the table), with
#   G = Q^2 (z00 U+ - z01 U-), Q^2 (z10 U- - Q z11 U+), -(z00 V+ - z01 V-), Q z11 V+ - z10 V-, Q^2 z01 W+ - Q z00 W-, Q^2 (z11 W- - z10 W+)
# and U+-, V+-, W+- replaced by the characters Q^e N(r, s) = (Q)inf times the sums (Theorems 112, 115, checked in D above to Q^1088).
# z.. are Rogers' series summed as q-series, so the check does not use Rogers' product identities.
for PRB in (2147483629, 2147483587):
    tb = time.time()
    M = NB + 1
    P = lambda c: nmod_poly([x % PRB for x in c], PRB)
    def cut(p):
        c = [int(v) for v in p.coeffs()[:M]]; c += [0]*(M - len(c)); return c
    zs = {k: [0]*M for k in ('00', '01', '10', '11')}
    cur = [1] + [0]*(M - 1); n = 0
    while True:
        j, odd = divmod(n, 2)
        for key, e in ((('00', j*j), ('10', j*j + j)) if not odd else (('01', j*j + j), ('11', j*j + 2*j))):
            if e < M:
                zz = zs[key]
                for t in range(M - e):
                    if cur[t]: zz[t + e] = (zz[t + e] + cur[t]) % PRB
        n += 1
        if (n//2)**2 >= M: break
        for k in range(n, M): cur[k] = (cur[k] + cur[k - n]) % PRB
    Z = {k: P(v) for k, v in zs.items()}
    def mono_(e): return P([0]*e + [1])
    def NP(r, s_, e):
        c = [0]*M
        for nn in range(-30, 31):
            for ex, sg in ((35*nn*nn + (7*r - 5*s_)*nn, 1), (35*nn*nn + (7*r + 5*s_)*nn + r*s_, -1)):
                if 0 <= ex + e < M: c[ex + e] += sg
        return P(c)
    def FP(av, e):
        c = [0]*M
        for t in range(-45, 46):
            e2 = 35*t*t + av*t
            if e2 % 2 == 0 and 0 <= e2//2 + e < M: c[e2//2 + e] += (-1)**(t % 2)
        return P(c)
    tabs = {'F1, l=1': ([(1, 0, 1), (1, 3, 29)], [(-1, 0, 15)]), 'F1, l=2': ([(-1, 1, 15)], [(1, 0, 13), (-1, 2, 27)]),
            'F3, l=1': ([(-1, 0, 11), (1, 3, 31)], [(1, 1, 25)]), 'F3, l=2': ([(1, 2, 25)], [(-1, -1, 3), (1, 0, 17)]),
            'A3, l=1': ([(1, 0, 9), (1, 1, 19)], [(-1, -1, 5)]), 'A3, l=2': ([(-1, 0, 5)], [(1, 1, 23), (1, 3, 33)])}
    results = []
    for x, which in (('a', 0), ('b', 1)):
        S = {nm: NP(chars[(nm, x)][1], chars[(nm, x)][2], chars[(nm, x)][0]) for nm in ('U+', 'U-', 'V+', 'V-', 'W+', 'W-')}
        z = Z; q1, q2 = mono_(1), mono_(2)
        G = {'F1, l=1': q2*(z['00']*S['U+'] - z['01']*S['U-']), 'F1, l=2': q2*(z['10']*S['U-'] - q1*z['11']*S['U+']),
             'F3, l=1': -(z['00']*S['V+'] - z['01']*S['V-']), 'F3, l=2': q1*z['11']*S['V+'] - z['10']*S['V-'],
             'A3, l=1': q2*z['01']*S['W+'] - q1*z['00']*S['W-'], 'A3, l=2': q2*(z['11']*S['W-'] - z['10']*S['W+'])}
        for nm, g in G.items():
            th = P([0]*M)
            for sg, e, av in tabs[nm][which]:
                th = th + (FP(av, e + 2) if sg > 0 else -FP(av, e + 2))      # Q^2 * Q^e f(a); e + 2 >= 1
            rhs = cut(th); lhs = cut(g)                  # forms(characters) = forms(sums)*(Q)inf = (Q)inf A* resp. (Q)inf B*
            results.append(lhs == rhs)
    print(f'D. the twelve identities (Q)inf A*, (Q)inf B* = theta, with the characters of M(5,7), exactly to Q^{NB} modulo {PRB}:',
          all(results), results.count(True), 'of', len(results), f'({time.time() - tb:.0f} s)', flush=True)
