"""Independent check of addendum v181, Claude Opus 5.5, 8 Dec 2026. Own code from the text; nothing from oddgrowth.py.
  0. The families: 194 (1/(-q)_m with the sign -, (-q)_n) + 28 ((-q)_m, 1/(-q)_n, no sign) for Theorem 188, in 19 forms; 6 for
     Theorem 189; the hypothesis of Theorem 188 for every form.
  1. Theorem 188 / M57 (a), (b): f/E_beta at q = zeta e^{-t} from the double sums in complex128 with exact phases
     (q^E = zeta^{E mod N} e^{-tE}, log (-q)_n as a sum of complex logarithms, every inner sum scaled by its largest term), two
     Richardson steps, against Omega^+(zeta) from its formula: all 222 at e(1/3) (the 14 with b = -1 and no sign from
     N^2 t = 0.008, 0.004, 0.002; d451 also at 0.001), the functions at q = 1, a sample at e(2/5) and e(1/7); d63; the inner sum
     cut where its terms are below e^{-60} of the largest (checked on the last term).
  2. Theorem 189 / M57 (c): the maximiser of H_odd, mu = pi^2/30 for (2, -1, 2); the six functions at e(1/3) and two at e(2/5).
  3. M57 (d): Omega^+ and Xi^+ at all primitive roots of odd order N <= 15.
"""
import math, cmath, json, collections, time
import numpy as np
from scipy.special import spence
from scipy.optimize import brentq, fsolve
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
PHI = (1 + 5**0.5)/2
Li2 = lambda x: spence(1 - x)
B = lambda u: float(Li2(-math.exp(-u))) + math.pi**2/12
def yc(c): return brentq(lambda y: y**c*(1 + y) - 1, 0, 1)
def kc(c): v = -math.log(yc(c)); return -c*v*v/2 + B(v)
C = {x['id']: x for x in json.load(open('../../census2/cands2.json'))}
F = [i for i, c in C.items() if c['cp'] == '' and c['f1'] in ('(-q)', '1/(-q)') and c['f2'] in ('(-q)', '1/(-q)')]
pat = lambda i: (C[i]['f1'], C[i]['f2'], C[i]['s1'], C[i]['s2'])
famA = sorted(i for i in F if pat(i) == ('1/(-q)', '(-q)', -1, 1)); famB = sorted(i for i in F if pat(i) == ('(-q)', '1/(-q)', 1, 1))
fam188 = famA + famB; fam189 = sorted(i for i in F if pat(i) == ('(-q)', '(-q)', 1, 1))
def roles(i):
    """(a, d, s; c, e; b): m the variable with 1/(-q), n the one with (-q) (no sign)."""
    c = C[i]
    if c['f1'] == '1/(-q)': return c['a'], c['d'], c['s1'], c['c'], c['e'], c['b']
    return c['c'], c['e'], c['s2'], c['a'], c['d'], c['b']
forms = {(roles(i)[0], roles(i)[5], roles(i)[3]) for i in fam188}
hyp = all(b >= 0 or ((a - 0.5)*c >= b*b and abs(b)*(-math.log(yc(c))) < math.log(2)) for (a, b, c) in forms)
report(f'0. Theorem 188: 194 + 28 functions, {len(forms)} forms (a, b, c), the hypothesis holds for each; Theorem 189: 6 functions (2, -1, 2; +, +)',
       len(famA) == 194 and len(famB) == 28 and len(forms) == 19 and hyp and len(fam189) == 6 and all((C[i]['a'], C[i]['b'], C[i]['c']) == (2, -1, 2) for i in fam189))
# ---------------- constants
def Omega_plus(h, N, i):
    a, d, s, c, e, b = roles(i); z = lambda k: cmath.exp(2j*math.pi*h*(k % N)/N); y = yc(c); x = y**(1/N)
    pz = [1]; px = [1]
    for j in range(1, N): pz.append(pz[-1]*(1 + z(j))); px.append(px[-1]*(1 + z(j)*x))
    tot = 0
    for nu in range(N):
        inner = sum(s**r*z((a*r*r + d*r)//2 + b*r*nu)*x**(b*r)/pz[r] for r in range(N))
        tot += z((c*nu*nu + e*nu)//2)*x**(c*nu)*px[nu]*inner
    return tot/(1 - s*y**b/2)
def maxim189(a, b, c):
    g = lambda u: math.log(1 + math.exp(-u))
    return fsolve(lambda p: [a*p[0] + b*p[1] - g(p[0]), b*p[0] + c*p[1] - g(p[1])], [0.5, 0.5], xtol=1e-14)
def Xi_plus(h, N, i):
    c_ = C[i]; a, b, c, d, e = c_['a'], c_['b'], c_['c'], c_['d'], c_['e']; U, V = maxim189(a, b, c)
    x1, x2 = math.exp(-U/N), math.exp(-V/N); z = lambda k: cmath.exp(2j*math.pi*h*(k % N)/N)
    p1 = [1]; p2 = [1]
    for j in range(1, N): p1.append(p1[-1]*(1 + z(j)*x1)); p2.append(p2[-1]*(1 + z(j)*x2))
    return sum(z((a*r*r + d*r)//2 + b*r*nu + (c*nu*nu + e*nu)//2)*x1**(a*r + b*nu)*x2**(b*r + c*nu)*p1[r]*p2[nu] for r in range(N) for nu in range(N))
# ---------------- double sums in complex128
def logpoch(h, N, t, M):
    j = np.arange(1, M + 1)
    return np.concatenate([[0], np.cumsum(np.log(1 + np.exp(2j*np.pi*((h*j) % N)/N - t*j)))])
TRUNC = []
def ratio188(h, N, N2t, i):
    a, d, s, c, e, b = roles(i); t = N2t/N**2
    vc = -math.log(yc(c)); Vmax = vc + math.sqrt(2*60*N2t/c) + 0.2
    nmax = int(Vmax/(N*t)) + 2*N
    w = abs(b)*Vmax; Umax = 2*(w + 1)/a + math.sqrt(120*N2t/a) + 1
    mmax = int(Umax/(N*t)) + 2*N
    lp = logpoch(h, N, t, max(mmax, nmax) + 1)
    m = np.arange(mmax)[:, None]
    logI = np.empty(nmax); I = np.empty(nmax, complex); last = -1e9
    for n0 in range(0, nmax, 200):
        n = np.arange(n0, min(nmax, n0 + 200))[None, :]
        E = (a*m*m + d*m)//2 + b*m*n
        L = -t*E - lp[:mmax][:, None].real
        ph = 2*np.pi*((h*E) % N)/N - lp[:mmax][:, None].imag
        mx = L.max(axis=0)
        W = np.where(m % 2 == 1, s, 1)*np.exp(L - mx + 1j*ph)
        I[n0:n0 + n.shape[1]] = W.sum(axis=0); logI[n0:n0 + n.shape[1]] = mx
        last = max(last, (L[-1] - mx).max())
    TRUNC.append(last)
    n = np.arange(nmax); E2 = (c*n*n + e*n)//2
    Lb = -t*E2 + lp[:nmax].real; phb = 2*np.pi*((h*E2) % N)/N + lp[:nmax].imag
    tot = Lb + logI; G = tot.max(); Gb = Lb[::N].max()
    f = (np.exp(tot - G + 1j*phb)*I).sum()
    Eb = np.exp(Lb[::N] - Gb + 1j*phb[::N]).sum()
    return f/Eb*math.exp(G - Gb), N2t*(Gb + math.log(abs(Eb)))
def rich(v): v1 = [2*v[1] - v[0], 2*v[2] - v[1]]; return (4*v1[1] - v1[0])/3
slow = [i for i in fam188 if roles(i)[5] == -1 and roles(i)[2] == 1]
t0 = time.time(); worst = 0; byclass = collections.defaultdict(float); d63 = None
for i in fam188:
    steps = (0.008, 0.004, 0.002) if i in slow else (0.02, 0.01, 0.005)
    v = [ratio188(1, 3, x, i) for x in steps]
    O = Omega_plus(1, 3, i); err = abs(rich([r[0] for r in v]) - O)/abs(O)
    if i in slow: byclass['slow'] = max(byclass['slow'], err)
    else: worst = max(worst, err)
    if i == 63: d63 = [r[1] for r in v]
v451 = [ratio188(1, 3, x, 451)[0] for x in (0.008, 0.004, 0.002, 0.001)]
e451 = abs(rich(v451[1:]) - Omega_plus(1, 3, 451))/abs(Omega_plus(1, 3, 451))
tab451 = (1.46215 + 3.19816j, 1.55959 + 3.55118j, 1.62641 + 3.79235j, 1.66769 + 3.94102j)
print(f'    e(1/3): 208 functions within {worst:.1e}; the 14 with b = -1 and no sign within {byclass["slow"]:.1e}; d451 {[f"{x:.5f}" for x in v451]}, from the last three {e451:.1e}, Omega^+ = {Omega_plus(1, 3, 451):.5f}; d63: N^2 t log|E_beta| = {[round(x, 4) for x in d63]}; inner sums cut below e^{max(TRUNC):.0f} of the largest term [{time.time() - t0:.0f} s]')
ok = worst < 3e-3 and byclass['slow'] < 1.2e-2 and e451 < 3e-3 and all(abs(a - b) < 2e-5 for a, b in zip(v451, tab451)) and abs(Omega_plus(1, 3, 451) - (1.71726 + 4.11923j)) < 1e-5
ok &= all(abs(a - b) < 2e-4 for a, b in zip(d63, (0.1451, 0.1245, 0.1125))) and max(TRUNC) < -60 and len(slow) == 14
report('1. Theorem 188 / M57 (a) at e(1/3): 208 functions within 3e-3 (the addendum: 1.9e-3), the 14 slow ones within 1.2e-2 (9.9e-3); d451 as in the table, within 3e-3 from the last three; d63 as stated; the cut of the inner sums checked', ok)
# q = 1 and other roots
w1 = max(abs(rich([ratio188(0, 1, x, i)[0] for x in (0.02, 0.01, 0.005)]) - Omega_plus(0, 1, i))/abs(Omega_plus(0, 1, i)) for i in fam188 if i not in slow)
sel5 = []; seen = set()
for i in fam188:
    k = (roles(i)[0], roles(i)[5], roles(i)[3], roles(i)[2])
    if i not in slow and k not in seen: seen.add(k); sel5.append(i)
w5 = max(abs(rich([ratio188(2, 5, x, i)[0] for x in (0.02, 0.01, 0.005)]) - Omega_plus(2, 5, i))/abs(Omega_plus(2, 5, i)) for i in sel5)
sel7 = sel5[:3]
w7 = max(abs(rich([ratio188(1, 7, x, i)[0] for x in (0.02, 0.01, 0.005)]) - Omega_plus(1, 7, i))/abs(Omega_plus(1, 7, i)) for i in sel7)
okn1 = all(abs(Omega_plus(0, 1, i) - 1/(1 - roles(i)[2]*yc(roles(i)[3])**roles(i)[5]/2)) < 1e-12 for i in fam188)
print(f'    q = 1: {sum(1 for i in fam188 if i not in slow)} functions within {w1:.1e}; e(2/5): {len(sel5)} functions (one per class) within {w5:.1e}; e(1/7): {len(sel7)} within {w7:.1e} [{time.time() - t0:.0f} s]')
report('   M57 (b): at q = 1 (Omega^+ = 1/(1 - s y_c^b/2)) the 208 within 2e-4; one function per class at e(2/5) within 5e-3, three at e(1/7) within 3e-3', okn1 and w1 < 2e-4 and w5 < 5e-3 and w7 < 3e-3)
# the census class of v172: Omega^+ against Omega of v172 (the six functions (1, 1, 2; +, +))
def Omega172(h, N, d, e):
    x = PHI**(-1/N); z = lambda k: cmath.exp(2j*math.pi*h*(k % N)/N)
    def P(w):
        s_ = 0; den = 1
        for r in range(N):
            if r: den *= 1 + z(r)
            s_ += z(r*r + e*r//2)*w**r/den
        return s_/(1 - w**N/2)
    s_ = 0; poch = 1
    for c in range(N):
        if c: poch *= 1 + z(c)*x
        s_ += x**c*z(c*(c + d)//2)*poch*P(x*z(c))
    return s_
six = [i for i in famB if (C[i]['a'], C[i]['b'], C[i]['c']) == (1, 1, 2)]
report('   the special case (a, b, c) = (2, 1, 1), s = +1: Omega^+ equals Omega of Theorem 166 of v172 at e(1/3), e(2/5), e(1/7) for the six functions',
       len(six) == 6 and all(abs(Omega_plus(h, N, i) - Omega172(h, N, C[i]['d'], C[i]['e'])) < 1e-12 for i in six for (h, N) in ((1, 3), (2, 5), (1, 7))))
# ---------------- 2. Theorem 189
U, V = maxim189(2, -1, 2)
ok = abs(U - math.log(PHI)) < 1e-12 and abs(V - math.log(PHI)) < 1e-12 and abs(-(2*U*U - 2*U*V + 2*V*V)/2 + B(U) + B(V) - math.pi**2/30) < 1e-12
def ratio189(h, N, N2t, i):
    c_ = C[i]; a, b, c, d, e = c_['a'], c_['b'], c_['c'], c_['d'], c_['e']; t = N2t/N**2
    K = int((math.log(PHI) + math.sqrt(120*N2t) + 0.3)/(N*t)) + 2*N
    lp = logpoch(h, N, t, K + 1)[:K]
    m = np.arange(K)[:, None]; n = np.arange(K)[None, :]
    E = (a*m*m + d*m)//2 + b*m*n + (c*n*n + e*n)//2
    L = -t*E + lp.real[:, None] + lp.real[None, :]; ph = 2*np.pi*((h*E) % N)/N + lp.imag[:, None] + lp.imag[None, :]
    G = L.max(); W = np.exp(L - G + 1j*ph)
    return W.sum()/W[::N, ::N].sum(), N2t*(G + math.log(abs(W[::N, ::N].sum())))
tab = {1152: -1.24662 + 2.01939j, 1177: 1.52993 - 0.65012j, 1202: -0.60031 + 0.60581j, 1244: 3.13066 - 0.41216j, 1269: 1.14031 - 1.15076j, 1329: 2.97610 + 0.78292j}
w3 = 0; okt = True
for i in fam189:
    v = [ratio189(1, 3, x, i) for x in (0.02, 0.01, 0.005)]
    X = Xi_plus(1, 3, i); w3 = max(w3, abs(rich([r[0] for r in v]) - X)/abs(X)); okt &= abs(X - tab[i]) < 1e-5
    if i == 1152: el = [r[1] for r in v]
w5b = max(abs(rich([ratio189(2, 5, x, i)[0] for x in (0.02, 0.01, 0.005)]) - Xi_plus(2, 5, i))/abs(Xi_plus(2, 5, i)) for i in fam189[:2])
print(f'    e(1/3): six functions within {w3:.1e}; e(2/5): two within {w5b:.1e}; N^2 t log|E_tau| = {[round(x, 4) for x in el]}')
report('2. Theorem 189 / M57 (c): U* = V* = log phi, mu = pi^2/30; the six functions at e(1/3) within 1e-6 of Xi^+ (the table to the printed digits), two at e(2/5) within 1e-4; N^2 t log|E_tau| as stated',
       ok and okt and w3 < 1e-6 and w5b < 1e-4 and all(abs(x - y) < 2e-4 for x, y in zip(el, (0.4270, 0.3849, 0.3604))) and Xi_plus(0, 1, fam189[0]) == 1)
# ---------------- 3. M57 (d)
roots = [(h, N) for N in range(1, 16, 2) for h in (range(1, N) if N > 1 else [0]) if N == 1 or math.gcd(h, N) == 1]
mO = min((abs(Omega_plus(h, N, i)), i, h, N) for i in fam188 for (h, N) in roots)
mX = min((abs(Xi_plus(h, N, i)), i, h, N) for i in fam189 for (h, N) in roots)
print(f'    {len(fam188)*len(roots)} values of Omega^+: smallest {mO[0]:.4f} (d{mO[1]} at e({mO[2]}/{mO[3]})); Xi^+: smallest {mX[0]:.4f} (d{mX[1]} at e({mX[2]}/{mX[3]}))')
report('3. M57 (d): no Omega^+ or Xi^+ is 0 for odd N <= 15; smallest moduli 0.084 (d3596 at e(1/5) or its conjugate, 10,878 values) and 0.498 (d1152 at e(1/7) or its conjugate)',
       len(fam188)*len(roots) == 10878 and abs(mO[0] - 0.084) < 5e-4 and mO[1] == 3596 and mO[3] == 5 and abs(mX[0] - 0.498) < 5e-4 and mX[1] == 1152 and mX[3] == 7)
print('ALL OK' if ok_all else 'SOME CHECK FAILED')
