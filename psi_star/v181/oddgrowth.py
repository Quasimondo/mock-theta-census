"""Addendum v181: the sign-twist functions that grow at the roots of unity of odd order N and are not in v172 or v177:
   a factor (-q) without a sign, the other factor 1/(-q) (Theorem 188), and two factors (-q) without signs (Theorem 189).
python3 oddgrowth.py     about 4 minutes; python-flint, numpy, mpmath; reads ../../census2 (cands2.json, results/stage*.jsonl), writes nothing

   Theorem 188:  f = sum_n beta_n I_n,  beta_n = q^{(c n^2 + e n)/2} (-q)_n,  I_n = sum_m s^m q^{(a m^2 + d m)/2 + b m n}/(-q)_m,
                 E_beta = sum_k beta_{Nk},  f/E_beta -> Omega^+(zeta).
   Theorem 189:  tau_{m,n} = q^{E(m,n)} (-q)_m (-q)_n,  E_2 = sum_{k,l} tau_{Nk,Nl},  f/E_2 -> Xi^+(zeta).
"""
import cmath, collections, json, math, os, sys, time
from flint import arb, acb, ctx
t0 = time.time(); ok = True
def check(name, cond):
    global ok
    ok &= bool(cond); print('   %-118s %s' % (name, 'ok' if cond else 'FAILED'), flush=True)
PI = math.pi; PI2 = PI*PI; phi = (1 + 5**0.5)/2; LOG2 = math.log(2)
rich = lambda v: (4*(2*v[2] - v[1]) - (2*v[1] - v[0]))/3
C2 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'census2')
cands = {x['id']: x for x in json.load(open(os.path.join(C2, 'cands2.json')))}
cells = collections.defaultdict(dict)
for st in 'ABCD':
    p = os.path.join(C2, 'results', 'stage%s.jsonl' % st)
    if os.path.exists(p):
        for l in open(p):
            r = json.loads(l); cells[int(r['name'][1:])][(r['h'], r['m'])] = r['kappa']
FL = {'(-q)': 1, '1/(-q)': -1}
def roles(x):
    """Theorem 188: ((a, d, s) of the variable with 1/(-q), (c, e) of the variable with (-q), b); None if the type is another"""
    if x['cp'] != '' or x['f1'] not in FL or x['f2'] not in FL: return None
    F1, F2 = FL[x['f1']], FL[x['f2']]
    if F1 < 0 and F2 > 0 and x['s2'] > 0: return ((x['a'], x['d'], x['s1']), (x['c'], x['e']), x['b'])
    if F1 > 0 and F2 < 0 and x['s1'] > 0: return ((x['c'], x['e'], x['s2']), (x['a'], x['d']), x['b'])
    return None
T188 = {i: roles(x) for i, x in cands.items() if roles(x)}
T189 = {i: (x['a'], x['d'], x['c'], x['e'], x['b']) for i, x in cands.items() if x['cp'] == '' and x['f1'] == x['f2'] == '(-q)' and x['s1'] > 0 and x['s2'] > 0}
key = lambda i: (cands[i]['f1'], cands[i]['f2'], cands[i]['a'], cands[i]['b'], cands[i]['c'], cands[i]['s1'], cands[i]['s2'])
CL = collections.defaultdict(list)
for i in list(T188) + list(T189): CL[key(i)].append(i)
sg = lambda s: '+' if s > 0 else '-'
def yc(c):
    lo, hi = 0.0, 1.0
    for _ in range(200):
        mid = (lo + hi)/2
        if mid**c*(1 + mid) < 1: lo = mid
        else: hi = mid
    return lo
import mpmath as mp
B_ = lambda u: float(mp.polylog(2, -math.exp(-u))) + PI2/12
kc = lambda c: -c*math.log(yc(c))**2/2 + B_(-math.log(yc(c)))

print('Part 0. The census functions of Theorems 188 and 189')
nY = sum(1 for i in T188 if cands[i]['f1'] == '1/(-q)'); nX = len(T188) - nY
print('      Theorem 188: %d functions with 1/(-q)_m (sign -), (-q)_n and %d with (-q)_m, 1/(-q)_n and no sign; Theorem 189: %d functions; %d classes in all' % (nY, nX, len(T189), len(CL)))
check('194 + 28 = 222 functions for Theorem 188 (the six of the class with (-q)_m of v172 among them), 6 for Theorem 189, 24 classes',
      (nY, nX, len(T189), len(CL)) == (194, 28, 6, 24) and all(i in T188 for i in (262, 290, 319, 349, 379, 407)))
allids = list(T188) + list(T189)
c1 = [(i, km) for i in allids for hm, km in cells[i].items() if hm[1] == 1]; codd = [km for i in allids for hm, km in cells[i].items() if hm[1] % 2 == 1 and hm[1] > 1]
pred = {i: kc(T188[i][1][0])/(4*PI2) for i in T188}; pred.update({i: 1/120 for i in T189})
check('census: probed at q = 1 only (%d cells there, %d at other roots of odd order); at q = 1 the measured exponent is k_c(v_c)/(4 pi^2) resp. 1/120 within 3e-5' % (len(c1), len(codd)),
      len(c1) == 228 and len(codd) == 0 and all(abs(km - pred[i]) < 3e-5 for i, km in c1))

print('Part 1. The hypotheses and the maximisers')
forms = sorted({(r[0][0], r[2], r[1][0]) for r in T188.values()}); good = True
for (a, b, c) in forms: good &= b >= 0 or ((a - 0.5)*c >= b*b and abs(b)*(-math.log(yc(c))) < LOG2)
print('      forms (a of the variable with 1/(-q), b, c of the variable with (-q)): %s' % forms)
check('Theorem 188: b >= 0, or b < 0 with (a - 1/2) c >= b^2 and |b| v_c < log 2, for all %d forms' % len(forms), good and len(forms) == 19)
print('      c: y_c, v_c, k_c(v_c), k_c(v_c)/(4 pi^2): ' + '; '.join('%d: %.6f, %.6f, %.6f, %.7f' % (c, yc(c), -math.log(yc(c)), kc(c), kc(c)/(4*PI2)) for c in (1, 2, 3)))
check('k_1(v_1) = pi^2/60 with y_1 = 1/phi; the exponents are 1/240, 0.0024569, 0.0017469', abs(kc(1) - PI2/60) < 1e-12 and abs(kc(2)/(4*PI2) - 0.0024569) < 1e-7 and abs(kc(3)/(4*PI2) - 0.0017469) < 1e-7)
import numpy as np
gu = np.linspace(0, 3, 601); Bg = np.array([B_(u) for u in gu]); worst = 0
for (a, b, c) in forms:
    H = -a*gu[:, None]**2/2 - b*np.outer(gu, gu) - c*gu[None, :]**2/2 - Bg[:, None] + Bg[None, :]; i, j = np.unravel_index(H.argmax(), H.shape)
    worst = max(worst, abs(H.max() - kc(c))); good &= i == 0 and abs(gu[j] + math.log(yc(c))) < 0.006
check('on a grid the maximum of H_odd is on the edge U = 0, at V = v_c, with the value k_c(v_c) (largest difference %.1e)' % worst, good and worst < 2e-5)
u9 = math.log(phi); H9 = lambda U, V: -(U*U - U*V + V*V) + B_(U) + B_(V)
check('Theorem 189, form (2, -1, 2): the maximiser is U = V = log phi (gradient 0: 2U - V = log(1 + e^{-U})), H = pi^2/30, exponent 1/120',
      abs(u9 - math.log(1 + 1/phi)) < 1e-12 and abs(H9(u9, u9) - PI2/30) < 1e-12 and all(H9(u9 + du, u9 + dv) < H9(u9, u9) for du in (-0.01, 0, 0.01) for dv in (-0.01, 0, 0.01) if (du, dv) != (0, 0)) and set(v[4] for v in T189.values()) == {-1} and set((v[0], v[2]) for v in T189.values()) == {(2, 2)})

class Q:
    def __init__(self, h, N, t):
        self.N = N; self.t = t; self.u = arb(-t).exp(); self.zp = [(acb(0, 2*h*c)*acb.pi()/N).exp() for c in range(N)]
    def pow(self, k): return self.zp[k % self.N]*self.u**k
def prods(q, mx):
    P = [acb(1)]; lg = acb(0); uk = arb(1)
    for m in range(1, mx + 1): uk = uk*q.u; lg += (1 + q.zp[m % q.N]*uk).log(); P.append(lg.exp())
    return P
def Min_of(b, c, N):
    rho = 0.48 if b >= 0 else LOG2 - abs(b)*(-math.log(yc(c)))
    return int(70*N/rho) + 1
def inner_sums(q, P, a, d, s, b, mxo, Min):
    """I_n for n <= mxo, the sum over m <= Min; and log of the modulus of the last term"""
    N = q.N; A = [s**m*q.pow((a*m*m + d*m)//2)/P[m] for m in range(Min + 1)]; out = []; lastlog = []
    la = float(abs(A[Min]).log().mid())
    for n in range(mxo + 1):
        rho = q.u**(b*n); ph = (b*n) % N; rn = arb(1); tot = acb(0)
        for m in range(Min + 1):
            tot += A[m]*q.zp[(ph*m) % N]*rn; rn = rn*rho
        out.append(tot); lastlog.append(la - b*n*q.t*Min)
    return out, lastlog
def sweep188(h, N, ids, TE):
    """f/E_beta at the values of N^2 t in TE"""
    res = collections.defaultdict(list); bykey = collections.defaultdict(list)
    for i in ids:
        (a, d, s), (c, e), b = T188[i]; bykey[(a, d, s, b, Min_of(b, c, N))].append(i)
    for te in TE:
        t = te/N**2; ctx.prec = 256 + int(1/te); q = Q(h, N, t); mxo = int(3.2*N/te) + 50; P = prods(q, max(mxo, max(k[4] for k in bykey)))
        for (a, d, s, b, Min), lst in bykey.items():
            I, lastlog = inner_sums(q, P, a, d, s, b, mxo, Min)
            for i in lst:
                c, e = T188[i][1]; f = acb(0); E = acb(0); tail = -1e9
                for n in range(mxo + 1):
                    w = q.pow((c*n*n + e*n)//2)*P[n]; f += w*I[n]
                    if n % N == 0: E += w
                    if n % 16 == 0: tail = max(tail, float(abs(w).log().mid()) + lastlog[n])
                assert f.rad() < 1e-20*float(abs(f).mid()) and tail < float(abs(f).log().mid()) - 45, (i, te, tail)
                res[i].append((complex(f/E), te*float(abs(E).log().mid())))
    return res
def Omega(i, h, N):
    (a, d, s), (c, e), b = T188[i]; z = cmath.exp(2j*cmath.pi*h/N); y = yc(c); x = y**(1.0/N); tot = 0; Pz = [1]
    for j in range(1, N): Pz.append(Pz[-1]*(1 + z**j))
    px = 1
    for s2 in range(N):
        if s2 > 0: px *= 1 + z**s2*x
        tot += z**(((c*s2*s2 + e*s2)//2) % N)*x**(c*s2)*px*sum(s**r*z**(((a*r*r + d*r)//2 + b*r*s2) % N)*x**(b*r)/Pz[r] for r in range(N))
    return tot/(1 - s*y**b/2)
def Xi(i, h, N):
    a, d, c, e, b = T189[i]; z = cmath.exp(2j*cmath.pi*h/N); x = phi**(-1.0/N); px = [1]
    for j in range(1, N): px.append(px[-1]*(1 + z**j*x))
    return sum(z**(((a*r*r + 2*b*r*s + c*s*s + d*r + e*s)//2) % N)*x**((a + b)*r + (b + c)*s)*px[r]*px[s] for r in range(N) for s in range(N))
def sweep189(h, N, ids, TE):
    res = collections.defaultdict(list); bykey = collections.defaultdict(list)
    for i in ids: bykey[(T189[i][2], T189[i][3], T189[i][4])].append(i)
    for te in TE:
        t = te/N**2; ctx.prec = 256 + int(2/te); q = Q(h, N, t); mx = int(3.2*N/te) + 50; P = prods(q, mx)
        for (c, e, b), lst in bykey.items():
            A2 = [q.pow((c*n*n + e*n)//2)*P[n] for n in range(mx + 1)]; S = []; SE = []
            for m in range(mx + 1):
                rho = q.u**(b*m); ph = (b*m) % N; rn = arb(1); s = acb(0); sE = acb(0)
                for n in range(mx + 1):
                    w = A2[n]*q.zp[(ph*n) % N]*rn; s += w; rn = rn*rho
                    if n % N == 0: sE += w
                S.append(s); SE.append(sE)
            for i in lst:
                a, d = T189[i][0], T189[i][1]; f = acb(0); E = acb(0)
                for m in range(mx + 1):
                    w = q.pow((a*m*m + d*m)//2)*P[m]; f += w*S[m]
                    if m % N == 0: E += w*SE[m]
                assert f.rad() < 1e-20*float(abs(f).mid())
                res[i].append((complex(f/E), te*float(abs(E).log().mid())))
    return res
cx = lambda v: '%.5f%+.5fi' % (v.real, v.imag)
def report(res, const, ids, lbl):
    errs = {i: abs(rich([v[0] for v in res[i]]) - const(i))/abs(const(i)) for i in ids}; w = max(errs, key=errs.get)
    print('      %s: %d functions, largest relative error after extrapolation %.1e (d%d: %s against %s)' % (lbl, len(ids), errs[w], w, cx(rich([v[0] for v in res[w]])), cx(const(w))), flush=True)
    return errs

print('Part 2. Theorem 188 at zeta = e(1/3): f/E_beta at N^2 t = 0.02, 0.01, 0.005 against Omega^+   [%.0f s]' % (time.time() - t0))
slow = sorted(i for i in T188 if T188[i][2] < 0 and T188[i][0][2] > 0); fast = sorted(i for i in T188 if i not in slow)
res = sweep188(1, 3, fast, (0.02, 0.01, 0.005)); errs = report(res, lambda i: Omega(i, 1, 3), fast, 'all functions except those with b < 0 and no sign')
check('e(1/3): %d functions within 3e-3 (relative) of Omega^+   [%.0f s]' % (len(fast), time.time() - t0), len(fast) == 208 and max(errs.values()) < 3e-3)
i0 = fast[0]; c0 = T188[i0][1][0]
print('      d%d (c = %d): N^2 t log|E_beta| = %s; k_c(v_c) = %.4f' % (i0, c0, ' '.join('%.4f' % v[1] for v in res[i0]), kc(c0)))
check('N^2 t log|E_beta| decreases towards k_c(v_c)', res[i0][0][1] > res[i0][1][1] > res[i0][2][1] > kc(c0))
for k in sorted(CL):
    ids = [i for i in CL[k] if i in errs]
    if ids: print('      %s %s (%d, %2d, %d; %s, %s): %2d functions, largest error %.1e, |Omega^+| from %.3f to %.3f' % (k[0].ljust(6), k[1].ljust(6), k[2], k[3], k[4], sg(k[5]), sg(k[6]), len(ids), max(errs[i] for i in ids), min(abs(Omega(i, 1, 3)) for i in ids), max(abs(Omega(i, 1, 3)) for i in ids)))

print('Part 3. The %d functions with b < 0 and no sign (the ratio of the geometric series is e^{|b| v_c}/2, up to 0.81): N^2 t = 0.008, 0.004, 0.002   [%.0f s]' % (len(slow), time.time() - t0))
res = sweep188(1, 3, slow, (0.008, 0.004, 0.002)); errs = report(res, lambda i: Omega(i, 1, 3), slow, 'e(1/3)')
check('e(1/3): %d functions within 3e-2 (relative) of Omega^+ (slow: the coefficient of t is large)   [%.0f s]' % (len(slow), time.time() - t0), len(slow) == 14 and max(errs.values()) < 3e-2)
i1 = max(errs, key=errs.get); r2 = sweep188(1, 3, [i1], (0.004, 0.002, 0.001)); e2 = abs(rich([v[0] for v in r2[i1]]) - Omega(i1, 1, 3))/abs(Omega(i1, 1, 3))
print('      d%d: f/E_beta at N^2 t = 0.008, 0.004, 0.002, 0.001: %s %s; Omega^+ = %s; error after extrapolation from the last three %.1e   [%.0f s]' % (i1, ' '.join(cx(v[0]) for v in res[i1]), cx(r2[i1][2][0]), cx(Omega(i1, 1, 3)), e2, time.time() - t0))
check('the function with the largest error: the error falls with smaller t (below 6e-3 from N^2 t = 0.004, 0.002, 0.001)', e2 < 6e-3 and e2 < errs[i1])

print('Part 4. Other roots of odd order   [%.0f s]' % (time.time() - t0))
pick = [CL[k][0] for k in sorted(CL) if CL[k][0] in fast][::2]
res = sweep188(2, 5, pick, (0.04, 0.02, 0.01)); errs = report(res, lambda i: Omega(i, 2, 5), pick, 'e(2/5), one function of every second class, N^2 t = 0.04, 0.02, 0.01')
check('e(2/5): %d functions within 5e-3 of Omega^+   [%.0f s]' % (len(pick), time.time() - t0), len(pick) >= 10 and max(errs.values()) < 5e-3)
pick7 = pick[:3]; res = sweep188(1, 7, pick7, (0.04, 0.02, 0.01)); errs = report(res, lambda i: Omega(i, 1, 7), pick7, 'e(1/7), N^2 t = 0.04, 0.02, 0.01')
check('e(1/7): %d functions within 3e-3 of Omega^+   [%.0f s]' % (len(pick7), time.time() - t0), max(errs.values()) < 3e-3)
res = sweep188(1, 1, sorted(T188)[::9], (0.02, 0.01, 0.005)); ids1 = sorted(T188)[::9]; errs = report(res, lambda i: Omega(i, 1, 1), [i for i in ids1 if i not in slow], 'q = 1 (Theorem 169 of v174): Omega^+ = 1/(1 - s y_c^b/2)')
check('q = 1: Omega^+ is 1/(1 - s y_c^b/2), and f/psi agrees within 1e-3 for a sample', max(errs.values()) < 1e-3 and all(abs(Omega(i, 1, 1) - 1/(1 - T188[i][0][2]*yc(T188[i][1][0])**T188[i][2]/2)) < 1e-12 for i in T188))
om262 = Omega(262, 1, 3)
check('the class with (-q)_m of v172: Omega^+(e(1/3)) of d262 is the Omega_{1,0} of Theorem 166 (1.51666 + 0.86186i): %s' % cx(om262), abs(om262 - (1.51666 + 0.86186j)) < 2e-5)

print('Part 5. Theorem 189: two factors (-q) without signs, f/E_2 against Xi^+   [%.0f s]' % (time.time() - t0))
ids9 = sorted(T189); res = sweep189(1, 3, ids9, (0.02, 0.01, 0.005)); errs = report(res, lambda i: Xi(i, 1, 3), ids9, 'e(1/3), N^2 t = 0.02, 0.01, 0.005')
for i in ids9: print('      d%d (d, e) = (%d, %d): %s; extrapolated %s; Xi^+ = %s' % (i, T189[i][1], T189[i][3], ' '.join(cx(v[0]) for v in res[i]), cx(rich([v[0] for v in res[i]])), cx(Xi(i, 1, 3))))
print('      N^2 t log|E_2| = %s; pi^2/30 = %.4f' % (' '.join('%.4f' % v[1] for v in res[ids9[0]]), PI2/30))
check('e(1/3): the six functions within 1e-4 of Xi^+; N^2 t log|E_2| decreases towards pi^2/30   [%.0f s]' % (time.time() - t0), max(errs.values()) < 1e-4 and res[ids9[0]][0][1] > res[ids9[0]][1][1] > res[ids9[0]][2][1] > PI2/30)
res = sweep189(2, 5, ids9[:2], (0.04, 0.02, 0.01)); errs = report(res, lambda i: Xi(i, 2, 5), ids9[:2], 'e(2/5), N^2 t = 0.04, 0.02, 0.01')
check('e(2/5): two functions within 5e-4 of Xi^+   [%.0f s]' % (time.time() - t0), max(errs.values()) < 5e-4)

print('Part 6. The constants at the primitive roots of odd order N <= 15   [%.0f s]' % (time.time() - t0))
roots = [(h, N) for N in range(1, 16, 2) for h in range(1, N + 1) if math.gcd(h, N) == 1 and h <= N]
m8 = min((abs(Omega(i, h, N)), i, h, N) for i in T188 for (h, N) in roots); m9 = min((abs(Xi(i, h, N)), i, h, N) for i in T189 for (h, N) in roots)
check('Omega^+ is not 0: smallest modulus %.3f (d%d at e(%d/%d)), over %d values' % (m8 + (len(T188)*len(roots),)), m8[0] > 0.02)
check('Xi^+ is not 0: smallest modulus %.3f (d%d at e(%d/%d)); Xi^+(1) = 1' % m9, m9[0] > 0.02 and all(abs(Xi(i, 1, 1) - 1) < 1e-12 for i in T189))
print('all checks passed: %s   [%.0f s]' % (ok, time.time() - t0))
