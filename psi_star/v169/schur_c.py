"""Addendum v169: the monodromy of the recurrence of the fifth-order family at a root of even order (Lemma P163,
Theorem 162, Observation M46), and the fourth class without saddle volume, (1,1,2; (-q)_m, 1/(-q)_n) (Corollary 36, Theorem 163).
python3 schur_c.py     about 1 minute; python-flint, mpmath; reads ../../census2 (cands2.json, results/stageA.jsonl), writes nothing

Recurrence (Lemma P156, in the limit): lambda_k + lambda_{k+1} = zeta^{1+k} lambda_{k+2}, lambda_k = Lambda_{2k}(zeta).
Step matrices S_k = [[0, 1], [zeta^{-(k+1)}, zeta^{-(k+1)}]], monodromy Mon = S_{N-1} ... S_0.
F_C(d,e) = sum q^{(m^2+2mn+2n^2+dm+en)/2} (-q)_m/(-q)_n = sum_m q^{m(m+d)/2} (-q)_m Phi(e+2m).
"""
import cmath, json, math, os, sys, time
from flint import fmpq_poly, fmpq, arb, acb, ctx
import mpmath
t0 = time.time(); ok = True
def check(name, cond):
    global ok
    ok &= bool(cond); print('   %-96s %s' % (name, 'ok' if cond else 'FAILED'))
phi = (1 + 5**0.5)/2
def Lam(e, h, N):
    z = cmath.exp(2j*cmath.pi*h/N); x = phi**(-1.0/N); s = 0; p = 1
    for c in range(N):
        s += z**((c*c + (e//2)*c) % N)*x**(2*c + e//2)/p; p *= 1 + z**(c + 1)*x
    return s

# ---------- Part 1: exact arithmetic in Q(zeta_N)(sqrt 5) ----------
def cyclo(n):
    p = fmpq_poly([-1] + [0]*(n - 1) + [1])
    for d in range(1, n):
        if n % d == 0: p = p // cyclo(d)
    return p
class K:                             # a + b sqrt5, a, b polynomials in zeta modulo the cyclotomic polynomial C
    C = None; N = None
    def __init__(s, a, b=None): s.a = a % K.C; s.b = (b if b is not None else fmpq_poly([0])) % K.C
    def __add__(s, o): return K(s.a + o.a, s.b + o.b)
    def __sub__(s, o): return K(s.a - o.a, s.b - o.b)
    def __mul__(s, o): return K(s.a*o.a + 5*s.b*o.b, s.a*o.b + s.b*o.a)
    def iszero(s): return s.a == 0 and s.b == 0
    def conj(s):                     # complex conjugation: zeta -> zeta^{-1}
        f = lambda p: sum((fmpq_poly([0]*((-i) % K.N) + [c]) for i, c in enumerate(p.coeffs())), fmpq_poly([0])) % K.C
        return K(f(s.a), f(s.b))
    def sig(s): return K(s.a, -s.b)  # sqrt5 -> -sqrt5
    def num(s, h=None):              # the embedding zeta_N -> e(1/N), sqrt5 -> +sqrt5 (the root zeta = zeta_N^h is built into the element)
        z = cmath.exp(2j*cmath.pi/K.N)
        ev = lambda p: sum(complex(float(c.p)/float(c.q))*z**i for i, c in enumerate(p.coeffs()))
        return ev(s.a) + 5**0.5*ev(s.b)
def zpow(k): return K(fmpq_poly([0]*(k % K.N) + [1]))
def monodromy(h):
    M = [[zpow(0), K(fmpq_poly([0]))], [K(fmpq_poly([0])), zpow(0)]]
    for k in range(K.N):
        w = zpow(-h*(k + 1)); S = [[K(fmpq_poly([0])), zpow(0)], [w, w]]
        M = [[S[i][0]*M[0][j] + S[i][1]*M[1][j] for j in range(2)] for i in range(2)]
    return M
legendre5 = lambda n: {0: 0, 1: 1, 4: 1, 2: -1, 3: -1}[n % 5]
print('Part 1. The monodromy, exactly, for all primitive roots of even order N <= 40')
one = None; cnt = 0; good_det = good_ev = good_nz = good_mod = good_rev = good_tri = True; args = {}
for N in range(2, 41, 2):
    K.C = cyclo(N); K.N = N; one = zpow(0); half = fmpq(1, 2)
    iphi = K(fmpq_poly([-half]), fmpq_poly([half]))                  # 1/phi = (sqrt5 - 1)/2
    phi2 = {1: K(fmpq_poly([3*half]), fmpq_poly([half])), -1: K(fmpq_poly([3*half]), fmpq_poly([-half]))}   # phi^2, phi^{-2}
    for h in range(1, N):
        if math.gcd(h, N) != 1: continue
        cnt += 1; M = monodromy(h)
        det = M[0][0]*M[1][1] - M[0][1]*M[1][0]; tr = M[0][0] + M[1][1]
        good_det &= (det + one).iszero() and (tr + one).iszero()
        # the eigenvector for 1/phi is proportional to (Lambda_0, Lambda_2): numerically
        l0, l2 = Lam(0, h, N), Lam(2, h, N)
        r1 = (M[0][0].num(h) - 1/phi)*l0 + M[0][1].num(h)*l2; r2 = M[1][0].num(h)*l0 + (M[1][1].num(h) - 1/phi)*l2
        good_ev &= abs(r1) + abs(r2) < 1e-7*(abs(l0) + abs(l2))*(1 + max(abs(M[i][j].num(h)) for i in range(2) for j in range(2)))
        A = iphi - M[0][0]                                           # rho = A / M12
        if N % 5:
            good_nz &= not M[0][1].iszero() and not M[1][0].iszero()
            s = -legendre5(N)                                        # |rho| = phi^s
            good_mod &= (A*A.conj() - phi2[s]*M[0][1]*M[0][1].conj()).iszero()
            # rho(zeta) * sigma(conj rho(zeta)) = -1  <=>  A * sigma(conj A) + M12 * conj(M12) = 0
            good_rev &= (A*A.conj().sig() + M[0][1]*M[0][1].conj()).iszero()
            rho = A.num(h)/M[0][1].num(h); args[(h, N)] = (s, cmath.phase(rho)/(2*math.pi))
        else:
            # sqrt5 lies in Q(zeta): work in Q(zeta) alone.  Exactly one of Lambda_0, Lambda_2 vanishes: Mon is triangular,
            # its diagonal entries are roots of X^2 + X - 1, and the one equal to 1/phi (numerically) sits in the corresponding corner
            isroot = lambda x: (x*x + x - one).iszero()
            good_tri &= all(M[i][j].b == 0 for i in range(2) for j in range(2)) and isroot(M[0][0]) and isroot(M[1][1])
            lam2zero = M[1][0].iszero() and abs(M[0][0].num() - 1/phi) < 1e-7; lam0zero = M[0][1].iszero() and abs(M[1][1].num() - 1/phi) < 1e-7
            good_tri &= (lam2zero != lam0zero) and (lam2zero == (abs(l2) < 1e-8)) and (lam0zero == (abs(l0) < 1e-8))
            good_tri &= lam2zero == (h % 5 in (1, 4)) if N % 5 == 0 else True
check('%d roots: det Mon = -1 and trace Mon = -1' % cnt, good_det)
check('(Lambda_0, Lambda_2) is an eigenvector of Mon for the eigenvalue 1/phi (floats)', good_ev)
check('5 does not divide N: Mon_12 and Mon_21 are not 0', good_nz)
check('5 does not divide N: |Lambda_2/Lambda_0| = phi^{-(N/5)} with the Legendre symbol (N/5), exactly', good_mod)
check('5 does not divide N: rho(zeta) sigma(conj rho(zeta)) = -1, exactly', good_rev)
check('5 | N: Mon is triangular; Lambda_2 = 0 for h = +-1 mod 5 and Lambda_0 = 0 for h = +-2 mod 5', good_tri)
print('   Lambda_2/Lambda_0 = phi^s e(a), a = arg/(2 pi):')
for N in (2, 4, 6, 8, 12, 14, 16, 18, 22, 24):
    print('      N = %-3d ' % N + '  '.join('h=%d: s=%+d, a=%+.5f' % (h, args[(h, N)][0], args[(h, N)][1]) for h in range(1, N) if (h, N) in args))
tw = max(abs(((a*N) % 1 + 0.5) % 1 - 0.5) for (h, N), (s, a) in args.items())
check('in all %d cases N a is an integer (max distance %.1e): Lambda_2/Lambda_0 is phi^s times an N-th root of unity' % (len(args), tw), tw < 1e-7)

# ---------- Part 2: class C as series ----------
print('Part 2. The class (1,1,2; (-q)_m, 1/(-q)_n) as power series below q^120')
MQ = 120
def mulq(a, b):
    r = [0]*MQ
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j >= MQ: break
                r[i + j] += x*y
    return r
ipq = [[1] + [0]*(MQ - 1)]; pq = [[1] + [0]*(MQ - 1)]
for k in range(1, 25):
    a = ipq[-1][:]
    for i in range(k, MQ): a[i] -= a[i - k]
    ipq.append(a); b = pq[-1][:]
    for i in range(MQ - 1, k - 1, -1): b[i] += pq[-1][i - k]
    pq.append(b)
def canon(cf):
    a = [int(x) for x in cf[1:]]; v = [i for i, x in enumerate(a) if x][0]; a = a[v:v + 25]
    if a[0] < 0: a = [-x for x in a]
    b = [x*(-1)**i for i, x in enumerate(a)]
    if b[0] < 0: b = [-x for x in b]
    return list(min(a, b))
cands = {x['id']: x for x in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'census2', 'cands2.json')))}
idsC = {(1, 0): 262, (1, 2): 290, (1, 4): 319, (3, 0): 349, (3, 2): 379, (3, 4): 407}
for (d, e), i in idsC.items():
    c = cands[i]; assert (c['a'], c['b'], c['c'], c['d'], c['e'], c['s1'], c['s2'], c['f1'], c['f2']) == (1, 1, 2, d, e, 1, 1, '(-q)', '1/(-q)')
    F = [0]*MQ
    for m in range(25):
        for n in range(25):
            ex = (m*m + 2*m*n + 2*n*n + d*m + e*n)//2
            if ex < MQ:
                t_ = mulq(pq[m], ipq[n])
                for j in range(MQ - ex): F[ex + j] += t_[j]
    G2 = [0]*MQ                      # sum_m q^{m(m+d)/2} (-q)_m Phi(e+2m)
    for m in range(25):
        ex = m*(m + d)//2
        if ex >= MQ: break
        Ph = [0]*MQ
        for n in range(25):
            e2 = n*n + (e//2 + m)*n
            if e2 < MQ:
                for j in range(MQ - e2): Ph[e2 + j] += ipq[n][j]
        t_ = mulq(pq[m], Ph)
        for j in range(MQ - ex): G2[ex + j] += t_[j]
    check('d%d = F_C(%d,%d): double sum = sum_m q^{m(m+d)/2} (-q)_m Phi(e+2m); census coefficients (canonical form)' % (i, d, e),
          F == G2 and canon(F)[:len(c['coeffs'])] == c['coeffs'])

# ---------- Part 3: class C at roots of even order ----------
print('Part 3. Corollary 36: F_C/E at roots of even order')
def lam_table(h, N, hi=60):
    z = cmath.exp(2j*cmath.pi*h/N); return {e: Lam(e, h, N) for e in range(0, hi + 1, 2)}
def LC(h, N, d, e):
    z = cmath.exp(2j*cmath.pi*h/N); L = lam_table(h, N); s = 0; p = 1
    for m in range(N//2):
        s += z**((m*(m + d)//2) % N)*p*L[e + 2*m]; p *= 1 + z**(m + 1)
    return s
def classC(t, h, N):
    ctx.prec = 300 + int(4.5/t); u = arb(-t).exp(); q = (acb(0, 2*h)*acb.pi()/N).exp()*u
    NN = int((2*(90 + 1.0/t)/t)**0.5) + 20
    qn = [acb(1)]
    for n in range(1, 2*NN + 12): qn.append(qn[-1]*q)
    ip = [acb(1)]; T0 = [acb(1)]; po = [acb(1)]
    for n in range(1, NN + 4):
        ip.append(ip[-1]/(1 + qn[n])); T0.append(T0[-1]*qn[n]*qn[n - 1]/(1 + qn[n])); po.append(po[-1]*(1 + qn[n]))
    E = sum((T0[N*b] for b in range(NN//N + 1)), acb(0))
    # Phi(2k) for 0 <= k <= NN + 6: the two largest from the series, then Phi(e) = 2 + q^{1+e/2} Phi(e+4) - Phi(e+2) downwards
    Ph = {}
    for k in (NN + 6, NN + 5):
        s = acb(0); w = qn[k]; wn = acb(1)
        for n in range(NN + 1): s += T0[n]*wn; wn = wn*w
        Ph[k] = s
    for k in range(NN + 4, -1, -1): Ph[k] = 2 + qn[1 + k]*Ph[k + 2] - Ph[k + 1]
    res = {}
    for (d, e) in idsC:
        s = acb(0); pw = acb(1)      # pw = q^{m(m+d)/2}
        for m in range(NN + 1):
            s += pw*po[m]*Ph[e//2 + m]; pw = pw*qn[m]*qn[(d + 1)//2]
        res[(d, e)] = complex(s/E)
    res['f0'] = complex(Ph[0]/E); res['direct'] = complex(sum(T0, acb(0))/E)
    return res
lamm1 = {0: 1.0, 2: -phi, 4: 1/phi}; okm1 = True
for (h, N), ts in (((1, 2), (0.004, 0.002, 0.001)), ((1, 4), (0.002, 0.001, 0.0005)), ((1, 6), (0.001, 0.0005, 0.00025))):
    data = {t: classC(t, h, N) for t in ts}; worst = 0
    w0 = max(abs(data[t]['f0'] - data[t]['direct']) for t in ts)
    print('   zeta = e(%d/%d): F_C/E at t = %g, %g, %g; extrapolated; the constant   [%.0f s]' % ((h, N) + ts + (time.time() - t0,)))
    for (d, e), i in idsC.items():
        v = [data[t][(d, e)] for t in ts]; ex = (4*(2*v[2] - v[1]) - (2*v[1] - v[0]))/3; L = LC(h, N, d, e); worst = max(worst, abs(ex - L)/abs(L))
        print('      d%-4d ' % i + '  '.join('%8.4f%+8.4fi' % (x.real, x.imag) for x in v) + '   | %8.4f%+8.4fi   | %8.4f%+8.4fi' % (ex.real, ex.imag, L.real, L.imag))
        if N == 2: okm1 &= abs(L/Lam(0, 1, 2) - lamm1[e]) < 1e-9
    check('   zeta = e(%d/%d): the recurrence for Phi against the series (%.0e); all six within %.1e (relative) of the constant' % (h, N, w0, worst), w0 < 1e-12 and worst < 2e-3)
check('at zeta = -1 the constants divided by Lambda_0 are 1, -phi, 1/phi for e = 0, 2, 4', okm1)
mn = min(abs(LC(h, N, d, e)) for N in range(2, 21, 2) for h in range(1, N) if math.gcd(h, N) == 1 for (d, e) in idsC)
check('the six constants are non-zero at every root of even order N <= 20 (smallest modulus %.3f)' % mn, mn > 1e-3)

# ---------- Part 4: class C at q -> 1 ----------
print('Part 4. Theorem 163: q = e^{-t}')
li = float(mpmath.polylog(2, -1/phi))
check('Li2(-1/phi) = -pi^2/15 + log^2(phi)/2; k(log phi) = pi^2/60', abs(li + math.pi**2/15 - math.log(phi)**2/2) < 1e-14
      and abs(-math.log(phi)**2/2 + li + math.pi**2/12 - math.pi**2/60) < 1e-14)
kfun = lambda u: -u*u/2 + float(mpmath.polylog(2, -math.exp(-u))) + math.pi**2/12
rows = []
for t in (0.02, 0.01, 0.005, 0.0025):
    ctx.prec = 200 + int(1/t); q = arb(-t).exp(); NN = int((2*(60 + 0.4/t)/t)**0.5) + 20
    qn = [arb(1)]
    for n in range(1, 2*NN + 12): qn.append(qn[-1]*q)
    ip = [arb(1)]; po = [arb(1)]; T0 = [arb(1)]
    for n in range(1, 2*NN + 8):
        ip.append(ip[-1]/(1 + qn[n])); po.append(po[-1]*(1 + qn[n])); T0.append(T0[-1]*qn[n]*qn[n - 1]/(1 + qn[n]))
    out = {}
    for d in (1, 3):
        b = []; pw = arb(1)
        for m in range(2*NN): b.append(pw*po[m]); pw = pw*qn[m]*qn[(d + 1)//2]
        psi = sum(b, arb(0)); out[('psi', d)] = psi
        dev = [float(b[m].log()) - kfun(m*t)/t + d*m*t/2 for m in range(2*NN)]
        out[('dev', d)] = (min(dev), max(dev)); mmax = max(range(2*NN), key=lambda m: float(b[m].log())); out[('umax', d)] = mmax*t
        for e in (0, 2, 4):
            s = arb(0)
            for m in range(2*NN):
                w = qn[e//2 + m] if e//2 + m < len(qn) else q**(e//2 + m); wn = arb(1); ph = arb(0)
                for n in range(0, 2*NN + 6):
                    term = T0[n]*wn
                    ph += term; wn = wn*w
                    if n > 20 and float(abs(term)) < 1e-40: break
                s += b[m]*ph
            out[(d, e)] = float(s/psi)
    rows.append((t, out))
print('   t         t log psi_1   t log psi_3   log b_m - (k(mt)/t - d m t/2) in        F_C(d,e)/psi_d for (d,e) = (1,0) (1,2) (1,4) (3,0) (3,2) (3,4)')
for t, o in rows:
    print('   %-8g  %.5f       %.5f       [%.3f, %.3f]                 ' % (t, t*float(o[('psi', 1)].log()), t*float(o[('psi', 3)].log()), min(o[('dev', 1)][0], o[('dev', 3)][0]), max(o[('dev', 1)][1], o[('dev', 3)][1]))
          + '  '.join('%.5f' % o[k] for k in idsC))
ex = [2*rows[-1][1][k] - rows[-2][1][k] for k in idsC]
print('   extrapolated linearly: ' + '  '.join('%.5f' % x for x in ex) + ';  2 phi/sqrt5 = %.5f;  pi^2/60 = %.5f' % (2*phi/5**0.5, math.pi**2/60))
check('F_C(d,e)/psi_d -> 2 phi/sqrt 5 (extrapolated within 2e-4); -log 2 <= log b_m - (k(mt)/t - d m t/2) <= 0; largest term at |mt - log phi| <= 4t',
      max(abs(x - 2*phi/5**0.5) for x in ex) < 2e-4 and all(-math.log(2) - 1e-9 <= o[('dev', d)][0] and o[('dev', d)][1] <= 1e-9 and abs(o[('umax', d)] - math.log(phi)) <= 4*t for t, o in rows for d in (1, 3)))
check('t log psi_d decreases towards pi^2/60 (within 0.01 at t = 0.0025)', all(abs(rows[-1][0]*float(rows[-1][1][('psi', d)].log()) - math.pi**2/60) < 0.01 for d in (1, 3)))
kap = {}
for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'census2', 'results', 'stageA.jsonl')):
    x = json.loads(l); i = int(x['name'][1:])
    if i in idsC.values(): kap[i] = (x['h'], x['m'], x['kappa'])
check('census: the six functions were probed at q = 1 with kappa = 1/240 (pi^2/60 = 4 pi^2/240)', len(kap) == 6 and all(v[:2] == (0, 1) and abs(v[2] - 1/240) < 1e-6 for v in kap.values()))
print('all checks passed:', ok, ' [%.0f s]' % (time.time() - t0))
sys.exit(0 if ok else 1)
