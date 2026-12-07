"""Addendum v168: the fifth-order family and the classes (1,1,2), (1,-1,2) at every root of unity of even order.
python3 evenroots.py     about 1 minute; python-flint, mpmath; reads ../../census2 (cands2.json, results/stage*.jsonl), writes nothing

zeta = e(h/N) primitive of even order N = 2M, q = zeta e^{-t}.  Phi(e) = sum_n T_n(e), T_n(e) = q^{n^2+en/2}/(-q)_n.
E = sum_b T_{Nb}(0).  x = phi^{-1/N}.  Lambda_e(zeta) = sum_{c<N} zeta^{c^2+ec/2} x^{2c+e/2}/(-zeta x; zeta)_c.
h_N(u) = -u^2 + (pi^2/6 - Li2(e^{-Nu}))/N^2, maximum pi^2/(15 N^2) at e^{-Nu} = 1/phi.
Part 1: the finite sums Lambda_e (recurrence, zeros, modulus of the ratio).
Part 2: Lemma P162 (d): log|T_n| against h_N(nt)/t.
Part 3: Theorem 161: Phi(e)/E against Lambda_e.
Part 4: Corollary 35: the twelve census functions at zeta = i, e(1/6), e(3/8) against the predicted constants; the census exponents.
"""
import cmath, json, math, os, sys, time
from flint import arb, acb, ctx
import mpmath
t0 = time.time(); ok = True
def check(name, cond):
    global ok
    ok &= bool(cond); print('   %-92s %s' % (name, 'ok' if cond else 'FAILED'))
phi = (1 + 5**0.5)/2
def Lam(e, h, N):                    # e >= 0 even
    z = cmath.exp(2j*cmath.pi*h/N); x = phi**(-1.0/N); s = 0; p = 1
    for c in range(N):
        s += z**((c*c + (e//2)*c) % N)*x**(2*c + e//2)/p; p *= 1 + z**(c + 1)*x
    return s
def lam_table(h, N, lo=-24, hi=24):  # lambda_e for even e in [lo, hi]: Lambda_e for e >= 0, the recurrence downwards
    z = cmath.exp(2j*cmath.pi*h/N); L = {e: Lam(e, h, N) for e in range(0, hi + 1, 2)}
    for e in range(-2, lo - 1, -2): L[e] = z**((1 + e//2) % N)*L[e + 4] - L[e + 2]
    return L
def limits(h, N):                    # the constants of Corollary 35 for the twelve functions
    z = cmath.exp(2j*cmath.pi*h/N); M = N//2; L = lam_table(h, N)
    poch = [1]
    for j in range(1, M + 1): poch.append(poch[-1]*(1 + z**j))
    out = {}
    for d in (1, 3):
        r = (d + 1)//2
        for e in (0, 2, 4):
            out[('B', d, e)] = -2*sum(poch[j - 1]*z**((j*(1 - r)) % N)*L[e - 2*j] for j in range(1, M + 1))
            out[('A', d, e)] = 2*sum((-1)**(j - 1)*poch[j - 1]*z**((j*(1 - r)) % N)*L[e + 2*j] for j in range(1, M + 1))
    return out

print('Part 1. The finite sums Lambda_e(zeta), all primitive zeta of even order N <= 24')
w1 = 0; zero_pattern = True; mods = True; cnt = 0
for N in range(2, 25, 2):
    for h in range(1, N):
        if math.gcd(h, N) != 1: continue
        cnt += 1; z = cmath.exp(2j*cmath.pi*h/N)
        for e in range(0, 14, 2):
            w1 = max(w1, abs(Lam(e, h, N) + Lam(e + 2, h, N) - z**(1 + e//2)*Lam(e + 4, h, N)))
        l0, l2 = abs(Lam(0, h, N)), abs(Lam(2, h, N))
        if N % 5 == 0: zero_pattern &= (min(l0, l2) < 1e-9 and max(l0, l2) > 1)
        else:
            zero_pattern &= min(l0, l2) > 0.5; mods &= min(abs(l2/l0 - phi), abs(l2/l0 - 1/phi)) < 1e-9
check('%d roots: Lambda_e + Lambda_{e+2} = zeta^{1+e/2} Lambda_{e+4}, e = 0..12: max diff %.1e' % (cnt, w1), w1 < 1e-9)
check('Lambda_0 Lambda_2 = 0 exactly when 5 | N (then one of them is 0); otherwise |Lambda_2/Lambda_0| is phi or 1/phi', zero_pattern and mods)
for (h, N) in ((1, 2), (1, 4), (1, 6), (1, 8), (1, 10), (3, 10), (1, 12)):
    l0, l2 = Lam(0, h, N), Lam(2, h, N)
    print('      zeta = e(%d/%d): Lambda_0 = %8.4f%+8.4fi, Lambda_2 = %8.4f%+8.4fi' % (h, N, l0.real, l0.imag, l2.real, l2.imag)
          + (', ratio %8.5f%+8.5fi' % ((l2/l0).real, (l2/l0).imag) if abs(l0) > 1e-9 else ''))
check('at zeta = -1: Lambda_2/Lambda_0 = -phi; at zeta = i: i/phi', abs(Lam(2, 1, 2)/Lam(0, 1, 2) + phi) < 1e-12 and abs(Lam(2, 1, 4)/Lam(0, 1, 4) - 1j/phi) < 1e-12)

def setup(t, h, N):
    ctx.prec = 300 + int(2.5/t); u = arb(-t).exp(); z = (acb(0, 2*h)*acb.pi()/N).exp()
    NN = int((2*(90 + 1.0/t)/t)**0.5) + 20
    zp = [z**k for k in range(N)]
    qp = lambda e: (acb(u)**e)*zp[e % N] if e >= 0 else zp[e % N]/(acb(u)**(-e))
    ip = [acb(1)]
    for k in range(1, NN + 4): ip.append(ip[-1]/(1 + qp(k)))
    return u, NN, qp, ip
hN = lambda u, N: -u*u + (math.pi**2/6 - float(mpmath.polylog(2, math.exp(-N*u))))/N**2 if u > 0 else 0.0

print('Part 2 and 3. Lemma P162 (d) and Theorem 161')
for (h, N) in ((1, 4), (1, 6), (3, 8), (1, 10), (3, 10)):
    rows = []
    for t in (0.002, 0.001, 0.0005):
        u, NN, qp, ip = setup(t, h, N)
        T = lambda n, e: qp(n*n + (e//2)*n)*ip[n]
        dev = [float(abs(T(n, 0)).log()) - hN(n*t, N)/t for n in range(NN + 1)]
        E = sum((T(N*b, 0) for b in range(NN//N + 1)), acb(0))
        ph = [complex(sum((T(n, e) for n in range(NN + 1)), acb(0))/E) for e in (0, 2, 4)]
        rows.append((t, min(dev)/math.log(1/t), max(dev)/math.log(1/t), float(abs(E).log())*t, ph))
    print('   zeta = e(%d/%d): pi^2/(15 N^2) = %.5f' % (h, N, math.pi**2/15/N/N))
    for (t, lo, hi, le, ph) in rows:
        print('      t = %-6g (log|T_n| - h_N(nt)/t)/log(1/t) in [%.3f, %.3f];  t log|E| = %.5f;  Phi(e)/E, e = 0, 2, 4: ' % (t, lo, hi, le)
              + '  '.join('%.4f%+.4fi' % (p.real, p.imag) for p in ph))
    ex = [2*rows[2][4][k] - rows[1][4][k] for k in range(3)]; tg = [Lam(e, h, N) for e in (0, 2, 4)]; last = rows[2][4]
    print('      extrapolated linearly:' + ' '*58 + '  '.join('%.4f%+.4fi' % (p.real, p.imag) for p in ex))
    print('      Lambda_e:' + ' '*71 + '  '.join('%.4f%+.4fi' % (p.real, p.imag) for p in tg))
    dv = max(min(abs(a - b), abs(c - b)) for a, b, c in zip(ex, tg, last))/max(abs(b) for b in tg)
    check('   zeta = e(%d/%d): bounds within [-1, 1] log(1/t); Phi(e)/E -> Lambda_e, difference %.1e of the largest' % (h, N, dv),
          all(-1 <= r[1] and r[2] <= 1 for r in rows) and dv < 1e-3)

print('Part 4. Corollary 35: the twelve census functions')
cands = {x['id']: x for x in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'census2', 'cands2.json')))}
ids = {('B', 1, 0): 259, ('B', 1, 2): 287, ('B', 1, 4): 316, ('B', 3, 0): 346, ('B', 3, 2): 376, ('B', 3, 4): 404,
       ('A', 1, 0): 61, ('A', 1, 2): 81, ('A', 1, 4): 101, ('A', 3, 0): 124, ('A', 3, 2): 147, ('A', 3, 4): 170}
for (cls, d, e), i in ids.items():
    c = cands[i]; assert (c['a'], c['b'], c['c'], c['d'], c['e'], c['s1'], c['s2']) == ((1, 1, 2, d, e, 1, 1) if cls == 'B' else (1, -1, 2, d, e, -1, 1))
lm = limits(1, 2)
check('at zeta = -1 the constants are those of Corollary 34 of v167 times Lambda_0 = 1 - R*',
      all(abs(lm[k]/Lam(0, 1, 2) - v) < 1e-9 for k, v in {('B', 1, 0): 2*phi**2, ('B', 1, 2): -2, ('B', 1, 4): 2*phi, ('B', 3, 0): -2*phi**2, ('B', 3, 2): 2, ('B', 3, 4): -2*phi,
                                                      ('A', 1, 0): -2*phi, ('A', 1, 2): 2/phi, ('A', 1, 4): -2, ('A', 3, 0): 2*phi, ('A', 3, 2): -2/phi, ('A', 3, 4): 2}.items()))
def twelve(t, h, N, direct=False):
    """F/E for the twelve functions.  sigma_k and pi_k by their recurrences (stable directions), O(n) steps;
    with direct=True by the double sums, O(n^2)."""
    ctx.prec = 300 + int(4.5/t); u = arb(-t).exp(); q = (acb(0, 2*h)*acb.pi()/N).exp()*u
    NN = int((2*(90 + 1.0/t)/t)**0.5) + 20
    qn = [acb(1)]                    # q^n
    for n in range(1, NN + 5): qn.append(qn[-1]*q)
    ip = [acb(1)]; T0 = [acb(1)]     # 1/(-q)_n and T_n(0) = q^{n^2}/(-q)_n
    for n in range(1, NN + 4):
        ip.append(ip[-1]/(1 + qn[n])); T0.append(T0[-1]*qn[n]*qn[n - 1]/(1 + qn[n]))
    T = lambda n, e: T0[n]*qn[n]**(e//2)
    E = sum((T0[N*b] for b in range(NN//N + 1)), acb(0))
    if direct:
        qp = lambda e: q**e if e >= 0 else 1/q**(-e)
        sig = {k: sum((qp(m*(m - 1)//2 + k*m)*ip[m] for m in range(NN + 1)), acb(0)) for k in range(1, NN + 3)}
        pik = {}
        for k in range(2 - NN, 3):
            sm = acb(0)
            for m in range(0, min(NN + 3, NN - k + 2) if k < 0 else NN + 1): sm += (-1)**m*qp(m*(m - 1)//2 + k*m)*ip[m]
            pik[k] = sm
    else:
        K = NN + 3                   # sigma_K from the definition, then sigma_k = 2 - (1 - q^k) sigma_{k+1} downwards
        sm = acb(0); term = acb(1); qK = qn[K]
        for m in range(NN + 1):      # term = q^{m(m-1)/2 + Km}
            sm += term*ip[m]; term = term*qn[m]*qK
        sig = {K: sm}
        for k in range(K - 1, 0, -1): sig[k] = 2 - (1 - qn[k])*sig[k + 1]
        k0 = -NN                     # pi_{k0} by Lemma P159 (ii), then pi_k = (2 - pi_{k-1})/(1 + q^{k-1}) upwards
        sm = acb(0); poch = acb(1); j = 1; w = qn[1 - k0]; wj = w; qj = q; lw = float(abs(w).log())
        while j < 40 or j*lw > -0.7*ctx.prec:
            sm += 2*(-1)**(j - 1)*poch*wj; poch = poch*(1 + qj); wj = wj*w; qj = qj*q; j += 1
        pik = {k0: sm}
        for k in range(k0 + 1, 3): pik[k] = (2 - pik[k - 1])/(1 + (1/qn[1 - k] if k <= 0 else qn[k - 1]))
    res = {}
    for (cls, d, e) in ids:
        r = (d + 1)//2
        if cls == 'B': res[(cls, d, e)] = complex(sum((T(n, e)*sig[r + n] for n in range(NN + 1)), acb(0))/E)
        else: res[(cls, d, e)] = complex(sum((T(n, e)*pik[r - n] for n in range(NN - 2)), acb(0))/E)
    return res
a_, b_ = twelve(0.008, 1, 4, direct=True), twelve(0.008, 1, 4)
w = max(abs(a_[k] - b_[k])/abs(a_[k]) for k in ids)
check('the recurrences for sigma_k, pi_k against the double sums (zeta = i, t = 0.008): max relative difference %.1e (double precision)' % w, w < 1e-12)
for (h, N), ts in (((1, 4), (0.002, 0.001, 0.0005)), ((1, 6), (0.001, 0.0005, 0.00025)), ((3, 8), (0.001, 0.0005, 0.00025))):
    data = {}
    for t in ts:
        data[t] = twelve(t, h, N); print('   zeta = e(%d/%d), t = %g done [%.0f s]' % (h, N, t, time.time() - t0), flush=True)
    lm = limits(h, N); worst = 0
    print('   zeta = e(%d/%d): F/E at t = %g, %g, %g; extrapolated (two Richardson steps); the constant of Corollary 35' % ((h, N) + ts))
    for key, i in ids.items():
        v = [data[t][key] for t in ts]; ex = (4*(2*v[2] - v[1]) - (2*v[1] - v[0]))/3; worst = max(worst, abs(ex - lm[key])/abs(lm[key]))
        print('      d%-4d ' % i + '  '.join('%8.4f%+8.4fi' % (x.real, x.imag) for x in v) + '   | %8.4f%+8.4fi   | %8.4f%+8.4fi' % (ex.real, ex.imag, lm[key].real, lm[key].imag))
    check('   zeta = e(%d/%d): all twelve within %.1e (relative) of the constant; smallest modulus of a constant %.3f' % (h, N, worst, min(abs(v) for v in lm.values())),
          worst < 5e-3 and min(abs(v) for v in lm.values()) > 0.1)
# the constants at further roots, and the census exponents
print('   smallest modulus of the twelve constants at the roots of order N:')
allnz = True
for N in range(2, 21, 2):
    ms = [min(abs(v) for v in limits(h, N).values()) for h in range(1, N) if math.gcd(h, N) == 1]
    allnz &= min(ms) > 1e-6; print('      N = %-3d %.4f' % (N, min(ms)))
check('the twelve constants are non-zero at every root of even order N <= 20', allnz)
kap = {}
for st in 'ABC':
    for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'census2', 'results', 'stage%s.jsonl' % st)):
        x = json.loads(l); i = int(x['name'][1:])
        if i in ids.values() and x['m'] % 2 == 0: kap[(i, x['h'], x['m'])] = x['kappa']
print('   census exponents kappa of the twelve functions at roots of even order (%d cells): ' % len(kap)
      + 'min %.8f, max %.8f; 1/60 = %.8f' % (min(kap.values()), max(kap.values()), 1/60))
print('      orders probed: ' + ', '.join(str(m) for m in sorted({k[2] for k in kap})))
check('every probed cell at a root of even order has kappa = 1/60 within 1e-6', all(abs(v - 1/60) < 1e-6 for v in kap.values()) and len(kap) >= 12)
print('all checks passed:', ok, ' [%.0f s]' % (time.time() - t0))
sys.exit(0 if ok else 1)
