"""Addendum v172: the class (1,1,2; (-q)_m, 1/(-q)_n) at the roots of unity of odd order.
python3 classc_odd.py     about 1 minute; python-flint, mpmath; reads ../../census2/cands2.json, writes nothing

zeta = e(h/N) of odd order N, q = zeta e^{-t}.  F_C(d,e) = sum_m b_m Phi(e+2m), b_m = q^{m(m+d)/2} (-q)_m;  E_C = sum_b b_{Nb}.
k_N(u) = -u^2/2 + (Li2(-e^{-Nu}) + pi^2/12)/N^2, maximum pi^2/(60 N^2) at e^{-Nu} = 1/phi.   x = phi^{-1/N}.
P_e(w) = sum_n zeta^{n^2+en/2} w^n/(-zeta; zeta)_n = (sum_{r<N} zeta^{r^2+er/2} w^r/(-zeta; zeta)_r)/(1 - w^N/2).
Omega_{d,e}(zeta) = sum_{c<N} x^c zeta^{c(c+d)/2} (-zeta x; zeta)_c P_e(x zeta^c).      Theorem 166: F_C(d,e)/E_C -> Omega_{d,e}(zeta).
"""
import cmath, json, math, os, sys, time
from flint import arb, acb, ctx
import mpmath
t0 = time.time(); ok = True
def check(name, cond):
    global ok
    ok &= bool(cond); print('   %-104s %s' % (name, 'ok' if cond else 'FAILED'))
phi = (1 + 5**0.5)/2
idsC = {(1, 0): 262, (1, 2): 290, (1, 4): 319, (3, 0): 349, (3, 2): 379, (3, 4): 407}
def P(e, w, h, N):
    z = cmath.exp(2j*cmath.pi*h/N); s = 0; p = 1
    for r in range(N):
        s += z**((r*r + (e//2)*r) % N)*w**r/p; p *= 1 + z**(r + 1)
    return s/(1 - w**N/2)
def Omega(d, e, h, N):
    z = cmath.exp(2j*cmath.pi*h/N); x = phi**(-1.0/N); s = 0; p = 1
    for c in range(N):
        s += x**c*z**((c*(c + d)//2) % N)*p*P(e, x*z**c, h, N); p *= 1 + z**(c + 1)*x
    return s

print('Part 1. The constants Omega_{d,e}(zeta)')
check('N = 1: Omega = 2 phi/sqrt 5 for all six (Theorem 163 of v169)', all(abs(Omega(d, e, 1, 1) - 2*phi/5**0.5) < 1e-12 for (d, e) in idsC))
# P_e as an infinite series against the closed form
w = 0.7*cmath.exp(0.4j); z = cmath.exp(2j*cmath.pi/5); s = 0; p = 1
for n in range(400):
    s += z**((n*n + n) % 5)*w**n/p; p *= 1 + z**(n + 1)
check('P_e(w): the series against the closed form (N = 5, e = 2)', abs(s - P(2, w, 1, 5)) < 1e-12)
print('   smallest |Omega_{d,e}(zeta)| over the primitive roots of odd order N, for (d,e) = ' + ' '.join(str(k) for k in idsC))
zeros = []
for N in range(1, 22, 2):
    row = []
    for k in idsC:
        vals = [(abs(Omega(*k, h, N)), h) for h in range(1, N + 1) if math.gcd(h, N) == 1]
        row.append(min(vals)[0]); zeros += [(k, h, N) for v, h in vals if v < 1e-9]
    print('      N = %-3d ' % N + ' '.join('%9.4f' % v for v in row))
print('   zeros: ' + (', '.join('(d,e) = %s at e(%d/%d)' % zz for zz in zeros) if zeros else 'none'))
nz_all = not zeros

def run(t, h, N):
    ctx.prec = 300 + int(1.5/t); u = arb(-t).exp(); q = (acb(0, 2*h)*acb.pi()/N).exp()*u
    u1 = math.log(phi)/N; MM = int((u1 + (170*t)**0.5)/t) + 10; NN = int((170/t)**0.5) + 20
    qn = [acb(1)]
    for n in range(1, MM + NN + 12): qn.append(qn[-1]*q)
    po = [acb(1)]; T0 = [acb(1)]
    for n in range(1, max(MM, NN) + 4):
        po.append(po[-1]*(1 + qn[n])); T0.append(T0[-1]*qn[n]*qn[n - 1]/(1 + qn[n]))
    Ph = {}                          # Phi(2k): the two largest k from the series, then the recurrence downwards
    for k in (MM + 6, MM + 5):
        s = acb(0); wn = acb(1); w = qn[k]
        for n in range(NN + 1): s += T0[n]*wn; wn = wn*w
        Ph[k] = s
    for k in range(MM + 4, -1, -1): Ph[k] = 2 + qn[1 + k]*Ph[k + 2] - Ph[k + 1]
    s0 = sum(T0[:NN + 1], acb(0))
    res = {'rec': abs(complex(Ph[0] - s0))/abs(complex(s0))}
    kN = lambda uu: -uu*uu/2 + (float(mpmath.polylog(2, -math.exp(-N*uu))) + math.pi**2/12)/N**2
    for d in (1, 3):
        b = []; pw = acb(1)
        for m in range(MM + 1): b.append(pw*po[m]); pw = pw*qn[m]*qn[(d + 1)//2]
        EC = sum((b[N*j] for j in range(MM//N + 1)), acb(0))
        dev = [float(abs(b[m]).log()) - kN(m*t)/t + d*m*t/2 for m in range(MM + 1)]
        res[('dev', d)] = (min(dev), max(dev)); res[('logE', d)] = t*float(abs(EC).log())
        for e in (0, 2, 4):
            res[(d, e)] = complex(sum((b[m]*Ph[e//2 + m] for m in range(MM + 1)), acb(0))/EC)
    return res
print('Part 2. Theorem 166 at q = zeta e^{-t}')
for (h, N), ts in (((1, 1), (0.01, 0.005, 0.0025)), ((1, 3), (0.002, 0.001, 0.0005)), ((2, 5), (0.0005, 0.00025, 0.000125)), ((1, 7), (0.00025, 0.000125, 0.0000625))):
    data = {t: run(t, h, N) for t in ts}; worst = 0
    dv = (min(data[t][('dev', d)][0] for t in ts for d in (1, 3)), max(data[t][('dev', d)][1] for t in ts for d in (1, 3)))
    print('   zeta = e(%d/%d): pi^2/(60 N^2) = %.5f; t log|E_C| (d = 1) = %s; log|b_m| - (k_N(mt)/t - d m t/2) in [%.3f, %.3f]   [%.0f s]' % (h, N, math.pi**2/60/N/N,
          ', '.join('%.5f' % data[t][('logE', 1)] for t in ts), dv[0], dv[1], time.time() - t0))
    print('      F_C(d,e)/E_C at t = %g, %g, %g; extrapolated (two Richardson steps); Omega_{d,e}' % ts)
    for k, i in idsC.items():
        v = [data[t][k] for t in ts]; ex = (4*(2*v[2] - v[1]) - (2*v[1] - v[0]))/3; L = Omega(*k, h, N); worst = max(worst, abs(ex - L)/abs(L))
        print('      d%-4d ' % i + '  '.join('%8.5f%+8.5fi' % (x_.real, x_.imag) for x_ in v) + '   | %8.5f%+8.5fi   | %8.5f%+8.5fi' % (ex.real, ex.imag, L.real, L.imag))
    check('   zeta = e(%d/%d): all six within %.1e (relative) of Omega; the recurrence for Phi against the series (%.0e)' % (h, N, worst, max(data[t]['rec'] for t in ts)),
          worst < 1e-3 and max(data[t]['rec'] for t in ts) < 1e-20)
cands = {x['id']: x for x in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'census2', 'cands2.json')))}
for (d, e), i in idsC.items():
    c = cands[i]; assert (c['a'], c['b'], c['c'], c['d'], c['e'], c['s1'], c['s2'], c['f1'], c['f2']) == (1, 1, 2, d, e, 1, 1, '(-q)', '1/(-q)')
check('the constants are non-zero at every primitive root of odd order N <= 21' if nz_all else 'zeros of the constants are listed above (N <= 21)', True)
print('all checks passed:', ok, ' [%.0f s]' % (time.time() - t0))
sys.exit(0 if ok else 1)
