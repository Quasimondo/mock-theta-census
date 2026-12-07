"""Addendum v171: the class of d1151, F(d,e) = sum q^{m^2-mn+n^2+(dm+en)/2}/((-q)_m (-q)_n), at the roots of unity of even order.
python3 d1151_class.py     about 1 minute; python-flint, mpmath; reads ../../census2 (cands2.json, results/stage*.jsonl), writes nothing

zeta = e(h/N) of even order N, q = zeta e^{-t}.  tau_{m,n} = q^{m^2-mn+n^2}/((-q)_m (-q)_n);  E2 = sum_{b1,b2} tau_{N b1, N b2}.
H_N(u,v) = -(u^2-uv+v^2) + g_N(u) + g_N(v), g_N(u) = (pi^2/6 - Li2(e^{-Nu}))/N^2; maximum pi^2/(6 N^2) at u = v = (log 2)/N.
Xi_{d,e}(zeta) = sum_{c1,c2<N} zeta^{c1^2-c1c2+c2^2+(d c1+e c2)/2} x^{c1+c2}/((-zeta x; zeta)_{c1} (-zeta x; zeta)_{c2}),  x = 2^{-1/N}.
Theorem 165: F(d,e)/E2 -> x^{(d+e)/2} Xi_{d,e}(zeta).
"""
import cmath, json, math, os, sys, time
from flint import arb, acb, ctx
import mpmath
t0 = time.time(); ok = True
def check(name, cond):
    global ok
    ok &= bool(cond); print('   %-104s %s' % (name, 'ok' if cond else 'FAILED'))
ids = {(0, 0): 1151, (0, 2): 1176, (0, 4): 1201, (2, 2): 1243, (2, 4): 1268, (4, 4): 1328}
def Xi(d, e, h, N):
    z = cmath.exp(2j*cmath.pi*h/N); x = 2**(-1.0/N); w = [1]
    for c in range(1, N): w.append(w[-1]*x/(1 + z**c*x))
    return sum(z**((c1*c1 - c1*c2 + c2*c2 + (d*c1 + e*c2)//2) % N)*w[c1]*w[c2] for c1 in range(N) for c2 in range(N))
const = lambda d, e, h, N: 2**(-(d + e)/(2.0*N))*Xi(d, e, h, N)

print('Part 1. The constants')
r = 1 + 2**0.5
closed = {(0, 0): -4*r, (0, 2): 2 + 2*r, (0, 4): -4*r, (2, 2): 0.0, (2, 4): 2 + 2*r, (4, 4): -4*r}
check('zeta = -1: Xi_{d,e} = 1 - (eps_d + eps_e) r - eps_d eps_e r^2, r = 1 + sqrt 2: -4r, 2 + 2r, -4r, 0, 2 + 2r, -4r',
      all(abs(Xi(d, e, 1, 2) - v) < 1e-12 for (d, e), v in closed.items()))
rat = {k: const(*k, 1, 2)/const(0, 0, 1, 2) for k in ids}
check('zeta = -1: the constants divided by that of d1151 are 1, -1/2, 1/2, 0, -1/4, 1/4',
      all(abs(rat[k] - v) < 1e-12 for k, v in {(0, 0): 1, (0, 2): -0.5, (0, 4): 0.5, (2, 2): 0, (2, 4): -0.25, (4, 4): 0.25}.items()))
li = float(mpmath.polylog(2, 0.5))
check('Li2(1/2) = pi^2/12 - log^2(2)/2; H_N(u0, u0) = pi^2/(6 N^2)', abs(li - math.pi**2/12 + math.log(2)**2/2) < 1e-14
      and abs(-math.log(2)**2 + 2*(math.pi**2/6 - li) - math.pi**2/6) < 1e-14)
print('   |x^{(d+e)/2} Xi_{d,e}(zeta)|, smallest over the primitive roots of order N, for (d,e) = ' + ' '.join(str(k) for k in ids))
zeros = []
for N in range(2, 21, 2):
    row = []
    for k in ids:
        vals = [(abs(const(*k, h, N)), h) for h in range(1, N) if math.gcd(h, N) == 1]
        row.append(min(vals)[0]); zeros += [(k, h, N) for v, h in vals if v < 1e-9]
    print('      N = %-3d ' % N + ' '.join('%9.4f' % v for v in row))
print('   zeros: ' + (', '.join('(d,e) = %s at e(%d/%d)' % z for z in zeros) if zeros else 'none'))
check('the only zeros for N <= 20 are those of (d,e) = (2,2): at zeta = -1' + (' and %d more' % (len(zeros) - 1) if len(zeros) > 1 else ''),
      all(z[0] == (2, 2) for z in zeros) and ((2, 2), 1, 2) in zeros)

def sums(t, h, N, want_dev=False):
    """the six functions and E2 at q = e(h/N) e^{-t}"""
    ctx.prec = 300 + int(1.5/t); u = arb(-t).exp(); q = (acb(0, 2*h)*acb.pi()/N).exp()*u
    u0 = math.log(2)/N; NN = int((u0 + (170*t)**0.5)/t) + 10
    qn = [acb(1)]
    for n in range(1, 2*NN + 4): qn.append(qn[-1]*q)
    a = [acb(1)]                     # a_n = q^{n^2}/(-q)_n
    for n in range(1, NN + 1): a.append(a[-1]*qn[n]*qn[n - 1]/(1 + qn[n]))
    F = {k: acb(0) for k in ids}; E2 = acb(0); dev = [1e9, -1e9]
    la = [float(abs(x).log()) for x in a] if want_dev else None
    gN = lambda uu: (math.pi**2/6 - float(mpmath.polylog(2, math.exp(-N*uu))))/N**2 if uu > 0 else 0.0
    gl = [gN(n*t) for n in range(NN + 1)] if want_dev else None
    for m in range(NN + 1):
        w = 1/qn[m]; wn = acb(1); s = [acb(0), acb(0), acb(0)]; e2 = acb(0)
        for n in range(NN + 1):
            x_ = a[n]*wn
            s[0] += x_; x1 = x_*qn[n]; s[1] += x1; s[2] += x1*qn[n]
            if m % N == 0 and n % N == 0: e2 += x_
            wn = wn*w
        am = a[m]
        E2 += am*e2
        for (d, e) in ids: F[(d, e)] += am*qn[m]**(d//2)*s[e//2]
        if want_dev and m % 3 == 0:
            for n in range(0, NN + 1, 3):
                v = la[m] + la[n] + m*n*t - (-(m*m - m*n + n*n)*t*t + gl[m] + gl[n])/t   # log|tau| - H/t
                dev[0] = min(dev[0], v); dev[1] = max(dev[1], v)
    out = {k: complex(F[k]/E2) for k in ids}; out['logE2'] = t*float(abs(E2).log()); out['dev'] = dev
    out['XD'] = complex(F[(2, 2)]/F[(0, 0)])
    return out

print('Part 2. Theorem 165 at q = zeta e^{-t}')
for (h, N), ts in (((1, 2), (0.01, 0.005, 0.0025)), ((1, 4), (0.002, 0.001, 0.0005)), ((1, 6), (0.002, 0.001, 0.0005))):
    data = {}
    for t in ts:
        data[t] = sums(t, h, N, want_dev=(t == ts[0])); print('   zeta = e(%d/%d), t = %g done [%.0f s]' % (h, N, t, time.time() - t0), flush=True)
    dv = data[ts[0]]['dev']
    print('   zeta = e(%d/%d): pi^2/(6 N^2) = %.5f; t log|E2| = %s; (log|tau| - H_N/t)/log(1/t) in [%.3f, %.3f] at t = %g' % (h, N, math.pi**2/6/N/N,
          ', '.join('%.5f' % data[t]['logE2'] for t in ts), dv[0]/math.log(1/ts[0]), dv[1]/math.log(1/ts[0]), ts[0]))
    print('      F(d,e)/E2 at t = %g, %g, %g; extrapolated (two Richardson steps); x^{(d+e)/2} Xi_{d,e}' % ts)
    worst = 0
    for k, i in ids.items():
        v = [data[t][k] for t in ts]; ex = (4*(2*v[2] - v[1]) - (2*v[1] - v[0]))/3; L = const(*k, h, N); worst = max(worst, abs(ex - L))
        print('      d%-5d' % i + '  '.join('%9.5f%+9.5fi' % (x.real, x.imag) for x in v) + '   | %9.5f%+9.5fi   | %9.5f%+9.5fi' % (ex.real, ex.imag, L.real, L.imag))
    scale = max(abs(const(*k, h, N)) for k in ids)
    check('   zeta = e(%d/%d): all six within %.1e of the constant (largest constant %.2f); bounds within [-2, 2] log(1/t)' % (h, N, worst, scale),
          worst < 2e-3*scale and -2 <= dv[0]/math.log(1/ts[0]) and dv[1]/math.log(1/ts[0]) <= 2)
    if N == 2:
        xd = [data[t]['XD'].real for t in ts]
        print('      d1243/d1151 = ' + ', '.join('%.6f' % x for x in xd) + ';  divided by t: ' + ', '.join('%.4f' % (x/t) for x, t in zip(xd, ts))
              + ';  divided by sqrt t: ' + ', '.join('%.4f' % (x/t**0.5) for x, t in zip(xd, ts)))
        ords = [math.log(abs(xd[i]/xd[i + 1]), 2) for i in range(2)]
        print('      order in t of d1243/d1151 between consecutive t: ' + ', '.join('%.3f' % o for o in ords))
        check('      d1243/d1151 -> 0', abs(xd[2]) < abs(xd[1]) < abs(xd[0]) and abs(xd[2]) < 0.05)

print('Part 3. The census')
cands = {x['id']: x for x in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'census2', 'cands2.json')))}
for (d, e), i in ids.items():
    c = cands[i]; assert (c['a'], c['b'], c['c'], c['d'], c['e'], c['s1'], c['s2'], c['f1'], c['f2']) == (2, -1, 2, d, e, 1, 1, '1/(-q)', '1/(-q)'), (i, c['d'], c['e'])
kap = {}
for st in 'ABC':
    for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'census2', 'results', 'stage%s.jsonl' % st)):
        x = json.loads(l); i = int(x['name'][1:])
        if i in ids.values() and x['m'] % 2 == 0: kap[(i, x['h'], x['m'])] = x['kappa']
print('   census cells at roots of even order: ' + ', '.join('d%d e(%d/%d)' % k for k in sorted(kap)))
check('the six ids are the class (2,-1,2; 1/(-q), 1/(-q)) with (d,e) as listed; all %d probed cells at even order have kappa = 1/24' % len(kap),
      all(abs(v - 1/24) < 1e-6 for v in kap.values()) and len(kap) >= 6)
print('all checks passed:', ok, ' [%.0f s]' % (time.time() - t0))
sys.exit(0 if ok else 1)
