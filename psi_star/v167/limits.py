"""Addendum v167: f0, f1 at q = -1 and the leading constants of the twelve census functions of the classes (1,1,2), (1,-1,2).
python3 limits.py     about 1 minute; python-flint, mpmath; reads ../../census2/cands2.json, writes nothing

q = -e^{-t}.  a_n = |q^{n^2}/(-q)_n|, x_n = e^{-nt}:  f0 = sum (-1)^n a_n,  f1 = sum a_n x_n.
h(u) = -u^2 + (pi^2/6 - Li2(e^{-2u}))/4,  maximum pi^2/60 at u* = (log phi)/2.
Part 1: Lemma P161 (the two-sided bound for a_n, the ratio of neighbours, the concentration).
Part 2: Theorem 159 (f0 < 0, the lower bound, f1/f0 -> -phi).
Part 3: Corollary 34 (the twelve limits F/f0).
"""
import json, math, os, sys, time
from flint import arb, ctx
import mpmath
t0 = time.time(); ok = True
def check(name, cond):
    global ok
    ok &= bool(cond); print('   %-86s %s' % (name, 'ok' if cond else 'FAILED'))
phi = (1 + 5**0.5)/2; us = math.log(phi)/2; xs = phi**-0.5; Rs = xs*xs/(1 - xs)
h = lambda u: -u*u + (math.pi**2/6 - float(mpmath.polylog(2, math.exp(-2*u))))/4 if u > 0 else 0.0
print('Constants: u* = %.6f, x* = e^{-u*} = %.6f, R* = x*^2/(1 - x*) = %.6f, x*(1 + R*)/(1 - R*) = %.6f, -phi = %.6f' % (us, xs, Rs, xs*(1 + Rs)/(1 - Rs), -phi))
check('h(u*) = pi^2/60 and h(u) <= pi^2/60 - (u - u*)^2 on a grid of 0 < u <= 3',
      abs(h(us) - math.pi**2/60) < 1e-12 and all(h(k/200) <= math.pi**2/60 - (k/200 - us)**2 + 1e-12 for k in range(1, 601)))
check('x*(1 + R*)/(1 - R*) = -phi', abs(xs*(1 + Rs)/(1 - Rs) + phi) < 1e-12)

def setup(t):
    ctx.prec = 600 + int(3/t); u = arb(-t).exp(); N = int((2*(90 + 1.0/t)/t)**0.5) + 20
    qp = lambda e: (u**e)*(-1 if e % 2 else 1)
    ip = [arb(1)]
    for k in range(1, N + 4): ip.append(ip[-1]/(1 + qp(k)))
    return u, N, qp, ip
print('Part 1. Lemma P161')
for t in (0.02, 0.01, 0.005, 0.0025):
    u, N, qp, ip = setup(t)
    la = [float((abs(qp(n*n)*ip[n])).log()) for n in range(N + 1)]            # log a_n
    lo = min(la[n] - h(n*t)/t - 0.5*math.log(t/(2*math.e)) for n in range(N + 1))
    hi = max(la[n] - h(n*t)/t - math.log(4/t) for n in range(N + 1))
    nmax = max(range(N + 1), key=lambda n: la[n])
    # ratio a_{2p+1}/a_{2p} = e^t y^2/(1 - y), y = e^{-(2p+1)t}
    rt = max(abs(math.exp(la[2*p + 1] - la[2*p]) - math.exp(t)*math.exp(-(2*p + 1)*t)**2/(1 - math.exp(-(2*p + 1)*t)))/math.exp(la[2*p + 1] - la[2*p]) for p in range(0, N//2 - 1))
    eps = 0.1; tot = sum(math.exp(l - la[nmax]) for l in la); out = sum(math.exp(la[n] - la[nmax]) for n in range(N + 1) if abs(n*t - us) > eps)
    print('   t = %-7g min log(a_n/lower bound) = %.3f, max log(a_n/upper bound) = %.3f, largest term at n t = %.4f, share of the terms with |nt - u*| > 0.1: %.1e' % (t, lo, hi, nmax*t, out/tot))
    check('t = %g: (t/2e)^(1/2) e^{h(nt)/t} <= a_n <= (4/t) e^{h(nt)/t} for all n; ratio formula; |n_max t - u*| <= 2t' % t, lo >= 0 and hi <= 0 and rt < 1e-9 and abs(nmax*t - us) <= 2*t)

print('Part 2 and 3. Theorem 159 and Corollary 34')
cands = {x['id']: x for x in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'census2', 'cands2.json')))}
B = {(1, 0): 259, (1, 2): 287, (1, 4): 316, (3, 0): 346, (3, 2): 376, (3, 4): 404}
A = {(1, 0): 61, (1, 2): 81, (1, 4): 101, (3, 0): 124, (3, 2): 147, (3, 4): 170}
for (d, e), i in B.items(): c = cands[i]; assert (c['a'], c['b'], c['c'], c['d'], c['e'], c['s1'], c['s2']) == (1, 1, 2, d, e, 1, 1)
for (d, e), i in A.items(): c = cands[i]; assert (c['a'], c['b'], c['c'], c['d'], c['e'], c['s1'], c['s2']) == (1, -1, 2, d, e, -1, 1)
limB = {(1, 0): 2*phi**2, (1, 2): -2, (1, 4): 2*phi, (3, 0): -2*phi**2, (3, 2): 2, (3, 4): -2*phi}
limA = {(1, 0): -2*phi, (1, 2): 2/phi, (1, 4): -2, (3, 0): 2*phi, (3, 2): -2/phi, (3, 4): 2}
def run(t):
    u, N, qp, ip = setup(t)
    qz = lambda e: qp(e) if e >= 0 else (-1 if e % 2 else 1)/(u**(-e))
    T = lambda n, e: qp(n*n + (e//2)*n)*ip[n]
    f0 = sum((T(n, 0) for n in range(N + 1)), arb(0)); f1 = sum((T(n, 2) for n in range(N + 1)), arb(0))
    sig = {}; pik = {}
    for k in range(1, N + 3):        # sigma_k = sum_m q^{m(m-1)/2 + km}/(-q)_m
        sig[k] = sum((qp(m*(m - 1)//2 + k*m)*ip[m] for m in range(N + 1)), arb(0))
    for k in range(2 - N, 3):        # pi_k = sum_m (-1)^m q^{m(m-1)/2 + km}/(-q)_m; the terms are largest near m = -k
        s = arb(0)
        for m in range(0, N - k + 2 if k < 0 else N + 1):
            if m <= N + 3: s += (-1)**m*qz(m*(m - 1)//2 + k*m)*ip[m]
        pik[k] = s
    res = {'f0': f0, 'rho': float(f1/f0), 'f1pos': bool(f1 > 0), 'f0neg': bool(f0 < 0),
           'low': float(abs(f0)*arb(-math.pi**2/60/t).exp())/t**0.5, 'up': float(abs(f0)*arb(-math.pi**2/60/t).exp())*t*t}
    for (d, e) in B:
        r = (d + 1)//2; res[('B', d, e)] = float(sum((T(n, e)*sig[r + n] for n in range(N + 1)), arb(0))/f0)
    for (d, e) in A:
        k0 = (d + 1)//2; res[('A', d, e)] = float(sum((T(n, e)*pik[k0 - n] for n in range(N - 2)), arb(0))/f0)
    return res
ts = (0.01, 0.005, 0.0025); data = {}
for t in ts:
    data[t] = run(t); print('   t = %g done [%.0f s]' % (t, time.time() - t0), flush=True)
print('   t        f1/f0       |f0| e^{-pi^2/(60t)} t^{-1/2}    |f0| e^{-pi^2/(60t)} t^2')
for t in ts: print('   %-8g %-11.6f %-32.4f %.3e' % (t, data[t]['rho'], data[t]['low'], data[t]['up']))
ex = 2*data[ts[-1]]['rho'] - data[ts[-2]]['rho']
print('   f1/f0 extrapolated linearly: %.5f; -phi = %.5f' % (ex, -phi))
check('f0 < 0 and f1 > 0 at all t; f1/f0 -> -phi (extrapolated within 2e-4)', all(data[t]['f0neg'] and data[t]['f1pos'] for t in ts) and abs(ex + phi) < 2e-4)
check('|f0| >= t^(1/2) e^{pi^2/(60t)} and |f0| <= (13/t^2) e^{pi^2/(60t)}', all(data[t]['low'] >= 1 and data[t]['up'] <= 13 for t in ts))
print('   F/f0 at t = 0.01, 0.005, 0.0025, extrapolated (two Richardson steps), and the limit of Corollary 34')
for cls, ids, lim in (('B', B, limB), ('A', A, limA)):
    for (d, e), i in ids.items():
        v = [data[t][(cls, d, e)] for t in ts]; ex = (4*(2*v[2] - v[1]) - (2*v[1] - v[0]))/3
        print('      d%-4d = F_%s(%d,%d): %10.5f %10.5f %10.5f   extrapolated %9.5f   limit %9.5f' % (i, cls, d, e, v[0], v[1], v[2], ex, lim[(d, e)]))
        check('      d%d: extrapolated value within 1e-3 of the limit' % i, abs(ex - lim[(d, e)]) < 1e-3)
print('all checks passed:', ok, ' [%.0f s]' % (time.time() - t0))
sys.exit(0 if ok else 1)
