"""Independent check of addendum v171, Claude Opus 5.5, 7 Dec 2026. Own code from the text; nothing from d1151_class.py.
Written after docs/checking-pitfalls.md (cut-offs from the decay of the terms, precision from the size of the largest terms,
q^E at q = i e^{-t} as i^E e^{-tE} in mpmath, a control for each comparison).
  1. Lemma P165 (b): the maximum of H_N at u = v = log 2/N is pi^2/(6N^2) (N = 2, 4, 6, on a grid), Li2(1/2) = pi^2/12 - log^2 2/2;
     (a) at q = -e^{-t}: log|tau_mn| - H_2(mt, nt)/t within +-2(log(1/t) + 2) for all m, n with non-negligible terms.
  2. Corollary 38 (ii): Xi_{d,e}(-1) from the definition, = 1 - (eps_d + eps_e) r - eps_d eps_e r^2, and the ratios -1/2, 1/2, 0, -1/4, 1/4.
  3. Theorem 165 at q = -e^{-t}: the six functions from their double sums (ball arithmetic, one pass), F/E_2 at t = 0.01, 0.005,
     0.0025 against the table of §3 and, extrapolated, against 2^{-(d+e)/4} Xi_{d,e}(-1); Observation M47 (a): d1243/(t d1151).
  4. Theorem 165 at zeta = i (mpmath): d1151 and d1243 at t = 0.004, 0.002, 0.001, extrapolated, against 2^{-(d+e)/8} Xi_{d,e}(i);
     Remark 1 of §3: the four relations among the six constants at q = i.
  5. Observation M47 (b): the smallest moduli of the six constants over the primitive roots of order N <= 10, against the table of §4,
     and that Xi_{2,2}(-1) is the only zero for N <= 20.
"""
import json, math, cmath
import numpy as np
from flint import arb, ctx
from mpmath import mp, mpf, mpc, polylog, log as mlog, pi as mpi, exp as mexp
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
FUN = {1151: (0, 0), 1176: (0, 2), 1201: (0, 4), 1243: (2, 2), 1268: (2, 4), 1328: (4, 4)}
C = {x['id']: x for x in json.load(open('../../census2/cands2.json'))}
report('0. the six ids are (2, -1, 2; +, +; 1/(-q), 1/(-q)) with the listed (d, e)',
       all((C[i]['a'], C[i]['b'], C[i]['c'], C[i]['s1'], C[i]['s2'], C[i]['f1'], C[i]['f2'], C[i]['cp'], C[i]['d'], C[i]['e']) == (2, -1, 2, 1, 1, '1/(-q)', '1/(-q)', '', *de) for i, de in FUN.items()))
# 1.
mp.dps = 30
ok = abs(polylog(2, mpf(1)/2) - (mpi**2/12 - mlog(2)**2/2)) < 1e-25
for N in (2, 4, 6):
    g = lambda u: (mpi**2/6 - polylog(2, mexp(-N*u)))/N**2
    H = lambda u, v: -(u*u - u*v + v*v) + g(u) + g(v)
    u0 = mlog(2)/N
    grid = [u0*(1 + mpf(k)/40) for k in range(-20, 21)]
    mx = max(H(u, v) for u in grid for v in grid)
    ok &= abs(H(u0, u0) - mpi**2/(6*N*N)) < 1e-25 and mx <= H(u0, u0) + 1e-25
t = 0.01; ctx.prec = 300; q = -arb(-t).exp(); mqv = [arb(1)]
for j in range(1, 700): mqv.append(mqv[-1]*(1 + q**j))
worst = 0
g2 = lambda u: (math.pi**2/6 - float(polylog(2, math.exp(-2*u))))/4
for m in range(0, 400, 3):
    for n in range(0, 400, 3):
        Hv = -((m*t)**2 - m*t*n*t + (n*t)**2) + g2(m*t) + g2(n*t)
        if Hv < -0.5: continue
        lt = float(abs(q**(m*m - m*n + n*n)/(mqv[m]*mqv[n])).log())
        worst = max(worst, abs(lt - Hv/t)/math.log(1/t))
report(f'1. Lemma P165 (b): max H_N = pi^2/(6N^2) at u = v = log 2/N (N = 2, 4, 6); Li2(1/2); (a) at t = 0.01: |log|tau| - H/t| <= {worst:.2f} log(1/t) (v171: between -0.43 and 0.78)', ok and worst < 1.0)
# 2.
r = 1 + 2**0.5
def Xi(z, N, d, e):
    x = 2**(-1/N); s = 0
    den = [1]
    for c in range(1, N): den.append(den[-1]*(1 + z*x*z**(c - 1)))
    for c1 in range(N):
        for c2 in range(N):
            s += z**(c1*c1 - c1*c2 + c2*c2 + (d*c1 + e*c2)//2)*x**(c1 + c2)/(den[c1]*den[c2])
    return s
def const(z, N, d, e): return 2**(-(d + e)/(2*N))*Xi(z, N, d, e)
ok = True
for i, (d, e) in FUN.items():
    ed, ee = (-1)**(d//2), (-1)**(e//2)
    ok &= abs(Xi(-1, 2, d, e) - (1 - (ed + ee)*r - ed*ee*r*r)) < 1e-12
rat = [const(-1, 2, *FUN[i])/const(-1, 2, 0, 0) for i in (1176, 1201, 1243, 1268, 1328)]
ok &= all(abs(a - b) < 1e-12 for a, b in zip(rat, (-0.5, 0.5, 0, -0.25, 0.25)))
report(f'2. Corollary 38 (ii): Xi_(d,e)(-1) = 1 - (eps_d + eps_e) r - eps_d eps_e r^2; ratios to d1151: {[round(x.real, 12) for x in rat]}', ok)
# 3.
def six_at_minus(t):
    prec = 300 + int(3/t); ctx.prec = prec; q = -arb(-t).exp()
    lim = (0.7*prec + 60)/t                                   # stop where |q^E| e^{growth} is below 2^-prec: E > lim (form >= (m^2+n^2)/2)
    MX = int(math.sqrt(2*lim)) + 20
    mq = [arb(1)]
    for j in range(1, MX + 1): mq.append(mq[-1]*(1 + q**j))
    imq = [1/v for v in mq]
    qh = [q**k for k in range(0, 5)]                          # q^{(dm+en)/2} built from q^m, q^n powers below
    S = {i: arb(0) for i in FUN}; E2 = arb(0)
    qm = [arb(1)]
    for j in range(1, MX + 1): qm.append(qm[-1]*q)
    for m in range(MX):
        for n in range(MX):
            E = m*m - m*n + n*n
            if E > lim:
                if n > m: break
                continue
            tau = q**E*imq[m]*imq[n]
            if m % 2 == 0 and n % 2 == 0: E2 += tau
            for i, (d, e) in FUN.items():
                S[i] += tau*qm[d//2*m]*qm[e//2*n] if d//2*m <= MX and e//2*n <= MX else tau*q**((d*m + e*n)//2)
    return {i: S[i]/E2 for i in FUN}, S
tab = {1151: (-9.63618, -9.64653, -9.65170), 1176: (4.84230, 4.83536, 4.83189), 1201: (-4.86639, -4.84741, -4.83792),
       1243: (-0.02433, -0.01212, -0.00605), 1268: (2.44536, 2.42977, 2.42198), 1328: (-2.46969, -2.44188, -2.42803)}
res = {}; raw = {}
for t in (0.01, 0.005, 0.0025):
    res[t], raw[t] = six_at_minus(t)
ok = all(abs(float(res[t][i]) - tab[i][k]) < 1.5e-5 for i in FUN for k, t in enumerate((0.01, 0.005, 0.0025)))
worst = 0
for i, (d, e) in FUN.items():
    v = [float(res[t][i]) for t in (0.01, 0.005, 0.0025)]
    v1 = [2*v[1] - v[0], 2*v[2] - v[1]]; ex = (4*v1[1] - v1[0])/3
    worst = max(worst, abs(ex - const(-1, 2, d, e).real))
ctrl = abs(float(res[0.0025][1176]) - 2**(-1.0)*Xi(-1, 2, 0, 2).real) > 0.1          # control: the wrong power 2^{-(d+e)/2} must fail
print(f'    table: {ok}, control fails: {ctrl}')
report(f'3. Theorem 165 at q = -e^(-t): the table of §3 to the printed digits; extrapolated to 2^(-(d+e)/4) Xi(-1) within {worst:.1e}; control (a wrong power of 2) fails', ok and worst < 2e-5 and ctrl)
m47 = [float(raw[t][1243]/raw[t][1151])/t for t in (0.01, 0.005, 0.0025)]
report(f'   Observation M47 (a): d1243/(t d1151) = {[round(x, 4) for x in m47]} (v171: 0.2525, 0.2513, 0.2506)', all(abs(a - b) < 2e-4 for a, b in zip(m47, (0.2525, 0.2513, 0.2506))))
# 4.
mp.dps = 50
def at_i(t, d, e):
    qp = lambda k: (1, 1j, -1, -1j)[k % 4]*mexp(-mpf(t)*k)
    lim = 140/t; MX = int(math.sqrt(2*lim)) + 20
    mq = [mpc(1)]
    for j in range(1, MX + 1): mq.append(mq[-1]*(1 + qp(j)))
    imq = [1/v for v in mq]
    s = mpc(0); E2 = mpc(0)
    for m in range(MX):
        for n in range(MX):
            E = m*m - m*n + n*n
            if E > lim:
                if n > m: break
                continue
            tau = qp(E)*imq[m]*imq[n]
            if m % 4 == 0 and n % 4 == 0: E2 += tau
            s += tau*qp((d*m + e*n)//2)
    return complex(s/E2)
ok = True; out = []
for i in (1151, 1243):
    d, e = FUN[i]; v = [at_i(t, d, e) for t in (0.004, 0.002, 0.001)]
    v1 = [2*v[1] - v[0], 2*v[2] - v[1]]; ex = (4*v1[1] - v1[0])/3; cst = const(1j, 4, d, e)
    out.append((i, ex, cst)); ok &= abs(ex - cst)/abs(cst) < 1e-3
for i, a, b in out: print(f'    d{i} at i: extrapolated {a:.4f}, constant {b:.4f}')
K = {i: const(1j, 4, *FUN[i]) for i in FUN}
rel = [abs(2*K[1176] + K[1151] + (1 - 1j)*K[1243]), abs(1j*K[1201] - K[1176] - K[1243]), abs((1 + 1j)*K[1268] + 1j*K[1201]), abs((1 + 1j)*K[1328] + K[1243] + 2*K[1268])]
print('    the six constants at i:', [complex(round(K[i].real, 3), round(K[i].imag, 3)) for i in FUN])
report(f'4. Theorem 165 at zeta = i for d1151, d1243 (t = 0.004, 0.002, 0.001, two Richardson steps); Remark 1: the four relations at q = i hold to {max(rel):.0e}', ok and max(rel) < 1e-10)
# 5.
tab5 = {2: (9.66, 4.83, 4.83, 0, 2.41, 2.41), 4: (20.8, 20.8, 14.7, 14.7, 10.4, 10.4), 6: (32.1, 42.5, 42.5, 55.6, 42.5, 32.1),
        8: (43.4, 61.3, 40.7, 52.5, 22.0, 35.5), 10: (54.7, 69.8, 66.3, 99.2, 41.0, 32.2)}
ok = True; zeros = []
for N in range(2, 21, 2):
    mins = []
    for i in FUN:
        vals = [abs(const(cmath.exp(2j*math.pi*h/N), N, *FUN[i])) for h in range(1, N) if math.gcd(h, N) == 1]
        mins.append(min(vals)); zeros += [(i, N) for v in vals if v < 1e-9]
    if N in tab5: ok &= all(abs(a - b) <= 0.006*max(b, 1) for a, b in zip(mins, tab5[N]))
report(f'5. M47 (b): smallest moduli for N = 2..10 as in the table of §4; zeros for N <= 20: {zeros}', ok and zeros == [(1243, 2)])
print('ALL OK' if ok_all else 'SOME FAILED')
