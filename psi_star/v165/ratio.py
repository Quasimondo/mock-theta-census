"""d259 against the fifth-order f0, f1 near q = -1 (addendum v165, Observation M43).  python3 ratio.py   10 seconds; python-flint

q = -exp(-t).  X = d259 = sum q^{(m^2+2mn+2n^2+m)/2}/((-q)_m (-q)_n),  f0 = sum q^{n^2}/(-q)_n,  f1 = sum q^{n^2+n}/(-q)_n.
"""
import math, time
from flint import arb, ctx
t0 = time.time()
def run(t):
    ctx.prec = 700 + int(3/t)
    u = arb(-t).exp()
    N = int((2*(70 + 1.0/t)/t)**0.5) + 10
    qpow = lambda e: (u**e)*(-1 if e % 2 else 1)
    ip = [arb(1)]
    for k in range(1, N + 1): ip.append(ip[-1]/(1 + qpow(k)))
    X = arb(0)
    for n in range(N + 1):
        inner = arb(0)
        for m in range(N + 1): inner += qpow(m*(m + 1)//2 + m*n)*ip[m]
        X += qpow(n*n)*ip[n]*inner
    f0 = sum((qpow(n*n)*ip[n] for n in range(N + 1)), arb(0)); f1 = sum((qpow(n*n + n)*ip[n] for n in range(N + 1)), arb(0))
    return float(X), float(f0), float(f1)
phi = (1 + 5**0.5)/2; rows = []
print('  t        X/f0      f1/f0      (X - 2 f0 + 2 f1)/f0    the same divided by t')
for t in (0.05, 0.025, 0.0125, 0.0065, 0.004, 0.0025):
    X, f0, f1 = run(t); d = (X - 2*f0 + 2*f1)/f0; rows.append((t, X/f0, f1/f0, d))
    print('  %-8g %-9.5f %-10.5f %-23.5f %.3f' % (t, X/f0, f1/f0, d, d/t))
print('  -phi = %.5f,  2 + 2 phi = 3 + sqrt 5 = %.5f' % (-phi, 2 + 2*phi))
ok = abs(rows[-1][2] + phi) < 2e-3 and abs(rows[-1][3]) < 0.05 and all(abs(a[3]) > abs(b[3]) for a, b in zip(rows, rows[1:]))
print('all checks passed:', ok, ' [%.0f s]' % (time.time() - t0))
