"""Theorem 154 near q = -1: the two terms of F_B(1, 0) = (q; q^2)_inf sigma - 2 Rem separately (addendum v164).
python3 minus1.py      a minute; python-flint (real ball arithmetic)

q = -exp(-t).  F_B(1, 0) = sum q^{(m^2+2mn+2n^2+m)/2}/((-q)_m (-q)_n),  Rem = sum_{n>=1} (-1)^n q^{n^2} Q_n/(q^2; q^2)_n.
"""
import math, time
from flint import arb, ctx
t0 = time.time()
def run(t, prec=600):
    ctx.prec = prec
    q = -(arb(-t).exp()); u = -q
    N = int((2*(70 + 1.0/t)/t)**0.5) + 10
    qp = [arb(1)]
    for k in range(1, 4*N + 2): qp.append(qp[-1]*q)
    ipoch = [arb(1)]                                   # 1/(-q)_k
    for k in range(1, N + 1): ipoch.append(ipoch[-1]/(1 + qp[k]))
    # F_B(1, 0): exponent (m^2 + 2mn + 2n^2 + m)/2 = m(m+1)/2 + mn + n^2
    lq = None
    def qpow(e):                                       # q^e for a large integer e
        return (u**e) * (-1 if e % 2 else 1)
    F = arb(0)
    for n in range(N + 1):
        inner = arb(0)
        for m in range(N + 1):
            inner += qpow(m*(m + 1)//2 + m*n)*ipoch[m]
        F += qpow(n*n)*ipoch[n]*inner
    # sigma by the formula of Andrews, Dyson and Hickerson, and the product (q; q^2)_inf
    sig = arb(1); qn = arb(1); n = 0
    while True:
        term = qp[1]**(n + 1)*qn*(-1 if n % 2 else 1)
        sig += term
        n += 1; qn *= (1 - qpow(n))
        if n > 80/t: break
    prod = arb(1); j = 0
    while (2*j + 1)*t < 150:
        prod *= (1 - qpow(2*j + 1)); j += 1
    # Rem directly
    Q = arb(0); qk = arb(1); rem = arb(0); p2 = arb(1)
    for n in range(0, N + 1):
        if n >= 1:
            p2 *= (1 - qpow(2*n))                      # (q^2; q^2)_n
            rem += (-1 if n % 2 else 1)*qpow(n*n)*Q/p2
        Q += (-1 if n % 2 else 1)*qk                   # Q_{n+1} = Q_n + (-1)^n (q)_n
        qk *= (1 - qpow(n + 1))
    f0 = arb(0)                                         # the fifth-order f0 = sum q^{n^2}/(-q)_n
    for n in range(N + 1): f0 += qpow(n*n)*ipoch[n]
    return F, sig, prod, rem, f0
print('  t      F_B(1,0)          sigma       (q;q^2)_inf      2 Rem          F - (prod sigma - 2 Rem)   t log|F|   t log|prod sigma|   F/(prod sigma)')
rows = []
for t in (0.4, 0.2, 0.1, 0.07, 0.05, 0.035, 0.025, 0.0175, 0.0125, 0.009, 0.0065, 0.0045, 0.003):
    F, sig, prod, rem, f0 = run(t, 600 + int(3/t))
    st = prod*sig
    d = F - (st - 2*rem)
    rows.append((t, float(F), float(sig), float(prod), float(2*rem), float(f0)))
    print('  %-6g %-17.8g %-11.6f %-16.8g %-14.8g %-26.2e %-10.5f %-19.5f %.3e' % (t, float(F), float(sig), float(prod), float(2*rem), float(abs(d)), t*math.log(abs(float(F))), t*math.log(abs(float(st))), float(F/st)))
print('  pi^2/24 = %.5f   pi^2/60 = %.5f   pi^2/15 = %.5f' % (math.pi**2/24, math.pi**2/60, math.pi**2/15))
# the exponent of F: differences of log|F| in 1/t
for (t1, F1, *_), (t2, F2, *_) in zip(rows, rows[1:]):
    print('  slope of log|F| against 1/t between t = %g and %g: %.5f' % (t1, t2, (math.log(abs(F2)) - math.log(abs(F1)))/(1/t2 - 1/t1)))
# three-parameter fit log|F| = c/t + b log t + a from the last three values
import numpy as np
A = np.array([[1/r[0], math.log(r[0]), 1.0] for r in rows[-3:]]); y = np.array([math.log(abs(r[1])) for r in rows[-3:]])
c, b_, a_ = np.linalg.solve(A, y)
print('  fit of log|F| by c/t + b log t + a from the last three t: c = %.5f (pi^2/60 = %.5f), b = %.3f' % (c, math.pi**2/60, b_))
A = np.array([[1/r[0], math.log(r[0]), 1.0] for r in rows[-3:]]); y = np.array([math.log(abs(r[3]*r[2])) for r in rows[-3:]])
c2, b2, a2 = np.linalg.solve(A, y)
print('  the same for (q;q^2)_inf sigma: c = %.5f (pi^2/24 = %.5f), b = %.3f;  sigma(-1) = -2, last value %.5f' % (c2, math.pi**2/24, b2, rows[-1][2]))
print('  F_B(1,0)/f0 (f0 the fifth-order function) at the same t:', ' '.join('%.5f' % (r[1]/r[5]) for r in rows))
rat = [(r[0], r[1]/r[5]) for r in rows]
(t1, r1), (t2, r2), (t3, r3) = rat[-3:]
lin = r3 - (r3 - r2)*t3/(t3 - t2)
quad = np.polyfit([t1, t2, t3], [r1, r2, r3], 2)[-1]
print('  the ratio extrapolated to t = 0: linear in t (last two) %.4f, quadratic (last three) %.4f;  3 + sqrt 5 = %.4f' % (lin, quad, 3 + 5**0.5))
ok = abs(quad - (3 + 5**0.5)) < 5e-3
A = np.array([[1/r[0], math.log(r[0]), 1.0] for r in rows[-3:]]); y = np.array([math.log(abs(r[5])) for r in rows[-3:]])
c3, b3, a3 = np.linalg.solve(A, y)
print('  fit for f0: c = %.5f, b = %.3f' % (c3, b3))
print('  signs of F:', ''.join('+' if r[1] > 0 else '-' for r in rows))
ok &= abs(c - math.pi**2/60) < 1e-3 and abs(c2 - math.pi**2/24) < 1e-3 and abs(c3 - math.pi**2/60) < 1e-4 and all(abs(r[1]/(r[3]*r[2])) < 1 for r in rows[2:])
print('all checks passed:', ok, ' [%.0f s]' % (time.time() - t0))
