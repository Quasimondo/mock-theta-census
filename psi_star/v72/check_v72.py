"""Independent spot check of addendum v72 (Claude Opus, 1 Dec 2026). Own code from the text; nothing from cusp1.py or v55/v56.
Exact part: series in u = Q^(1/4) with rational coefficients (Lemma P36 (i), (ii); the series of M, X, Y, 2Psi1, 2Psi0, sigma^h).
Numeric part: Proposition L at three tau; Theorem 63 Remark 2 / table (h): W(-e^-eps) e^(-pi^2/(20 eps))/C on the radius.
Not checked: Observations S3 and E themselves (they need the kernel and state integrals of Theorem 37 below the axis)."""
from fractions import Fraction as Fr
from mpmath import mp, mpf, mpc, exp, pi, sqrt, fsum, log, quad, cosh, inf
NQ = 40                      # order in Q; series built from Q^(-shift) tau_n are exact only to Q^VQ
def _ok(n):                  # Q^(-shift) tau_m reaches Q^n only for terms whose source exponent n + shift stays <= NQ
    k = 0
    while (k + 1)*(k + 2) <= n: k += 1
    return n + (k + 1)*(k + 2) <= NQ
VQ = max(n for n in range(NQ) if all(_ok(j) for j in range(n + 1)))
L = 4*NQ + 1                 # length in u = Q^(1/4)
def z(): return [Fr(0)]*L
def mul(a, b):
    c = z()
    for i, x in enumerate(a):
        if x:
            for j in range(L - i): c[i + j] += x*b[j]
    return c
def add(*xs): return [sum(t) for t in zip(*xs)]
def sc(k, a): return [k*x for x in a]
def sh(a, k): return [Fr(0)]*k + a[:L - k] if k >= 0 else a[-k:] + [Fr(0)]*(-k)   # times u^k
def inv(a):
    b = z(); b[0] = 1/a[0]
    for n in range(1, L): b[n] = -sum(a[k]*b[n - k] for k in range(1, n + 1))/a[0]
    return b
def poch_inv(m):             # 1/(Q;Q)_m
    a = z(); a[0] = Fr(1)
    for j in range(1, m + 1):
        for k in range(4*j, L): a[k] += a[k - 4*j]
    return a
def mono(e4, c=1): a = z(); a[e4] = Fr(c); return a if e4 < L else z()
def H_parts(shift):          # sum_m i^m Q^{(m^2 + 2 shift m)/4}/(Q;Q)_m split into even (real) and odd (imag) parts
    ev, od = z(), z(); m = 0
    while m*m + 2*shift*m < L:
        t = sh(poch_inv(m), m*m + 2*shift*m)
        if m % 2 == 0: ev = add(ev, sc((-1)**(m//2), t))
        else: od = add(od, sc((-1)**((m - 1)//2), t))
        m += 1
    return ev, od
he, ho = H_parts(1)          # H_Q(+-i Q^(1/2)) = he +- i ho
hpe, hpo = H_parts(0)        # H_Q(+-i) = h'e +- i h'o
one = mono(0)
print('Lemma P36 (i): he h\'e + ho h\'o = 1 :', add(mul(he, hpe), mul(ho, hpo)) == one)
# tails tau_n = sum_{m>n} Q^{m(m+1)/2}/(Q;Q)_m
def tau(n):
    s = z(); m = n + 1
    while 2*m*(m + 1) < L: s = add(s, sh(poch_inv(m), 2*m*(m + 1))); m += 1
    return s
taus = [tau(n) for n in range(30)]
def negsh(a, e): return sh(a, -4*e)   # times Q^(-e); valid since tails start high enough
frs = sc(-1, add(*[sc((-1)**k, negsh(taus[2*k], k*(k + 1))) for k in range(14)]))
frk = add(*[sc((-1)**k, negsh(taus[2*k + 1], (k + 1)**2)) for k in range(14)])
frs1 = add(*[sc((-1)**k, negsh(taus[2*k + 1], (k + 1)*(k + 2))) for k in range(13)])
frk1 = sc(-1, add(*[sc((-1)**k, negsh(taus[2*k], (k + 1)**2)) for k in range(14)]))
mQ = z(); mQ[0] = Fr(1)
for j in range(1, NQ + 1):   # (-Q;Q)_inf
    for k in range(L - 1, 4*j - 1, -1): mQ[k] += mQ[k - 4*j]
eqv = lambda a, b: a[:4*VQ + 1] == b[:4*VQ + 1]
print(f'Lemma P36 (ii), to Q^{VQ}: s - s\' = h\'e - (-Q;Q)  :', eqv(add(frs, sc(-1, frs1)), add(hpe, sc(-1, mQ))))
print(f'Lemma P36 (ii), to Q^{VQ}: -k - k\' = Q^(-1/4) h\'o :', eqv(add(sc(-1, frk), sc(-1, frk1)), sh(hpo, -1)))
th4 = z(); n = 0
while 4*n*n < L: th4[4*n*n] += 1 if n == 0 else 2*(-1)**n; n += 1
lam = z()
for n in range(NQ):
    if 4*(n + 1)**2 >= L: break
    g = z(); g[0] = Fr(1); k = 0                           # 1/(1 - Q^(2n+1))
    while 4*(2*n + 1)*k < L: g[4*(2*n + 1)*k] = Fr(1); k += 1
    lam = add(lam, sc((-1)**n, sh(g, 4*(n + 1)**2)))
M = sc(-2, mul(lam, inv(th4)))
qs = lambda a, k: [a[4*i] for i in range(k)]
print('M (Q^0..Q^7):', [str(x) for x in qs(M, 8)], ' (claimed 0, -2, -6, -14, -28, -54, ...)')
X = add(frs, mul(mQ, M)); Y = add(sc(-1, frk), sc(Fr(1, 2), mQ))
print('X  :', [str(x) for x in qs(X, 8)], ' (claimed 0, -3, -9, -24, -53, -114, -228, -432)')
print('Y  :', [str(x) for x in qs(Y, 7)], ' (claimed 1/2, 1/2, -1/2, 0, -1, -3/2, -1)')
P1 = sc(2, add(mul(X, he), mul(Y, sh(ho, 1)))); P0 = sc(2, add(sc(-1, mul(X, sh(hpo, 3))), mul(Y, sh(hpe, 4))))
for nm, a in (('2Psi1', P1), ('2Psi0', P0)):
    off = [i for i in range(4*VQ + 1) if a[i] and i % 4]
    print(f'{nm}: only integer powers of Q to Q^{VQ}: {not off}; integer coefficients to Q^{VQ}: {all(x.denominator == 1 for x in a[:4*VQ + 1])}')
    print('   ', [int(x) for x in qs(a, 14)])
print('claimed 2Psi1: 0, -5, -16, -41, -82, -153, -260, -396, -550, -679, -654, -266, 878, 3488')
print('claimed 2Psi0: 0, 1, 6, 21, 64, 150, 326, 655, 1230, 2196, 3778')
# sigma^h = -1/4 psi(Q) [(-Q^(1/2);Q)^8 + (Q^(1/2);Q)^8]/(-Q;Q)^4
def prodp(sg):
    a = mono(0)
    for j in range(NQ + 1):
        e = 2 + 4*j
        if e >= L: break
        a = add(a, sc(sg, sh(a, e)))
    return a
def pw(a, n):
    r = mono(0)
    for _ in range(n): r = mul(r, a)
    return r
psiQ = z(); n = 0
while 2*n*(n + 1) < L: psiQ[2*n*(n + 1)] += 1; n += 1
sig = sc(Fr(-1, 4), mul(mul(psiQ, add(pw(prodp(1), 8), pw(prodp(-1), 8))), inv(pw(mQ, 4))))
print('sigma^h:', [str(x) for x in sig[:8]], ' (claimed -1/2 - 25/2 Q - ..., in powers of Q^(1/4))')
# ---------------- numerics ----------------
mp.dps = 30
I = mpc(0, 1)
def qp(a, q, tol=mpf(10)**-40):
    r = mpc(1); x = mpc(a)
    while abs(x) > tol: r *= 1 - x; x *= q
    return r
def frakm(q, N=20000):
    return (1 + 4*fsum(q**(n*(n + 1)//2)/(1 + q**n) for n in range(1, N) if abs(q)**(n*(n + 1)//2) > mpf(10)**-35))/(4*qp(-q, q)**2*qp(q, q))
def frakM(Xv, N=400):
    lamv = fsum((-1)**n*Xv**((n + 1)**2)/(1 - Xv**(2*n + 1)) for n in range(N) if abs(Xv)**((n + 1)**2) > mpf(10)**-35)
    t4 = 1 + 2*fsum((-1)**n*Xv**(n*n) for n in range(1, N) if abs(Xv)**(n*n) > mpf(10)**-35)
    return -2*lamv/t4
for t in (mpc(0.2, 0.9), mpc(-0.3, 0.6), mpc(0, 0.35)):
    q = exp(2*pi*I*t); Xv = exp(-pi*I/t)
    lhs = exp(-2*pi*I*t/8)*frakm(q) + (-I*t)**mpf(-0.5)*exp(pi*I/(4*t))*frakM(Xv)
    rhs = quad(lambda y: exp(pi*I*t*y*y)/cosh(pi*y), [-inf, -5, 0, 5, inf])/2
    print(f'Prop L at tau = {complex(t)}: |lhs - rhs| = {float(abs(lhs - rhs)):.1e}  (|rhs| = {float(abs(rhs)):.3f})')
mp.dps = 40
def s0(R):
    epsn = lambda n: (1, 1, -1, -1)[n % 4]
    Q2 = R*R; vals = []; m = 0; po = mpf(1)
    while True:
        m += 1; po *= 1 - Q2**m; v = R**(m*m)/po; vals.append(v)
        if abs(v) < mpf(10)**-45 and m > 10: break
    tails = [fsum(vals[k:]) for k in range(len(vals))]
    return -fsum(epsn(n)*R**(-n*(n + 1)//2)*tails[n] for n in range(len(tails)))
C = sqrt(2)*(sqrt(5) - 1)/2/mpf(5)**0.25
out = []
for e in ('0.4', '0.2', '0.1', '0.05', '0.025'):
    eps = mpf(e); R = -exp(-eps)
    Wv = s0(R) + qp(-R, R*R)*frakm(-R)
    out.append(log(Wv*exp(-pi**2/(20*eps))/C)/eps)
print('(h) log[W(-e^-eps) e^(-pi^2/(20 eps))/C]/eps at eps = 0.4 ... 0.025:', [round(complex(v).real, 4) for v in out],
      ' imag max', float(max(abs(complex(v).imag) for v in out)))
print('    claimed: -0.3297, -0.3389, -0.3443, -0.3472, -0.3487; Richardson limit from the last two:', round(float((2*out[4] - out[3]).real), 4))
