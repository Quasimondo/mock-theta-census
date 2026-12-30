# S17 fork L: Theorem 241 of v231 at m = 3 (own code from the printed statement), and the
# formal correspondence of g(y) with Garoufalidis-Zagier's D_zeta(x)^{-1/m}.
from mpmath import mp, mpf, mpc, exp, pi, sqrt, log, polylog, findroot, fabs
mp.dps = 40
def F(z, q, tol=mpf(10)**-35):
    s = mpc(0); term = mpc(1); n = 0; poch = mpc(1)
    while True:
        t = z**n * q**(n*(n+1)//2) * poch
        s += t
        n += 1; poch *= (1 + q**n)
        if n > 20 and abs(t) < tol: return s
def lead(m, h, a, t):
    zeta = exp(2j*pi*h/m); z = exp(2j*pi*a)
    N = round(m*a); alpha = m*a - N
    # w root of w^2+w = e^{-2 pi i alpha} with |w|<1
    c = exp(-2j*pi*alpha); r = [(-1+sqrt(1+4*c))/2, (-1-sqrt(1+4*c))/2]
    w = min(r, key=abs); X = -log(w); y = exp(-X/m)
    beta = (1+2*w)/(1+w)
    U = -X**2/2 + polylog(2, -exp(-X)) + pi**2/12
    V = 2j*pi*alpha*X + U
    A = 0; P = 1
    for rr in range(m):
        if rr > 0: P *= z*y*(1 + zeta**rr * y)
        A += zeta**(rr*(rr+1)//2) * P
    g = sqrt(y)
    for rho in range(1, m+1):
        g *= ((1 + zeta**rho*y)/(1 + zeta**rho))**(mpf(rho)/m - mpf(1)/2)
    L = sqrt(2*pi/(m*m*t*beta)) * exp(V/(m*m*t)) * g * A
    return L, V, alpha, y, zeta
for (m, h, a) in [(3, 1, mpf('0.02')), (3, 2, mpf('0.3')+mpf('0.01')), (3, 1, mpf('0.05'))]:
    print('m h a =', m, h, a)
    for t in [mpf('0.02'), mpf('0.01'), mpf('0.005')]:
        L, V, alpha, y, zeta = lead(m, h, a, t)
        q = zeta*exp(-t); f = F(exp(2j*pi*a), q)
        print('  alpha=%.4f t=%s ReV=%.6f |F|=%.4e |F/L-1|/t=%.4f' % (float(alpha), t, float(V.real), float(abs(f)), float(abs(f/L-1)/t)))
# formal correspondence: prod_{rho=1}^{m} (1+zeta^rho y)^{rho/m} = D_zeta(-y)^{1/m} * (1+y)
m, zeta, y = 3, exp(2j*pi/3), mpc('0.31','0.12')
lhs = 1
for rho in range(1, m+1): lhs *= (1+zeta**rho*y)**(mpf(rho)/m)
D = 1
for tt in range(1, m): D *= (1+zeta**tt*y)**tt
print('D-correspondence diff:', abs(lhs - D**(mpf(1)/m)*(1+y)))
