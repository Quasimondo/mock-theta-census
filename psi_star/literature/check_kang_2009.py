# Kang, Mock Jacobi forms in basic hypergeometric series (arXiv:0806.1878v2; Compos. Math. 145 (2009) 553-565).
# Checks (1.1) vs (2.1), (3.3), (3.4), (1.3), (1.6), (1.7), (3.7), (1.8), and Jang-Lobrich's quotation (1) of (1.8).
from mpmath import mp, mpc, exp, pi, sqrt, mpf
mp.dps = 30; N = 80; I = mpc(0, 1)
tau = mpc(0.13, 0.42); q = exp(2*pi*I*tau)
def e(x): return exp(2*pi*I*x)
def qp(t, a): return exp(2*pi*I*tau*a)          # q^a := e(a tau)
def poch(a, Q, n):
    p = 1
    for k in range(n): p *= 1 - a*Q**k
    return p
def theta11(z, t):   # (1.1)
    Q = exp(2*pi*I*t)
    return sum((-1)**n*exp(pi*I*(2*n+1)*z)*exp(2*pi*I*t*(mpf(n*(n+1))/2+mpf(1)/8)) for n in range(-N, N))
def theta21(z, t):   # (2.1) product as printed
    Q = exp(2*pi*I*t); x = exp(2*pi*I*z)
    p = exp(2*pi*I*t/8)*exp(-pi*I*z)
    for n in range(1, 200): p *= (1-Q**n)*(1-x*Q**(n-1))*(1-Q**n/x)
    return p
def eta(t):
    Q = exp(2*pi*I*t); return exp(2*pi*I*t/24)*poch(Q, Q, 300)
def mu(u, v, t):     # (1.2)
    Q = exp(2*pi*I*t); a = e(u); b = e(v)
    return exp(pi*I*u)/theta11(v, t)*sum((-b)**n*Q**(n*(n+1)//2)/(1-a*Q**n) for n in range(-N, N))
def g2(w): return sum(poch(-q, q, n)*q**(n*(n+1)//2)/(poch(w, q, n+1)*poch(q/w, q, n+1)) for n in range(N))
def g3(w): return sum(q**(n*(n+1))/(poch(w, q, n+1)*poch(q/w, q, n+1)) for n in range(N))
def R(w): return sum(q**(n*n)/(poch(w*q, q, n)*poch(q/w, q, n)) for n in range(N))
qinf = poch(q, q, 300)
res = []
def rep(name, L, Rr): err = abs(L-Rr)/max(1, abs(L)); res.append((name, err)); print("%-48s rel err %.1e" % (name, err))
z = mpc(0.21, 0.07)
rep("(1.1) vs (2.1) as printed", theta11(z, tau), theta21(z, tau))
rep("(1.1) vs -(2.1)", theta11(z, tau), -theta21(z, tau))
al = mpc(0.17, 0.05); w = e(al)
rep("(3.3)", g2(w), poch(-q, q, 300)/qinf*sum((-1)**n*q**(n*(n+1))/(1-w*q**n) for n in range(-N, N)))
rep("(3.4)", g3(w), 1/qinf*sum((-1)**n*q**(3*n*(n+1)//2)/(1-w*q**n) for n in range(-N, N)))
rep("(1.3)", qp(tau, -mpf(1)/24)*R(w)/(exp(-pi*I*al)-exp(pi*I*al)),
    eta(3*tau)**3/(eta(tau)*theta11(3*al, 3*tau)) - qp(tau, -mpf(1)/6)*e(-al)*mu(3*al, -tau, 3*tau) + qp(tau, -mpf(1)/6)*e(al)*mu(3*al, tau, 3*tau))
rep("(1.6)", w*g2(w), eta(2*tau)**4/(eta(tau)**2*theta11(2*al, 2*tau)) + w*qp(tau, -mpf(1)/4)*mu(2*al, tau, 2*tau))
rep("(1.7)", w*(g2(w)+g2(-w)), 2*eta(2*tau)**4/(eta(tau)**2*theta11(2*al, 2*tau)))
rep("(3.7)", qp(tau, -mpf(1)/24)*exp(3*pi*I*al)*g3(w),
    eta(3*tau)**3/(eta(tau)*theta11(3*al, 3*tau)) + qp(tau, -mpf(1)/6)*e(al)*mu(3*al, tau, 3*tau) + qp(tau, -mpf(2)/3)*e(2*al)*mu(3*al, 2*tau, 3*tau))
z3 = e(mpf(1)/3); S = g3(w)+g3(z3*w)+g3(z3**2*w)
rep("(1.8) with w^{3/2} = e^{3 pi i alpha}", exp(3*pi*I*al)*qp(tau, -mpf(1)/24)*S, 3*eta(3*tau)**3/(eta(tau)*theta11(3*al, 3*tau)))
def j(x, Q): return poch(x, Q, 300)*poch(Q/x, Q, 300)*poch(Q, Q, 300)
rep("Jang-Lobrich (1): S = 3i(q^3)^3/((q) j(x^3,q^3))", S, 3*I*poch(q**3, q**3, 300)**3/(qinf*j(w**3, q**3)))
rep("variant: S = -3(q^3)^3/((q) j(x^3,q^3))", S, -3*poch(q**3, q**3, 300)**3/(qinf*j(w**3, q**3)))
rep("variant: S = +3(q^3)^3/((q) j(x^3,q^3))", S, 3*poch(q**3, q**3, 300)**3/(qinf*j(w**3, q**3)))
# --- which theta normalisation makes the paper consistent ---
def thetaZ(z, t):    # Zwegers' theta: sum over nu in 1/2+Z of e^{pi i nu^2 t + 2 pi i nu (z+1/2)}
    return sum(exp(pi*I*(n+mpf(1)/2)**2*t + 2*pi*I*(n+mpf(1)/2)*(z+mpf(1)/2)) for n in range(-N, N))
rep("(1.1) = -i * Zwegers' theta (sentence on p. 5)", theta11(z, tau), -I*thetaZ(z, tau))
rep("(2.1) product = +i * Zwegers' theta", theta21(z, tau), I*thetaZ(z, tau))
def mu_with(th):
    def m(u, v, t):
        Q = exp(2*pi*I*t); a = e(u); b = e(v)
        return exp(pi*I*u)/th(v, t)*sum((-b)**n*Q**(n*(n+1)//2)/(1-a*Q**n) for n in range(-N, N))
    return m
u, v = mpc(0.23, 0.11), mpc(-0.31, 0.05)
for name, th in [("(1.1)", theta11), ("(2.1)", theta21)]:
    m = mu_with(th)
    rep("(2.2) second equality, theta = " + name, -m(u, v, tau), e(-(u-v))*exp(-pi*I*tau)*m(u+tau, v, tau) + exp(-pi*I*(u-v)-pi*I*tau/4))
    rep("(3.7), theta = " + name, qp(tau, -mpf(1)/24)*exp(3*pi*I*al)*g3(w),
        eta(3*tau)**3/(eta(tau)*th(3*al, 3*tau)) + qp(tau, -mpf(1)/6)*e(al)*m(3*al, tau, 3*tau) + qp(tau, -mpf(2)/3)*e(2*al)*m(3*al, 2*tau, 3*tau))
    rep("(1.8), theta = " + name, exp(3*pi*I*al)*qp(tau, -mpf(1)/24)*S, 3*eta(3*tau)**3/(eta(tau)*th(3*al, 3*tau)))
    rep("(1.6), theta = " + name, w*g2(w), eta(2*tau)**4/(eta(tau)**2*th(2*al, 2*tau)) + w*qp(tau, -mpf(1)/4)*m(2*al, tau, 2*tau))
    rep("(1.3), theta = " + name, qp(tau, -mpf(1)/24)*R(w)/(exp(-pi*I*al)-exp(pi*I*al)),
        eta(3*tau)**3/(eta(tau)*th(3*al, 3*tau)) - qp(tau, -mpf(1)/6)*e(-al)*m(3*al, -tau, 3*tau) + qp(tau, -mpf(1)/6)*e(al)*m(3*al, tau, 3*tau))
    rep("(1.7), theta = " + name, w*(g2(w)+g2(-w)), 2*eta(2*tau)**4/(eta(tau)**2*th(2*al, 2*tau)))
