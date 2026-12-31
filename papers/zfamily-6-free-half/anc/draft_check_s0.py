from mpmath import mp, mpf, mpc, qp
mp.dps = 30
eps = [1, 1, -1, -1]; epp = [1, -1, -1, 1]; J = 60
jj = lambda z, q: qp(z, q)*qp(q/z, q)*qp(q, q)
def m(x, q, z, Rr=60): return -z/jj(z, q)*sum((-1)**r*q**(r*(r+1)//2)*z**r/(1 - x*z*q**r) for r in range(-Rr, Rr+1))
fm = lambda q: m(1, q, -1)
fm_l = lambda q: (1 + 4*sum(q**(n*(n+1)//2)/(1+q**n) for n in range(1, 80)))/(4*qp(-q, q)**2*qp(q, q))
Pi = lambda t: qp(-t, t*t)
th = lambda j, t: sum(t**(-n*n) for n in range(-j, j+1))
Sth = lambda t: sum((-1)**k*t**(2*k*k+3*k+1)*th(k, t)/(qp(t*t, t*t, k)*(1+t**(2*k+1))) for k in range(J))
Delta = lambda t: Sth(t)/(Pi(t)*qp(t*t, t*t))
s0 = lambda t: -sum(eps[n % 4]*t**(-n*(n+1)//2)*sum(t**(mm*mm)/qp(t*t, t*t, mm) for mm in range(n+1, J)) for n in range(36))
for t in (mpc('0.3', '0.2'), mpc('-0.25', '0.4')):
    w = -t; Q = t*t
    print('m Lambert:', mp.nstr(abs(fm(w) - fm_l(w)), 3), ' Thm 47:', mp.nstr(abs(s0(t) - Delta(t) + Pi(t)*fm(-t) - 2*fm(t*t)/Pi(t)**2 + Pi(t)**6*qp(Q, Q)/4), 3))
    # P17
    sig = lambda M: sum((-1)**n*w**(-n*(n+1)//2) for n in range(M))
    z = mpc('0.7', '0.4')
    e = max(abs(m(w**M, w, z) - (-1)**M*w**(M*(M-1)//2)*(m(1, w, z) - sig(M))) for M in range(5))
    thw = lambda j: sum((-1)**n*w**(-n*n) for n in range(-j, j+1))
    e2 = abs(m(w, Q, -1) - mpf(1)/2) + max(abs(thw(j) - 2*(-1)**j*w**(-j*j)*m(w**(2*j+1), Q, -1)) for j in range(4))
    print('P17:', mp.nstr(e, 3), mp.nstr(e2, 3))
    cA = lambda ze: sum((-1)**r*Q**(r*(r+1)//2)*ze**r/((1 - ze*Q**r)*qp(ze*w*Q**r, Q)) for r in range(-40, 41))
    a = lambda ze: -ze*cA(ze)/jj(ze, Q)
    e1, e2_ = qp(w, w), qp(Q, Q)
    print('P18 periodic:', mp.nstr(abs(a(Q*z) - a(z)), 3), ' P19 value:', mp.nstr(abs(a(-1/w) - a(-1) + e1**7/(4*e2_**6)), 3))
    print('Step A:', mp.nstr(abs(s0(t) + Pi(t)*m(1, w, z) - (a(z) + a(z/w))/Pi(t)), 3), ' Step B:', mp.nstr(abs(Delta(t) + 2*m(1, Q, -1)/Pi(t)**2 - 2*a(-1)/Pi(t)), 3))
print('s0 at 0.1:', mp.nstr(s0(mpf('0.1')), 15))
