from mpmath import mp, mpf, mpc, exp, pi, sqrt, quad, qp, cosh, linspace
mp.dps = 22
eps = [1, 1, -1, -1]; epp = [1, -1, -1, 1]; J = 45
jj = lambda z, q: qp(z, q)*qp(q/z, q)*qp(q, q)
def m(x, q, z, Rr=45): return -z/jj(z, q)*sum((-1)**r*q**(r*(r+1)//2)*z**r/(1 - x*z*q**r) for r in range(-Rr, Rr+1))
fm = lambda q: m(1, q, -1)
Pi = lambda t: qp(-t, t*t)
phi = lambda t: sum(t**(n*n) for n in range(-60, 61))
th = lambda j, t: sum(t**(-n*n) for n in range(-j, j+1))
Sth = lambda t: sum((-1)**k*t**(2*k*k+3*k+1)*th(k, t)/(qp(t*t, t*t, k)*(1+t**(2*k+1))) for k in range(J))
Delta = lambda t: Sth(t)/(Pi(t)*qp(t*t, t*t))
tails = lambda sg, t: -sum(sg[n % 4]*t**(-n*(n+1)//2)*sum(t**(mm*mm)/qp(t*t, t*t, mm) for mm in range(n+1, J)) for n in range(34))
s0 = lambda t: tails(eps, t); ft = lambda t: tails(epp, t)
W = lambda t: s0(t) + Pi(t)*fm(-t)
def S4(sg, k, t): return sum(sg[mm % 4]*t**(mm*(mm+k)//2)/qp(t*t, t*t, mm) for mm in range(J))
A1f = lambda t: S4(eps, 1, t); B1f = lambda t: S4(epp, 1, t)
A0f = lambda t: sum(epp[mm % 4]*t**(mm*(mm-1)//2)/qp(t*t, t*t, mm) for mm in range(J))
B0f = lambda t: sum(eps[mm % 4]*t**(mm*(mm-1)//2)/qp(t*t, t*t, mm) for mm in range(J))
Vp = lambda t: [A1f(t), t*A0f(t)]; Vm = lambda t: [B1f(t), -t*B0f(t)]
Gv = lambda t: [ft(t)*Vm(t)[i]/2 + W(t)*Vp(t)[i]/2 for i in range(2)]
def below(tau):
    b = sqrt(tau); R = exp(-1j*pi*tau); P = exp(1j*pi/tau); sig = -1j/(2*tau)
    phis = lambda s: qp(-R*exp(2*pi*tau*s), R*R)/qp(-P*exp(2*pi*s), P*P)
    T = 7/sqrt(sig.real); pts = linspace(-T, T, 57)
    Iint = lambda a: b*sig*quad(lambda x: exp(-1j*pi*tau*(x*sig)**2 + 2*pi*a*(x*sig))*phis(x*sig), pts)
    def Jint(a1, eta=mpf('-0.25')):
        def f(x):
            s = x*sig + 1j*eta
            return exp(-1j*pi*tau*s*s + 2*pi*a1*s)*phis(s)/(1 - exp(2*pi*s))
        return b*sig*quad(f, pts)
    nu = (1j/b)*exp(2j*pi*tau/48)*exp(1j*pi/(24*tau)); a1 = (1+tau)/2
    N = [nu*Jint(a1), nu*Jint(a1+tau)]
    M = [[nu*Iint(a1-1), -nu*Iint(a1)/P], [nu*Iint(a1+tau-1), -nu*Iint(a1+tau)/P]]
    return N, M
for tau in (mpc('0.3', '-0.9'), mpc('-0.4', '-0.7')):
    u = -tau; R = exp(-1j*pi*tau); P = exp(1j*pi/tau); c = exp(1j*pi/4)/sqrt(tau)
    Rp = lambda a: exp(-1j*pi*a*tau); Pp = lambda a: exp(1j*pi*a/tau)
    q = R*R
    h = lambda w: quad(lambda s: exp(1j*pi*u*s*s - 2*pi*w*s)/cosh(pi*s), linspace(-14, 14, 57))
    isq = -1j*c   # (-iu)^{-1/2}
    w = mpc('0.23', '0.31')
    print('tau', tau)
    print(' P20 (a),(b):', mp.nstr(abs(h(w)+h(w+1) - 2*isq*exp(1j*pi*(w+0.5)**2/u)), 3), mp.nstr(abs(h(w) + exp(-2j*pi*w - 1j*pi*u)*h(w+u) - 2*exp(-1j*pi*w - 1j*pi*u/4)), 3))
    Af = lambda w: exp(1j*pi*w)*sum(R**(n*(n+1))/(1 - exp(2j*pi*w)*R**(2*n)) for n in range(-40, 41))
    Bf = lambda w: exp(1j*pi*w/u)*sum((-1)**n*P**(n*n)/(1 - exp(2j*pi*w/u)*P**(2*n)) for n in range(-40, 41))
    Th0 = jj(-1, q); Th1 = jj(P, P*P)
    print(' theta:', mp.nstr(abs(Th0 - 2*qp(-q, q)**2*qp(q, q)) + abs(Th1 - qp(P, P*P)**2*qp(P*P, P*P)) + abs(Th1 - Rp(mpf(1)/4)*Th0/isq), 3))
    e = abs(Af(w+1)+Af(w)) + abs(Af(w+u) - R*exp(1j*pi*w)*Th0 - R*exp(2j*pi*w)*Af(w)) + abs(Bf(w+u)+Bf(w)) + abs(Bf(w+1) - exp(-1j*pi*w/u)*Th1 + exp(-2j*pi*w/u)*Bf(w))
    print(' P21:', mp.nstr(e, 3))
    F = lambda w: -2j*Rp(-mpf(1)/4)*Af(w)/Th0 + 2*Pp(mpf(1)/4)*isq*exp(1j*pi*(w-0.5)**2/u)*Bf(w)/Th1
    print(' Prop M:', mp.nstr(abs(h(w-0.5) - F(w)), 3))
    Pq = lambda ze, qq: -sum(ze*qq**k/(1-ze*qq**k)**2 for k in range(0, 80)) - sum((qq**k/ze)/(1-qq**k/ze)**2 for k in range(1, 80))
    ze = mpc('0.6', '-0.5'); q2 = P*P
    print(' P22:', mp.nstr(abs(m(1, q2, ze) - fm(q2) - (Pq(ze, q2) - Pq(-1, q2))/qp(q2, q2)**3), 3), mp.nstr(abs(m(1, q2, P) - fm(q2) + phi(P)**4/(4*qp(q2, q2)**3)), 3))
    muh = quad(lambda s: exp(-1j*pi*tau*s*s)/cosh(pi*s), linspace(0, 14, 29))
    f1 = Rp(-mpf(1)/4)*fm(R*R) - 1j*c*Pp(-mpf(1)/4)*m(1, P*P, P)
    f3 = Rp(-mpf(1)/4)*fm(R*R) - 1j*c*Pp(-mpf(1)/4)*fm(P*P) - Rp(-mpf(1)/4)*phi(R)**4/(4*qp(R*R, R*R)**3)
    print(' Thm 49:', mp.nstr(abs(muh - f1), 3), mp.nstr(abs(muh - f3), 3), ' mu(1/2) = h(0)/2:', mp.nstr(abs(muh - h(0)/2), 3))
    Om = lambda t: 2*fm(t*t)/Pi(t)**2 - Pi(t)**6*qp(t*t, t*t)/4
    f2R = Rp(-mpf(1)/12)*Pi(R)**2
    rho_m = c*Rp(mpf(1)/6)*Pp(-mpf(1)/6); rho_p = 1j*rho_m
    print(' Cor:', mp.nstr(abs(Rp(mpf(1)/6)/f2R*muh - Om(R)/2 + rho_p*Om(P)/2), 3), ' W = Delta + Omega\':', mp.nstr(abs(W(R) - Delta(R) - Om(R)), 3))
    N, M = below(tau)
    vp, vmm = Vp(R), Vm(R); det = vp[0]*vmm[1]-vp[1]*vmm[0]
    npl = (N[0]*vmm[1]-N[1]*vmm[0])/det
    GR, GP = Gv(R), Gv(P)
    MG = [M[0][0]*GP[0]+M[0][1]*GP[1], M[1][0]*GP[0]+M[1][1]*GP[1]]
    print(' Thm 50: n+ :', mp.nstr(abs(npl - (W(R) - rho_p*W(P))/2), 3), '  N = G(R) - M G(P):', mp.nstr(max(abs(N[i] - GR[i] + MG[i]) for i in range(2)), 3))
    print('   W(R) =', mp.nstr(W(R), 10))
