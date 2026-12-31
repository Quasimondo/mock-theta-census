# Draft check for stage 3 (Sections 6 and 7) of z-family Part VI. Run without arguments.
# Sections: definitions (as in draft_check_mordell.py), then Section 6, then Section 7.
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
from mpmath import log
Theta = lambda q: jj(-1, q)
print('== Section 6 ==')
for tau in (mpc('0.3', '-0.9'), mpc('-0.4', '-0.7')):
    u = -tau
    R = exp(1j*pi*u); P = exp(-1j*pi/u)
    Rp = lambda a: exp(1j*pi*a*u); Pp = lambda a: exp(-1j*pi*a/u)
    c = exp(1j*pi/4)/sqrt(tau); isq = 1/sqrt(-1j*u)
    rho_p = 1j*c*Rp(mpf(1)/6)*Pp(-mpf(1)/6)
    print('tau', tau, '  -i c(tau) = (-iu)^(-1/2), rho_+ = -(-iu)^(-1/2)(R/P)^(1/6):', mp.nstr(abs(-1j*c - isq) + abs(rho_p + isq*Rp(mpf(1)/6)*Pp(-mpf(1)/6)), 3))
    K = lambda w: quad(lambda x: exp(2j*pi*u*x*x - 4*pi*w*x)*cosh(pi*x)/cosh(2*pi*x), linspace(-10, 10, 41))
    w = mpc('0.13', '0.21')
    ea = abs(K(w)+K(w+1) - (1/sqrt(-2j*u))*(exp(2j*pi*(w+0.25)**2/u) + exp(2j*pi*(w+0.75)**2/u)))
    eb = abs(K(w) + exp(-4j*pi*w)/R**2*K(w+u) - (Rp(-mpf(1)/8)*exp(-1j*pi*w) + Rp(-mpf(9)/8)*exp(-3j*pi*w))/sqrt(2))
    J2 = lambda w: exp(-2j*pi*w)*jj(exp(4j*pi*w), R**4)
    ec = abs(J2(w+1) - J2(w)) + abs(J2(w+u) + exp(-4j*pi*w)/R**2*J2(w)) + abs(J2(0))
    print(' Lemma K (a), (b), theta function of (c):', mp.nstr(ea, 3), mp.nstr(eb, 3), mp.nstr(ec, 3))
    def sa(v, q): return exp(1j*pi*v)*sum(q**(n*(n+1)//2)/(1 + exp(2j*pi*v)*q**n) for n in range(-45, 46))
    s_ = mpc('0.2', '0.6'); q_ = exp(2j*pi*s_); qh = exp(1j*pi*s_); v = mpc('0.11', '-0.07')
    e = abs(sa(v+1, q_)+sa(v, q_)) + abs(sa(v+s_, q_) - qh*exp(1j*pi*v)*Theta(q_) + qh*exp(2j*pi*v)*sa(v, q_)) \
        + abs(sa(v+2*s_, q_) - q_*exp(1j*pi*v)*Theta(q_) + q_**2*exp(3j*pi*v)*Theta(q_) - q_**2*exp(4j*pi*v)*sa(v, q_)) \
        + abs(sa(v-2*s_, q_) - q_**2*exp(-4j*pi*v)*sa(v, q_) + q_**2*exp(-3j*pi*v)*Theta(q_) - q_*exp(-1j*pi*v)*Theta(q_)) \
        + abs(sa(0, q_) - Theta(q_)*fm(q_))
    d = mpf(10)**(-8)
    res = lambda f, x0: (f(x0+d)*d + f(x0+1j*d)*1j*d - f(x0-d)*d - f(x0-1j*d)*1j*d)/4   # residue of a simple pole, error O(d^4)
    er = abs(res(lambda x: sa(x, q_), mpf(1)/2)*2j*pi + 1j) + abs(res(lambda x: sa(x, q_), mpf(1)/2 + s_)*2j*pi + 1j*qh) + abs(res(lambda x: sa(x, q_), mpf(1)/2 - s_)*2j*pi + 1j*qh)
    print(' Lemma a (i)-(iii), a(0) = Theta fm:', mp.nstr(e, 3), '  (iv) residues:', mp.nstr(er, 3))
    Cf = lambda w: 1j*sa(w, -R); Df = lambda w: sa(w/u, -P)
    e = abs(Cf(w+1)+Cf(w)) + abs(Cf(w) + exp(-4j*pi*w)/R**2*Cf(w+u) - 1j*Theta(-R)*(exp(-1j*pi*w) + exp(-3j*pi*w)/R)) \
        + abs(Df(w+u)+Df(w)) + abs(Df(w+1) + P*P*exp(-4j*pi*w/u)*Df(w) - (P*P*exp(-3j*pi*w/u) + P*exp(-1j*pi*w/u))*Theta(-P))
    er = abs(res(Cf, mpf(1)/2)*2j*pi - 1) + abs(res(Cf, u/2)*2j*pi + 1j*Rp(mpf(1)/2)) + abs(res(Df, mpf(1)/2)*2j*pi - u*Pp(mpf(1)/2)) + abs(res(Df, u/2)*2j*pi + 1j*u)
    print(' Corollary C, D (i), (ii):', mp.nstr(e, 3), '  (iii) residues:', mp.nstr(er, 3))
    eta = lambda z: exp(1j*pi*z/12)*qp(exp(2j*pi*z), exp(2j*pi*z))
    e = abs(Pp(mpf(1)/8)*Theta(-P) - sqrt(-1j*u)*Rp(mpf(1)/8)*Theta(-R)) + abs(Theta(-R) - 2*qp(R, R)*qp(R**4, R**4)/qp(R*R, R*R)) + abs(Rp(mpf(1)/8)*Theta(-R) - 2*eta(u/2)*eta(2*u)/eta(u))
    print(' theta constants:', mp.nstr(e, 3))
    F = lambda w: -1j*Rp(-mpf(1)/8)*Cf(w)/(sqrt(2)*Theta(-R)) + (1/sqrt(-2j*u))*Pp(-mpf(1)/8)*exp(2j*pi*w*w/u)*Df(w)/Theta(-P)
    print(' Proposition M2 at two w:', mp.nstr(abs(K(w) - F(w)), 3), mp.nstr(abs(K(-0.4+0.1j) - F(-0.4+0.1j)), 3))
    N2 = sqrt(2)*K(0)
    N2b = sqrt(2)*quad(lambda x: exp(1j*pi*u*x*x/2)*cosh(pi*x/2)/cosh(pi*x), linspace(0, 20, 41))
    print(' N2 = sqrt2 K(0):', mp.nstr(abs(N2 - N2b), 3), '  Theorem (law of fm(-R)):', mp.nstr(abs(Rp(-mpf(1)/8)*fm(-R) + isq*Pp(-mpf(1)/8)*fm(-P) - N2b), 3))
    def g2(w_):
        if w_.imag >= 1: return sum(mm*[0, 1, 0, 1, 0, -1, 0, -1][mm % 8]*exp(1j*pi*mm*mm*w_/8) for mm in range(1, 60, 2))
        return (-1j*w_)**(-mpf(3)/2)*g2(-1/w_)
    k2 = exp(-1j*pi/4)/(2*sqrt(2))
    per = 1j*quad(lambda y: g2(mpc(0, y))*(1j*y + u)**(-mpf(1)/2), [0, 0.1, 0.2, 0.5, 1, 2, 4, 8, 16, 32, 64, 128, 256])
    wt = mpc('0.3', '0.4')
    g2d = sum(mm*[0, 1, 0, 1, 0, -1, 0, -1][mm % 8]*exp(1j*pi*mm*mm*wt/8) for mm in range(1, 200, 2))
    print(' g2 = e^(-pi i/8) eta((w+1)/2)^3:', mp.nstr(abs(g2d - exp(-1j*pi/8)*eta((wt+1)/2)**3), 3), '  g2 inversion:', mp.nstr(abs(g2d - g2(wt)), 3), '  N2 = k2 * period integral:', mp.nstr(abs(N2b - k2*per), 3))
    N, M = below(tau)
    vp, vmm = Vp(R), Vm(R); det = vp[0]*vmm[1]-vp[1]*vmm[0]
    npl = (N[0]*vmm[1]-N[1]*vmm[0])/det
    print(' Theorem (free half), n+ by quadrature:', mp.nstr(abs(npl - (s0(R)/2 - rho_p*s0(P)/2 + Rp(mpf(1)/8)*qp(-R, R*R)*N2b/2)), 3))

print('== Section 7 ==')
mp.dps = 25
phi2 = lambda t: sum(t**(n*n) for n in range(-80, 81))
sh = lambda R: phi2(R)*(qp(R, R*R)**8 - 16*R*qp(-R*R, R*R)**8)/qp(-R, R*R)**4
Zf = lambda R: R/qp(-R, R*R)**24
def web(u):
    R = exp(1j*pi*u)
    return exp(-1j*pi*u/24)*qp(-R, R*R), exp(-1j*pi*u/24)*qp(R, R*R), sqrt(2)*exp(1j*pi*u/12)*qp(-R*R, R*R)
for u in (mpc('-0.3', '0.9'), mpc('0.4', '0.7'), mpc('1.4', '0.6')):
    R = exp(1j*pi*u); P = exp(-1j*pi/u)
    f, f1, f2 = web(u); g, g1, g2_ = web(-1/u); h, h1, h2 = web(u+1)
    e = abs(f**8 - f1**8 - f2**8) + abs(f*f1*f2 - sqrt(2)) + abs(g - f) + abs(g1 - f2) + abs(g2_ - f1) + abs(h - exp(-1j*pi/24)*f1) + abs(h1 - exp(-1j*pi/24)*f) + abs(h2 - exp(1j*pi/12)*f2) \
        + abs((f1**8 - f2**8)**2 - (f**24 - 64)/f**8) + abs(phi2(P) - sqrt(-1j*u)*phi2(R))
    rho_p = -(1/sqrt(-1j*u))*exp(1j*pi*u/6)*exp(1j*pi/(6*u))
    e2 = abs(sh(R) - exp(1j*pi*u/6)*phi2(R)*(f1**8 - f2**8)/f**4) + abs(sh(R) - rho_p*sh(P)) + abs(Zf(R) - Zf(P)) + abs(Zf(R) - f**(-24))
    e3 = max(abs(Ef*sh(R) - rho_p*EP*sh(P)) for Ef, EP in ((Zf(R), Zf(P)), (exp(Zf(R)) - 3*Zf(R)**2, exp(Zf(P)) - 3*Zf(P)**2)))
    print(u, ' (W):', mp.nstr(e, 3), '  s^h, Z:', mp.nstr(e2, 3), '  E(Z)s^h solves s = rho_+ s\' for E = Z, e^Z - 3Z^2:', mp.nstr(e3, 3))
f, f1, f2 = web(mpc(0, 1)); print(' X(i) =', mp.nstr(f**24, 15), '  s^h at u = i:', mp.nstr(abs(sh(exp(-pi))), 3))
x = mpf(10)**(-6)
print(' s^h - (1 - 26R + 78R^2 - 300R^3) at R = 1e-6, over R^4:', mp.nstr((sh(x) - (1 - 26*x + 78*x**2 - 300*x**3))/x**4, 8), '   (Z - R + 24R^2)/R^3:', mp.nstr((Zf(x) - x + 24*x*x)/x**3, 8))
for w in (mpc(0, 1), mpc('0.5', '1'), mpc(0, 4), mpc('0.3', '6')):
    u = 1 - 1/w; R = exp(1j*pi*u)
    f, f1, f2 = web(w); qw = exp(2j*pi*w)
    th2 = sum(exp(1j*pi*w*(n+mpf(1)/2)**2) for n in range(-40, 40))
    form = exp(1j*pi*u/6)*exp(-1j*pi/6)*sqrt(-1j*w)*th2*(f**8 + f1**8)/f2**4
    lower = exp(-pi/6)/2*sqrt(abs(w))*exp(5*pi*w.imag/12)
    print(' Lemma (cusp 1), w =', w, ':', mp.nstr(abs(sh(R) - form)/abs(form), 3), '  |s^h|/lower bound:', mp.nstr(abs(sh(R))/lower, 6), '  Z*(-2^12 e^(2 pi i w)):', mp.nstr(Zf(R)*(-2**12*qw), 8), '  Z = -f2(w)^(-24):', mp.nstr(abs(Zf(R) + f2**(-24))/abs(Zf(R)), 3))
mp.dps = 22
worst = [0, 0]
for rr in ('0.5', '0.8', '0.93'):
    for k in range(8):
        R = mpf(rr)*exp(2j*pi*k/8 + 0.1j); ep = log(1/abs(R))
        worst[0] = max(worst[0], abs(s0(R))/exp(2/ep)); worst[1] = max(worst[1], abs(qp(-R, R*R)*fm(-R))/(mpf(5)/4/(1-abs(R))**2*exp((1+pi**2/12)/ep)))
print(' Lemma (bounds): largest ratio |s0|/bound and |Pi fm(-R)|/bound at |R| = 0.5, 0.8, 0.93:', mp.nstr(worst[0], 3), mp.nstr(worst[1], 3))

print('== Proposition 7.8 (the radius to +1) ==')
mp.dps = 30
def fmL(q): return (1 + 4*sum(q**(n*(n+1)//2)/(1 + q**n) for n in range(1, 400)))/(4*qp(-q, q)**2*qp(q, q))
def s0b(t, MM=140):   # s_0 in the base -t, (3.1)
    vp = -t; tot = 0
    for M in range(1, MM):
        sig = sum((-1)**n*vp**(-(n*(n+1)//2)) for n in range(M))
        tot -= (-1)**M*vp**(M*M)*sig/qp(vp*vp, vp*vp, M)
    return tot
Wb = lambda t: s0b(t) + qp(-t, t*t)*fmL(-t)
phi3 = lambda t: sum(t**(n*n) for n in range(-200, 201))
sh3 = lambda R: phi3(R)*(qp(R, R*R)**8 - 16*R*qp(-R*R, R*R)**8)/qp(-R, R*R)**4
def parts(u):
    R = exp(1j*pi*u); P = exp(-1j*pi/u)
    rho = -(1/sqrt(-1j*u))*exp(1j*pi*u/6)*exp(1j*pi/(6*u))
    N2 = sqrt(2)*quad(lambda x: exp(1j*pi*u*x*x/2)*cosh(pi*x/2)/cosh(pi*x), linspace(0, 40, 81))
    return R, P, rho, N2
for u in (mpc('-0.3', '0.9'), mpc('0.4', '0.7')):
    R, P, rho, N2 = parts(u)
    print(' (a) at u =', u, ':', mp.nstr(abs(Wb(R) - rho*qp(-P, P*P)*fmL(-P) - s0b(R) - exp(1j*pi*u/8)*qp(-R, R*R)*N2), 3), '  |N2| =', mp.nstr(abs(N2), 5))
print(' int_0^oo cosh(pi w/2)/cosh(pi w) dw = 1/sqrt2:', mp.nstr(abs(quad(lambda x: cosh(pi*x/2)/cosh(pi*x), linspace(0, 60, 61)) - 1/sqrt(2)), 3))
for e in ('1', '0.5', '0.3', '0.2', '0.15'):
    ep = mpf(e); R, P, rho, N2 = parts(1j*ep/pi); R = R.real; rho = rho.real
    rho_f = -sqrt(pi/ep)*exp(-ep/6)*exp(pi**2/(6*ep))
    w = Wb(R); d = 4*w/rho - 1
    bound_no_C0 = 16/ep**2*exp(-pi**2/(12*ep)) + 4*exp(-(pi**2/6 - mpf(1)/2)/ep)
    first = 4*(qp(-P, P*P)*fmL(-P) - mpf(1)/4)
    alt = w - sh3(R)/4
    print(' (b) eps =', e, ': rho_+ formula', mp.nstr(abs(rho-rho_f)/abs(rho), 2), ' W =', mp.nstr(w, 8), ' delta =', mp.nstr(d, 4), ' term with C0:', mp.nstr(first, 3), ' the two other terms of the bound:', mp.nstr(bound_no_C0, 3),
          ' |s0| over its bound:', mp.nstr(abs(s0b(R))*ep**2/(4*exp(pi**2/(12*ep))), 3), ' (c) with E = -1/4: (W - s^h/4)/rho_+ =', mp.nstr(alt/rho, 3), ', |W - s^h/4| eps^2 e^(-pi^2/(12 eps)) =', mp.nstr(abs(alt)*ep**2/exp(pi**2/(12*ep)), 3))
