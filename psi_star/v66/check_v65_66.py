"""Independent spot check of v65 and v66 (Claude Opus, 30 Nov 2026). Own code from the text: the Mordell integrals h, K, N2 by
quadrature, the Appell-type sums A, B, a, the Lambert series of frak m, m(x,q,z), j, P(zeta). Nothing from psi_star/v57-v66."""
from mpmath import mp, mpf, mpc, exp, pi, sqrt, quad, cosh, inf, fsum, linspace
mp.dps = 40
I = mpc(0, 1)
def qp(a, q, tol=mpf(10)**-48):
    r = mpc(1); x = mpc(a)
    while abs(x) > tol: r *= 1 - x; x *= q
    return r
def jj(z, q): return qp(z, q)*qp(q/z, q)*qp(q, q)
def mAL(x, q, z, Rn=80): return -z/jj(z, q)*fsum((-1)**r*q**(r*(r + 1)//2)*z**r/(1 - x*z*q**r) for r in range(-Rn, Rn + 1))
def frakm(q, Nn=400):                                                    # Lambert series
    return (1 + 4*fsum(q**(n*(n + 1)//2)/(1 + q**n) for n in range(1, Nn)))/(4*qp(-q, q)**2*qp(q, q))
def Pz(z, q, Kn=400):
    return -fsum(z*q**k/(1 - z*q**k)**2 for k in range(Kn)) - fsum((q**k/z)/(1 - q**k/z)**2 for k in range(1, Kn))
def phi(q, Nn=200): return 1 + 2*fsum(q**(n*n) for n in range(1, Nn))
pts = [-inf] + list(linspace(-12, 12, 49)) + [inf]
def h(w, sg): return quad(lambda s: exp(pi*I*sg*s*s - 2*pi*w*s)/cosh(pi*s), pts)
def K(w, u): return quad(lambda x: exp(2*pi*I*u*x*x - 4*pi*w*x)*cosh(pi*x)/cosh(2*pi*x), pts)
def N2(u): return sqrt(2)*quad(lambda w: exp(pi*I*u*w*w/2)*cosh(pi*w/2)/cosh(pi*w), [0] + list(linspace(0.5, 20, 40)) + [inf])
print('== v65 ==')
for sg in (mpc(-0.3, 0.8), mpc(0.45, 1.1), mpc(1.2, 0.7)):             # sigma = -tau, Im sigma > 0
    q, qt = exp(2*pi*I*sg), exp(-2*pi*I/sg)
    qa = lambda a: exp(2*pi*I*a*sg); qta = lambda a: exp(-2*pi*I*a/sg)
    msq = (-I*sg)**(-mpf(1)/2)
    Th0 = fsum(q**(n*(n - 1)//2) for n in range(-80, 81)); Th1 = fsum((-1)**n*qta(mpf(n*n)/2) for n in range(-80, 81))
    def A(w): return exp(pi*I*w)*fsum(q**(n*(n + 1)//2)/(1 - exp(2*pi*I*w)*q**n) for n in range(-80, 81))
    def B(w): return exp(pi*I*w/sg)*fsum((-1)**n*qta(mpf(n*n)/2)/(1 - exp(2*pi*I*w/sg)*qt**n) for n in range(-80, 81))
    w = mpc(0.3, 0.2)
    p20a = h(w, sg) + h(w + 1, sg) - 2*msq*exp(pi*I*(w + mpf(1)/2)**2/sg)
    p20b = h(w, sg) + exp(-2*pi*I*w - pi*I*sg)*h(w + sg, sg) - 2*exp(-pi*I*w - pi*I*sg/4)
    jp = Th1 - (-I*sg)**(mpf(1)/2)*qa(mpf(1)/8)*Th0
    PM = max(abs(h(w - mpf(1)/2, sg) - (-2*I*qa(-mpf(1)/8)*A(w)/Th0 + 2*qta(mpf(1)/8)*msq*exp(pi*I*(w - mpf(1)/2)**2/sg)*B(w)/Th1))
             for w in (mpf(1)/2, mpc(0.3, 0.2), mpc(-0.4, 0.1), mpc(1.3, -0.4)))
    zeta = mpc(0.3, 0.7)
    p22 = mAL(1, q, zeta) - (frakm(q) + (Pz(zeta, q) - Pz(-1, q))/qp(q, q)**3)
    r = qa(mpf(1)/2)
    p22b = mAL(1, q, r) - (frakm(q) - phi(r)**4/(4*qp(q, q)**3))
    # Theorem 49 in tau = -sigma: R = e^{-pi i tau} = e^{pi i sg}, P = e^{pi i/tau} = e^{-pi i/sg}
    tau = -sg; Ra = lambda a: exp(-pi*I*a*tau); Pa = lambda a: exp(pi*I*a/tau); R, P = Ra(1), Pa(1)
    c = exp(pi*I/4)*tau**(-mpf(1)/2)
    mu = h(0, sg)/2
    t49a = mu - (Ra(-mpf(1)/4)*frakm(R**2) - I*c*Pa(-mpf(1)/4)*mAL(1, P**2, P))
    t49c = mu - (Ra(-mpf(1)/4)*frakm(R**2) - I*c*Pa(-mpf(1)/4)*frakm(P**2) - Ra(-mpf(1)/4)*phi(R)**4/(4*qp(R**2, R**2)**3))
    Pi_ = qp(-R, R**2); Om = 2*frakm(R**2)/Pi_**2 - Pi_**6*qp(R**2, R**2)/4
    f2 = (Ra(-mpf(1)/24)*Pi_)**2
    H1 = lambda Rx, Ra_, mm: None
    cor = Ra(-mpf(1)/4)*frakm(R**2) - (Ra(-mpf(1)/4)*phi(R)**4/(8*qp(R**2, R**2)**3)) - Ra(-mpf(1)/6)*f2*Om/2
    print(f'sigma={complex(sg)}: P20(a) {float(abs(p20a)):.0e} (b) {float(abs(p20b)):.0e}; (J\') {float(abs(jp)):.0e}; Prop M (4 w) {float(PM):.0e}; '
          f'P22 {float(abs(p22)):.0e}, at q^1/2 {float(abs(p22b)):.0e}; Thm 49 form 2 {float(abs(t49a)):.0e}, form 3 {float(abs(t49c)):.0e}; H1 = R^-1/6 f^2 Omega\'/2: {float(abs(cor)):.0e}')
print('== v66 ==')
for u in (mpc(-0.3, 0.8), mpc(0.45, 1.1), mpc(1.4, 0.6)):
    Ra = lambda a: exp(pi*I*a*u); Pa = lambda a: exp(-pi*I*a/u); R, P = Ra(1), Pa(1)
    cu = (-I*u)**(-mpf(1)/2)
    w = mpc(0.3, 0.2)
    p23a = K(w, u) + K(w + 1, u) - (-2*I*u)**(-mpf(1)/2)*(exp(2*pi*I*(w + mpf(1)/4)**2/u) + exp(2*pi*I*(w + mpf(3)/4)**2/u))
    p23b = K(w, u) + exp(-4*pi*I*w)*Ra(-2)*K(w + u, u) - (Ra(-mpf(1)/8)*exp(-pi*I*w) + Ra(-mpf(9)/8)*exp(-3*pi*I*w))/sqrt(2)
    ThR = fsum((-R)**(n*(n - 1)//2) for n in range(-80, 81)); ThP = fsum((-P)**(n*(n - 1)//2) for n in range(-80, 81))
    jpp = Pa(mpf(1)/8)*ThP - (-I*u)**(mpf(1)/2)*Ra(mpf(1)/8)*ThR
    # a(v; q) with q = -R (q^(1/2) = i R^(1/2)) and q = -P
    def a_(v, q): return exp(pi*I*v)*fsum(q**(n*(n + 1)//2)/(1 + exp(2*pi*I*v)*q**n) for n in range(-80, 81))
    calA = lambda w: I*a_(w, -R); calB = lambda w: a_(w/u, -P)
    PM2 = max(abs(K(w, u) - (-I*Ra(-mpf(1)/8)*calA(w)/(sqrt(2)*ThR) + (-2*I*u)**(-mpf(1)/2)*Pa(-mpf(1)/8)*exp(2*pi*I*w*w/u)*calB(w)/ThP))
              for w in (mpf(0), mpc(0.3, 0.2), mpc(-0.4, 0.1), mpc(1.2, -0.3)))
    n2 = N2(u)
    t51 = Ra(-mpf(1)/8)*frakm(-R) + cu*Pa(-mpf(1)/8)*frakm(-P) - n2
    k0 = n2 - sqrt(2)*K(0, u)
    # Lemma P24 (i) for a general q (s = 0.2+0.9i)
    s = mpc(0.2, 0.9); q = exp(2*pi*I*s); qh = exp(pi*I*s); v = mpc(0.1, 0.3); Th = fsum(q**(n*(n - 1)//2) for n in range(-80, 81))
    p24 = a_(v + s, q) - (qh*exp(pi*I*v)*Th - qh*exp(2*pi*I*v)*a_(v, q))
    print(f'u={complex(u)}: P23(a) {float(abs(p23a)):.0e} (b) {float(abs(p23b)):.0e}; P24(i) {float(abs(p24)):.0e}; (J\'\') {float(abs(jpp)):.0e}; '
          f'Prop M2 (4 w) {float(PM2):.0e}; N2 = sqrt2 K(0) {float(abs(k0)):.0e}; Thm 51 {float(abs(t51)):.0e}')
