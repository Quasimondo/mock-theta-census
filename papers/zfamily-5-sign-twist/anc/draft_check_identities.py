# numerical check of Sections 8, 9 of Part V
from mpmath import mp, mpf, mpc, exp, pi, sqrt, quad, qp, cosh, linspace
mp.dps = 25
eps = [1, 1, -1, -1]; epp = [1, -1, -1, 1]
J = 45
def S4(sg, k, t): return sum(sg[m % 4]*t**(m*(m+k)//2)/qp(t*t, t*t, m) for m in range(J))
A1 = lambda t: S4(eps, 1, t); B1 = lambda t: S4(epp, 1, t)
A0 = lambda t: sum(epp[m % 4]*t**(mpf(m*(m-1))/2)/qp(t*t, t*t, m) for m in range(J))
B0 = lambda t: sum(eps[m % 4]*t**(mpf(m*(m-1))/2)/qp(t*t, t*t, m) for m in range(J))
Vp = lambda t: [A1(t), t*A0(t)]; Vm = lambda t: [B1(t), -t*B0(t)]
Pi = lambda t: qp(-t, t*t)
fN = lambda v, t: sum((-1)**j*t**(2*j*j)*v**j/qp(t*t, t*t, j) for j in range(J))
th = lambda j, t: sum(t**(-n*n) for n in range(-j, j+1))
ps = lambda j, t: sum((-1)**n*t**(-n*(n+1)) for n in range(0, j+1)) if j >= 0 else 0
Sg = lambda g, t: sum((-1)**k*t**(2*k*k+3*k+1)*g(k, t)/(qp(t*t, t*t, k)*(1+t**(2*k+1))) for k in range(J))
one = lambda k, t: 1
phi = lambda t: sum(t**(n*n) for n in range(-60, 61))
ft = lambda t: -sum(epp[n % 4]*t**(-n*(n+1)//2)*sum(t**(m*m)/qp(t*t, t*t, m) for m in range(n+1, J)) for n in range(30))
Th1 = lambda t: sum((-1)**j*t**(2*j*j+j)*th(j, t)/qp(t*t, t*t, j) for j in range(J))
Th2 = lambda t: sum((-1)**j*t**(2*j*j+3*j+1)*th(j+1, t)/qp(t*t, t*t, j) for j in range(J))
q0 = lambda t: [-sum((-1)**j*t**(2*j*j+j)*ps(j-1, t)/qp(t*t, t*t, j) for j in range(J)), t*t*sum((-1)**j*t**(2*j*j+3*j)*ps(j, t)/qp(t*t, t*t, j) for j in range(J))]
Delta = lambda t: Sg(th, t)/(Pi(t)*qp(t*t, t*t))
for t in (mpc('0.3', '0.2'), mpc('-0.25', '0.4')):
    print('t =', t)
    print('  (P):   ', mp.nstr(abs(A1(t) - Pi(t)*fN(t, t)), 3), mp.nstr(abs(A0(t) + t*Pi(t)*fN(t**3, t)), 3))
    print('  (I3):  ', mp.nstr(abs(ft(t) + Pi(t)*Sg(one, t)), 3))
    print('  (I1):  ', mp.nstr(abs(Th1(t) - phi(t)*B1(t)/Pi(t)), 3), mp.nstr(abs(Th2(t) - phi(t)*B0(t)/Pi(t)), 3))
    a = Sg(th, t)/qp(t*t, t*t)/2; be = ft(t)*Pi(t)/2
    print('  (I2):  ', mp.nstr(max(abs(q0(t)[i] - a*Vp(t)[i] - be*Vm(t)[i]) for i in range(2)), 3))
    print('  A1B0+A0B1 = 2:', mp.nstr(abs(A1(t)*B0(t)+A0(t)*B1(t)-2), 3))
# Theorem 9.1 with N by quadrature
tau = mpc('0.3', '-0.9'); b = sqrt(tau)
def comps(tau):
    b = sqrt(tau); R = exp(-1j*pi*tau); P = exp(1j*pi/tau); sig = -1j/(2*tau)
    phis = lambda s: qp(-R*exp(2*pi*tau*s), R*R)/qp(-P*exp(2*pi*s), P*P)
    pts = linspace(-14, 14, 57)
    def Jint(a1, eta=mpf('-0.25')):
        def f(x):
            s = x*sig + 1j*eta
            return exp(-1j*pi*tau*s*s + 2*pi*a1*s)*phis(s)/(1 - exp(2*pi*s))
        return b*sig*quad(f, pts)
    nu = (1j/b)*exp(2j*pi*tau/48)*exp(1j*pi/(24*tau)); a1 = (1+tau)/2
    N = [nu*Jint(a1), nu*Jint(a1+tau)]
    vp, vm = Vp(R), Vm(R); det = vp[0]*vm[1]-vp[1]*vm[0]
    npl = (N[0]*vm[1]-N[1]*vm[0])/det; nmi = (vp[0]*N[1]-vp[1]*N[0])/det
    return R, P, npl, nmi
R, P, npl, nmi = comps(tau)
Rp = lambda a: exp(-1j*pi*a*tau); Pp = lambda a: exp(1j*pi*a/tau)
c = exp(1j*pi/4)/b; rho_m = c*Rp(mpf(1)/6)*Pp(-mpf(1)/6); rho_p = 1j*rho_m
print('Thm 9.1 (i):  n- =', mp.nstr(nmi, 10), ' diff', mp.nstr(abs(nmi - (ft(R) - rho_m*ft(P))/2), 3))
muh = lambda tau: quad(lambda s: exp(-1j*pi*tau*s*s)/cosh(pi*s), linspace(0, 12, 25))
f2 = Rp(-mpf(1)/12)*qp(-R, R*R)**2
form = Rp(mpf(1)/6)/f2*muh(tau) + Delta(R)/2 - rho_p*Delta(P)/2
print('Thm 9.1 (ii): n+ =', mp.nstr(npl, 10), ' diff', mp.nstr(abs(npl - form), 3))
R2, P2, npl2, nmi2 = comps(-1/tau)
print('Thm 9.1 (iii): n+ + rho+ n+\' =', mp.nstr(abs(npl + rho_p*npl2), 3), '   n- + rho- n-\' - t(R) =', mp.nstr(abs(nmi + rho_m*nmi2 - ft(R)), 3))
print('t(R) series: ', [mp.nstr(x, 3) for x in [ft(mpf('0.1')), -mpf('0.1') - mpf('0.1')**4 + mpf('0.1')**7]])
