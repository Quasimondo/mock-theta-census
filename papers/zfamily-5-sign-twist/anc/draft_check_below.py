# numerical check of Sections 6, 7 of Part V (below the axis), by quadrature of the integrals in the form of [III, Lemma 11.1]
from mpmath import mp, mpf, mpc, exp, pi, sqrt, quad, qp, cosh, linspace
mp.dps = 22
tau = mpc('0.3', '-0.9')
b = sqrt(tau)
R = exp(-1j*pi*tau); P = exp(1j*pi/tau)
Rp = lambda a: exp(-1j*pi*a*tau); Pp = lambda a: exp(1j*pi*a/tau)
sig = -1j/(2*tau)
def phi(s):  # 1/Phi_b(bs), [III, (11.1)]: (-Q^{1/2} e^{2 pi x s}; Q)_inf / (-P w; P^2)_inf, Q = R^2
    return qp(-R*exp(2*pi*tau*s), R*R)/qp(-P*exp(2*pi*s), P*P)
pts = linspace(-14, 14, 57)
def Iint(a):   # I(a/b)
    f = lambda t: exp(-1j*pi*tau*(t*sig)**2 + 2*pi*a*(t*sig))*phi(t*sig)
    return b*sig*quad(f, pts)
def Jint(a1, eta=mpf('-0.25')):  # J(a1/b), kernel 1/(1 - w)
    def f(t):
        s = t*sig + 1j*eta
        return exp(-1j*pi*tau*s*s + 2*pi*a1*s)*phi(s)/(1 - exp(2*pi*s))
    return b*sig*quad(f, pts)
nu = (1j/b)*exp(2j*pi*tau/48)*exp(1j*pi/(24*tau))
a1 = (1 + tau)/2
p = 1/P
M = [[nu*Iint(a1-1), -p*nu*Iint(a1)], [nu*Iint(a1+tau-1), -p*nu*Iint(a1+tau)]]
N = [nu*Jint(a1), nu*Jint(a1+tau)]
eps = [1, 1, -1, -1]; epp = [1, -1, -1, 1]
def S4(sg, k, t, J=60): return sum(sg[m % 4]*t**(m*(m+k)//2)/qp(t*t, t*t, m) for m in range(J))
A1 = lambda t: S4(eps, 1, t); B1 = lambda t: S4(epp, 1, t)
A0 = lambda t: 1 + sum(epp[m % 4]*t**(m*(m-1)//2)/qp(t*t, t*t, m) for m in range(1, 60))
B0 = lambda t: 1 + sum(eps[m % 4]*t**(m*(m-1)//2)/qp(t*t, t*t, m) for m in range(1, 60))
Vp = lambda t: [A1(t), t*A0(t)]; Vm = lambda t: [B1(t), -t*B0(t)]
c = exp(1j*pi/4)/b
rho_p = 1j*c*Rp(mpf(1)/6)*Pp(-mpf(1)/6); rho_m = c*Rp(mpf(1)/6)*Pp(-mpf(1)/6)
mv = lambda M, v: [M[0][0]*v[0]+M[0][1]*v[1], M[1][0]*v[0]+M[1][1]*v[1]]
d = lambda x, y: max(abs(x[0]-y[0]), abs(x[1]-y[1]))
print('Thm 6.x (i): M V+(P) = rho+ V+(R):', mp.nstr(d(mv(M, Vp(P)), [rho_p*x for x in Vp(R)]), 3))
print('Thm 6.x (i): M V-(P) = rho- V-(R):', mp.nstr(d(mv(M, Vm(P)), [rho_m*x for x in Vm(R)]), 3))
detM = M[0][0]*M[1][1]-M[0][1]*M[1][0]
print('det M = -(1/tau)(rt/r)^{4/3}:', mp.nstr(abs(detM + (1/tau)*Rp(mpf(4)/3)*Pp(-mpf(4)/3)), 3))
# Lemma 6.1 at alpha = 0.3+0.2i
H = lambda y, t: sum(y**m*t**(mpf(m*m)/2)/qp(t*t, t*t, m) for m in range(60))   # H(y; t^2), t^{1/2} via powers below
def Hn(y, tp):  # tp(a) = t^a
    t = tp(1); return sum(y**m*tp(mpf(m*m)/2)/qp(t*t, t*t, m) for m in range(60))
al = mpc('0.3', '0.2')
cst = exp(-1j*pi/4)/sqrt(2)*Rp(mpf(1)/12)*Pp(-mpf(1)/12)
y = exp(1j*pi*al*tau)*R
He = (Hn(y, Rp) + Hn(-y, Rp))/2; Ho = (Hn(y, Rp) - Hn(-y, Rp))/2
rhs = cst*exp(-1j*pi*al*al*tau/2)*(Hn(exp(1j*pi*al), Pp)*He - Hn(-exp(1j*pi*al), Pp)*Ho)
print('Lemma 6.x: I(alpha b):', mp.nstr(abs(Iint(al*tau) - rhs), 3))
# Theorem 7.x
def fN(v, t, J=40): return sum((-1)**j*t**(2*j*j)*v**j/qp(t*t, t*t, j) for j in range(J))
th = lambda j, t: sum(t**(-n*n) for n in range(-j, j+1))
ps = lambda j, t: sum((-1)**n*t**(-n*(n+1)) for n in range(0, j+1)) if j >= 0 else 0
def Sg(g, t, K=40): return sum((-1)**k*t**(2*k*k+3*k+1)*g(k, t)/(qp(t*t, t*t, k)*(1+t**(2*k+1))) for k in range(K))
nvec = [fN(R, R), -R*R*fN(R**3, R)]
q0 = [-sum((-1)**j*R**(2*j*j+j)*ps(j-1, R)/qp(R*R, R*R, j) for j in range(40)), R*R*sum((-1)**j*R**(2*j*j+3*j)*ps(j, R)/qp(R*R, R*R, j) for j in range(40))]
q1 = [sum((-1)**j*R**(2*j*j+j)*(th(j, R)-1)/qp(R*R, R*R, j) for j in range(40))/2, -R*R*sum((-1)**j*R**(2*j*j+3*j)*(th(j+1, R)-1)/qp(R*R, R*R, j) for j in range(40))/2]
muh = quad(lambda s: exp(-1j*pi*tau*s*s)/cosh(pi*s), linspace(0, 12, 25))
S1 = Sg(lambda k, t: 1, P); Sth = Sg(th, P)
CP = -1j*Pp(-mpf(1)/4)*S1/qp(P*P, P*P)
Lam = -1j*Rp(mpf(1)/4)*muh/qp(-P, P*P) + Rp(mpf(1)/4)*Pp(-mpf(1)/4)/2*(S1 - c*Sth)/qp(P*P, P*P)
nub = 1j*Pp(mpf(1)/24)*Rp(-mpf(1)/24)
form = [nub*(Lam*nvec[i] - 1j*q0[i]/qp(-P, P*P) + 1j*Rp(mpf(1)/4)*CP*q1[i]) for i in range(2)]
print('nu b:', mp.nstr(abs(nu*b - nub), 3))
print('Thm 7.x: N =', mp.nstr(N[0], 8), mp.nstr(N[1], 8), ' difference:', mp.nstr(d(N, form), 3))
