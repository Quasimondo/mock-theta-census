#!/usr/bin/env python3
"""Part V (the sign twist at the fixed point): checks of the statements with integrals.
Python 3 with mpmath, 22 digits; run without arguments; about two minutes.

The integrals are computed by quadrature: above the real axis from the definitions (2.3) with the
product formula for Faddeev's function; below it in the form of Part III, Lemma 11.1, along the
lines L* + i eta. Test points: tau = 0.3 + 0.9i above, tau = 0.3 - 0.9i and tau = -0.4 - 0.7i below.

 1  Proposition 2.1 (i): the law w(r) = N + M w(r~); (ii): det M, above and below the axis
 2  Lemma 5.1 (iii) and Theorem 5.2 (i): M D_+-' = lambda_+- D_+-, m_+- M = lambda_+- m_+-'
 3  Theorem 5.2 (iii), (iv), (v): the scalar laws; mu_- = (n_- + lambda_- n_-')/2; n_+ + lambda_+ n_+' = 0
 4  Corollary 5.3: g(tau) = g(-1/tau) + n(tau), n(-1/tau) = -n(tau);
    Remark 5.4 (b): n(tau + 2) - e^{pi i/6} n(tau) is not zero (its value is printed)
 5  Lemma 6.2: the state integral below the axis as a bilinear form, at a complex alpha
 6  Theorem 6.3 (i), (ii): M V_+-(P) = rho_+- V_+-(R); rho_+ rho_+' = 1, rho_- rho_-' = -1
 7  Lemma 7.1: three values of the Mordell integral
 8  Theorem 7.2: the kernel integrals as sums
 9  Lemma 8.4: two state integrals through Theta_1, Theta_2
10  Theorem 9.1 (i), (ii), (iii); Corollary 9.2 (i): N + M N' = t(R) V_-(R)
"""
from mpmath import mp, mpf, mpc, exp, pi, sqrt, quad, qp, cosh, linspace, arg
import time
mp.dps = 22
t0 = time.time(); results = []
def chk(name, err, tol=mpf(10)**(-17)):
    ok = abs(err) < tol; results.append(ok)
    print(('PASS  ' if ok else 'FAIL  ') + name + '   [' + mp.nstr(abs(err), 3) + ']')
eps = [1, 1, -1, -1]; epp = [1, -1, -1, 1]
J = 45
def S4(sg, k, t): return sum(sg[m % 4]*t**(m*(m+k)//2)/qp(t*t, t*t, m) for m in range(J))
A1f = lambda t: S4(eps, 1, t); B1f = lambda t: S4(epp, 1, t); A3f = lambda t: S4(eps, 3, t); A2f = lambda t: S4(epp, 3, t)
A0f = lambda t: sum(epp[m % 4]*t**(m*(m-1)//2)/qp(t*t, t*t, m) for m in range(J))
B0f = lambda t: sum(eps[m % 4]*t**(m*(m-1)//2)/qp(t*t, t*t, m) for m in range(J))
mv = lambda M, v: [M[0][0]*v[0]+M[0][1]*v[1], M[1][0]*v[0]+M[1][1]*v[1]]
vm = lambda v, M: [v[0]*M[0][0]+v[1]*M[1][0], v[0]*M[0][1]+v[1]*M[1][1]]
dot = lambda a, b: a[0]*b[0]+a[1]*b[1]
dd = lambda x, y: max(abs(x[0]-y[0]), abs(x[1]-y[1]))
third = mpf(1)/3; sixth = mpf(1)/6

# ---------------- above the axis ----------------
def above(tau):
    b = sqrt(tau); q = exp(2j*pi*tau); p = exp(-1j*pi/tau)
    qh = exp(1j*pi*tau)
    Phi = lambda s: qp(-qh*exp(2*pi*b*s), q)/qp(-p*exp(2*pi*s/b), p*p)
    delta = (pi/2 - arg(b))/2
    dirn = exp(-1j*delta); pts = linspace(-9, 9, 37)
    def Iint(v): return dirn*quad(lambda x: exp(-1j*pi*(x*dirn)**2 + 2*pi*v*x*dirn)/Phi(x*dirn), pts)
    base = -0.25j*b
    def Jint(v):
        def f(x):
            s = base + x*dirn
            return exp(-1j*pi*s*s + 2*pi*v*s)/(Phi(s)*(1 - exp(2*pi*s/b)))
        return dirn*quad(f, pts)
    nu = (1j/b)*exp(2j*pi*tau/48)*exp(1j*pi/(24*tau)); a1 = (1+tau)/2
    N = [nu*Jint(a1/b), nu*Jint((a1+tau)/b)]
    M = [[nu*Iint((a1-1)/b), -p*nu*Iint(a1/b)], [nu*Iint((a1+tau-1)/b), -p*nu*Iint((a1+tau)/b)]]
    return N, M
def Uj(j, r): return sum((-1)**n*r**(n*n+n+2*j*n)*qp(-r, r*r, n) for n in range(J))
print('--- above the axis, tau = 0.3 + 0.9i')
tau = mpc('0.3', '0.9'); taup = -1/tau
r = exp(1j*pi*tau); rt = exp(-1j*pi/tau)
N, M = above(tau); Np, Mp = above(taup)
w = [Uj(0, r), Uj(1, r)]; wp = [Uj(0, rt), Uj(1, rt)]
chk('1  Proposition 2.1 (i): w(r) = N + M w(r~)', dd(w, [N[i] + mv(M, wp)[i] for i in range(2)]))
chk('1  Proposition 2.1 (i) at -1/tau', dd(wp, [Np[i] + mv(Mp, w)[i] for i in range(2)]))
ratio = lambda a: exp(-1j*pi*a/tau)/exp(1j*pi*a*tau)      # (r~/r)^a
detM = M[0][0]*M[1][1]-M[0][1]*M[1][0]
chk('1  Proposition 2.1 (ii): det M (above)', detM + ratio(4*third)/tau)
lam_p = exp(1j*pi/4)/sqrt(tau)*ratio(sixth); lam_m = 1j*lam_p
lam_pp = exp(1j*pi/4)/sqrt(taup)/ratio(sixth); lam_mp = 1j*lam_pp
D = lambda t: ([A1f(t), -A2f(t)/t], [B1f(t), A3f(t)/t])
mrow = lambda t: ([A3f(t), -t*B1f(t)], [A2f(t), t*A1f(t)])
Dp, Dm = D(r); Dpp, Dmp = D(rt); mp_, mm_ = mrow(r); mpp, mmp = mrow(rt)
chk('2  Theorem 5.2 (i): M D_+\' = lambda_+ D_+, M D_-\' = lambda_- D_-', dd(mv(M, Dpp), [lam_p*x for x in Dp]) + dd(mv(M, Dmp), [lam_m*x for x in Dm]))
chk('2  Theorem 5.2 (i): m_+- M = lambda_+- m_+-\'', dd(vm(mp_, M), [lam_p*x for x in mpp]) + dd(vm(mm_, M), [lam_m*x for x in mmp]))
chk('2  lambda_+ lambda_+\' = 1, lambda_- lambda_-\' = -1', abs(lam_p*lam_pp - 1) + abs(lam_m*lam_mp + 1))
mup, mum = dot(mp_, w), dot(mm_, w); mupp, mump = dot(mpp, wp), dot(mmp, wp)
np_, nm_ = dot(mp_, N), dot(mm_, N); npp, nmp = dot(mpp, Np), dot(mmp, Np)
chk('3  Theorem 5.2 (iii): the two scalar laws', abs(mup - np_ - lam_p*mupp) + abs(mum - nm_ - lam_m*mump))
chk('3  Theorem 5.2 (iv): mu_- = (n_- + lambda_- n_-\')/2', mum - (nm_ + lam_m*nmp)/2)
chk('3  Theorem 5.2 (v): n_+ + lambda_+ n_+\' = 0', np_ + lam_p*npp)
gg = lambda tau_, mu_: exp(1j*pi*tau_/12)*mu_/(2*qp(exp(2j*pi*tau_), exp(2j*pi*tau_)))
g, gp, n, n2 = gg(tau, mup), gg(taup, mupp), gg(tau, np_), gg(taup, npp)
chk('4  Corollary 5.3: g = g\' + n, n\' = -n', abs(g - gp - n) + abs(n2 + n))
N3, M3 = above(tau + 2)
n3 = gg(tau + 2, dot(mp_, N3))      # r is the same at tau + 2, so the row m_+ is the same
dn = abs(n3 - exp(1j*pi/6)*n)
ok = dn > mpf('0.001'); results.append(ok)
print(('PASS  ' if ok else 'FAIL  ') + '4  Remark 5.4 (b): |n(tau+2) - e^{pi i/6} n(tau)| = ' + mp.nstr(dn, 6) + ' (not zero), |n(tau)| = ' + mp.nstr(abs(n), 6))
print('        mu_+ = ' + mp.nstr(mup, 12) + ',  mu_- = ' + mp.nstr(mum, 12))

# ---------------- below the axis ----------------
Pi = lambda t: qp(-t, t*t)
fN = lambda v, t: sum((-1)**j*t**(2*j*j)*v**j/qp(t*t, t*t, j) for j in range(J))
th = lambda j, t: sum(t**(-n*n) for n in range(-j, j+1))
ps = lambda j, t: sum((-1)**n*t**(-n*(n+1)) for n in range(0, j+1)) if j >= 0 else 0
Sg = lambda g, t: sum((-1)**k*t**(2*k*k+3*k+1)*g(k, t)/(qp(t*t, t*t, k)*(1+t**(2*k+1))) for k in range(J))
onef = lambda k, t: 1
ft = lambda t: -sum(epp[n % 4]*t**(-n*(n+1)//2)*sum(t**(m*m)/qp(t*t, t*t, m) for m in range(n+1, J)) for n in range(34))
Th1 = lambda t: sum((-1)**j*t**(2*j*j+j)*th(j, t)/qp(t*t, t*t, j) for j in range(J))
Th2 = lambda t: sum((-1)**j*t**(2*j*j+3*j+1)*th(j+1, t)/qp(t*t, t*t, j) for j in range(J))
Delta = lambda t: Sg(th, t)/(Pi(t)*qp(t*t, t*t))
def below(tau):
    b = sqrt(tau); R = exp(-1j*pi*tau); P = exp(1j*pi/tau); sig = -1j/(2*tau)
    phis = lambda s: qp(-R*exp(2*pi*tau*s), R*R)/qp(-P*exp(2*pi*s), P*P)       # 1/Phi_b(bs), Part III (11.1)
    T = 7/sqrt(sig.real); pts = linspace(-T, T, 57)
    def Iint(a): return b*sig*quad(lambda x: exp(-1j*pi*tau*(x*sig)**2 + 2*pi*a*(x*sig))*phis(x*sig), pts)
    def Jint(a1, eta=mpf('-0.25')):
        def f(x):
            s = x*sig + 1j*eta
            return exp(-1j*pi*tau*s*s + 2*pi*a1*s)*phis(s)/(1 - exp(2*pi*s))
        return b*sig*quad(f, pts)
    nu = (1j/b)*exp(2j*pi*tau/48)*exp(1j*pi/(24*tau)); a1 = (1+tau)/2
    N = [nu*Jint(a1), nu*Jint(a1+tau)]
    Iv = {'a1-1': Iint(a1-1), 'a1': Iint(a1), 'a1+tau-1': Iint(a1+tau-1), 'a1+tau': Iint(a1+tau)}
    M = [[nu*Iv['a1-1'], -nu*Iv['a1']/P], [nu*Iv['a1+tau-1'], -nu*Iv['a1+tau']/P]]
    return N, M, Iv, Iint
muhalf = lambda tau: quad(lambda s: exp(-1j*pi*tau*s*s)/cosh(pi*s), linspace(0, 14, 29))
def mu_int(c, tau): return quad(lambda s: exp(-1j*pi*tau*s*s + 2*pi*c*s)/(1 + exp(2*pi*s)), linspace(-14, 14, 57))
for tau in (mpc('0.3', '-0.9'), mpc('-0.4', '-0.7')):
    print('--- below the axis, tau = ' + mp.nstr(tau, 3))
    taup = -1/tau; b = sqrt(tau)
    R = exp(-1j*pi*tau); P = exp(1j*pi/tau)
    Rp = lambda a: exp(-1j*pi*a*tau); Pp = lambda a: exp(1j*pi*a/tau)
    N, M, Iv, Iint = below(tau); N2, M2, Iv2, Iint2 = below(taup)
    c = exp(1j*pi/4)/b; c2 = exp(1j*pi/4)/sqrt(taup)
    chk('1  Proposition 2.1 (ii): det M (below), and c c\' = -1', abs(M[0][0]*M[1][1]-M[0][1]*M[1][0] + Rp(4*third)*Pp(-4*third)/tau) + abs(c*c2 + 1))
    al = mpc('0.3', '0.2')
    def Hn(y, tp):
        t = tp(1); return sum(y**m*tp(mpf(m*m)/2)/qp(t*t, t*t, m) for m in range(J))
    y = exp(1j*pi*al*tau)*R
    He = (Hn(y, Rp) + Hn(-y, Rp))/2; Ho = (Hn(y, Rp) - Hn(-y, Rp))/2
    cst = exp(-1j*pi/4)/sqrt(2)*Rp(mpf(1)/12)*Pp(-mpf(1)/12)
    chk('5  Lemma 6.2 at alpha = 0.3 + 0.2i', Iint(al*tau) - cst*exp(-1j*pi*al*al*tau/2)*(Hn(exp(1j*pi*al), Pp)*He - Hn(-exp(1j*pi*al), Pp)*Ho))
    Vp = lambda t: [A1f(t), t*A0f(t)]; Vm = lambda t: [B1f(t), -t*B0f(t)]
    rho_m = c*Rp(sixth)*Pp(-sixth); rho_p = 1j*rho_m
    rho_m2 = c2*Pp(sixth)*Rp(-sixth); rho_p2 = 1j*rho_m2
    chk('6  Theorem 6.3 (i): M V_+-(P) = rho_+- V_+-(R)', dd(mv(M, Vp(P)), [rho_p*x for x in Vp(R)]) + dd(mv(M, Vm(P)), [rho_m*x for x in Vm(R)]))
    chk('6  Theorem 6.3 (ii): rho_+ rho_+\' = 1, rho_- rho_-\' = -1', abs(rho_p*rho_p2 - 1) + abs(rho_m*rho_m2 + 1))
    itm = exp(-1j*pi/4)/b       # (i tau)^{-1/2}
    mh = muhalf(tau)
    e = abs(mu_int(tau/2, tau) - Rp(mpf(1)/4)*(itm + 1j)/2) + abs(mu_int(3*tau/2, tau) - R*R*mu_int(tau/2, tau) - 1j*Rp(mpf(5)/4)) \
        + abs(mu_int(mpf(1)/2 + tau, tau) + R*mh - Rp(mpf(3)/4)) + abs(mu_int(mpf(1)/2, tau) - mh) + abs(itm + 1j*c)
    chk('7  Lemma 7.1', e)
    nvec = [fN(R, R), -R*R*fN(R**3, R)]
    q0 = [-sum((-1)**j*R**(2*j*j+j)*ps(j-1, R)/qp(R*R, R*R, j) for j in range(J)), R*R*sum((-1)**j*R**(2*j*j+3*j)*ps(j, R)/qp(R*R, R*R, j) for j in range(J))]
    q1 = [sum((-1)**j*R**(2*j*j+j)*(th(j, R)-1)/qp(R*R, R*R, j) for j in range(J))/2, -R*R*sum((-1)**j*R**(2*j*j+3*j)*(th(j+1, R)-1)/qp(R*R, R*R, j) for j in range(J))/2]
    S1 = Sg(onef, P); Sth = Sg(th, P)
    CP = -1j*Pp(-mpf(1)/4)*S1/qp(P*P, P*P)
    Lam = -1j*Rp(mpf(1)/4)*mh/qp(-P, P*P) + Rp(mpf(1)/4)*Pp(-mpf(1)/4)/2*(S1 - c*Sth)/qp(P*P, P*P)
    nub = 1j*Pp(mpf(1)/24)*Rp(-mpf(1)/24)
    form = [nub*(Lam*nvec[i] - 1j*q0[i]/qp(-P, P*P) + 1j*Rp(mpf(1)/4)*CP*q1[i]) for i in range(2)]
    chk('8  Theorem 7.2: N by quadrature against the sums', dd(N, form))
    pref = b*Rp(mpf(1)/4)*Pp(-mpf(1)/4)/(2*qp(P*P, P*P))
    e = abs(Iv['a1'] - pref*(fN(P, P)*Th1(R) - c*fN(R, R)*Th1(P))) + abs(Iv['a1-1'] - pref*(c*fN(R, R)*Th2(P) - P*fN(P**3, P)*Th1(R)))
    chk('9  Lemma 8.4', e)
    def comps(Nv, t):
        vp, vmm = Vp(t), Vm(t); det = vp[0]*vmm[1]-vp[1]*vmm[0]
        return (Nv[0]*vmm[1]-Nv[1]*vmm[0])/det, (vp[0]*Nv[1]-vp[1]*Nv[0])/det
    npl, nmi = comps(N, R); npl2, nmi2 = comps(N2, P)
    chk('10 Theorem 9.1 (i): n_-', nmi - (ft(R) - rho_m*ft(P))/2)
    f2 = Rp(-mpf(1)/12)*qp(-R, R*R)**2
    chk('10 Theorem 9.1 (ii): n_+', npl - (Rp(sixth)/f2*mh + Delta(R)/2 - rho_p*Delta(P)/2))
    chk('10 Theorem 9.1 (iii): n_+ + rho_+ n_+\' = 0, with n_+\' from a second quadrature', npl + rho_p*npl2)
    lhs = [N[i] + mv(M, N2)[i] for i in range(2)]
    chk('10 Corollary 9.2 (i): N + M N\' = t(R) V_-(R)', dd(lhs, [ft(R)*x for x in Vm(R)]))
    print('        n_+ = ' + mp.nstr(npl, 12) + ',  n_- = ' + mp.nstr(nmi, 12) + ',  t(R) = ' + mp.nstr(ft(R), 12))
print('%d checks, %d passed; %.0f s' % (len(results), sum(results), time.time() - t0))
