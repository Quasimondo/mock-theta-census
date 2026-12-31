#!/usr/bin/env python3
"""Part VI (the free half of the sign twist): checks of the statements with integrals.
Python 3 with mpmath, 22 digits; run without arguments; about a minute.

All integrals are computed by quadrature: the Mordell integrals from their definitions, the
kernel integrals N and the state integrals M below the axis in the form of Part III, Lemma 11.1.

 A  Section 4: Lemma 4.3, Proposition 4.5, Theorem 4.1, Corollary 4.2
 B  Sections 2 and 5: (V1), Theorem 5.1 (i), (ii), and the 'if' of (iii)
 C  Section 6: Lemma 6.4 (a), (b), Proposition 6.7, Theorems 6.1, 6.3, Corollary 6.2
 D  Section 7: Proposition 7.8 (a)
 E  Section 8: McIntosh's second formula and Hikami's formula in the notation of the paper
"""
from mpmath import mp, mpf, mpc, exp, pi, sqrt, quad, qp, cosh, linspace
import time
mp.dps = 22
t0 = time.time(); results = []
def chk(name, err, tol=mpf(10)**(-18)):
    ok = abs(err) < tol; results.append(ok)
    print(('PASS  ' if ok else 'FAIL  ') + name + '   [' + mp.nstr(abs(err), 3) + ']')
def chk_true(name, cond, note=''):
    results.append(bool(cond)); print(('PASS  ' if cond else 'FAIL  ') + name + ('   [' + note + ']' if note else ''))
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
sh = lambda R: phi(R)*(qp(R, R*R)**8 - 16*R*qp(-R*R, R*R)**8)/qp(-R, R*R)**4
Zf = lambda R: R/qp(-R, R*R)**24
def below(tau):     # N and M of Part V, (2.4), below the axis, as in Part III, Lemma 11.1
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
Theta = lambda q: jj(-1, q)
def sa(v, q): return exp(1j*pi*v)*sum(q**(n*(n+1)//2)/(1 + exp(2j*pi*v)*q**n) for n in range(-45, 46))
mv = lambda M, v: [M[0][0]*v[0]+M[0][1]*v[1], M[1][0]*v[0]+M[1][1]*v[1]]

for tau in (mpc('0.3', '-0.9'), mpc('-0.4', '-0.7')):
    print('--- tau = ' + mp.nstr(tau, 3))
    u = -tau; R = exp(-1j*pi*tau); P = exp(1j*pi/tau); q = R*R
    Rp = lambda a: exp(-1j*pi*a*tau); Pp = lambda a: exp(1j*pi*a/tau)
    c = exp(1j*pi/4)/sqrt(tau); isq = -1j*c
    rho_m = c*Rp(mpf(1)/6)*Pp(-mpf(1)/6); rho_p = 1j*rho_m
    # A
    h = lambda w: quad(lambda s: exp(1j*pi*u*s*s - 2*pi*w*s)/cosh(pi*s), linspace(-14, 14, 57))
    w = mpc('0.23', '0.31')
    chk('A1  Lemma 4.3 (a), (b)', abs(h(w)+h(w+1) - 2*isq*exp(1j*pi*(w+0.5)**2/u)) + abs(h(w) + exp(-2j*pi*w - 1j*pi*u)*h(w+u) - 2*exp(-1j*pi*w - 1j*pi*u/4)))
    Af = lambda w: exp(1j*pi*w)*sum(R**(n*(n+1))/(1 - exp(2j*pi*w)*R**(2*n)) for n in range(-40, 41))
    Bf = lambda w: exp(1j*pi*w/u)*sum((-1)**n*P**(n*n)/(1 - exp(2j*pi*w/u)*P**(2*n)) for n in range(-40, 41))
    Th0 = jj(-1, q); Th1 = jj(P, P*P)
    F = lambda w: -2j*Rp(-mpf(1)/4)*Af(w)/Th0 + 2*Pp(mpf(1)/4)*isq*exp(1j*pi*(w-0.5)**2/u)*Bf(w)/Th1
    chk('A2  Proposition 4.5 at a complex w', h(w-0.5) - F(w))
    muh = quad(lambda s: exp(-1j*pi*tau*s*s)/cosh(pi*s), linspace(0, 14, 29))
    chk('A3  Theorem 4.1, first form', muh - Rp(-mpf(1)/4)*fm(R*R) + 1j*c*Pp(-mpf(1)/4)*m(1, P*P, P))
    chk('A4  Theorem 4.1, second form', muh - Rp(-mpf(1)/4)*fm(R*R) + 1j*c*Pp(-mpf(1)/4)*fm(P*P) + Rp(-mpf(1)/4)*phi(R)**4/(4*qp(R*R, R*R)**3))
    Om = lambda t: 2*fm(t*t)/Pi(t)**2 - Pi(t)**6*qp(t*t, t*t)/4
    f2R = Rp(-mpf(1)/12)*Pi(R)**2
    H1 = lambda Rv, Rm16, f2: Rm16*f2*Om(Rv)/2
    chk('A5  Corollary 4.2: both formulas', abs(Rp(mpf(1)/6)/f2R*muh - Om(R)/2 + rho_p*Om(P)/2) + abs(muh - H1(R, Rp(-mpf(1)/6), f2R) + 1j*c*H1(P, Pp(-mpf(1)/6), Pp(-mpf(1)/12)*Pi(P)**2)))
    # B
    N, M = below(tau)
    vp, vmm = Vp(R), Vm(R); det = vp[0]*vmm[1]-vp[1]*vmm[0]
    npl = (N[0]*vmm[1]-N[1]*vmm[0])/det
    MVp = mv(M, Vp(P)); MVm = mv(M, Vm(P))
    chk('B1  (V1): M V_+(P) = rho_+ V_+(R), M V_-(P) = rho_- V_-(R)', max(abs(MVp[i] - rho_p*vp[i]) + abs(MVm[i] - rho_m*vmm[i]) for i in range(2)))
    chk('B2  Theorem 5.1 (i): n_+ = [W(R) - rho_+ W(P)]/2', npl - (W(R) - rho_p*W(P))/2)
    GR, GP = Gv(R), Gv(P); MG = mv(M, GP)
    chk('B3  Theorem 5.1 (ii): N = G(R) - M G(P)', max(abs(N[i] - GR[i] + MG[i]) for i in range(2)))
    sR, sP = Zf(R)*sh(R), Zf(P)*sh(P)
    G1R = [GR[i] + sR*vp[i]/2 for i in range(2)]; G1P = [GP[i] + sP*Vp(P)[i]/2 for i in range(2)]; MG1 = mv(M, G1P)
    chk('B4  Theorem 5.1 (iii), Theorem 7.3, the \'if\': W + Z s^h gives a solution', max(abs(N[i] - G1R[i] + MG1[i]) for i in range(2)))
    # C
    K = lambda w: quad(lambda x: exp(2j*pi*u*x*x - 4*pi*w*x)*cosh(pi*x)/cosh(2*pi*x), linspace(-10, 10, 41))
    w = mpc('0.13', '0.21')
    chk('C1  Lemma 6.4 (a)', K(w)+K(w+1) - (1/sqrt(-2j*u))*(exp(2j*pi*(w+0.25)**2/u) + exp(2j*pi*(w+0.75)**2/u)))
    chk('C2  Lemma 6.4 (b)', K(w) + exp(-4j*pi*w)/R**2*K(w+u) - (Rp(-mpf(1)/8)*exp(-1j*pi*w) + Rp(-mpf(9)/8)*exp(-3j*pi*w))/sqrt(2))
    Cf = lambda w: 1j*sa(w, -R); Df = lambda w: sa(w/u, -P)
    F2 = lambda w: -1j*Rp(-mpf(1)/8)*Cf(w)/(sqrt(2)*Theta(-R)) + (1/sqrt(-2j*u))*Pp(-mpf(1)/8)*exp(2j*pi*w*w/u)*Df(w)/Theta(-P)
    chk('C3  Proposition 6.7 at two complex w', abs(K(w) - F2(w)) + abs(K(mpc('-0.4', '0.1')) - F2(mpc('-0.4', '0.1'))))
    N2f = lambda uu: sqrt(2)*quad(lambda x: exp(1j*pi*uu*x*x/2)*cosh(pi*x/2)/cosh(pi*x), linspace(0, 24, 49))
    N2 = N2f(u)
    chk('C4  N_2 = sqrt2 K(0)', N2 - sqrt(2)*K(0))
    chk('C5  Theorem 6.1', Rp(-mpf(1)/8)*fm(-R) + isq*Pp(-mpf(1)/8)*fm(-P) - N2)
    def g2(w_):
        if w_.imag >= 1: return sum(mm*[0, 1, 0, 1, 0, -1, 0, -1][mm % 8]*exp(1j*pi*mm*mm*w_/8) for mm in range(1, 60, 2))
        return (-1j*w_)**(-mpf(3)/2)*g2(-1/w_)
    k2 = exp(-1j*pi/4)/(2*sqrt(2))
    per = 1j*quad(lambda y: g2(mpc(0, y))*(1j*y + u)**(-mpf(1)/2), [0, 0.1, 0.2, 0.5, 1, 2, 4, 8, 16, 32, 64, 128, 256])
    chk('C6  Corollary 6.2: N_2 = k_2 times the period integral of g_2', N2 - k2*per)
    chk('C7  Theorem 6.3, n_+ from the kernel integrals', npl - (s0(R)/2 - rho_p*s0(P)/2 + Rp(mpf(1)/8)*qp(-R, R*R)*N2/2))
    # D
    chk('D1  Proposition 7.8 (a)', W(R) - rho_p*qp(-P, P*P)*fm(-P) - s0(R) - Rp(mpf(1)/8)*qp(-R, R*R)*N2)
    chk_true('D2  |N_2(u)| <= 1', abs(N2) <= 1, '|N_2| = ' + mp.nstr(abs(N2), 5))
    # E
    N2d = N2f(-1/u)
    chk('E1  N_2(-1/u) = (-iu)^(1/2) N_2(u)', N2d - N2/isq)
    Nn = 200
    mu = lambda qq: sum((-1)**n*qq**(n*n)*qp(qq, qq*qq, n)/qp(-qq*qq, qq*qq, n)**2 for n in range(Nn))
    Am = lambda qq: sum(qq**((n+1)**2)*qp(-qq, qq*qq, n)/qp(qq, qq*qq, n+1)**2 for n in range(Nn))
    chk('E2  McIntosh\'s second formula in the notation of the paper: R^(-1/8) A(R) = (-iu)^(-1/2) P^(-1/8) mu(-P)/4 - N_2(u)/2', Rp(-mpf(1)/8)*Am(R) - isq/4*Pp(-mpf(1)/8)*mu(-P) + N2/2)

print('--- real alpha (Section 8)')
Nn = 200
mu = lambda qq: sum((-1)**n*qq**(n*n)*qp(qq, qq*qq, n)/qp(-qq*qq, qq*qq, n)**2 for n in range(Nn))
Am = lambda qq: sum(qq**((n+1)**2)*qp(-qq, qq*qq, n)/qp(qq, qq*qq, n+1)**2 for n in range(Nn))
h1 = lambda q: sum(qp(-q, q, 2*n)*q**n/qp(q, q*q, n+1)**2 for n in range(400))
for al in (mpf('0.8'), mpf('1.3'), mpf('2.5')):
    q = exp(-al); q1 = exp(-pi**2/al)
    Kal = quad(lambda x: exp(-al*x*x/2)*cosh(al*x/2)/cosh(al*x), linspace(0, 40, 41))
    chk('E3  McIntosh\'s second formula as printed, alpha = ' + mp.nstr(al, 3), q**(-mpf(1)/8)*Am(q) - sqrt(pi/(16*al))*q1**(-mpf(1)/8)*mu(-q1) + sqrt(al/(2*pi))*Kal)
    lhs = quad(lambda x: exp(-al*x*x)/cosh(al*x), linspace(-40, 40, 81))
    chk('E4  Hikami\'s (19) as printed, alpha = ' + mp.nstr(al, 3), lhs + 4*sqrt(pi/al)*q**(mpf(3)/4)*h1(q) - (pi/al)*q1**(-mpf(1)/4)*(mu(q1*q1) - qp(q1*q1, q1*q1)**5/(2*qp(q1**4, q1**4)**4)))
    tau = -1j*pi/al
    muh = quad(lambda s: exp(-1j*pi*tau*s*s)/cosh(pi*s), linspace(0, 40, 41))
    chk('E5  the left side of (19) is (2 pi/alpha) mu(1/2; tau) at tau = -i pi/alpha, and (19) with 2 fm(q_1^2), alpha = ' + mp.nstr(al, 3),
        abs(lhs - 2*pi/al*muh) + abs(muh - q1**(-mpf(1)/4)*fm(q1*q1) + 2*sqrt(al/pi)*q**(mpf(3)/4)*h1(q)))

print('\n%d checks, %d passed, %d failed; %.0f s' % (len(results), sum(results), len(results) - sum(results), time.time() - t0))
