"""The law (Q2) of chi_0, chi_1 used by Theorem 17 (v24), against Andersen-Anderson, arXiv:2509.02777v1, Lemma 2.4
(after N. Andersen, Res. Number Theory 2 (2016), Lemma 5). Claude Opus 5.5, 6 Dec 2026, own code.

K := H^(5,1) + H^(5,2) is, by Lemma 2.4, a vector-valued harmonic Maass form of weight 1/2 for the Weil representation of
L(60) = (Z, -120xy). With the replacements of Lemma 2.4 (f0 -> -psi0, f1 -> -psi1, F0 - 1 -> -phi0(-q)/2, F1 -> q^-1 phi1(-q)/2)
its components are, by (R1)-(R4) of v24:
  even h (= +-2, +-4 mod 10):  -X0(2tau), -X1(2tau) + completion,   X0(s) = e(-s/120)(chi0(e(s)) - 2), X1(s) = e(71 s/120) chi1(e(s)),
  odd  h (= +-1, +-3 mod 10):  -(a_h X0(tau/2) + b_h z X0((tau+1)/2))/2 + completion  (z = e(1/240) resp. e(-71/240)).
So the S-law of K, read on the components h = 2 and h = 14, is a law that sends X at -2/tau to X at tau/2: the law (Q2).

  Normalisation. Vc below is i sqrt(2N) times the integral; the paper prints i/sqrt(2N) (checked on the rendered page 8; the
  text extraction had lost the fraction bar, which first read as i sqrt(2N)), so the printed V_{N,a} is Vc/(2N) = Vc/120.
  Footnote 3 of the paper (V against Zwegers' R) holds exactly with the printed V (`check_aa_footnote.py`). With the printed V
  the law holds exactly (30 digits) for the completion terms +V on f0, f1 as printed, but -(1/2) a_h V on F0, F1 (printed: +),
  and for H^(5,2) half of all of these. Found by fitting one factor per class of h (1/120, 1/120, -1/120, -1/120 for H^(5,1),
  half for H^(5,2), residual 1e-29), then imposed. So, against the printed Lemma 2.4 (page 10, rendered and read): the sign of
  the completion of F0, F1, and a factor 1/2 in the completions of psi0, psi1, phi0, phi1 (equivalently a factor 2 in their
  holomorphic replacements). Both are slips in the restatement: Andersen 2016 (arXiv:1604.05294, read) prints exactly the
  completions found here (`check_andersen2016.py`). The holomorphic parts, a_h, b_h, the roots of unity and the Weil representation are as printed. (A first version of this script had (-q;q)_n
  computed as prod(1 - (-q)^k), which is wrong for even k; fixed. With it the fit had a residual of 1e-13.)
  1. Lemma 2.4 itself: K(-1/tau) = sqrt(tau) rho(S) K(tau) for all 120 components, numerically (all functions from their own
     q-series f0, f1, F0, F1, psi0, psi1, phi0, phi1; completions V_{60,h} in closed form with erfc), two points, 25 digits.
  2. The reduction: the coefficients of rho(S) on the components h = 2, 14, collected by function. Those of X(2tau) and of
     X((tau+1)/2) vanish; those of X(tau/2) form, with sigma = tau/2, the matrix -[[c-, c+], [c+, -c-]] of (Q2), where
     c- = (2/sqrt5) sin(pi/5) (-i sigma)^(-1/2), c+ = (2/sqrt5) sin(2pi/5) (-i sigma)^(-1/2).
  3. The completed (Q2): Xt(sigma) = -[[c-,c+],[c+,-c-]] Xt(-1/sigma), and its holomorphic part is (Q2) with the Mordell
     integrals L(1/5, 10t), L(2/5, 10t) of v24 (t = -pi i sigma), two points.
"""
from mpmath import mp, mpf, mpc, exp, pi, sqrt, erfc, quad, cosh, inf, nstr
mp.dps = 30
e = lambda x: exp(2j*pi*x)
TOL = mpf(10)**-22
def qp_terms(q, n, step, start, sign=1):               # (sign*q^start; q^step)_n = prod (1 - sign q^(start+step i))
    p = mpc(1)
    for i in range(n): p *= 1 - sign*q**(start + step*i)
    return p
M = 60
def f0(q):   return sum(q**(n*n)/qp_terms(q, n, 1, 1, -1) for n in range(M))      # sum q^{n^2}/(-q;q)_n
def f1(q):   return sum(q**(n*n + n)/qp_terms(q, n, 1, 1, -1) for n in range(M))
def F0(q):   return sum(q**(2*n*n)/qp_terms(q, n, 2, 1) for n in range(M))
def F1(q):   return sum(q**(2*n*n + 2*n)/qp_terms(q, n + 1, 2, 1) for n in range(M))
def phi0(q): return sum(q**(n*n)*qp_terms(q, n, 2, 1, -1) for n in range(M))       # (-q;q^2)_n
def phi1(q): return sum(q**((n + 1)**2)*qp_terms(q, n, 2, 1, -1) for n in range(M))
def psi0(q): return sum(q**((n + 1)*(n + 2)//2)*qp_terms(q, n, 1, 1, -1) for n in range(M))
def psi1(q): return sum(q**(n*(n + 1)//2)*qp_terms(q, n, 1, 1, -1) for n in range(M))
def chi0(q): return sum(q**n/qp_terms(q, n, 1, n + 1) for n in range(M))
def chi1(q): return sum(q**n/qp_terms(q, n + 1, 1, n + 1) for n in range(M))
# closed form: int_0^inf e^{-c s}/sqrt(2y+s) ds = e^{2yc} sqrt(pi/c) erfc(sqrt(2yc)); times e^{-c y} from theta at Im = y
def Vc(Nn, a, tau):
    x, y = tau.real, tau.imag; s = mpc(0)
    for k in range(-40, 41):
        n = a + 2*Nn*k
        c = pi*n*n/(2*Nn)
        s += n*e(-n*n*x/(4*Nn))*exp(-c*y)*exp(2*y*c)*sqrt(pi/c)*erfc(sqrt(2*y*c))
    return -sqrt(2*Nn)*s
# check the closed form against quadrature once
tau0 = mpc('0.21', '0.74'); x0, y0 = tau0.real, tau0.imag
th = lambda z: sum((1 + 120*k)*e((1 + 120*k)**2*z/240) for k in range(-6, 7))
vq = -sqrt(120)*quad(lambda s: th(-x0 + 1j*(y0 + s))/sqrt(2*y0 + s), [0, 1, 5, inf])
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= ok; print(('ok   ' if ok else 'FAIL ') + name, flush=True)
report('V_{60,1} closed form = quadrature of the defining integral (%s)' % nstr(abs(vq - Vc(60, 1, tau0)), 3), abs(vq - Vc(60, 1, tau0)) < TOL)
E0 = [h for h in range(1, 60) if h % 10 in (2, 8) and h % 4 != 0 and h % 3 != 0 and h % 5 != 0]
E1 = [h for h in range(1, 60) if h % 10 in (4, 6) and h % 4 != 0 and h % 3 != 0 and h % 5 != 0]
O0 = [h for h in range(1, 60) if h % 10 in (1, 9) and h % 3 != 0]
O1 = [h for h in range(1, 60) if h % 10 in (3, 7) and h % 3 != 0]
a_ = lambda h: 1 if h < 30 else -1
b_ = lambda h: 1 if h % 60 in (1, 59, 13, 47) else -1
def tilde(tau, which):                                 # the completed functions of Lemma 2.4 at tau, with the normalisation found
    # here: the completion terms are lam*V_{60,h} on f, psi and -lam*V on F, phi, lam = 1/(2N) = 1/120 in H^(5,1), 1/240 in H^(5,2)
    # (as printed: +V and +V/2·a_h with V_{N,a} = i sqrt(2N) int ...; see the docstring)
    lam = mpf(1)/120 if which == 1 else mpf(1)/240
    q = e(tau); Q = lambda c: e(c*tau)
    VE0 = lam*sum(Vc(60, h, tau) for h in E0); VE1 = lam*sum(Vc(60, h, tau) for h in E1)
    VO0 = -lam*sum(a_(h)*Vc(60, h, 2*tau) for h in O0)/2; VO1 = -lam*sum(a_(h)*Vc(60, h, 2*tau) for h in O1)/2
    if which == 1:
        return {'f0': Q(-mpf(1)/60)*f0(q) + VE0, 'f1': Q(mpf(11)/60)*f1(q) + VE1,
                'F0': Q(-mpf(1)/120)*(F0(q) - 1) + VO0, 'F1': Q(mpf(71)/120)*F1(q) + VO1}
    return {'psi0': -Q(-mpf(1)/60)*psi0(q) + VE0, 'psi1': -Q(mpf(11)/60)*psi1(q) + VE1,
            'phi0': Q(-mpf(1)/120)*(-phi0(-q)/2) + VO0, 'phi1': Q(mpf(71)/120)*(phi1(-q)/(2*q)) + VO1}
def Hvec(tau, which):                                  # which = 1: H^(5,1); 2: H^(5,2); components indexed mod 120
    T = tilde(tau, which); T2 = tilde(tau/2, which); T21 = tilde((tau + 1)/2, which)
    n = {1: ('f0', 'f1', 'F0', 'F1'), 2: ('psi0', 'psi1', 'phi0', 'phi1')}[which]
    H = [mpc(0)]*120
    def put(h, v): H[h % 120] += v; H[(-h) % 120] -= v
    for h in E0: put(h, T[n[0]])
    for h in E1: put(h, T[n[1]])
    for h in O0: put(h, -(a_(h)*T2[n[2]] + b_(h)*e(mpf(1)/240)*T21[n[2]]))
    for h in O1: put(h, -(a_(h)*T2[n[3]] + b_(h)*e(-mpf(71)/240)*T21[n[3]]))
    return H
def rhoS(Hv):
    return [e(mpf(1)/8)/sqrt(120)*sum(e(mpf(h*beta)/120)*Hv[h] for h in range(120)) for beta in range(120)]
for tau in (mpc('0.25', '0.9'), mpc('-0.4', '1.1')):
    for which in (1, 2):
        lhs = Hvec(-1/tau, which); rhs = [sqrt(tau)*v for v in rhoS(Hvec(tau, which))]
        err = max(abs(a - b) for a, b in zip(lhs, rhs)); size = max(abs(a) for a in lhs)
        report('1. Lemma 2.4, H^(5,%d)(-1/tau) = sqrt(tau) rho(S) H^(5,%d)(tau), tau = %s: max error %s (entries up to %s)' % (which, which, nstr(tau, 3), nstr(err, 3), nstr(size, 3)), err < TOL)
# 2. the reduction, exactly in the cyclotomic sense (numerically to 30 digits): coefficient of each function in components 2 and 14
# K components: even h: -X0(2tau) [h in +-E0], -X1(2tau) [+-E1]; odd h: -(a_h X0(tau/2) + b_h z0 X0((tau+1)/2))/2, same for X1 with z1
z0, z1 = e(mpf(1)/240), e(-mpf(71)/240)
def coeffs(beta):
    C = {k: mpc(0) for k in ('X0(2t)', 'X1(2t)', 'X0(t/2)', 'X1(t/2)', 'X0((t+1)/2)', 'X1((t+1)/2)')}
    w = lambda h: e(mpf(1)/8)/sqrt(120)*(e(mpf(h*beta)/120) - e(mpf(-h*beta)/120))
    for h in E0: C['X0(2t)'] += -w(h)
    for h in E1: C['X1(2t)'] += -w(h)
    for h in O0: C['X0(t/2)'] += -a_(h)*w(h)/2; C['X0((t+1)/2)'] += -b_(h)*z0*w(h)/2
    for h in O1: C['X1(t/2)'] += -a_(h)*w(h)/2; C['X1((t+1)/2)'] += -b_(h)*z1*w(h)/2
    return C
C2, C14 = coeffs(2), coeffs(14)
zero = all(abs(C[k]) < TOL for C in (C2, C14) for k in ('X0(2t)', 'X1(2t)', 'X0((t+1)/2)', 'X1((t+1)/2)'))
report('2. on components 2 and 14 the coefficients of X(2 tau) and X((tau+1)/2) vanish', zero)
# component 2 of K(-1/tau) is -X0(-2/tau); so -X0(-1/sigma) = sqrt(tau)[C2 X0(sigma) + ...], sigma = tau/2; (Q2) solved for X(-1/sigma):
# X(-1/sigma) = -Minv X(sigma) + ..., M = (-i sigma)^(-1/2) (2/sqrt5)[[s1, s2], [s2, -s1]], M^2 = (-i sigma)^(-1)... compare numerically at a point
s1, s2 = mp.sin(pi/5), mp.sin(2*pi/5)
ok = True
for tau in (mpc('0.25', '0.9'), mpc('-0.4', '1.1'), mpc('0.03', '0.6')):
    sig = tau/2
    A = [[-sqrt(tau)*C2['X0(t/2)'], -sqrt(tau)*C2['X1(t/2)']], [-sqrt(tau)*C14['X0(t/2)'], -sqrt(tau)*C14['X1(t/2)']]]   # X(-1/sig) = A X(sig)
    Mq = [[(-1j*sig)**mpf(-0.5)*2/sqrt(5)*s1, (-1j*sig)**mpf(-0.5)*2/sqrt(5)*s2], [(-1j*sig)**mpf(-0.5)*2/sqrt(5)*s2, -(-1j*sig)**mpf(-0.5)*2/sqrt(5)*s1]]
    # (Q2) completed: X(sig) = -Mq X(-1/sig)  <=>  X(-1/sig) = -Mq^{-1} X(sig); Mq^2 = (4/5)(s1^2+s2^2)/(-i sig) I = 1/(-i sig) I
    Minv = [[Mq[i][j]*(-1j*sig) for j in range(2)] for i in range(2)]
    ok &= all(abs(A[i][j] + Minv[i][j]) < TOL for i in range(2) for j in range(2))
report('2. the coefficients of X(tau/2) give X(-1/sigma) = -[[c-, c+], [c+, -c-]]^(-1) X(sigma): the matrix of (Q2), three tau', ok)
# 3. completed (Q2) directly, and its holomorphic part with v24's Mordell integrals
def Lint(r, al): return quad(lambda x: exp(-3*al*x*x/2)*(cosh((3*r - 2)*al*x) + cosh((3*r - 1)*al*x))/cosh(3*al*x/2), [0, inf])
ok = True; ok_h = True
for sig in (mpc('0.15', '0.55'), mpc('-0.1', '0.7')):
    def Xt(s):
        T1, T2_ = tilde(s, 1), tilde(s, 2)             # completed X = 2(F~ + phi~): completion -(1/80) sum a_h V_{60,h}(2s)
        return [2*(T1['F0'] + T2_['phi0']), 2*(T1['F1'] + T2_['phi1'])]
    def Xh(s):
        q = e(s); return [e(-s/120)*(chi0(q) - 2), e(71*s/120)*chi1(q)]
    c_m = 2/sqrt(5)*s1*(-1j*sig)**mpf(-0.5); c_p = 2/sqrt(5)*s2*(-1j*sig)**mpf(-0.5)
    a, b = Xt(sig), Xt(-1/sig)
    ok &= abs(a[0] + c_m*b[0] + c_p*b[1]) < TOL and abs(a[1] + c_p*b[0] - c_m*b[1]) < TOL
    a, b = Xh(sig), Xh(-1/sig); t = -1j*pi*sig
    ok_h &= abs(a[0] + c_m*b[0] + c_p*b[1] + sqrt(135*t/pi)*Lint(mpf(1)/5, 10*t)) < TOL
    ok_h &= abs(a[1] + c_p*b[0] - c_m*b[1] + sqrt(135*t/pi)*Lint(mpf(2)/5, 10*t)) < TOL
report('3. completed (Q2) from the completions of Lemma 2.4, two sigma', ok)
report('3. its holomorphic part is (Q2) as quoted in v24, with L(1/5,10t), L(2/5,10t), two sigma', ok_h)
print('ALL OK' if ok_all else 'SOME CHECK FAILED')
