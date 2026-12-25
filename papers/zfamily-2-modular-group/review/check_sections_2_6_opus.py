# Independent check of Part II, Sections 2-6 (Claude Opus 5.5, 25 Dec 2026). Own code; nothing from anc/.
# Phi_b from the products (Im x > 0) or from Phi_b = Phi_{1/b} (Im x < 0); state integrals by quadrature on L.
# Usage: python3 check_sections_2_6_opus.py head tail lower   (head ~2 min, tail ~40 min, lower ~60 min)
from mpmath import mp, mpf, mpc, exp, pi, sqrt, quad, matrix, det, inverse, conj, mnorm, inf
mp.dps = 20
I1 = mpc(0, 1)
def qp(a, q, N=3000):
    r = mpc(1)
    for k in range(N):
        t = a*q**k; r *= 1 - t
        if abs(t) < mpf(10)**(-mp.dps-5): break
    return r
def Phi(y, x):
    if x.imag > 0:
        b = sqrt(x); q = exp(2*pi*I1*x); p = exp(-pi*I1/x)
        return qp(-exp(pi*I1*x)*exp(2*pi*b*y), q)/qp(-p*exp(2*pi*y/b), p**2)
    xt = 1/x; bt = sqrt(xt); q = exp(2*pi*I1*xt); p = exp(-pi*I1/xt)   # Phi_b = Phi_{1/b}
    return qp(-exp(pi*I1*xt)*exp(2*pi*bt*y), q)/qp(-p*exp(2*pi*y/bt), p**2)
def integral(u, x, kernel, d0=None):
    b = sqrt(x); beta = mp.arg(b)
    if d0 is None: d0 = (pi/2 - abs(beta))/2
    e = exp(-I1*d0)
    def f(s):
        y = s*e; v = exp(-pi*I1*y**2 + 2*pi*u*y)/Phi(y, x)
        if kernel: v /= 1 + exp(2*pi*y/b)
        return v*e
    return quad(f, [-9, -3, 0, 3, 9])
def consts(x):
    b = sqrt(x); Q = lambda al: exp(2*pi*I1*x*al); Pp = lambda al: exp(-pi*I1*al/x)
    P = 2**mpf(-0.5)*Q(-mpf(1)/6)*Pp(-mpf(1)/24)/b
    c = exp(-pi*I1/4)*2**mpf(-0.5)*Q(-mpf(1)/24)*Pp(mpf(1)/12)
    return b, P, c, Q, Pp
def S(a, x):
    b, P, c, Q, Pp = consts(x)
    Jc = lambda A: I1*P*exp(-pi*I1*A)*integral(A/b, x, True)
    I0 = lambda A: I1*P*exp(-pi*I1*A)*integral(A/b, x, False)
    I1_ = lambda A: I1*P*exp(-pi*I1*A)*integral((A-1)/b, x, False)
    return matrix([[1, Jc(a), Jc(a+x)], [0, I0(a), I0(a+x)], [0, I1_(a), I1_(a+x)]])
def Sc(a, x): 
    M = S(-conj(a), -conj(x)); return matrix([[conj(M[i, j]) for j in range(3)] for i in range(3)])
def F(z, q, N=200):
    s, t, pr = mpc(0), mpc(1), mpc(1)
    for n in range(N):
        s += z**n*q**(n*(n+1)/2)*pr; pr *= 1 + q**(n+1)
    return s
def H(y, r, r4, N=200):   # H(y; r) with r^{1/4} = r4
    s, d = mpc(0), mpc(1)
    for m in range(N):
        s += y**m*r4**(m*m)/d; d *= 1 - r**(m+1)
        if m > 10 and abs(r4**(m*m)) < mpf(10)**(-30): break
    return s
def W(T, p, N=200):
    s, pr = mpc(0), mpc(1)
    for k in range(N):
        s += (-T)**k*p**(k*k+k)*pr; pr *= 1 - p**(2*k+1)
    return s
def frames(a, x):
    b, P, c, Q, Pp = consts(x); q = Q(1); p = Pp(1); q4 = Q(mpf(1)/4); p2 = Pp(mpf(1)/2)
    zeta = exp(pi*I1*a); z = zeta**2; zt = exp(pi*I1*a/x); T = p*zt**2; mu = Q(-mpf(3)/4)/zeta
    h = lambda y: H(y, q, q4); ht = lambda y: H(y, p**2, p2)
    he = lambda y: (ht(y)+ht(-y))/2; ho = lambda y: (ht(y)-ht(-y))/2
    J = matrix([[1, F(z, q), F(z*q, q)], [0, h(zeta), mu*h(zeta*Q(mpf(1)/2))], [0, h(-zeta), -mu*h(-zeta*Q(mpf(1)/2))]])
    Jt = matrix([[1, p*T*W(p*p*T, p), -W(T, p)], [0, he(zt*p**2), ho(zt*p)/(zt*p2)], [0, ho(zt*p**2), he(zt*p)/(zt*p2)]])
    delta = exp(pi*I1/4)/(2*b)*Q(-mpf(5)/24)*Pp(mpf(1)/24)*exp(-pi*I1*a - pi*I1*a**2/(2*x))
    return J, Jt, delta, (q, p, z, T, zt)
def rel(A, B): return mnorm(A - B, 1)/mnorm(B, 1)
res = []
def report(name, val, tol):
    ok = val < tol; res.append(ok); print(('ok  ' if ok else 'FAIL'), name, mp.nstr(val, 3))
import sys
for x, a in ([(mpc(0.3, 0.8), mpc(0.37, 0.11)), (mpc(-0.2, 0.6), mpc(-0.6, 0.25))] if ('head' in sys.argv or 'all' in sys.argv) else []):
    print('x =', x, ' a =', a)
    Sm = S(a, x); J, Jt, delta, (q, p, z, T, zt) = frames(a, x)
    D = matrix([[1, 0, 0], [0, delta, 0], [0, 0, delta]])
    report('Thm 3.1  Jt S = Delta J', rel(Jt*Sm, D*J), 1e-12)
    dS = -I1/(2*x)*exp(2*pi*I1*x*(-mpf(7)/6))*exp(-pi*I1*(mpf(7)/12)/x)*exp(-3*pi*I1*a + pi*I1*a/x - pi*I1*a**2/x)
    report('(3.3) det S', abs(det(Sm)/dS - 1), 1e-12)
    report('(2.6) det J = -2 mu, det Jt', abs(det(J)/(-2*exp(2*pi*I1*x*(-mpf(3)/4))/exp(pi*I1*a)) - 1) + abs(det(Jt)*zt*exp(-pi*I1*(mpf(1)/2)/x) - 1), 1e-15)
    A = matrix([[1, 0, -1/(z*q**2)], [0, 0, 1/(z*q**2)], [0, 1, -1/q]])
    report('Rem 3.3  S(a+x) = S A(z)', rel(S(a+x, x), Sm*A), 1e-12)
    C = matrix([[1, -1, 0], [0, p, -p/T], [0, -1, 0]])
    report('Lem 6.1  S(a+1) = C S', rel(S(a+1, x), C*Sm), 1e-12)
    J1 = frames(a, x+1)[0]; CT = matrix([[1, 0, 0], [0, (1+I1)/2, (1-I1)/2], [0, (1-I1)/2, (1+I1)/2]])
    report('Thm 4.2 (i)  J(x+1) = C_T J', rel(J1, CT*J), 1e-15)
    xp = x/(1+2*x); ap = a/(1+2*x)
    Jp = frames(ap, xp)[0]; dp = frames(ap, xp)[2]
    lam = (1+2*x)**mpf(-0.5)*exp(pi*I1/12)*exp(-5*pi*I1*x*xp/6)*exp(-pi*I1*(a-ap))*exp(-pi*I1*a*ap)
    report('Thm 4.2 (ii)  lambda = delta/delta\'', abs(lam/(delta/dp) - 1), 1e-15)
    Om = inverse(Sm)*S(ap, xp); L = matrix([[1, 0, 0], [0, lam, 0], [0, 0, -lam]])
    report('Thm 4.2 (ii)  J(a\';x\') = Lambda J Omega', rel(Jp, L*J*Om), 1e-12)
    J2, Jt2, d2, _ = frames(-a, x)
    report('Prop 5.1  Jt(-a) S^c = Delta J', rel(Jt2*Sc(a, x), D*J), 1e-12)
    Om2 = inverse(S(a, x+1))*Sc(ap, xp-1)
    report('Thm 5.2  Omega = S(a,x+1)^-1 S^c(a\',x\'-1)', rel(Om2, Om), 1e-12)
# continuation through (-1/2, 0) and through 0. At real x the products do not converge, so the points are
# x = x0 +- 0.02i. Formula (5.2) is evaluated away from the cuts of its factors, so it is continuous across the axis;
# what is tested is that on both sides it equals S^c(a,x)^-1 S^c(a',x') (Cor 5.3 (ii)), which below the axis is the
# continuation through (-1/2, 0) and through 0.
import sys
a = mpc(0.3, 0.1)
if 'tail' in sys.argv or 'all' in sys.argv:
  mp.dps = 30
  for x0 in ([mpf(0)] if 'zeroonly' in sys.argv else [mpf(-0.2), mpf(0)]):
    for eps in ([mpf(0.02), mpf(-0.02)] if x0 != 0 else [mpf(0.1)]):   # at x0 = 0: det S ~ p^{7/12}, ill-conditioned for small |x|; below 0 see 'lower'
        x = x0 + I1*eps; xp = x/(1+2*x); ap = a/(1+2*x)
        report('Cor 5.3 (ii) at x = %s' % mp.nstr(x, 3), rel(inverse(S(a, x+1))*Sc(ap, xp-1), inverse(Sc(a, x))*Sc(ap, xp)), 1e-11)
if 'tail' in sys.argv or 'all' in sys.argv:
  x = mpc(0.25, -0.5); xp = x/(1+2*x); ap = a/(1+2*x)
  report('Thm 5.2 below the axis (a = 0.3 + 0.1i)', rel(inverse(S(a, x+1))*Sc(ap, xp-1), inverse(S(a, x))*S(ap, xp)), 1e-11)
  # Remark 6.7 (b): I(a/b) for Im x < 0 from the bilinear form at 1/x
  b = sqrt(x); q = exp(2*pi*I1*x); p = exp(-pi*I1/x); c = consts(x)[2]
  zeta = exp(pi*I1*a); zt = exp(pi*I1*a/x)
  qm4 = exp(-2*pi*I1*x/4); pm2 = exp(pi*I1*(mpf(1)/2)/x)
  he = (H(zt, 1/p**2, pm2) + H(-zt, 1/p**2, pm2))/2; ho = (H(zt, 1/p**2, pm2) - H(-zt, 1/p**2, pm2))/2
  val = c*exp(-pi*I1*a**2/(2*x))*(he*H(-zeta*exp(-pi*I1*x), 1/q, qm4) + ho*H(zeta*exp(-pi*I1*x), 1/q, qm4))
  report('Rem 6.7 (b)  I(a/b) at Im x < 0', abs(val/integral(a/b, x, False) - 1), 1e-10)

if 'lower' in sys.argv:
  # Below the axis with a = 0.05 + 0.1i: at a = 0.3 + 0.1i the matrices S^c(a, x) have condition numbers up to 7e28
  # (zeta-tilde at -conj(a) is e^{+9.4} at x = -0.1i), and the comparison is meaningless at any precision used here.
  # Finer quadrature (57 pieces): S^c needs points close to the negative axis, where the poles approach L.
  from mpmath import linspace
  mp.dps = 30
  def integral(u, x, kernel, d0=None):
      b = sqrt(x); d0 = (pi/2 - abs(mp.arg(b)))/2; e = exp(-I1*d0)
      def f(s):
          y = s*e; v = exp(-pi*I1*y**2 + 2*pi*u*y)/Phi(y, x)
          if kernel: v /= 1 + exp(2*pi*y/b)
          return v*e
      return quad(f, sorted(set(list(linspace(-9, 9, 37)) + list(linspace(-1, 1, 21)))))
  a = mpc(0.05, 0.1)
  for x, tol in [(mpc(0.25, -0.5), 1e-11), (mpc(0, -0.1), 1e-6)]:
      xp = x/(1+2*x); ap = a/(1+2*x)
      f1 = inverse(S(a, x))*S(ap, xp); f2 = inverse(Sc(a, x))*Sc(ap, xp); f3 = inverse(S(a, x+1))*Sc(ap, xp-1)
      report('Thm 5.2 below the axis at x = %s' % mp.nstr(x, 3), rel(f3, f1), 1e-15)
      report('Cor 5.3 (ii), (iii) at x = %s (accuracy of S^c limited by quadrature)' % mp.nstr(x, 3), rel(f2, f1), tol)
print('all pass' if all(res) else '%d FAIL' % res.count(False))
