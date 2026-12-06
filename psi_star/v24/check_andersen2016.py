"""Andersen-Anderson Lemma 2.4 against its source, N. Andersen, Vector-valued modular forms and the mock theta conjectures,
Res. Number Theory 2 (2016), arXiv:1604.05294v1 (read in full, rendered pages 1-11). Claude Opus 5.5, 6 Dec 2026, own code.

compare_andersen.py found that Lemma 2.4 of arXiv:2509.02777v1 holds only with (i) the opposite sign on the completion of
F0, F1 and (ii) half the completions for psi0, psi1, phi0, phi1. Here the completions used there are compared with the ones
Andersen 2016 prints, written with Zwegers' R:
  (2.3) f~0(z) = q^(-1/60) f0 - z10 (z12^-1 R_{1/30,1/2} + z12 R_{11/30,1/2})(30z)
  (2.4) f~1(z) = q^(11/60) f1 - z5  (z12^-1 R_{7/30,1/2} + z12 R_{17/30,1/2})(30z)
  (2.5) F~0(z) = q^(-1/120)(F0 - 1) + (1/2) z10 (z12^-1 R_{1/30,1/2} + z12 R_{11/30,1/2})(15z)
  (2.6) F~1(z) = q^(71/120) F1     + (1/2) z5  (z12^-1 R_{7/30,1/2} + z12 R_{17/30,1/2})(15z)
and, for the second family, (5.1)-(5.4) with (2.10), (2.19), (2.21): the non-holomorphic parts of psi~ and phi~ are
  nh(psi~_j) = -(1/2) nh(f~_j),   nh(phi~_j) = -nh(F~_j)          (both from the completion C_a of M~(a/5, .)):
  f~0 = -M~(1/5,10z)+..., 2 psi~0 = M~(1/5,10z)+..., F~0 = (1/2) M~(1/5,5z)+..., phi~0 = -(1/2) M~(1/5,5z)+...
With the replacements of Lemma 2.4 (f -> -psi, F0 - 1 -> -phi0(-q)/2, F1 -> q^-1 phi1(-q)/2) the second vector's completions
are therefore +(1/2) nh(f~) and +(1/2) nh(F~): half those of the first vector, which is point (ii).
Point (i) is checked numerically: nh(f~_j)(tau) and nh(F~_j)(tau) of Andersen 2016 against the completions of compare_andersen.py,
  VE_j(tau) = (1/120) sum_{h in E_j} V_{60,h}(tau),   VO_j(tau) = -(1/240) sum_{h in O_j} a_h V_{60,h}(2 tau)."""
from mpmath import mp, mpf, mpc, exp, pi, sqrt, erfc, nstr
mp.dps = 30
e = lambda x: exp(2j*pi*x)
def Vc(Nn, a, tau):                                    # i sqrt(2N) times the integral, as in compare_andersen.py
    x, y = tau.real, tau.imag; s = mpc(0)
    for k in range(-60, 61):
        n = a + 2*Nn*k
        c = pi*n*n/(2*Nn)
        s += n*e(-n*n*x/(4*Nn))*exp(c*y)*sqrt(pi/c)*erfc(sqrt(2*y*c))
    return -sqrt(2*Nn)*s
def R(a, d, tau):                                      # Zwegers, thesis Def. 4.1 (as in check_aa_footnote.py)
    y = tau.imag; s = mpc(0)
    for k in range(-80, 81):
        nu = a + k
        if nu == 0: continue
        s += (1 if nu > 0 else -1)*erfc(sqrt(2*pi*nu*nu*y))*exp(-1j*pi*nu*nu*tau - 2j*pi*nu*d)
    return s
z5, z10, z12 = e(mpf(1)/5), e(mpf(1)/10), e(mpf(1)/12)
half = mpf(1)/2
def Cpair(j, w):                                       # the bracket of (2.3)/(2.5) (j = 0) and (2.4)/(2.6) (j = 1) at w
    a, b = ((mpf(1)/30, mpf(11)/30), (mpf(7)/30, mpf(17)/30))[j]
    return (z10, z5)[j]*(R(a, half, w)/z12 + z12*R(b, half, w))
E = [[h for h in range(1, 60) if h % 10 in (2, 8) and h % 4 and h % 3 and h % 5],
     [h for h in range(1, 60) if h % 10 in (4, 6) and h % 4 and h % 3 and h % 5]]
O = [[h for h in range(1, 60) if h % 10 in (1, 9) and h % 3], [h for h in range(1, 60) if h % 10 in (3, 7) and h % 3]]
a_ = lambda h: 1 if h < 30 else -1
ok = True
for tau in (mpc('0.21', '0.47'), mpc('-0.33', '0.8')):
    for j in (0, 1):
        nh_f = -Cpair(j, 30*tau); nh_F = half*Cpair(j, 15*tau)
        VE = sum(Vc(60, h, tau) for h in E[j])/120
        VO = -sum(a_(h)*Vc(60, h, 2*tau) for h in O[j])/240
        rf, rF = VE/nh_f, VO/nh_F
        print('tau=%s j=%d  (compare_andersen f-completion)/(Andersen 2016 nh f~_%d) = %s   (F-completion)/(nh F~_%d) = %s'
              % (nstr(tau, 3), j, j, nstr(rf, 15), j, nstr(rF, 15)))
        ok &= abs(rf - 1) < mpf(10)**-20 and abs(rF - 1) < mpf(10)**-20
print('ALL OK: the completions that make Lemma 2.4 hold are exactly those of Andersen 2016' if ok else 'MISMATCH')
