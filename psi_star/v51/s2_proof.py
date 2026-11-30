"""Addendum v51: the steps of the proof of Theorem 33 (N = the period integral of ghat), each tested on its own.
   (z) Lemma P2:  int_R e^(pi i sigma w^2) cosh(2 pi c w)/cosh(pi w) dw = 2 e^(-pi i/4) int_0^(i inf) theta_c(z) (z + sigma)^(-1/2) dz,
       theta_c(z) = sum_{n>=0} (-1)^n (n + 1/2) cos(2 pi c (n + 1/2)) e^(pi i (n + 1/2)^2 z),   Im sigma > 0, |c| < 1/2
   (f) three finite identities, exactly in Q(w), w = e^(2 pi i/240) (every entry reduced modulo the 240th cyclotomic polynomial), n odd:
       v(n) = (eps_4 + eps_1, eps_7 + eps_2)(n),  eps_k(n) = (-1)^((n-1)/2) cos(pi k n/15),  chihat = (chi_1, -chi_7)
       (F0)  (-i/sqrt 120) sum_{a mod 120} chihat(a) e(m a/120) = -S chihat(m)            (gives the law (a) of s1_shadow.py by Poisson summation)
       (FA)  S D1 S D v(n) e^(pi i n^2/120)  = (sqrt 15/2) e^(-pi i/4) chihat(n)
       (FB)  D1 S v(n) e^(-pi i n^2/120)     = (sqrt 15/2) chihat(n)
   (s) the two halves of the Mordell form of N (Theorem 28 (ii), v36) against the two pieces of the contour 0 -> -1 -> i inf:
       (sqrt 15 t/pi) e^(pi i/4) S D1 S D LL(10 t)            = kappa int_(-1)^(-1 + i inf) ghat(u) (u + tau)^(-1/2) du
       -(sqrt 15 t/pi) i (-i tau)^(1/2) S D1 S LL(10 tau t)   = kappa int_0^(-1) ghat(u) (u + tau)^(-1/2) du   (along the half circle u = -1/(1 + i y))
   (l) Corollary C: the Mordell pair of v24 as a period integral of the unsigned pair g^AB = sum n (chi_A, -chi_B)(n) e^(pi i n^2 z/120):
       LL(alpha) = (pi e^(-pi i/4)/(6 sqrt 2 alpha)) S int_0^(i inf) g^AB(z) (z + 20 pi i/alpha)^(-1/2) dz,   Re alpha > 0
Usage: python3 s2_proof.py [z f s l]"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v38"))
from mpmath import mp, mpf, mpc, exp, pi, sqrt, quad, nstr, matrix, cosh, cos, arg, fabs, linspace
from other import Smat, CH1, CH7, chi, I
mp.dps = 25
parts = sys.argv[1:] or ["z", "f", "s", "l"]
S = Smat(); kap = exp(-I*pi/4)/(2*sqrt(120))
z60 = exp(2*pi*I/60); D = matrix([[z60**(-11), 0], [0, z60]]); D1 = matrix([[exp(pi*I/120), 0], [0, exp(49*pi*I/120)]])
def vquad(f, pts): return matrix([quad(lambda s: f(s)[0], pts), quad(lambda s: f(s)[1], pts)])

# ---------------------------------------------------------------- (z)
def theta_c(c, z):
    """theta_c(z); for |z| < 1 by Poisson summation: sum_{a in Z+1/2} a e^(2 pi i a b) e^(-pi a^2 y) = -i y^(-3/2) sum_m (-1)^m (m - b) e^(-pi (m - b)^2/y), y = -i z"""
    if abs(z) >= 1:
        s = mpc(0)
        for n in range(0, 2000):
            a = n + mpf(1)/2; t = exp(pi*I*a*a*z)
            if abs(t) < mpf(10)**(-mp.dps - 12): break
            s += (-1)**n*a*cos(2*pi*c*a)*t
        return s
    y = -I*z; tot = mpc(0)
    for b in (mpf(1)/2 + c, mpf(1)/2 - c):
        for m in range(-40, 41):
            tot += (-1)**m*(m - b)*exp(-pi*(m - b)**2/y)
    return (-I/4)*(-I)*y**mpf("-1.5")*tot
if "z" in parts:
    print("(z) Lemma P2: Mordell integral, period integral, difference")
    for sig, c in ((mpc("0.3", "0.5"), mpf(4)/15), (mpc("-0.7", "0.2"), mpf(7)/15), (mpc("0.1", "1.3"), mpf(1)/15), (mpc("1.2", "0.4"), mpf(2)/15), (mpc("-0.2", "0.05"), mpf(-1)/3)):
        lhs = quad(lambda w: exp(pi*I*sig*w*w)*cosh(2*pi*c*w)/cosh(pi*w), linspace(-60, 60, 41))
        rhs = 2*exp(-I*pi/4)*quad(lambda s: theta_c(c, I*s)/sqrt(I*s + sig)*I, [0, mpf(1)/100, mpf(1)/10, mpf(1)/2, 1, 2, 5, 30, 200])
        print(f"   sigma = {nstr(sig, 3)}, c = {nstr(c, 4)}: {nstr(lhs, 15)}  {nstr(rhs, 15)}  {nstr(abs(lhs - rhs), 3)}", flush=True)

# ---------------------------------------------------------------- (f)
if "f" in parts:
    from sympy import symbols, Poly, cyclotomic_poly, rem, expand, Rational
    w = symbols("w"); W = lambda k: w**(k % 240); C = Poly(cyclotomic_poly(240, w), w)
    red = lambda e: rem(Poly(expand(e), w), C)
    sq5 = W(48) - W(96) - W(144) + W(192); sq3 = W(20) + W(-20); sq2 = W(30) + W(-30); im = W(60)
    M = [[W(48) - W(-48), W(24) - W(-24)], [W(24) - W(-24), -(W(48) - W(-48))]]          # M = 2 i [[s2, s1], [s1, -s2]],  S = M/(i sqrt 5)
    Dx = [W(-44), W(4)]; D1x = [W(1), W(49)]
    mv = lambda A, v: [A[0][0]*v[0] + A[0][1]*v[1], A[1][0]*v[0] + A[1][1]*v[1]]
    print("(f) encoding: (sqrt5)^2 - 5, (sqrt3)^2 - 3, (sqrt2)^2 - 2:", red(sq5**2 - 5).as_expr(), red(sq3**2 - 3).as_expr(), red(sq2**2 - 2).as_expr())
    ch = lambda n: [chi(CH1, n), -chi(CH7, n)]
    ok0 = okA = okB = True; cnt = 0
    for m in range(0, 120):                                   # (F0):  sum_a chihat(a) w^(2 m a) = -2 sqrt2 sqrt3 M chihat(m)
        lhs = [sum(ch(a)[j]*W(2*m*a) for a in range(120)) for j in range(2)]; r = mv(M, ch(m))
        ok0 = ok0 and all(red(lhs[j] + 2*sq2*sq3*r[j]).is_zero for j in range(2))
    for n in range(1, 240, 2):
        sg = (-1)**((n - 1)//2)
        V = [sg*(W(32*n) + W(-32*n) + W(8*n) + W(-8*n)), sg*(W(56*n) + W(-56*n) + W(16*n) + W(-16*n))]      # V = 2 v
        a = mv(M, [D1x[j]*x for j, x in enumerate(mv(M, [Dx[j]*V[j] for j in range(2)]))])               # M D1 M D V
        okA = okA and all(red(a[j]*W(n*n) + 5*sq3*sq5*W(-30)*ch(n)[j]).is_zero for j in range(2))           # = -5 sqrt15 e^(-pi i/4) chihat
        b = [D1x[j]*x for j, x in enumerate(mv(M, V))]                                                    # D1 M V
        okB = okB and all(red(b[j]*W(-n*n) - im*5*sq3*ch(n)[j]).is_zero for j in range(2))                  # = i 5 sqrt3 chihat
        cnt += 1
    print(f"   (F0) for all m modulo 120: {ok0};   (FA), (FB) for the {cnt} odd n < 240: {okA}, {okB}   (remainders exactly 0)")

# ---------------------------------------------------------------- (s)
def L(r, a):                      # Mordell integral of v24 (as in v36/m1_phi.py)
    e = exp(-I*arg(a)/2); A = fabs(a)
    f = lambda rho: exp(-1.5*A*rho*rho)*(cosh((3*r - 2)*a*e*rho) + cosh((3*r - 1)*a*e*rho))/cosh(1.5*a*e*rho)
    return e*quad(f, linspace(0, 14/sqrt(A), 29))
def series(coef, z):              # sum_{n>=1} n coef(n) e^(pi i n^2 z/120), two components
    s = [mpc(0), mpc(0)]
    for n in range(1, 6000):
        t = exp(pi*I*n*n*z/120)
        if abs(t) < mpf(10)**(-mp.dps - 20) and n > 130: break
        c = coef(n)
        s[0] += n*c[0]*t; s[1] += n*c[1]*t
    return matrix(s)
chh = lambda n: (chi(CH1, n), -chi(CH7, n))
tw = lambda n: tuple(x*exp(-pi*I*n*n/120) for x in chh(n))            # coefficients of ghat(z - 1)
_ft = {}
def twhat(m):                     # finite Fourier transform of tw: (-i/sqrt 120) sum_a tw(a) e(m a/120)
    m %= 120
    if m not in _ft:
        _ft[m] = tuple((-I/sqrt(120))*sum(tw(a)[j]*exp(2*pi*I*m*a/120) for a in range(120)) for j in range(2))
    return _ft[m]
def ghat(u):
    """ghat on the upper half-plane: the series for |u| >= 1 away from -1, the S-law near 0, T then Poisson near -1"""
    if abs(u + 1) < mpf("0.9"):
        z = u + 1                 # ghat(u) = F_tw(z) = (-i z)^(-3/2) F_twhat(-1/z)
        return (-I*z)**mpf("-1.5")*series(twhat, -1/z)
    if abs(u) < 1:
        x = -1/u
        return -(-I*x)**mpf("1.5")*(S*series(chh, x))
    return series(chh, u)
if "s" in parts:
    print("(s) the two Mordell halves against the two pieces of the contour:")
    for tau in (mpc("0.3", "0.8"), mpc("-0.4", "0.6"), mpc("0.9", "0.5")):
        t = 2*pi*I/(tau - 1); LL = lambda al: matrix([L(mpf(2)/5, al), L(mpf(1)/5, al)])
        A = sqrt(15)*t/pi*exp(I*pi/4)*(S*D1*S*D*LL(10*t)); B = -sqrt(15)*t/pi*I*sqrt(-I*tau)*(S*D1*S*LL(10*tau*t))
        PA = kap*vquad(lambda s: ghat(-1 + I*s)/sqrt(-1 + I*s + tau)*I, [0, mpf(1)/20, mpf(1)/4, 1, 4, 20, 100, 400, 1500, 6000, 20000])
        uu = lambda y: -1/(1 + I*y)                           # y from inf (u = 0) to 0 (u = -1);  du = i/(1 + i y)^2 dy
        PB = -kap*vquad(lambda y: ghat(uu(y))/sqrt(uu(y) + tau)*I/(1 + I*y)**2, [0, mpf(1)/20, mpf(1)/4, 1, 4, 20, 100, 400, 1500, 6000, 20000])
        print(f"   tau = {nstr(tau, 3)}: first half ({nstr(A[0], 10)}, {nstr(A[1], 10)}), difference {nstr(max(abs(A[0] - PA[0]), abs(A[1] - PA[1])), 3)};"
              f"  second half ({nstr(B[0], 10)}, {nstr(B[1], 10)}), difference {nstr(max(abs(B[0] - PB[0]), abs(B[1] - PB[1])), 3)}", flush=True)

# ---------------------------------------------------------------- (l)
if "l" in parts:
    cab = lambda n: (chi(CH1, n)*(-1)**((n*n - 1)//120) if chi(CH1, n) else 0, -chi(CH7, n)*(-1)**((n*n - 49)//120) if chi(CH7, n) else 0)   # (chi_A, -chi_B)
    _fb = {}
    def cabhat(m):
        m %= 120
        if m not in _fb:
            _fb[m] = tuple((-I/sqrt(120))*sum(cab(a)[j]*exp(2*pi*I*m*a/120) for a in range(120)) for j in range(2))
        return _fb[m]
    def gab(z): return series(cab, z) if abs(z) >= 1 else (-I*z)**mpf("-1.5")*series(cabhat, -1/z)
    print("(l) Corollary C: the Mordell pair LL(alpha) against the period integral of g^AB:")
    for al in (mpc(3, 1), mpc("0.8", "-2.5"), mpc(12, 0)):
        LL = matrix([L(mpf(2)/5, al), L(mpf(1)/5, al)]); sg = 20*pi*I/al
        Pv = pi*exp(-I*pi/4)/(6*sqrt(2)*al)*(S*vquad(lambda s: gab(I*s)/sqrt(I*s + sg)*I, [0, mpf(1)/20, mpf(1)/4, 1, 4, 20, 100, 400, 1500, 6000, 20000]))
        print(f"   alpha = {nstr(al, 3)}: LL = ({nstr(LL[0], 12)}, {nstr(LL[1], 12)}), difference {nstr(max(abs(LL[0] - Pv[0]), abs(LL[1] - Pv[1])), 3)}", flush=True)
