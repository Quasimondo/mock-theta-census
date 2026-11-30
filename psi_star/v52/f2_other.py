"""Addendum v52: Observation F2 of v38 (the other side of psi_0, psi_1) as a theorem (Theorem 34).
   chi^AB = (chi_A, -chi_B) (period 60),  g^AB(z) = sum_{n>=1} n chi^AB(n) e^(pi i n^2 z/120),  Theta^AB(tau) = sum chi^AB(n) e^(-pi i n^2 tau/120) (Im tau < 0),
   J0 = [[0, -1], [1, 0]],  kappa = e^(-pi i/4)/(2 sqrt 120),  c0(x) = e^(pi i/4)/sqrt(2 x)  (= (pi/t)^(1/2) above the axis).
   (f) (F3), exactly in Q(e^(2 pi i/240)):  (-i/sqrt 60) sum_{a mod 60} chi^AB(a) e(m a/60) = S J0 chi^AB(m)
   (g) Lemma P4:  g^AB(z) = (-i z/2)^(-3/2) S J0 g^AB(-4/z)
   (m) Lemma P5: M = (M_1, M_0) from the kernel integrals of the type y = -q (v24, v38) against the period integral of g^AB at tau' = -1/x:
         Im x > 0:  M(x) = 2 kappa c0(x) S Pi(tau'),            Pi(tau') = int_0^(i inf) g^AB(z) (z + tau')^(-1/2) dz
         Im x < 0:  M(x) = 2 kappa c0(x) S [E(tau') - Y(tau')],  Y = int_0^(-tau') g^AB(z) (z + tau')^(-1/2) dz (straight segment),  E = e^(pi i/4) sqrt 120 Theta^AB(tau')
   (y) the last step of Theorem 34, Im x < 0:  2 kappa c0(x) S Y(-1/x) = -(Theta_B(4x), Theta_A(4x))
Usage: python3 f2_other.py [f g m y]"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v38"))
from mpmath import mp, mpf, mpc, exp, pi, sqrt, quad, nstr, matrix, arg
from other import Smat, CH1, CH7, chi, I, _phi, _pts
mp.dps = 22
parts = sys.argv[1:] or ["f", "g", "m", "y"]
S = Smat(); J0 = matrix([[0, -1], [1, 0]]); K0 = S*J0; kap = exp(-I*pi/4)/(2*sqrt(120))
def cab(n):
    a, b = chi(CH1, n), chi(CH7, n)
    return (a*(-1)**((n*n - 1)//120) if a else 0, -b*(-1)**((n*n - 49)//120) if b else 0)
def vquad(f, pts): return matrix([quad(lambda s: f(s)[0], pts), quad(lambda s: f(s)[1], pts)])
def graw(z):
    s = [mpc(0), mpc(0)]
    for n in range(1, 8000):
        t = exp(pi*I*n*n*z/120)
        if abs(t) < mpf(10)**(-mp.dps - 20) and n > 130: break
        c = cab(n); s[0] += n*c[0]*t; s[1] += n*c[1]*t
    return matrix(s)
def gab(z): return graw(z) if abs(z) >= 2 else (-I*z/2)**mpf("-1.5")*(K0*graw(-4/z))
def ThAB(tau): return matrix([sum(cab(n)[j]*exp(-pi*I*n*n*tau/120) for n in range(1, 900)) for j in range(2)])
c0 = lambda x: exp(I*pi/4)/sqrt(2*x)
PTS = [0, mpf(1)/20, mpf(1)/4, 1, 4, 20, 100, 400, 1500, 6000, 20000]
def Pi(tp): return vquad(lambda s: gab(I*s)/sqrt(I*s + tp)*I, PTS)
def Y(tp):                         # z = -lam tp, lam = 1 - s^2 (s from 1 to 0):  z + tp = s^2 tp,  dz = 2 s tp ds
    return -vquad(lambda s: gab(-(1 - s*s)*tp)*2*sqrt(tp), [0, mpf(1)/4, mpf(1)/2, mpf(3)/4, mpf(9)/10, mpf(99)/100, 1])
print(f"{mp.dps} digits")
if "f" in parts:
    from sympy import symbols, Poly, cyclotomic_poly, rem, expand
    w = symbols("w"); W = lambda k: w**(k % 240); C = Poly(cyclotomic_poly(240, w), w)
    red = lambda e: rem(Poly(expand(e), w), C)
    sq3 = W(20) + W(-20)
    M = [[W(48) - W(-48), W(24) - W(-24)], [W(24) - W(-24), -(W(48) - W(-48))]]          # S = M/(i sqrt 5)
    ok = True
    for m in range(60):           # sum_a chi^AB(a) w^(4 m a) = 2 sqrt3 M J0 chi^AB(m)
        lhs = [sum(cab(a)[j]*W(4*m*a) for a in range(60)) for j in range(2)]
        c = cab(m); jc = [-c[1], c[0]]
        rhs = [2*sq3*(M[j][0]*jc[0] + M[j][1]*jc[1]) for j in range(2)]
        ok = ok and all(red(lhs[j] - rhs[j]).is_zero for j in range(2))
    print("(f) (F3) for all m modulo 60 (remainders exactly 0):", ok)
if "g" in parts:
    print("(g) |g^AB(z) - (-i z/2)^(-3/2) S J0 g^AB(-4/z)|, both sides by their series:")
    for z in (mpc("0.5", "1.2"), mpc("-1.1", "1.6"), mpc("0.3", "2.4")):
        d = graw(z) - (-I*z/2)**mpf("-1.5")*(K0*graw(-4/z))
        print(f"   z = {nstr(z, 3)}: {nstr(max(abs(d[0]), abs(d[1])), 3)}")
def Mker(x):
    """(M_1, M_0) = (2 i q^(11/60) P J(1/b), 2 i q^(29/60) P J(b + 1/b)), kernel 1/(1 + e^(2 pi s/b)), as in v38/other.py psi_formula"""
    Phi = _phi(x); b = sqrt(x)
    d = min(mpf(2)/5, (pi/2 - abs(arg(b)))/2); e = exp(-I*d); pts = _pts(10 if d >= mpf(2)/5 else 16)
    def J(v):
        f = lambda s: exp(-pi*I*s*s + 2*pi*v*s)/(Phi(s)*(1 + exp(2*pi*s/b)))
        return quad(lambda t: f(t*e)*e, pts)
    qq = lambda al: exp(2*pi*I*x*al); P = qq(-mpf(1)/6)*exp(pi*I/(24*x))/(sqrt(2)*b)
    return matrix([2*I*qq(mpf(11)/60)*P*J(1/b), 2*I*qq(mpf(29)/60)*P*J((1 + x)/b)])
if "m" in parts:
    print("(m) M from the kernel integrals against the period integral form:")
    for x in (mpc("0.4", "0.5"), mpc("0.6", "-0.5"), mpc("1.2", "-0.7"), mpc("0.1", "-0.8")):
        Mk = Mker(x); tp = -1/x
        Mp = 2*kap*c0(x)*(S*(Pi(tp) if x.imag > 0 else exp(I*pi/4)*sqrt(120)*ThAB(tp) - Y(tp)))
        print(f"   x = {nstr(x, 3)}: M = ({nstr(Mk[0], 12)}, {nstr(Mk[1], 12)}), difference {nstr(max(abs(Mk[0] - Mp[0]), abs(Mk[1] - Mp[1])), 3)}", flush=True)
if "y" in parts:
    print("(y) |2 kappa c0 S Y(-1/x) + (Theta_B(4x), Theta_A(4x))|:")
    for x in (mpc(0, "-0.6"), mpc("0.6", "-0.5"), mpc("1.2", "-0.7"), mpc("-0.4", "-0.5"), mpc("0.1", "-0.8")):
        lhs = 2*kap*c0(x)*(S*Y(-1/x)); th = ThAB(4*x); rhs = -matrix([-th[1], th[0]])
        print(f"   x = {nstr(x, 3)}: ({nstr(lhs[0], 12)}, {nstr(lhs[1], 12)}), difference {nstr(max(abs(lhs[0] - rhs[0]), abs(lhs[1] - rhs[1])), 3)}", flush=True)
