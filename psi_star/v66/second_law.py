"""Addendum v66: the law of m(-R) with the second Mordell integral (Theorem 51 = Theorem 39 of v58 without the literature)
and Observation S2 of v57 in its original wording (Theorem 52).
Notation: Im u > 0, R = e^(pi i u), P = e^(-pi i/u), R^a = e^(pi i a u), P^a = e^(-pi i a/u);  m(q) = m(1,q,-1) as in v64;
          K(w) = int_R e^(2 pi i u x^2 - 4 pi w x) cosh(pi x)/cosh(2 pi x) dx,   N2(u) = sqrt(2) K(0);
          a(v;q) = e^(pi i v) sum_n q^(n(n+1)/2)/(1 + e^(2 pi i v) q^n),   Theta(q) = sum_n q^(n(n-1)/2);
          calA(w) = i a(w; -R),   calB(w) = a(w/u; -P).
 Part a (30 digits, three u):
   Lemma P23:       K(w) + K(w+1) = (-2iu)^(-1/2) [e^(2 pi i (w+1/4)^2/u) + e^(2 pi i (w+3/4)^2/u)]
                    K(w) + e^(-4 pi i w) R^(-2) K(w+u) = 2^(-1/2) [R^(-1/8) e^(-pi i w) + R^(-9/8) e^(-3 pi i w)]
   Lemma P24:       a(v+1) = -a(v);  a(v+s) = q^(1/2) e^(pi i v) Theta - q^(1/2) e^(2 pi i v) a(v)   (q = e^(2 pi i s));
                    calA(w) + e^(-4 pi i w) R^(-2) calA(w+u) = i Theta(-R) [e^(-pi i w) + R^(-1) e^(-3 pi i w)];
                    calB(w+u) = -calB(w);  calB(w+1) = -P^2 e^(-4 pi i w/u) calB(w) + [P^2 e^(-3 pi i w/u) + P e^(-pi i w/u)] Theta(-P)
   (J''):           P^(1/8) Theta(-P) = (-iu)^(1/2) R^(1/8) Theta(-R);   R^(1/8) Theta(-R) = 2 eta(u/2) eta(2u)/eta(u)
   Proposition M2:  K(w) = -i R^(-1/8) calA(w)/(sqrt(2) Theta(-R)) + (-2iu)^(-1/2) P^(-1/8) e^(2 pi i w^2/u) calB(w)/Theta(-P)
   Theorem 51:      R^(-1/8) m(-R) + (-iu)^(-1/2) P^(-1/8) m(-P) = N2(u) = sqrt(2) int_0^inf e^(pi i u w^2/2) cosh(pi w/2)/cosh(pi w) dw
 Part b (22 digits, three tau = -u; needs ../v57/w1_twist.py with ../v56, ../v55, ../v39):
   Theorem 52:      n+ = s0(R)/2 - rho+ s0(P)/2 + R^(1/8) (-R;R^2)_inf N2(u)/2
Usage: python3 second_law.py [a b]"""
import sys, os
parts = [x for x in sys.argv[1:] if x in ('a', 'b')] or ['a', 'b']
from mpmath import mp, mpf, mpc, qp, quad, exp, pi, cosh, sqrt, nstr, matrix
I = mpc(0, 1)
def frakm(q, N=90): return (1 + 4*sum(q**(mpf(n*(n + 1))/2)/(1 + q**n) for n in range(1, N)))/(4*qp(-q, q)**2*qp(q, q))
def N2f(u): return sqrt(2)*quad(lambda w: exp(I*pi*u*w*w/2)*cosh(pi*w/2)/cosh(pi*w), [0, 1, 3, 8, 30])

def part_a():
    mp.dps = 30
    ns = lambda x: nstr(abs(x), 3)
    print("part a, 30 digits, |difference|:")
    for u in (mpc('-0.3', '0.8'), mpc('0.45', '1.1'), mpc('-0.1', '0.6')):
        R = exp(I*pi*u); P = exp(-I*pi/u); Rp = lambda a: exp(I*pi*a*u); Pp = lambda a: exp(-I*pi*a/u)
        K = lambda w: quad(lambda x: exp(2*I*pi*u*x*x - 4*pi*w*x)*cosh(pi*x)/cosh(2*pi*x), [-20, -6, -2, -0.5, 0, 0.5, 2, 6, 20])
        NN = 45
        def a(v, q): return exp(I*pi*v)*sum(q**(mpf(n*(n + 1))/2)/(1 + exp(2*I*pi*v)*q**n) for n in range(-NN, NN + 1))
        Th = lambda q: sum(q**(mpf(n*(n - 1))/2) for n in range(-NN, NN + 1))
        cA = lambda w: I*a(w, -R); cB = lambda w: a(w/u, -P)
        print("  u =", nstr(u, 3), "  |R| =", nstr(abs(R), 3), "  |P| =", nstr(abs(P), 3))
        ws = (mpc('0.3', '0.2'), mpc('-0.4', '0.1'))
        print("    Lemma P23 (a), (b) at two w:", ", ".join(ns(K(w) + K(w + 1) - (-2*I*u)**(-mpf(1)/2)*(exp(2*I*pi*(w + mpf(1)/4)**2/u) + exp(2*I*pi*(w + mpf(3)/4)**2/u))) for w in ws), ";",
              ", ".join(ns(K(w) + exp(-4*I*pi*w)/R**2*K(w + u) - (Rp(-mpf(1)/8)*exp(-I*pi*w) + Rp(-mpf(9)/8)*exp(-3*I*pi*w))/sqrt(2)) for w in ws))
        w = ws[0]
        s = mpc('0.21', '0.47'); q = exp(2*I*pi*s); v = mpc('0.13', '-0.2')
        print("    Lemma P24, general a:", ns(a(v + 1, q) + a(v, q)), ns(a(v + s, q) - exp(I*pi*s)*exp(I*pi*v)*Th(q) + exp(I*pi*s)*exp(2*I*pi*v)*a(v, q)),
              "  calA:", ns(cA(w) + exp(-4*I*pi*w)/R**2*cA(w + u) - I*Th(-R)*(exp(-I*pi*w) + exp(-3*I*pi*w)/R)),
              "  calB:", ns(cB(w + u) + cB(w)), ns(cB(w + 1) + P**2*exp(-4*I*pi*w/u)*cB(w) - (P**2*exp(-3*I*pi*w/u) + P*exp(-I*pi*w/u))*Th(-P)))
        eta = lambda t: exp(2*I*pi*t/24)*qp(exp(2*I*pi*t), exp(2*I*pi*t))
        print("    (J''):", ns(Pp(mpf(1)/8)*Th(-P) - sqrt(-I*u)*Rp(mpf(1)/8)*Th(-R)), "   R^(1/8) Theta(-R) - 2 eta(u/2) eta(2u)/eta(u):", ns(Rp(mpf(1)/8)*Th(-R) - 2*eta(u/2)*eta(2*u)/eta(u)),
              "   Theta(q) - 2(-q;q)^2 (q;q) at q = -R:", ns(Th(-R) - 2*qp(R, -R)**2*qp(-R, -R)))
        F = lambda w: -I*Rp(-mpf(1)/8)*cA(w)/(sqrt(2)*Th(-R)) + (-2*I*u)**(-mpf(1)/2)*Pp(-mpf(1)/8)*exp(2*I*pi*w*w/u)*cB(w)/Th(-P)
        print("    Proposition M2 at w = 0, 0.3+0.2i, -0.4+0.1i, 0.5+0.02i (near a pole), 1.2-0.3i:", ", ".join(ns(F(w) - K(w)) for w in (mpf(0),) + ws + (mpc('0.5', '0.02'), mpc('1.2', '-0.3'))))
        N2 = N2f(u)
        print("    Theorem 51:", ns(Rp(-mpf(1)/8)*frakm(-R) + (-I*u)**(-mpf(1)/2)*Pp(-mpf(1)/8)*frakm(-P) - N2), "   N2 - sqrt(2) K(0):", ns(N2 - sqrt(2)*K(0)))

def part_b():
    here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, os.path.join(here, "..", "v57"))
    import w1_twist as W
    from w1_twist import Pt, tails, Vp, Vm
    mp.dps = 22
    print(f"part b, {mp.dps} digits:")
    for tau in [mpc("0.3", "-0.6"), mpc("-0.2", "-0.5"), mpc("0.7", "-0.9")]:
        u = -tau; R = exp(-pi*I*tau); P = exp(pi*I/tau)
        Q = Pt(tau)
        VR = matrix([[Vp(R)[0], Vm(R)[0]], [Vp(R)[1], Vm(R)[1]]])
        comp = mp.lu_solve(VR, Q.N)
        rhs = tails(R, W.EPS)/2 - Q.rp*tails(P, W.EPS)/2 + exp(I*pi*u/8)*qp(-R, R*R)*N2f(u)/2
        print(f"   tau = {nstr(tau, 3)}:  |n+ - (s0(R)/2 - rho+ s0(P)/2 + R^(1/8) (-R;R^2) N2/2)| = {nstr(abs(comp[0] - rhs), 3)}", flush=True)

if 'a' in parts: part_a()
if 'b' in parts: part_b()
