"""Addendum v65: the Mordell law of the Lambert series  m(q) = m(1,q,-1) = [1 + 4 sum_{n>=1} q^(n(n+1)/2)/(1+q^n)]/(4 (-q;q)^2 (q;q))
(Theorem 49) and Observation S2 of v57 without formulas from the literature (Theorem 50).
Notation: Im tau < 0, sigma = -tau, R = e^(-pi i tau), P = e^(pi i/tau), q = R^2 = e^(2 pi i sigma), q' = P^2 = e^(-2 pi i/sigma),
          c = e^(pi i/4) tau^(-1/2) = i (i tau)^(-1/2),  (-i sigma)^(1/2) = (i tau)^(1/2) (principal value),
          h(w) = int_R e^(pi i sigma s^2 - 2 pi w s)/cosh(pi s) ds,   mu(1/2;tau) = h(0)/2,
          A(w) = e^(pi i w) sum_n q^(n(n+1)/2)/(1 - e^(2 pi i w) q^n),   B(w) = e^(pi i w/sigma) sum_n (-1)^n P^(n^2)/(1 - e^(2 pi i w/sigma) P^(2n)),
          Theta0 = sum_n q^(n(n-1)/2),  Theta1 = sum_n (-1)^n P^(n^2).
 Part a (30 digits, three tau):
   Lemma P20:       h(w) + h(w+1) = 2 (-i sigma)^(-1/2) e^(pi i (w+1/2)^2/sigma);   h(w) + e^(-2 pi i w - pi i sigma) h(w+sigma) = 2 e^(-pi i w - pi i sigma/4)
   Lemma P21:       A(w+1) = -A(w),  A(w+sigma) = q^(1/2) e^(pi i w) Theta0 + q^(1/2) e^(2 pi i w) A(w);
                    B(w+sigma) = -B(w),  B(w+1) = e^(-pi i w/sigma) Theta1 - e^(-2 pi i w/sigma) B(w)
   Jacobi:          Theta1 = (-i sigma)^(1/2) q^(1/8) Theta0
   Proposition M:   h(w - 1/2) = -2i q^(-1/8) A(w)/Theta0 + 2 P^(1/4) (-i sigma)^(-1/2) e^(pi i (w-1/2)^2/sigma) B(w)/Theta1
   Lemma P22:       m(1,q,zeta) = m(q) + [P(zeta;q) - P(-1;q)]/(q;q)^3;   m(1,q,q^(1/2)) = m(q) - phi(q^(1/2))^4/(4 (q;q)^3)
   Theorem 49:      mu(1/2;tau) = R^(-1/4) m(R^2) - i c P^(-1/4) [m(P^2) - phi(P)^4/(4 (P^2;P^2)^3)]
                                = R^(-1/4) m(R^2) - i c P^(-1/4) m(P^2) - R^(-1/4) phi(R)^4/(4 (R^2;R^2)^3)
   Corollary:       mu(1/2;tau) = H1(tau) - i c H1(-1/tau),  H1 = R^(-1/4) [m(R^2) - phi(R)^4/(8 (R^2;R^2)^3)]
   remark:          N2(u) = sqrt(2) int_0^inf e^(pi i u w^2/2) cosh(pi w/2)/cosh(pi w) dw = h(1/4; u/2)/sqrt(2);   Yhat(u) + c(u) Yhat(-1/u) = N2(u), Yhat(u) = e^(-pi i u/8) m(-e^(pi i u))   (Theorem 39 of v58; not proved here)
 Part b (22 digits, three tau; needs ../v57/w1_twist.py with ../v56, ../v55, ../v39):
   Theorem 50:      N = G(R) - M G(P),  G = (t/2) V- + (W/2) V+,  W = s0 + (-R;R^2)_inf m(-R);   n+ = [W(R) - rho+ W(P)]/2
Usage: python3 mordell_law.py [a b]"""
import sys, os
parts = [x for x in sys.argv[1:] if x in ('a', 'b')] or ['a', 'b']
from mpmath import mp, mpf, mpc, qp, quad, exp, pi, cosh, sqrt, nstr, matrix
I = mpc(0, 1)

def frakm(q, N=90): return (1 + 4*sum(q**(mpf(n*(n + 1))/2)/(1 + q**n) for n in range(1, N)))/(4*qp(-q, q)**2*qp(q, q))
def phi(r, N=70): return 1 + 2*sum(r**(n*n) for n in range(1, N))

def part_a():
    mp.dps = 30
    ns = lambda x: nstr(abs(x), 3)
    print("part a, 30 digits, |difference|:")
    for tau in (mpc('0.3', '-0.8'), mpc('-0.45', '-1.1'), mpc('0.1', '-0.6')):
        sg = -tau; R = exp(-I*pi*tau); P = exp(I*pi/tau); q = R*R
        c = I*(I*tau)**(-mpf(1)/2); rt = sqrt(-I*sg)
        h = lambda w: quad(lambda s: exp(I*pi*sg*s*s - 2*pi*w*s)/cosh(pi*s), [-30, -8, -3, -1, 0, 1, 3, 8, 30])
        NN = 50
        A = lambda w: exp(I*pi*w)*sum(q**(mpf(n*(n + 1))/2)/(1 - exp(2*I*pi*w)*q**n) for n in range(-NN, NN + 1))
        B = lambda w: exp(I*pi*w/sg)*sum((-1)**n*P**(n*n)/(1 - exp(2*I*pi*w/sg)*P**(2*n)) for n in range(-NN, NN + 1))
        Th0 = sum(q**(mpf(n*(n - 1))/2) for n in range(-NN, NN + 1)); Th1 = sum((-1)**n*P**(n*n) for n in range(-NN, NN + 1))
        print("  tau =", nstr(tau, 3), "  |R| =", nstr(abs(R), 3), "  |P| =", nstr(abs(P), 3))
        ws = (mpc('0.3', '0.2'), mpc('-0.4', '0.1'))
        print("    Lemma P20 (a), (b) at two w:", ", ".join(ns(h(w) + h(w + 1) - 2/rt*exp(I*pi*(w + mpf(1)/2)**2/sg)) for w in ws), ";",
              ", ".join(ns(h(w) + exp(-2*I*pi*w - I*pi*sg)*h(w + sg) - 2*exp(-I*pi*w - I*pi*sg/4)) for w in ws))
        w = ws[0]
        print("    Lemma P21:", ns(A(w + 1) + A(w)), ns(A(w + sg) - R*exp(I*pi*w)*Th0 - R*exp(2*I*pi*w)*A(w)),
              ns(B(w + sg) + B(w)), ns(B(w + 1) - exp(-I*pi*w/sg)*Th1 + exp(-2*I*pi*w/sg)*B(w)))
        q18 = exp(I*pi*sg/4)                       # q^(1/8) = R^(1/4)
        print("    Jacobi:  Theta1 - (-i sigma)^(1/2) q^(1/8) Theta0:", ns(Th1 - rt*q18*Th0), "   Theta0 - 2(-q;q)^2 (q;q):", ns(Th0 - 2*qp(-q, q)**2*qp(q, q)), "   Theta1 - phi(-P):", ns(Th1 - phi(-P)))
        F = lambda w: -2*I/q18*A(w)/Th0 + 2*exp(-I*pi/(4*sg))/rt*exp(I*pi*(w - mpf(1)/2)**2/sg)*B(w)/Th1
        print("    Proposition M at w = 1/2, 0.3+0.2i, -0.4+0.1i, 1.3-0.4i:", ", ".join(ns(F(w) - h(w - mpf(1)/2)) for w in (mpf(1)/2,) + ws + (mpc('1.3', '-0.4'),)))
        # Lemma P20 in the base q' = P^2
        Q = P*P
        j = lambda z: qp(z, Q)*qp(Q/z, Q)*qp(Q, Q)
        m1 = lambda z: -z*sum((-1)**r*Q**(mpf(r*(r + 1))/2)*z**r/(1 - z*Q**r) for r in range(-NN, NN + 1))/j(z)
        Pf = lambda z: -sum(z*Q**k/(1 - z*Q**k)**2 for k in range(0, 150)) - sum((Q**k/z)/(1 - Q**k/z)**2 for k in range(1, 150))
        print("    Lemma P22 (base P^2) at zeta = 0.3+0.7i, P:", ", ".join(ns(m1(z) - frakm(Q) - (Pf(z) - Pf(mpf(-1)))/qp(Q, Q)**3) for z in (mpc('0.3', '0.7'), P)),
              "   P(-1) - P(q^(1/2)) - phi(q^(1/2))^4/4:", ns(Pf(mpf(-1)) - Pf(P) - phi(P)**4/4))
        mu = h(0)/2
        thR = phi(R)**4/(4*qp(q, q)**3); thP = phi(P)**4/(4*qp(Q, Q)**3)
        R14 = exp(-I*pi*tau/4); P14 = exp(I*pi/(4*tau))
        print("    Theorem 49, first and second form:", ns(mu - (frakm(q)/R14 - I*c/P14*(frakm(Q) - thP))), ns(mu - (frakm(q)/R14 - I*c/P14*frakm(Q) - thR/R14)),
              "   theta term: thR/R^(1/4) + i c thP/P^(1/4):", ns(thR/R14 + I*c*thP/P14))
        H1 = lambda Rr, r14: (frakm(Rr*Rr) - phi(Rr)**4/(8*qp(Rr*Rr, Rr*Rr)**3))/r14
        print("    Corollary:  mu(1/2;tau) - [H1(tau) - i c H1(-1/tau)]:", ns(mu - (H1(R, R14) - I*c*H1(P, P14))))
        u = sg
        N2 = sqrt(2)*quad(lambda w: exp(I*pi*u*w*w/2)*cosh(pi*w/2)/cosh(pi*w), [0, 1, 3, 8, 30])
        h2 = quad(lambda x: exp(I*pi*u/2*x*x - pi*x/2)/cosh(pi*x), [-30, -8, -3, -1, 0, 1, 3, 8, 30])
        Yh = lambda uu: exp(-I*pi*uu/8)*frakm(-exp(I*pi*uu))
        print("    remark:  N2(u) - h(1/4;u/2)/sqrt(2):", ns(N2 - h2/sqrt(2)), "   Yhat(u) + c(u) Yhat(-1/u) - N2(u):", ns(Yh(u) + exp(I*pi/4)*u**(-mpf(1)/2)*Yh(-1/u) - N2))

def part_b():
    here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, os.path.join(here, "..", "v57"))
    import w1_twist as W
    from w1_twist import Pt, tails, Vp, Vm
    mp.dps = 22
    print(f"part b, {mp.dps} digits:")
    for tau in [mpc("0.3", "-0.6"), mpc("-0.2", "-0.5"), mpc("0.7", "-0.9")]:
        R = exp(-pi*I*tau); P = exp(pi*I/tau)
        Wf = lambda t: tails(t, W.EPS) + qp(-t, t*t)*frakm(-t)
        G = lambda t: tails(t, W.EPSP)/2*Vm(t) + Wf(t)/2*Vp(t)
        Q = Pt(tau)
        # components of N along V+(R), V-(R)
        VR = matrix([[Vp(R)[0], Vm(R)[0]], [Vp(R)[1], Vm(R)[1]]])
        comp = mp.lu_solve(VR, Q.N)
        print(f"   tau = {nstr(tau, 3)}:  |N - G(R) + M G(P)| = {W.mx(Q.N - G(R) + Q.M*G(P))};  |n+ - (W(R) - rho+ W(P))/2| = {nstr(abs(comp[0] - (Wf(R) - Q.rp*Wf(P))/2), 3)}", flush=True)

if 'a' in parts: part_a()
if 'b' in parts: part_b()
