"""Addendum v96: the law of the member y = q on the lattice, above and below the axis.

  python3 law_lattice.py        both parts (about 4 minutes)
  python3 law_lattice.py up     part 1 alone (it uses the modules of ../v35; part 2 those of ../v38, ../v55)

1. Above the axis (Im x > 0; q = e^{2 pi i x}, p = e^{-pi i/x}, qt = p^2; integrals by quadrature, code of v35):
   (a) the four state integrals I(0), I(1/b), I(b), I(b + 1/b) against Proposition M of v24;
   (b) the relation I(v - 1/b) = p I(v) + I(v + 1/b) at v = 0 and v = b  ((B1) of v12 with e^{2 pi i v/b} = 1);
   (c) 2 pi i nu0 I(a1/b) and -2 pi i nu0 p I((a1+1)/b) against the rows of N (Theorem 101);
   (d) Theorem 102 (A):  G+(x) - N G+(-1/x)/x - psi(x), with
       psi_j = q^{e_j} nu0 { B0'(1/2) - (2 pi i/x) I(a1/b) }  at a = 1/2 (j = 1) and a = 1/2 + x (j = 2);
       B0' by Cauchy's formula on 8 points of the circle |c0 - 1/2| = 0.02.
2. Below the axis (Im x < 0; Q = e^{-2 pi i x}, P = e^{pi i/x}; I by Theorem 37 of v55):
   (a), (b), (c) as above for the continuations.
"""
import sys, os, subprocess
here = os.path.dirname(os.path.abspath(__file__))
from mpmath import mp, mpf, mpc, exp, pi, nstr, qp, sqrt, sin, matrix
I = mpc(0, 1); H = mpf(1)/2
MODE = sys.argv[1] if len(sys.argv) > 1 else "all"


def consts():
    s1, s2 = sin(pi/5), sin(2*pi/5); c = 2/sqrt(5)
    return s1, s2, c, matrix([[-s2, s1], [s1, s2]])*c


def closed(x):
    """Proposition M of v24 as functions on the cut plane: e^{-pi i/4} (2/sqrt 5) s e^{-pi i (A x + B/x)/30}"""
    s1, s2, c, N = consts(); eps = exp(-I*pi/4)
    f = lambda s, A, B: eps*c*s*exp(-pi*I*(A*x + B/x)/30)
    return {"I(0)": f(s2, 1, 1), "I(1/b)": f(s1, 1, 19), "I(b)": f(s1, 19, 1), "I(b+1/b)": -f(s2, 19, 19)}


def part_up():
    sys.path.insert(0, os.path.join(here, "..", "v35"))
    from geny import Pt, FF
    from lines import Jk, Ifree, choose
    mp.dps = 20
    s1, s2, c, N = consts(); E = (mpf(11)/60, mpf(59)/60)
    print("1. above the axis (20 digits, quadrature)")
    for x in (mpc('0.25', '0.9'), mpc('-0.3', '0.8')):
        P0 = Pt(H, H, x); ln = choose(P0, 0); d = ln[0]; b = P0.b; p = P0.p; q = P0.q
        Iv = {"I(0)": Ifree(P0, mpf(0), d), "I(1/b)": Ifree(P0, 1/b, d), "I(b)": Ifree(P0, b, d), "I(b+1/b)": Ifree(P0, b + 1/b, d)}
        cl = closed(x)
        print("   x = %s" % nstr(x, 3))
        print("   (a) " + ", ".join("%s: %s" % (k, nstr(abs(Iv[k] - cl[k]), 2)) for k in Iv))
        print("   (b) v = 0: %s,  v = b: %s" % (nstr(abs(Ifree(P0, -1/b, d) - p*Iv["I(0)"] - Iv["I(1/b)"]), 2),
                                                  nstr(abs(Ifree(P0, b - 1/b, d) - p*Iv["I(b)"] - Iv["I(b+1/b)"]), 2)))
        qpow = lambda al: exp(2*pi*I*x*al); qtpow = lambda al: exp(-2*pi*I*al/x)
        G = lambda z, qq: FF(z, qq, qq)
        Gp = lambda xx: matrix([exp(2*pi*I*xx*E[0])*G(mpf(-1), exp(2*pi*I*xx)), exp(2*pi*I*xx*E[1])*G(-exp(2*pi*I*xx), exp(2*pi*I*xx))])
        psi = []
        for j, a in enumerate((H, H + x)):
            Pa = Pt(a, H, x); ln = choose(Pa, 0); d = ln[0]
            nu0 = -(b/(2*pi))*qp(q, q)*exp(-pi*I*a + pi*I/(4*x) - pi*I*a/x)/(qpow(mpf(1)/8)*qp(p*p, p*p))
            I0 = Iv["I(0)"] if j == 0 else Iv["I(b)"]; I1 = Iv["I(1/b)"] if j == 0 else Iv["I(b+1/b)"]
            cA = 2*pi*I*nu0*I0*qpow(E[j])*qtpow(-E[0]); cB = -2*pi*I*nu0*p*I1*qpow(E[j])*qtpow(-E[1])
            print("   (c) row %d: %s, %s" % (j + 1, nstr(abs(cA - N[j, 0]), 2), nstr(abs(cB - N[j, 1]), 2)))
            def B0(c0):
                P = Pt(a, c0, x); a1 = a - c0
                return Jk(P, a1/b, 0, ln) - P.wt*Ifree(P, (a1 - 1)/b, d) + P.wt*P.p*P.T*Ifree(P, a1/b, d)
            K = 8; rho = mpf('0.02')
            der = sum(B0(H + rho*exp(2*pi*I*k/K))*exp(-2*pi*I*k/K) for k in range(K))/(K*rho)
            print("       |B0(1/2)| = %s, |T - 1| = %s" % (nstr(abs(B0(H)), 2), nstr(abs(Pa.T - 1), 2)), flush=True)
            psi.append(qpow(E[j])*nu0*(der - (2*pi*I/x)*I0))
        r = Gp(x) - N*Gp(-1/x)/x - matrix(psi)
        print("   (d) G+(x) - N G+(-1/x)/x - psi(x): %s, %s   (|G+| = %s, %s; |psi| = %s, %s)"
              % (nstr(abs(r[0]), 2), nstr(abs(r[1]), 2), nstr(abs(Gp(x)[0]), 3), nstr(abs(Gp(x)[1]), 3), nstr(abs(psi[0]), 3), nstr(abs(psi[1]), 3)), flush=True)


if MODE == "up":
    part_up(); sys.exit(0)

sys.stdout.flush()
subprocess.run([sys.executable, os.path.abspath(__file__), "up"])
sys.stdout.flush()

for v in ("v55", "v38"): sys.path.insert(0, os.path.join(here, "..", v))
_a = sys.argv; sys.argv = [_a[0], "none"]
from k1_below import Below
sys.argv = _a
mp.dps = 22
s1, s2, c, N = consts(); E = (mpf(11)/60, mpf(59)/60)
print("2. below the axis (22 digits, Theorem 37 of v55)")
for x in (mpc('0.3', '-0.6'), mpc('-0.4', '-0.7')):
    Bl = Below(x); P = Bl.P; Q = Bl.Q; b = Bl.b
    Iv = {"I(0)": Bl.I_formula(mpf(0)), "I(1/b)": Bl.I_formula(mpf(1)), "I(b)": Bl.I_formula(x), "I(b+1/b)": Bl.I_formula(x + 1)}
    cl = closed(x)
    print("   x = %s" % nstr(x, 3))
    print("   (a) " + ", ".join("%s: %s" % (k, nstr(abs(Iv[k] - cl[k]), 2)) for k in Iv))
    print("   (b) v = 0: %s,  v = b: %s" % (nstr(abs(Bl.I_formula(mpf(-1)) - Iv["I(0)"]/P - Iv["I(1/b)"]), 2),
                                              nstr(abs(Bl.I_formula(x - 1) - Iv["I(b)"]/P - Iv["I(b+1/b)"]), 2)))
    Qpow = lambda al: exp(-2*pi*I*x*al); Qtpow = lambda al: exp(2*pi*I*al/x)
    for j, a in enumerate((H, H + x)):
        nu0 = I*qp(P*P, P*P)*exp(-pi*I*a + pi*I/(4*x) - pi*I*a/x)/(b*exp(2*pi*I*x/8))/(-2*pi*I*qp(Q, Q))
        el = -exp(I*pi/4)/(2*pi)*exp(-pi*I*a + pi*I/(6*x) - pi*I*a/x - pi*I*x/3)
        I0 = Iv["I(0)"] if j == 0 else Iv["I(b)"]; I1 = Iv["I(1/b)"] if j == 0 else Iv["I(b+1/b)"]
        cA = 2*pi*I*nu0*I0*Qpow(-E[j])*Qtpow(E[0]); cB = -2*pi*I*nu0*I1/P*Qpow(-E[j])*Qtpow(E[1])
        print("   (c) row %d: %s, %s;   nu0 (eta quotient) against the elementary form: %s" % (j + 1, nstr(abs(cA - N[j, 0]), 2), nstr(abs(cB - N[j, 1]), 2), nstr(abs(nu0/el - 1), 2)))
