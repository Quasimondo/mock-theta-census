"""Addendum v93: the law of v86 on the lattice has the form of a period relation.

Below the axis (Im x < 0), Q = e^{-2 pi i x}, Qt = e^{2 pi i/x} (the nome at -1/x), u_k = Ghat(-Q^k) (double sums of v92),
  g(x) = (Q^{-11/60} u_0, Q^{-59/60} u_{-1}),   N = (2/sqrt 5) [[-s2, s1], [s1, s2]],  s_j = sin(j pi/5),  N^2 = 1.

  1  the coefficients of the law of v86 at a = 1/2 and a = 1/2 + x:  the coefficient functions of u~_0, u~_{-1}
     are N_jk/x times powers of the nomes (Observation M10)
  2  g(x) - N g(-1/x)/x = psi(x), with psi from the kernel integrals alone (the law, Observation M4 of v86, on the lattice)
  3  the reconstruction 2 g = psi(x) + N psi(-1/x)/x, and g = -(Q^{-11/60} P1, Q^{1/60} P3) with the two cone sums

Uses psi_star/v55/k1_below.py and psi_star/v56/y1_below.py (integrals below the axis). mpmath, 22 digits, about 4 minutes.
Run: python3 period.py > run_log_period.txt
"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
for v in ("v56", "v55", "v38"): sys.path.insert(0, os.path.join(here, "..", v))
_a = sys.argv; sys.argv = [_a[0], "none"]
from y1_below import BelowY
sys.argv = _a
from k1_below import Below
from mpmath import mp, mpf, mpc, exp, pi, qp, sqrt, nstr, sin, matrix
I = mpc(0, 1); H = mpf(1)/2
mp.dps = 22
c1 = 2/sqrt(5)*sin(pi/5); c2 = 2/sqrt(5)*sin(2*pi/5)
N = matrix([[-c2, c1], [c1, c2]])
EXP = (mpf(11)/60, mpf(59)/60)

def law(x):
    """coefficients of the law at a = 1/2 (j = 0) and a = 1/2 + x (j = 1):
       u(a) = psi_raw + A u~_0 + B u~_{-1}; returns [(psi_raw, A, B), ...]"""
    Bl = Below(x); P = Bl.P; Qx = Bl.Q; b = Bl.b
    out = []
    for a in (H, H + x):
        a1 = a - H
        I0 = Bl.I_formula(a1); I1 = Bl.I_formula(a1 - 1)
        def B0(c0):
            By = BelowY(x, c0); a1c = a - c0
            return By.Jy_formula(a) - By.wt*Bl.I_formula(a1c - 1) + By.wt/P*Bl.I_formula(a1c)
        K = 16; rho = mpf('0.12')
        der = sum(B0(H + rho*exp(2*pi*I*k/K))*exp(-2*pi*I*k/K) for k in range(K))/(K*rho)
        nu0 = I*qp(P*P, P*P)*exp(-pi*I*a + pi*I/(4*x) - pi*I*a/x)/(b*exp(2*pi*I*x/8))/(-2*pi*I*qp(Qx, Qx))
        out.append((nu0*(der - (2*pi*I/x)*I0), nu0*(2*pi*I/x)*I0, nu0*(2*pi*I/x)*(I0/P**2 - I1/P)))
    return out

def poch_list(Q, n): return [qp(Q, Q, k) for k in range(n)]
def lattice(x):
    """u_0, u_{-1} from the double sums of Theorem 94 (v92)"""
    Q = exp(-2*pi*I*x); po = poch_list(Q, 200); Qi = qp(Q, Q)
    def sm(a, b):
        n = a + b - 1
        return Q**(a*b)/po[n] if n >= 0 else 0
    u0 = Qi*(sum(sm(a, b) for a in range(1, 40) for b in range(a, a + 90)) - sum(sm(a, a) for a in range(1, 40))/2)
    um = mpf(0)
    for a in range(1, 40):
        for b in range(a, a + 90):
            um += Q**(1 - a)*sm(a, b)*(H if b <= a + 2 else 1)
    um = Qi*(um - Q/2 - Q/(2*(1 - Q)))
    return u0, um
def cones(x):
    Q = exp(-2*pi*I*x); P1 = mpf(0); P3 = mpf(0)
    for n in range(-14, 15):
        for nu in range(-24, 25):
            s = 1 if (n + nu) % 2 == 0 else -1
            for x0, tgt in ((3, 1), (1, 3)):
                X = abs(10*n + x0); Y = abs(6*nu + 1)
                if X > Y: continue
                e = (3*nu*nu + nu)//2 - (5*n*n + x0*n)//2
                t = (1 if X < Y else H)*s*Q**e
                if tgt == 1: P1 += t
                else: P3 += t
    return P1, P3
def gvec(x):
    Q = lambda al: exp(-2*pi*I*x*al)
    u0, um = lattice(x)
    return matrix([Q(-EXP[0])*u0, Q(-EXP[1])*um])
def psi(x):
    Q = lambda al: exp(-2*pi*I*x*al)
    L = law(x)
    return matrix([Q(-EXP[0])*L[0][0], Q(-EXP[1])*L[1][0]]), L

print("constants: 2 s1/sqrt5 = %s, 2 s2/sqrt5 = %s" % (nstr(c1, 18), nstr(c2, 18)))
for x in (mpc('0.3', '-0.6'), mpc('-0.4', '-0.7')):
    xt = -1/x
    print("x = %s,  -1/x = %s,  |Q| = %s, |Qt| = %s" % (nstr(x, 3), nstr(xt, 4), nstr(abs(exp(-2*pi*I*x)), 3), nstr(abs(exp(-2*pi*I*xt)), 3)))
    ps, L = psi(x)
    Qf = lambda al: exp(-2*pi*I*x*al); Qtf = lambda al: exp(2*pi*I/x*al)
    print("1  x * coefficient / (nome powers):")
    for j in (0, 1):
        A = L[j][1]*x*Qf(-EXP[j])*Qtf(EXP[0]); B = L[j][2]*x*Qf(-EXP[j])*Qtf(EXP[1])
        print("   row %d: %s, %s;  |difference to N| = %s, %s" % (j + 1, nstr(A, 18), nstr(B, 18), nstr(abs(A - N[j, 0]), 2), nstr(abs(B - N[j, 1]), 2)))
    g = gvec(x); gt = gvec(xt)
    r = g - N*gt/x - ps
    print("2  g(x) - N g(-1/x)/x - psi(x):  %s, %s   (|g| = %s, %s)" % (nstr(abs(r[0]), 2), nstr(abs(r[1]), 2), nstr(abs(g[0]), 3), nstr(abs(g[1]), 3)))
    pst, _ = psi(xt)
    rec = (ps + N*pst/x)/2
    P1, P3 = cones(x)
    f = matrix([Qf(-EXP[0])*P1, Qf(mpf(1)/60)*P3])
    print("3  psi(x) + N psi(-1/x)/x - 2 g(x):  %s, %s" % (nstr(abs(2*rec[0] - 2*g[0]), 2), nstr(abs(2*rec[1] - 2*g[1]), 2)))
    print("   the reconstruction against the cone sums, rec + f:  %s, %s" % (nstr(abs(rec[0] + f[0]), 2), nstr(abs(rec[1] + f[1]), 2)))
    sys.stdout.flush()
