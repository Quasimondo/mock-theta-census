"""Addendum v74: W at the cusp R = -1 on the radius R = -e^(-eps): an exact formula and the asymptotic series.
   x = -i pi/eps,  P = e^(-eps),  Q = e^(-2 pi^2/eps);  W, X, the frame h_e, h_o, h'_e, h'_o as in v72 (psi_star/v72/cusp1.py).
   rho(s) = e^(-pi^2 s^2/eps + pi s)/((1 + w)(-P w; P^2)_inf),  w = e^(2 pi s)   (positive);   rhohat_j = int rho(s) e^(-2 pi^2 i j s/eps) ds;
   Cc(eps) = sqrt2 (pi/eps)^(1/2) e^(pi^2/(12 eps) - 5 eps/24),   2/kappa+ = -2 (pi/eps)^(1/2) e^(5 pi^2/(12 eps) - eps/6),   c_j = Q^(j^2/2)/(Q;Q)_j.
   (a) Theorem 68:  W(-e^(-eps)) = Cc [ h'_e sum_j c_j rhohat_j - Q^(-1/4) h_o sum_j c_j rhohat_(j+1) ] + (2/kappa+) X(Q)
   (b) Corollary:   W = Cc rhohat_0 (1 + delta') + (2/kappa+) X,  |delta'| <= 2.1 e^(-pi^2/eps)  (eps <= 2)
   (c) Lemma P42:   Li2(-w)/(2 eps) <= -log(-P w; P^2)_inf <= Li2(-w)/(2 eps) + (eps/2) w/(1 + w)
   (d) Theorem 69:  W e^(-pi^2/(20 eps))/C0 against the partial sums of sum_k b_k eps^k (b_k exact, from laplace.py),  C0 = sqrt2 phi/5^(1/4),  phi = (sqrt5 - 1)/2
   (e) large order: b_k/(k b_(k-1)) against -30/(11 pi^2), and b_k (-11 pi^2/30)^k/Gamma(k + 1/2)
   (f) the rigid half on the same radius:  t(-e^(-eps)) e^(pi^2/(20 eps)) -> sqrt2/(5^(1/4) phi),  so W t -> 2/sqrt5   (t by Theorem 42 of v60)
Usage: python3 radial.py [a b c d e f]"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "v72")); sys.path.insert(0, here)
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, qp, quad, log, polylog, cos, linspace, matrix, lu_solve
import cusp1
from laplace import expansion
parts = sys.argv[1:] or ["a", "b", "c", "d", "e", "f"]
I = mpc(0, 1)

def rho_fn(eps):
    P = exp(-eps)
    return lambda s: exp(-pi**2*s*s/eps + pi*s)/((1 + exp(2*pi*s))*qp(-P*exp(2*pi*s), P*P))
def rhohat(eps, j, pieces=None):
    rho = rho_fn(eps); L = 6*sqrt(eps) + 1
    n = pieces or max(16, int(8*j*L*pi/eps) + 16)
    pts = linspace(-L, L, n + 1)
    return quad(lambda s: rho(s)*exp(-2*pi**2*I*j*s/eps), pts)
def Cc(eps): return sqrt(2)*sqrt(pi/eps)*exp(pi**2/(12*eps) - 5*eps/24)
def Wdirect(eps): return cusp1.pair(-exp(-eps))[1].real
def frame(Q, Kmax=30):
    ip = [1/qp(Q, Q, m) for m in range(2*Kmax + 2)]
    hpe = sum((-1)**k*Q**(k*k)*ip[2*k] for k in range(Kmax))
    ho4 = sum((-1)**k*Q**(k*k + 2*k)*ip[2*k + 1] for k in range(Kmax))          # Q^(-3/4) h_o
    tau = lambda n: sum(Q**(m*(m + 1)//2)*ip[m] for m in range(n + 1, 2*Kmax + 1))
    ss = -sum((-1)**k*Q**(-k*(k + 1))*tau(2*k) for k in range(8))
    X = ss + qp(-Q, Q)*cusp1.MM(Q)
    return hpe, ho4, X

if "a" in parts:
    mp.dps = 25
    print("(a) Theorem 68: W(-e^(-eps)) against the formula with the Fourier coefficients of rho (25 digits)")
    for eps in (mpf(3), mpf(2), mpf(1)):
        Q = exp(-2*pi**2/eps); hpe, ho4, X = frame(Q)
        rh = [rhohat(eps, j) for j in range(6)]
        c = [Q**(mpf(j*j)/2)/qp(Q, Q, j) for j in range(5)]
        br = hpe*sum(c[j]*rh[j] for j in range(5)) - sqrt(Q)*ho4*sum(c[j]*rh[j + 1] for j in range(5))
        kinv2 = -2*sqrt(pi/eps)*exp(5*pi**2/(12*eps) - eps/6)
        W = Wdirect(eps); rhs = Cc(eps)*br + kinv2*X
        print(f"   eps = {nstr(eps, 3)}: W = {nstr(W, 20)},  formula - W = {nstr(abs(rhs - W), 3)},  |Im| = {nstr(abs(rhs.imag), 3)},  rhohat_1/rhohat_0 = {nstr(rh[1]/rh[0], 6)}", flush=True)

if "b" in parts:
    mp.dps = 40
    print("(b) Corollary: W/(Cc rhohat_0) - 1 against the bound 2.1 e^(-pi^2/eps) (40 digits)")
    for eps in (mpf(2), mpf(1), mpf(1)/2, mpf(1)/4):
        W = Wdirect(eps); r0 = rhohat(eps, 0).real
        print(f"   eps = {nstr(eps, 3)}: W/(Cc rhohat_0) - 1 = {nstr(W/(Cc(eps)*r0) - 1, 6)},  2.1 e^(-pi^2/eps) = {nstr(2.1*exp(-pi**2/eps), 3)}", flush=True)

if "c" in parts:
    mp.dps = 25
    print("(c) Lemma P42: -log(-P w; P^2)_inf - Li2(-w)/(2 eps), divided by (eps/2) w/(1+w)  (must lie in [0, 1]; the Euler-Maclaurin value is 1/6)")
    for eps in (mpf(1), mpf(1)/10, mpf(1)/100):
        row = []
        for w in (mpf(1)/100, mpf(6)/10, mpf(5), mpf(1000)):
            P = exp(-eps); v = -log(qp(-P*w, P*P)) - polylog(2, -w)/(2*eps)
            row.append(nstr(v/(eps/2*w/(1 + w)), 6))
        print(f"   eps = {nstr(eps, 3)}: " + ", ".join(row))

if "d" in parts or "e" in parts:
    KS = 40
    A, a, b = expansion(KS)
if "d" in parts:
    mp.dps = 40
    bb = [t.hi(45) for t in b]
    phi = (sqrt(5) - 1)/2; C0 = sqrt(2)*phi/mpf(5)**(mpf(1)/4)
    print("(d) Theorem 69: T(eps) = W(-e^(-eps)) e^(-pi^2/(20 eps))/C0 against the partial sums S_K = sum_(k<=K) b_k eps^k (40 digits)")
    print("    b_1..b_6 =", ", ".join(nstr(t, 12) for t in bb[1:7]))
    for eps in (mpf(2)/5, mpf(1)/5, mpf(1)/10, mpf(1)/20, mpf(1)/40, mpf(1)/80):
        r0 = rhohat(eps, 0).real; T = Cc(eps)*r0*exp(-pi**2/(20*eps))/C0
        note = ""
        if eps >= mpf(1)/20:
            Td = Wdirect(eps)*exp(-pi**2/(20*eps))/C0; note = f" (from W itself: difference {nstr(abs(Td - T), 3)})"
        res = []
        for K in (0, 1, 2, 4, 6, 10):
            S = sum(bb[k]*eps**k for k in range(K + 1)); res.append(f"K={K}: {nstr(T - S, 3)} [{nstr(bb[K + 1]*eps**(K + 1), 3)}]")
        best = min(range(1, KS), key=lambda K: abs(bb[K + 1]*eps**(K + 1)))
        Sb = sum(bb[k]*eps**k for k in range(best + 1))
        print(f"   eps = {nstr(eps, 4)}: T = {nstr(T, 15)}{note};  T - S_K [next term]: " + "; ".join(res) + f";  least term at K = {best}: T - S = {nstr(T - Sb, 3)}", flush=True)

if "e" in parts:
    mp.dps = 30
    from mpmath import gamma
    bb = [t.hi(30) for t in b]
    xi = 11*pi**2/30
    print("(e) large order: the quotients b_k/(k b_(k-1)) against -30/(11 pi^2) =", nstr(-1/xi, 10), ", and c_k = b_k (-11 pi^2/30)^k/Gamma(k + 1/2)")
    r = {k: bb[k]/(k*bb[k - 1]) for k in range(2, KS + 1)}
    print("    quotients at k = 5, 10, 20, 30, 40:", ", ".join(nstr(r[k], 8) for k in (5, 10, 20, 30, 40)))
    print("    c_k at k = 10, 16, 22, 28, 34, 40:", ", ".join(nstr(bb[k]*(-xi)**k/gamma(k + mpf(1)/2), 8) for k in (10, 16, 22, 28, 34, 40)))
    print("    b_10, b_20, b_30, b_40 =", ", ".join(nstr(bb[k], 8) for k in (10, 20, 30, 40)))

if "f" in parts:
    mp.dps = 30
    phi = (sqrt(5) - 1)/2; C0 = sqrt(2)*phi/mpf(5)**(mpf(1)/4); C1 = sqrt(2)/(phi*mpf(5)**(mpf(1)/4))
    print("(f) t(-e^(-eps)) e^(pi^2/(20 eps))/C1, C1 = sqrt2/(5^(1/4) phi) =", nstr(C1, 10), ";  W t against 2/sqrt5 =", nstr(2/sqrt(5), 10))
    for eps in (mpf(2)/5, mpf(1)/5, mpf(1)/10, mpf(1)/20, mpf(1)/40, mpf(1)/80):
        p = exp(-eps); Q = exp(-2*pi**2/eps)
        pre = sqrt(2)*exp(-eps/24 - pi**2/(12*eps))*qp(-Q, Q)                    # (p;p^2)_inf by the law of eta
        tot = mpf(0); den = mpf(1); k = 0
        while True:
            term = p**(2*k*k + 3*k + 1)/(den*(1 - p**(2*k + 1))); tot += term; k += 1; den *= 1 - p**(2*k)
            if k > 5/eps and term < mpf(10)**(-35)*tot: break
        t = pre*tot
        if eps == mpf(2)/5:
            chk = abs(t - cusp1.tails(-p, cusp1.EPSP)) + abs(pre - qp(p, p*p))
        W = Cc(eps)*rhohat(eps, 0).real
        print(f"   eps = {nstr(eps, 4)}: t e^(pi^2/(20 eps))/C1 = {nstr(t*exp(pi**2/(20*eps))/C1, 10)},  W t = {nstr(W*t, 10)}" + (f"  (t against its definition by tails: {nstr(chk, 3)})" if eps == mpf(2)/5 else ""), flush=True)
