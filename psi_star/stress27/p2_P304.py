# 27, Priority 2: v232 Lemma P304 (b), the checkable steps, with own code (mpmath).
#  (1) the graph y(x) of Lemma P303 by Newton on Im Phi(x + iy) = 0, Phi = -u^2/2 + Li2(e^{iu})/2; the pieces of Gamma:
#      Gamma_0 = {Phi_c >= 0} (r <= gamma_0 = A0), Gamma_1 (0 >= Phi_c >= Phi_c(x3)), the exit lines Im u = y3, |x| >= x3 = 2.8;
#      y_min on Gamma, Phi real on Gamma_1 and <= 0, H <= 0.032 on the exit line, Lemma P241 (a) at random sigma.
#  (2) the integrand of the proof: e^{Phi/tau} A [1 + int e^{-s/tau} E ds] = e^{-u^2/(2 tau) + iu/2} / (e^{iu}; e^{-2tau})_inf
#      (Lemma P239 (b) with Lemma P238 (a)); the integral over Gamma against g1(tau) = O(e^{-tau}) from its q-series.
#  (3) the piece Gamma_0 against the Laplace integral int_0^{gamma_0} e^{-s/tau} s^{-1/2} b(s) ds, b from the exact rho_j(phi) of
#      p2_P298 (b(s) = b0 sum rho_j(phi) Gamma(1/2)/Gamma(j+1/2) s^j): eps_1 = e^{-A0/tau} int_{Gamma_0} - Laplace, against
#      t e^{-gamma_0 kappa}; and the whole formula: g1 (2 pi tau)^{1/2} e^{-tau/8} e^{-A0/tau} - Laplace against
#      t e^{-gamma_0 kappa} + (|tau|/t)^{1/2} e^{0.032/t - A0 kappa}.
import sys, time
import mpmath as mp
mp.mp.dps = 22
phi = (1 + mp.sqrt(5)) / 2
A0 = mp.pi ** 2 / 20; g0 = A0; x3 = mp.mpf("2.8")
Phi = lambda u: -u ** 2 / 2 + mp.polylog(2, mp.exp(1j * u)) / 2
dPhi = lambda u: -u + (-1j) * mp.log(1 - mp.exp(1j * u)) / 2 * 1j * 1j * (-1)   # d/du Li2(e^{iu})/2 = -(i/2) log(1 - e^{iu})
def dPhi(u): return -u - 0.5j * mp.log(1 - mp.exp(1j * u))
def ygraph(x, y0):
    f = lambda y: mp.im(Phi(x + 1j * y))
    return mp.findroot(f, y0)
def yprime(x, y):
    d = dPhi(x + 1j * y); return -mp.im(d) / mp.re(d)

def geometry():
    out = {}
    # y on a grid of (0, x3], continuation from log phi
    xs = [mp.mpf(k) / 200 * x3 for k in range(1, 201)]; ys = []; y = mp.log(phi)
    for x in xs: y = ygraph(x, y); ys.append(y)
    out["y(0+) -> log phi"] = (ygraph(mp.mpf("1e-8"), mp.log(phi)) - mp.log(phi))
    out["y3 = y(2.8)"] = ys[-1]
    out["y_min on [0, x3]"] = min(ys)
    out["y(x) <= Cl2(x)/(2x) on the grid"] = all(yy <= mp.clsin(2, x) / (2 * x) for x, yy in zip(xs, ys))
    Pc = [mp.re(Phi(x + 1j * yy)) for x, yy in zip(xs, ys)]
    out["max |Im Phi| on the graph"] = max(abs(mp.im(Phi(x + 1j * yy))) for x, yy in zip(xs, ys))
    out["Phi_c decreasing on the grid"] = all(Pc[i + 1] < Pc[i] for i in range(len(Pc) - 1))
    # x0: Phi_c(x0) = 0 (end of Gamma_0), r3
    x0 = mp.findroot(lambda x: mp.re(Phi(x + 1j * ygraph(x, mp.mpf("0.2")))), mp.mpf("1.2"))
    out["x0 (Phi_c = 0, end of Gamma_0), y(x0)"] = (x0, ygraph(x0, mp.mpf("0.2")))
    out["r3 = A0 - Phi_c(x3)"] = A0 - Pc[-1]
    # H on the exit line
    y3 = ys[-1]; Hmax = 0; xm = None
    for k in range(0, 4001):
        x = x3 + mp.mpf(k) / 100
        P = Phi(x + 1j * y3); H = (abs(P) + mp.re(P)) / 2
        if H > Hmax: Hmax, xm = H, x
    out["max H on the exit line x in [2.8, 42.8]"] = (Hmax, xm)
    # Lemma P241 (a) at random points and sigma
    import random; random.seed(1); worst = -1
    for _ in range(2000):
        u = mp.mpf(random.uniform(-6, 6)) + 1j * mp.mpf(random.uniform(0.01, 1.5)); s = mp.mpf(random.uniform(-30, 30))
        P = Phi(u); lhs = (mp.re(P) + s * mp.im(P)) / (1 + s * s); H = (abs(P) + mp.re(P)) / 2
        worst = max(worst, lhs - H)
    out["max of t Re(Phi/tau) - H over 2000 random (u, sigma)"] = worst
    return out, x0, y3

def logpoch(z, Q):                  # log (z; Q)_inf
    s = mp.mpf(0); qm = mp.mpf(1); eps = mp.mpf(10) ** (-mp.mp.dps - 3)
    while True:
        term = z * qm
        if abs(term) < eps: break
        s += mp.log(1 - term); qm *= Q
    return s

def integrand(u, tau):
    return mp.exp(-u ** 2 / (2 * tau) + 1j * u / 2 - logpoch(mp.exp(1j * u), mp.exp(-2 * tau)))

def g1(tau):                        # O(q) = sum q^{m(m+1)/2} / (q^2; q^2)_m at q = e^{-tau}
    with mp.workdps(mp.mp.dps + 40):
        q = mp.exp(-tau); s = mp.mpf(0); den = mp.mpf(1); m = 0; q2 = q * q; best = 0
        while True:
            term = q ** (m * (m + 1) // 2) / den
            s += term
            if m > 10 and abs(term) < abs(s) * mp.mpf(10) ** (-mp.mp.dps - 10): break
            m += 1; den *= (1 - q2 ** m)
        return +s

def path_integral(tau, x0, y3, which="all"):
    t = mp.re(tau); sg = mp.im(tau) / t
    def graph_piece(a, b):          # x from a to b (0 <= a < b <= x3) on the right half and its mirror -conj on the left
        def f(x):
            y = ygraph(x, YG[0]); YG[0] = y
            u = x + 1j * y; du = 1 + 1j * yprime(x, y)
            ul = -mp.conj(u); dul = mp.conj(du)       # left half: u_-(x) = -conj u_+, traversed from left to right
            return integrand(u, tau) * du + integrand(ul, tau) * dul
        YG = [mp.log(phi) if a == 0 else ygraph(a, mp.mpf("0.2"))]
        pts = mp.linspace(a, b, 9)
        return mp.quad(f, pts, maxdegree=5)
    tot = 0
    if which in ("all", "gamma0"): tot += graph_piece(mp.mpf(0), x0)
    if which == "gamma0": return tot
    tot += graph_piece(x0, x3)
    W = 6 + 8 * mp.sqrt(t * (1 + sg ** 2))           # Gaussian: e^{-x^2/(2t(1+sg^2))}
    Xend = x3 + 2 + mp.sqrt(2 * t * (1 + sg ** 2) * (mp.mp.dps + 10) * mp.log(10)) + 4
    def fr(x): return integrand(x + 1j * y3, tau) + integrand(-x + 1j * y3, tau)
    tot += mp.quad(fr, mp.linspace(x3, Xend, 16), maxdegree=5)
    return tot

def bfun_coeffs(Jmax):
    sys.argv = [sys.argv[0]]
    import p2_P298 as P
    P.N = 2 * Jmax + 2
    rho = P.exact(Jmax)
    with mp.workdps(60):
        r = [x.ev(1 + phi / 2) for x in rho]
    b0 = mp.sqrt(2) * mp.sqrt(phi) / mp.sqrt(1 + phi / 2)
    return [b0 * r[j] * mp.gamma(0.5) / mp.gamma(j + 0.5) for j in range(Jmax + 1)]

def laplace(tau, bc):
    b = lambda s: sum(c * s ** j for j, c in enumerate(bc))
    # s = v^2: 2 int_0^{sqrt g0} e^{-v^2/tau} b(v^2) dv
    return 2 * mp.quad(lambda v: mp.exp(-v * v / tau) * b(v * v), [0, mp.sqrt(g0) / 3, 2 * mp.sqrt(g0) / 3, mp.sqrt(g0)])

if __name__ == "__main__":
    t0 = time.time()
    G, x0, y3 = geometry()
    for k, v in G.items():
        print("%-60s %s" % (k, mp.nstr(v, 8) if not isinstance(v, (tuple, bool)) else (v if isinstance(v, bool) else tuple(mp.nstr(w, 8) for w in v))))
    print("[geometry %.0f s]" % (time.time() - t0), flush=True)
    bc = bfun_coeffs(30)
    print("b0 Gamma(1/2)/(2 pi)^{1/2} - (2/sqrt5)^{1/2} = %s; last coefficient |b_30| gamma0^30 = %s" % (
        mp.nstr(bc[0] * mp.gamma(0.5) / mp.sqrt(2 * mp.pi) - mp.sqrt(2 / mp.sqrt(5)), 3), mp.nstr(abs(bc[-1]) * g0 ** 30, 3)), flush=True)
    print("   t      sigma   |path - g1|/|g1|   |eps1|/(t e^{-g0 kap})   whole formula: |diff|/(t e^{-g0 kap} + (|tau|/t)^{1/2} e^{0.032/t - A0 kap})")
    for t, sg in [(mp.mpf("0.04"), 0), (mp.mpf("0.02"), 0), (mp.mpf("0.04"), -1), (mp.mpf("0.02"), -1), (mp.mpf("0.04"), 4),
                  (mp.mpf("0.02"), 4), (mp.mpf("0.04"), -8), (mp.mpf("0.02"), -8), (mp.mpf("0.01"), 2)]:
            tau = t * (1 + 1j * sg); kap = 1 / (t * (1 + sg ** 2))
            pref = mp.sqrt(2 * mp.pi * tau) * mp.exp(-tau / 8) * mp.exp(-A0 / tau)
            G1 = g1(tau)
            PI_all = path_integral(tau, x0, y3) / mp.sqrt(2 * mp.pi * tau) * mp.exp(tau / 8)
            P0 = path_integral(tau, x0, y3, "gamma0") * mp.exp(-A0 / tau)
            L = laplace(tau, bc)
            e1 = P0 - L
            whole = G1 * pref - L
            sc = t * mp.exp(-g0 * kap) + mp.sqrt(abs(tau) / t) * mp.exp(mp.mpf("0.032") / t - A0 * kap)
            print("  %.3f  %5.1f   %10s        %10s                 %10s     [%.0f s]" % (float(t), float(sg), mp.nstr(abs(PI_all - G1) / abs(G1), 3),
                  mp.nstr(abs(e1) / (t * mp.exp(-g0 * kap)), 4), mp.nstr(abs(whole) / sc, 4), time.time() - t0), flush=True)
