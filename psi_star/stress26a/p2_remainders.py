# 26a, Priority 2: the constants of v210 Lemma P243, v212 Lemma P250 (c), v218 Lemma P271, against measured values.
#  (1) K in |a_j| <= K j! rho^{-j} (rho = 0.26), |b_j| <= K j! rho_i^{-j} (0.28; v218: R = 0.385), j < 170.
#  (2) The remainder of the expansion after J terms, g(tau) - (2/sqrt5)^{1/2} e^{A0/tau} sum_{j<J} a_j tau^j (and g_i with b_j),
#      computed from the exact coefficients, divided by the bound without its constant C (and without t^{-C}):
#        P243 (b): t^{-1/2} e^{0.2445/t} + e^{A0 kappa} (e^{-sigma1 kappa} + J M_J),  sigma1 = 1/4, rho = 0.26
#        P250 (c): |e^{A1/tau}| (e^{-kappa0 kappa} + J M_J),  kappa0 = 0.15709, sigma1 = 0.2, rho_i = 0.28   (0 <= sigma <= lam)
#        P271 (b): |e^{A1/tau}| (e^{-gamma/|tau|} + J M_J'),  R = 0.385, gamma(sigma) of v218            (0.4 <= sigma <= 8)
#      M_J = max Gamma(j+1/2) (rho kappa)^{-j} over min(J, 0.9 sigma1 kappa) <= j <= J (log-convex: the larger end value).
#      The implied constant should stay bounded as t -> 0 for each J (including the J ~ rho kappa of the theorems).
import math, time, pickle
import mpmath as mp
from bessel26 import load_coeffs, coeff_values

def gsum(coef, tau):
    z = mp.exp(-tau); s = mp.mpc(0); zk = mp.mpc(1)
    for c in coef:
        s += c * zk; zk *= z
        if abs(zk) < mp.mpf(10)**(-mp.mp.dps - 400): break
    return s

def MJ(J, lo, base):
    """max over real j in [lo, J] of Gamma(j + 1/2) base^{-j}"""
    f = lambda j: mp.gamma(j + 0.5) * base**(-j)
    return max(f(lo), f(J))

if __name__ == "__main__":
    t0 = time.time()
    mp.mp.dps = 40
    C = load_coeffs(); a = coeff_values(C, 'a', 170); b = coeff_values(C, 'b', 170)
    fac = [mp.factorial(j) for j in range(170)]
    for name, vals, r in (("a_j, rho = 0.26", a, 0.26), ("b_j, rho_i = 0.28", b, 0.28), ("b_j, R = 0.385 (v218)", b, 0.385)):
        q = [abs(vals[j]) * mp.mpf(r)**j / fac[j] for j in range(170)]
        jm = max(range(170), key=lambda j: q[j])
        print("(1) %s: K = max_j |c_j| r^j/j! = %.4f at j = %d; the quotient at j = 169: %.1e" % (name, float(q[jm]), jm, float(q[169])))
    D = pickle.load(open("oe_200001.pkl", "rb"))
    OE = D["OE"]; G = [mp.mpc(x, y) for x, y in zip(D["R"], D["I"])]
    V = mp.clsin(2, mp.pi / 3); A0 = mp.pi**2 / 20; A1 = 1j * V / 2; lam = mp.sqrt(15)
    print("(2) remainder / bound (without C, t^{-C}); columns J = 5, 20, floor(rho kappa) (resp. floor(R/|tau|))")
    for lemma, sigmas, ts in (("P243", [0, 1, 2, float(lam)], [0.02, 0.013, 0.009]),
                              ("P250", [0, 0.5, 1, 2, float(lam)], [0.02, 0.013, 0.009]),
                              ("P271", [0.4, 1, 2, 4, 8], [0.02, 0.013, 0.009])):
        for sg in sigmas:
            row = []
            for t in ts:
                mp.mp.dps = int(0.5 / t / 2.3) + 40
                tau = t * (1 + 1j * sg); kap = 1 / (t * (1 + sg**2)); at = abs(tau)
                if lemma == "P243":
                    g = gsum(OE, tau); pre = mp.sqrt(2 / mp.sqrt(5)) * mp.exp(A0 / tau); cf = a; rho = 0.26
                    Js = [5, 20, max(1, int(rho * kap))]
                else:
                    g = gsum(G, tau); pre = mp.sqrt(2 / mp.sqrt(3)) * mp.exp(A1 / tau); cf = b
                    if lemma == "P250": rho = 0.28; Js = [5, 20, max(1, int(rho * kap))]
                    else:
                        R = 0.385; m = math.sqrt(1 + sg**2)
                        gam = max(0, float(V) * sg / (2 * m) - float(V) * m / 16) + 0.02
                        Js = [5, 20, max(1, int(R / at))]
                out = []
                for J in Js:
                    J = min(J, 169)
                    rem = abs(g - pre * mp.fsum(cf[j] * tau**j for j in range(J)))
                    if lemma == "P243":
                        bound = t**-0.5 * mp.exp(0.2445 / t) + mp.exp(A0 * kap) * (mp.exp(-0.25 * kap) + J * MJ(J, min(J, 0.9 * 0.25 * kap), rho * kap))
                    elif lemma == "P250":
                        bound = abs(mp.exp(A1 / tau)) * (mp.exp(-0.15709 * kap) + J * MJ(J, min(J, 0.9 * 0.2 * kap), rho * kap))
                    else:
                        bound = abs(mp.exp(A1 / tau)) * (mp.exp(-gam / at) + J * MJ(J, min(J, 0.9 * gam / at), R / at))
                    out.append("%.1e" % float(rem / bound))
                row.append("t=%.3f: %s (J=%d)" % (t, " ".join(out), min(Js[2], 169)))
            print("  %s sigma = %.3f: %s [%.0f s]" % (lemma, sg, " | ".join(row), time.time() - t0), flush=True)
