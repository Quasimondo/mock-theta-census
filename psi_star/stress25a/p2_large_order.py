# 25a, Priority 2: v214 Observation M86 (the large-order relation of each series with itself) and
# Lemma P255 (the saddles on all sheets), beyond order 60, with the alpha_j, beta_j of coeffs.py (j < 162).
#   kappa(j, K) = c_j / sum_{k<K} (-1)^k c_k Gamma(j-k) S^{k-j};  M86: kappa -> 1/(2 pi) (beta, S = iV), 1/pi (alpha, S = -2 pi^2/5)
# Also the rate S itself from the coefficients alone (no S assumed): j c_j/c_{j+1} with Richardson
# extrapolation in 1/j (three and four terms), on two windows of j.
import pickle, math
import mpmath as mp
mp.mp.dps = 200
with open("coeffs_162.pkl", "rb") as fh:
    CO = pickle.load(fh)
alpha = [mp.mpf(r) for (r, i) in CO["alpha"]]
beta = [mp.mpc(mp.mpf(r), mp.mpf(i)) for (r, i) in CO["beta"]]
V = mp.clsin(2, mp.pi / 3)

def kappa(c, S, j, K):
    return c[j] / mp.fsum((-1)**k * c[k] * mp.gamma(j - k) * S**(k - j) for k in range(K))

for name, c, S, kap in (("beta (q = -1)", beta, 1j * V, 1 / (2 * mp.pi)), ("alpha (q = 1)", alpha, -2 * mp.pi**2 / 5, 1 / mp.pi)):
    print("== %s: S = %s, kappa should be %s ==" % (name, mp.nstr(S, 12), mp.nstr(kap, 15)))
    for j in (60, 80, 100, 120, 140, 161):
        ks = [kappa(c, S, j, K) for K in (1, 2, 4, 8, j // 2)]
        print("  j = %3d: kappa(j, K) - kappa for K = 1, 2, 4, 8, j/2: %s" % (j, ", ".join(mp.nstr(mp.re(x) - kap, 3) for x in ks)),
              " | Im kappa(j, j/2) = %s" % mp.nstr(mp.im(ks[-1]), 3))
    # the rate from the coefficients alone
    def ratio(j):
        return j * c[j] / c[j + 1]
    def richardson(j0, order):
        # fit ratio(j) = S + a1/j + ... + a_{order-1}/j^{order-1} through `order` consecutive points j0, j0+2, ...
        js = [j0 + 2 * k for k in range(order)]
        M = mp.matrix([[mp.mpf(1) / mp.mpf(jj)**p for p in range(order)] for jj in js])
        b = mp.matrix([ratio(jj) for jj in js])
        return mp.lu_solve(M, b)[0]
    for order in (3, 4):
        e1 = richardson(100, order); e2 = richardson(150, order)
        print("  S from j c_j/c_{j+1}, Richardson with %d terms: window j = 100.. -> %s, window j = 150.. -> %s; |S_est - S| = %s, %s"
              % (order, mp.nstr(e1, 12), mp.nstr(e2, 12), mp.nstr(abs(e1 - S), 3), mp.nstr(abs(e2 - S), 3)))
    # with the partner sign (-1)^k already known, fit kappa(j, 1) = kappa (1 + a/j + b/j^2 + ...) with 3 terms on two windows
    for (j0, nm) in ((100, "j = 100, 110, 120"), (140, "j = 140, 150, 160")):
        js = [j0, j0 + 10, j0 + 20]
        M = mp.matrix([[mp.mpf(1) / mp.mpf(jj)**p for p in range(3)] for jj in js])
        b = mp.matrix([mp.re(kappa(c, S, jj, 1)) for jj in js])
        print("  three-term fit of kappa(j, 1) on %s: constant = %s (kappa = %s)" % (nm, mp.nstr(mp.lu_solve(M, b)[0], 12), mp.nstr(kap, 12)))

# Lemma P255: saddles of Phi_1, Phi_i on all sheets and their values
print("== Lemma P255: saddles on the sheets of the dilogarithm ==")
# Phi_s(u) = -u^2/2 + Li2(s e^{iu})/2 ; Phi' = -u - (i/2) log(1 - s e^{iu}) on sheet: log + 2 pi i a ; Li2 on sheet (a, b):
# continuation: log(1 - w) -> log(1 - w) + 2 pi i a goes with Li2(w) -> Li2(w) - 2 pi i a log w, and log w -> log w + 2 pi i
# adds 4 pi^2 b. Saddle equation -u - (i/2)(log(1 - w) + 2 pi i a) = 0, w = s e^{iu}, and
# Phi = -u^2/2 + (Li2(w) - 2 pi i a log w + 4 pi^2 b)/2 with log w = i u + log s
def saddles(s, logs):
    vals = []
    for a in range(-3, 4):
        def eq(u):
            w = s * mp.exp(1j * u)
            return -u - 0.5j * (mp.log(1 - w) + 2j * mp.pi * a)
        for guess in (0.3 + 0.2j, -0.5 + 0.5j, 1 + 0.1j, -1 - 0.3j, 2j, -2j, 0.5 - 1j, 3 + 1j, -3 + 1j, 3 - 0.5j, -3 - 0.5j, 6 + 0.5j, -6 + 0.5j, 3.6, -2.6, 5.7, -6.8):
            try:
                u = mp.findroot(eq, mp.mpc(guess))
            except Exception:
                continue
            w = s * mp.exp(1j * u)
            for b in (-1, 0, 1):
                Phi = -u**2 / 2 + (mp.polylog(2, w) - 2j * mp.pi * a * (1j * u + logs) + 4 * mp.pi**2 * b) / 2
                vals.append((a, b, Phi))
    return vals
for nm, s, logs, A in (("q = 1", mp.mpf(1), 0, mp.pi**2 / 20), ("q = -1", 1j, 0.5j * mp.pi, 1j * V / 2)):
    vals = saddles(s, logs)
    others = sorted(set(round(float(abs(P - A)), 9) for (a, b, P) in vals if abs(P - A) > 1e-12))
    allv = sorted(set((round(float(mp.re(P)), 6), round(float(mp.im(P)), 6)) for (a, b, P) in vals))
    print("  %s: A = %s; saddle values found (|a| <= 3, |b| <= 1): %s" % (nm, mp.nstr(A, 10), allv[:12]))
    print("     smallest distances |Phi - A| to the other values: %s" % others[:3])
print("  2 pi^2/5 = %s, V = %s" % (mp.nstr(2 * mp.pi**2 / 5, 10), mp.nstr(V, 10)))
