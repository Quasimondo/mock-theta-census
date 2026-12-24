# 25a: the coefficients alpha_j, beta_j of the note to high order, from the recipe (S) of v213
# (as stated in the text of v213; own implementation, nothing from psi_star/v45 or later scripts).
#
#   a_j(A, B; y) = coefficient of h^j in <exp S(t, h)>,   <t^{2m}> = (2m-1)!! (h/D)^m,  D = A + y,
#   S = (1/h) sum_{m>=3} phi_m t^m/m! + sum_{m>=1} l_m t^m/m! - h/24
#       - sum_{k>=1} B_{2k} h^{2k-1}/(2k)! sum_{m>=0} p_{2k+m-2}(y) t^m/m!,
#   phi_m = -p_{m-2}(y), l_1 = B + y/2, l_m = p_{m-1}(y)/2,  Li_{-n}(x) = p_n(x/(1-x)).
#   alpha_j = 2^j a_j(1/2, 1/4; (sqrt5 - 1)/2),  beta_j = 2^j a_j(1/2, 1/4; e^{-2 pi i/3}).
#
# Method: the Gaussian weight and the cubic and higher terms of S/h together are
# exp(F(t)/h) with F(t) = -D t^2/2 + sum phi_m t^m/m!. Put F(t) = -D w^2/2 (w = t sqrt(1 - 2 F1(t)/D)),
# invert to t(w), and average exp(G(t(w), h)) t'(w) against the Gaussian in w with variance h/D.
# Two variables (w, h) are packed into one by w = s x, h = s^2 (x-degree <= s-degree) and the
# Kronecker substitution x^b s^a -> z^{b + K a}, K = Smax + 1, so that one power series exp in
# python-flint does the work. p_n(y) = sum_k k! S(n+1, k+1) y^{k+1} is reduced exactly in Z[y]
# modulo the minimal polynomial of y and only then turned into a ball.
import sys, time, pickle
from fractions import Fraction
from flint import acb, arb, acb_series, ctx, fmpq

def stirling2(N):
    S = [[0] * (N + 2) for _ in range(N + 2)]
    S[0][0] = 1
    for n in range(1, N + 2):
        for k in range(1, n + 1):
            S[n][k] = k * S[n - 1][k] + S[n - 1][k - 1]
    return S

def p_exact(N, which):
    """p_n(y) = a_n + b_n y for n <= N, exact integers; which = 'beta' (y^2 = -1 - y) or 'alpha' (y^2 = 1 - y)"""
    S = stirling2(N + 1)
    pw = [(1, 0)]
    for k in range(N + 2):
        a, b = pw[-1]
        pw.append((-b, a - b) if which == "beta" else (b, a - b))   # y*(a + b y)
    fact = 1; facts = [1]
    for k in range(1, N + 2):
        facts.append(facts[-1] * k)
    out = []
    for n in range(N + 1):
        A = B = 0
        for k in range(n + 1):
            c = facts[k] * S[n + 1][k + 1]
            a, b = pw[k + 1]
            A += c * a; B += c * b
        out.append((A, B))
    return out

def bernoulli(N):
    Bn = [Fraction(0)] * (N + 1); Bn[0] = Fraction(1)
    from math import comb
    for m in range(1, N + 1):
        Bn[m] = -sum(comb(m + 1, k) * Bn[k] for k in range(m)) / (m + 1)
    return Bn

def coefficients(which, Jc, prec):
    """a_j * 2^j for j < Jc (alpha or beta), as acb balls"""
    ctx.prec = prec
    Smax = 2 * (Jc - 1)
    L = Smax + 3
    if which == "beta":
        y = acb(-0.5, -arb(3).sqrt() / 2)          # e^{-2 pi i/3}
    else:
        y = acb((arb(5).sqrt() - 1) / 2)           # 1/phi
    A, B = acb(arb(1) / 2), acb(arb(1) / 4)
    D = A + y
    NP = 2 * Smax + 10
    pe = p_exact(NP, which)
    p = [acb(a) + acb(b) * y for (a, b) in pe]
    fact = [arb(1)]
    for k in range(1, NP + 10):
        fact.append(fact[-1] * k)
    ctx.cap = L
    # F1(t) = sum_{m>=3} phi_m t^{m-2}/m!
    F1 = acb_series([(-p[m - 2]) / fact[m] for m in range(3, L + 3)], prec=L)
    # F1 coefficients: t^0 <-> m = 3, so F(t) = -D t^2/2 + t^3 F1(t)
    root = (acb_series([1], prec=L) - 2 * acb_series([0] + F1.coeffs()[:L - 1], prec=L) / D).sqrt()  # sqrt(1 - 2 t F1(t)/D)
    W = acb_series([0] + root.coeffs()[:L - 1], prec=L)          # w(t) = t * root
    T = W.reversion()                                             # t(w)
    dT = T.derivative()
    logdT = acb_series(dT.coeffs()[:L], prec=L).log()
    # G(t, h) as a list over powers of h of series in t
    Bn = bernoulli(Smax + 4)
    Gh = {}
    Gh[0] = acb_series([0] + [((B + y / 2) if m == 1 else p[m - 1] / 2) / fact[m] for m in range(1, L)], prec=L)
    Gh[1] = acb_series([acb(-1) / 24], prec=L)
    k = 1
    while 2 * k - 1 <= Smax // 2:
        Bk = acb(arb(fmpq(Bn[2 * k].numerator, Bn[2 * k].denominator)))
        ser = acb_series([-Bk / fact[2 * k] * p[2 * k + m - 2] / fact[m] for m in range(L)], prec=L)
        Gh[2 * k - 1] = Gh.get(2 * k - 1, acb_series([0], prec=L)) + ser
        k += 1
    K = Smax + 1
    Ntot = K * (Smax + 1)
    big = [acb(0)] * Ntot
    def put(l, ser_w):
        cs = ser_w.coeffs()
        for b, c in enumerate(cs):
            a = 2 * l + b
            if a > Smax: break
            big[b + K * a] += c
    for l, ser in Gh.items():
        if 2 * l > Smax: continue
        put(l, ser(T))                                            # composition with t(w)
    put(0, logdT)
    ctx.cap = Ntot
    E = acb_series(big, prec=Ntot).exp()
    ce = E.coeffs()
    ce += [acb(0)] * (Ntot - len(ce))
    dfact = [arb(1)]
    for b in range(1, Smax + 2):
        dfact.append(dfact[-1] * (2 * b - 1))
    out = []
    for j in range(Jc):
        a = 2 * j
        s = acb(0)
        for b in range(0, a + 1, 2):
            s += ce[b + K * a] * dfact[b // 2] / D ** (b // 2)
        out.append(s * 2 ** j)
    return out

# exact values from psi_star/v45/run_log.txt (2^k a_k; alpha odd: times sqrt5, beta odd: times sqrt(-3))
V45 = {"alpha": ["1", "-1/40", "69/3200", "-1669/384000", "155187/20480000", "-42126361/12288000000",
                 "9602784703/983040000000", "-5501862406909/825753600000000", "2334397873693307/88080384000000000"],
       "beta": ["1", "-17/216", "-4321/31104", "16874869/100776960", "25218124997/29023764480",
                "-87375818709047/43883931893760", "-1618073659810121219/94789292890521600",
                "1196923209050283433141/20474487264352665600", "1179506969830500283442963/1684757809181019340800"]}

if __name__ == "__main__":
    # Note on the balls: the Kronecker packing mixes coefficients of very different sizes in one
    # power series, and flint's error bounds for the series exp are then far too pessimistic
    # (radii ~1e-5 relative whatever the precision). The midpoints are accurate: the error is
    # measured by computing at two precisions and comparing the midpoints.
    import mpmath as mp
    Jc = int(sys.argv[1]) if len(sys.argv) > 1 else 162
    precs = (2400, 3200)
    mp.mp.dps = 1000
    res = {}
    for which in ("alpha", "beta"):
        runs = []
        for pr in precs:
            t0 = time.time()
            c = coefficients(which, Jc, pr)
            runs.append([mp.mpc(mp.mpf(x.real.mid().str(900, radius=False)), mp.mpf(x.imag.mid().str(900, radius=False))) for x in c])
            print("%s: Jc = %d at %d bits: %.0f s" % (which, Jc, pr, time.time() - t0), flush=True)
        rel = [abs(runs[0][j] - runs[1][j]) / abs(runs[1][j]) for j in range(Jc)]
        print("  largest relative difference of the midpoints between %d and %d bits, j < %d: %s (at j = %d)"
              % (precs[0], precs[1], Jc, mp.nstr(max(rel), 3), rel.index(max(rel))))
        # against v45
        r5 = mp.sqrt(5) if which == "alpha" else mp.sqrt(-3)
        err = 0
        for j, fs in enumerate(V45[which]):
            ex = mp.mpf(Fraction(fs).numerator) / Fraction(fs).denominator * (r5 if j % 2 else 1)
            err = max(err, abs(runs[1][j] - ex) / abs(ex))
        print("  against the exact values of v45, j <= 8: largest relative error %s" % mp.nstr(err, 3))
        # parity (Corollary 76 of v213): beta_j real for even j, imaginary for odd j; alpha_j real
        par = max(abs(runs[1][j].imag if (which == "alpha" or j % 2 == 0) else runs[1][j].real) / abs(runs[1][j]) for j in range(Jc))
        print("  parity: largest |wrong part|/|beta_j| = %s" % mp.nstr(par, 3))
        res[which] = [(mp.nstr(z.real, 700), mp.nstr(z.imag, 700)) for z in runs[1]]
        res[which + "_relerr"] = [float(x) for x in rel]
    with open("coeffs_%d.pkl" % Jc, "wb") as fh:
        pickle.dump(res, fh)
