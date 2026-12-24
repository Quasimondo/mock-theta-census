"""Round 24b, Priority 1: the recipes (R) of v215 and (R_3) of v216 against the functions.
Coefficients from my recipe.py (both forms at q = +-i, which agree); O(zeta e^{-tau}) from its series (mpmath, 130 digits).
Blocks: const (constants, closed forms, Corollary 79), radial (residual tests on the radius), fit (independent fits of the
coefficients from O alone), offaxis (sigma = +-1, +-3)."""
import sys, time
import mpmath as mp
import recipe as R

T0 = time.time()
pr = lambda s: print(s, flush=True)
mp.mp.dps = 60
I = mp.mpc(0, 1)
V = mp.clsin(2, mp.pi / 3)
JR = 8                      # recipe coefficients j <= 8
z8 = mp.expjpi(mp.mpf(1) / 4)
om = mp.expjpi(mp.mpf(2) / 3)
phi = (1 + mp.sqrt(5)) / 2
L = mp.log(phi)


def coef_i():
    out = {}
    for s in (1, -1):
        w0 = s * mp.expjpi(mp.mpf(1) / 6)
        a = R.recipe_RN(mp.mpf(-1), 2, w0, -mp.pi / 12, JR)
        b = R.recipe_R4(w0, JR)
        cc = (2 / mp.sqrt(3)) ** 0.5 * mp.expjpi(-mp.mpf(1) / 8) * (1 - w0) ** (-mp.mpf(1) / 2)
        out[s] = dict(b=b["coef"], bN=a["coef"], c=cc, cN=a["c"], E=a["E"])
    dp = [z8 / 2 * (out[1]["c"] * out[1]["b"][j] - out[-1]["c"] * out[-1]["b"][j]) for j in range(JR + 1)]
    dm = [mp.conj(out[1]["c"] * out[1]["b"][j] + out[-1]["c"] * out[-1]["b"][j]) / 2 for j in range(JR + 1)]
    return dp, dm, out


def coef_omega():
    a = [(2 + om) / 3, (2 + om) / 3, (1 + 2 * om ** 2) / 3]
    d = [mp.mpc(0)] * (JR + 1); parts = []
    for k in range(3):
        c = om ** k
        r = R.recipe_RN(om ** 2, 3, c * phi ** (-mp.mpf(1) / 3), I * L / 3, JR)
        parts.append(r)
        for j in range(JR + 1):
            d[j] += a[k] * r["c"] * r["coef"][j]
    return d, parts


def coef_six():
    ap = [(2 + om ** 2) / 3, (1 + 2 * om) / 3, (2 + om ** 2) / 3]
    dp = [mp.mpc(0)] * (JR + 1); dm = [mp.mpc(0)] * (JR + 1); parts = []
    for k in range(3):
        c = -I * om ** k
        r = R.recipe_RN(om, 3, c * mp.expjpi(-mp.mpf(1) / 18), -mp.pi / 18, JR)
        c2 = -I * om ** (-k)
        r2 = R.recipe_RN(om ** 2, 3, c2 * mp.expjpi(-mp.mpf(1) / 18), -mp.pi / 18, JR)
        parts.append((r, r2))
        for j in range(JR + 1):
            dp[j] += (1 - I) / 2 * ap[k] * r["c"] * r["coef"][j]
            dm[j] += (1 + I) / 2 * ap[k] * mp.conj(r2["c"] * r2["coef"][j])
    return dp, dm, parts, ap


def Oser(q, dps=130):
    old = mp.mp.dps; mp.mp.dps = dps
    q = mp.mpc(q)
    tot = mp.mpc(0); poch = mp.mpc(1); q2 = q * q; q2m = mp.mpc(1); m = 0; big = mp.mpf(0)
    qm = mp.mpc(1)      # q^{m(m+1)/2}
    while True:
        term = qm / poch
        tot += term
        a = abs(term); big = max(big, a)
        if m > 5 and a < big * mp.mpf(10) ** (-(dps - 5)):
            break
        m += 1
        qm *= q ** m
        q2m *= q2
        poch *= (1 - q2m)
    mp.mp.dps = old
    return +tot


dpi, dmi, Pi = coef_i()
dw, Pw = coef_omega()
dp6, dm6, P6, ap = coef_six()


def block_const():
    pr("== 24b.1 the recipes: constants and closed forms ==")
    pr("  (R_2) of v216 and (R_4) of v215 at w0 = +-e^{i pi/6}: max |b_j(R_2) - b_j(R_4)| over j <= %d: %.1e; the constants: |c(R_2) - c_+-| = %.1e" % (
        JR, max(abs(Pi[s]["b"][j] - Pi[s]["bN"][j]) for s in (1, -1) for j in range(JR + 1)),
        max(abs(Pi[s]["c"] - Pi[s]["cN"]) for s in (1, -1))))
    pr("  branches: c_+- = (2/sqrt3)^{1/2} e^{-i pi/8} (1 - w_+-)^{-1/2}, principal root (Re(1 - w_+-) > 0); in (R_N') principal powers of each factor")
    pr("  b+_1, b+_2 = %s, %s (text 0.1220085 - 0.4954356i, -2.2428075 - 0.6329962i)" % (mp.nstr(Pi[1]["b"][1], 8), mp.nstr(Pi[1]["b"][2], 8)))
    pr("  b-_1, b-_2 = %s, %s (text -0.4553418 - 0.1621022i, -0.5134296 + 2.3623741i)" % (mp.nstr(Pi[-1]["b"][1], 8), mp.nstr(Pi[-1]["b"][2], 8)))
    t1 = I * (3 * (2 + mp.sqrt(3))) ** (-0.25); t2 = (3 * (2 - mp.sqrt(3))) ** (-0.25)
    pr("  q = i: d+_0 = %s, i(3(2 + sqrt3))^{-1/4} = %s, |diff| = %.1e;  d-_0 = %s, (3(2 - sqrt3))^{-1/4} = %s, |diff| = %.1e" % (
        mp.nstr(dpi[0], 15), mp.nstr(t1, 15), abs(dpi[0] - t1), mp.nstr(dmi[0], 15), mp.nstr(t2, 15), abs(dmi[0] - t2)))
    s3 = mp.sqrt(3)
    cf = {1: (-(mp.mpf(1) / 3 + 77 * s3 / 216) * I, -(mp.mpf(1) / 3 - 77 * s3 / 216) * I),
          2: (-mp.mpf(89449) / 31104 - 647 * s3 / 648, -mp.mpf(89449) / 31104 + 647 * s3 / 648),
          3: ((mp.mpf(1281421) / 93312 + 1342779241 * s3 / 100776960) * I, (mp.mpf(1281421) / 93312 - 1342779241 * s3 / 100776960) * I)}
    for j in (1, 2, 3):
        pr("  v48 closed form d_%d/d_0 (upper sign: +iV/8): |d+_%d/d+_0 - .| = %.1e, |d-_%d/d-_0 - .| = %.1e" % (
            j, j, abs(dpi[j] / dpi[0] - cf[j][0]), j, abs(dmi[j] / dmi[0] - cf[j][1])))
    pr("  q = i, d+_j for j <= 6: " + "; ".join(mp.nstr(dpi[j], 10) for j in range(7)))
    pr("  q = i, d-_j for j <= 6: " + "; ".join(mp.nstr(dmi[j], 10) for j in range(7)))
    # order 3
    pr("  q = omega: E = %s (pi^2/180 = %s); saddle equation residues (removed X/tau terms): %.1e" % (
        mp.nstr(Pw[0]["E"], 12), mp.nstr(mp.pi ** 2 / 180, 12), max(abs(p["removed"][(1, -1)]) for p in Pw)))
    d02 = mp.mpf(3) / 2 - mp.sqrt(5) / 10 + I * (s3 / 2 + mp.sqrt(15) / 10)
    pr("  Corollary 78: |d_0^2 - (3/2 - sqrt5/10 + i(sqrt3/2 + sqrt15/10))| = %.1e; |d_1/d_0 - (-11 sqrt5/40 - i sqrt3/20)| = %.1e; |d_2/d_0 - (4089/3200 + 17 i sqrt15/160)| = %.1e; d_0 = %s (text 1.2379918 + 0.5061922i)" % (
        abs(dw[0] ** 2 - d02), abs(dw[1] / dw[0] - (-11 * mp.sqrt(5) / 40 - I * s3 / 20)), abs(dw[2] / dw[0] - (mp.mpf(4089) / 3200 + 17 * I * mp.sqrt(15) / 160)), mp.nstr(dw[0], 10)))
    pr("  q = omega, d_j for j <= 6: " + "; ".join(mp.nstr(dw[j], 10) for j in range(7)))
    # order 6, Corollary 79
    pr("  q = e^{i pi/3}: E = %s (iV/18 = %s i)" % (mp.nstr(P6[0][0]["E"], 12), mp.nstr(V / 18, 12)))
    pr("  Corollary 79: d+_0 = %s (|.| = %.1e; the summands have size %s)" % (mp.nstr(dp6[0], 5), abs(dp6[0]), mp.nstr(max(abs(ap[k] * P6[k][0]["c"]) for k in range(3)), 6)))
    # the claim: the three constants c(omega, -i omega^k) differ by the factors T_k only
    w = [mp.expjpi(-mp.mpf(5) / 9) * om ** j for j in range(3)]
    u = [(1 - w[j]) ** (mp.mpf(1) / 3) for j in range(3)]
    Tk = [u[(k + 1) % 3] * u[(k + 2) % 3] ** 2 for k in range(3)]
    ratios = [P6[k][0]["c"] / Tk[k] for k in range(3)]
    pr("  the constants c(omega, -i omega^k) / T_k (T_k = u_{k+1} u_{k+2}^2, u_j = (1 - w_j)^{1/3}): %s; spread %.1e" % (
        ", ".join(mp.nstr(x, 10) for x in ratios), max(abs(ratios[k] - ratios[0]) for k in range(3))))
    pr("  sum_k a'_k T_k = %.1e (proved in Lean); with the saddle points w_k = c e^{-i pi/18}: |w_k - (e^{-5 pi i/9} omega^k)| = %.1e" % (
        abs(sum(ap[k] * Tk[k] for k in range(3))), max(abs(-I * om ** k * mp.expjpi(-mp.mpf(1) / 18) - w[k]) for k in range(3))))
    aa, bb, cc = 2 * mp.sin(mp.pi / 18), 2 * mp.sin(5 * mp.pi / 18), 2 * mp.sin(7 * mp.pi / 18)
    pr("  abc = %s (= 1); ab - b + 1 = %.1e" % (mp.nstr(aa * bb * cc, 20), abs(aa * bb - bb + 1)))
    pr("  d+_1 = %s, e^{i pi/4} 3^{1/12} = %s, |diff| = %.1e;  d-_0 = %s, e^{i pi/4} 3^{-1/12}: |diff| = %.1e; d-_1 = %s (text 0.0776109559695881(1 - i))" % (
        mp.nstr(dp6[1], 12), mp.nstr(z8 * mp.mpf(3) ** (mp.mpf(1) / 12), 12), abs(dp6[1] - z8 * mp.mpf(3) ** (mp.mpf(1) / 12)),
        mp.nstr(dm6[0], 12), abs(dm6[0] - z8 * mp.mpf(3) ** (-mp.mpf(1) / 12)), mp.nstr(dm6[1], 12)))
    pr("  q = e^{i pi/3}, d+_j for j <= 6: " + "; ".join(mp.nstr(dp6[j], 10) for j in range(7)))
    pr("  q = e^{i pi/3}, d-_j for j <= 6: " + "; ".join(mp.nstr(dm6[j], 10) for j in range(7)))
    pr("  [%.0f s]" % (time.time() - T0))


def two_exp(F, t, ep, em, dp, dm, J):
    """residual (F - e^{ep} sum dp_j t^j - e^{em} sum dm_j t^j)/t^J"""
    s = mp.exp(ep) * mp.fsum(dp[j] * t ** j for j in range(J)) + mp.exp(em) * mp.fsum(dm[j] * t ** j for j in range(J))
    return (F - s) / t ** J


def block_radial():
    pr("== 24b.1 residuals on the radius: R_J(t) = (O(zeta e^{-t}) - recipe sums with J terms)/t^J ==")
    pr("   rho_J = |R_J - next recipe term| / (t (|d+_{J+1}| + |d-_{J+1}|)) must stay <= 1 + O(t) (two exponentials; it oscillates with the phase);")
    pr("   at q = omega (one exponential) q_J = (R_J - d_J)/(t d_{J+1}) must tend to 1")
    ts = [mp.mpf(x) for x in ("0.04", "0.02", "0.01", "0.005", "0.0025")]
    for name, zeta, ep, em, dp, dm in (("q = i", I, lambda t: I * V / (8 * t), lambda t: -I * V / (8 * t), dpi, dmi),
                                        ("q = e^{i pi/3}", mp.expjpi(mp.mpf(1) / 3), lambda t: I * V / (18 * t), lambda t: -I * V / (18 * t), dp6, dm6),
                                        ("q = omega", om, lambda t: mp.pi ** 2 / (180 * t), None, dw, None)):
        pr("  %s:" % name)
        Fs = {t: Oser(zeta * mp.exp(-t), 160) for t in ts}
        for J in range(1, JR):
            row = []
            for t in ts:
                F = Fs[t]
                if em is None:
                    res = (F * mp.exp(-ep(t)) - mp.fsum(dp[j] * t ** j for j in range(J))) / t ** J
                    row.append(mp.nstr((res - dp[J]) / (t * dp[J + 1]), 6))
                else:
                    res = two_exp(F, t, ep(t), em(t), dp, dm, J)
                    nxt = mp.exp(ep(t)) * dp[J] + mp.exp(em(t)) * dm[J]
                    row.append("%.3f" % float(abs(res - nxt) / (t * (abs(dp[J + 1]) + abs(dm[J + 1])))))
            pr("    J = %d: " % J + "  ".join("t=%s: %s" % (mp.nstr(t, 2), x) for t, x in zip(ts, row)))
        if name == "q = i":
            Fm = Oser(-I * mp.exp(-mp.mpf("0.01")))
            pr("  Theorem 227 (c): |O(-i e^{-t}) - conj O(i e^{-t})| at t = 0.01: %.1e; O(i e^{-0.01}) = %s (text 0.9882079 + 0.4192325i)" % (
                abs(Fm - mp.conj(Fs[mp.mpf("0.01")])), mp.nstr(Fs[mp.mpf("0.01")], 10)))
    pr("  [%.0f s]" % (time.time() - T0))


def lsq_fit(rows, rhs):
    A = mp.matrix(rows); b = mp.matrix(rhs)
    At = A.H
    x = mp.lu_solve(At * A, At * b)
    return x


def block_fit():
    pr("== 24b.1 independent fits of the coefficients from O alone (no recipe input), both exponentials at once ==")
    pr("   least squares at 130-digit precision on t in [t_lo, t_hi], K unknowns per exponential; accuracy = difference of two fits")
    CF = {"q = i": ([("0.002", "0.008", 20, 64), ("0.0025", "0.01", 18, 60)], 130),
          "q = e^{i pi/3}": ([("0.0006", "0.002", 24, 72), ("0.0008", "0.0025", 22, 66)], 200),
          "q = omega": ([("0.004", "0.016", 18, 60), ("0.005", "0.02", 16, 56)], 130)}
    for name, zeta, ep, em, dp, dm in (("q = i", I, lambda t: I * V / (8 * t), lambda t: -I * V / (8 * t), dpi, dmi),
                                        ("q = e^{i pi/3}", mp.expjpi(mp.mpf(1) / 3), lambda t: I * V / (18 * t), lambda t: -I * V / (18 * t), dp6, dm6),
                                        ("q = omega", om, lambda t: mp.pi ** 2 / (180 * t), None, dw, None)):
        fits = []
        cfgs, DPS = CF[name]
        pr("  %s: fits on t in [%s, %s] (K = %d) and [%s, %s] (K = %d), %d digits" % (name, cfgs[0][0], cfgs[0][1], cfgs[0][2], cfgs[1][0], cfgs[1][1], cfgs[1][2], DPS))
        for lo, hi, K, N in cfgs:
            mp.mp.dps = DPS
            lo, hi = mp.mpf(lo), mp.mpf(hi)
            rows = []; rhs = []
            for k in range(N):
                t = lo + (hi - lo) * k / (N - 1)
                F = Oser(mp.mpc(zeta) * mp.exp(-t), DPS)
                if em is None:
                    rows.append([t ** j for j in range(K)]); rhs.append(F * mp.exp(-ep(t)))
                else:
                    e1, e2 = mp.exp(ep(t)), mp.exp(em(t))
                    rows.append([e1 * t ** j for j in range(K)] + [e2 * t ** j for j in range(K)]); rhs.append(F)
            x = lsq_fit(rows, rhs)
            fits.append(x)
            mp.mp.dps = 60
        K = 7
        for j in range(K):
            f0 = fits[0][j]; f1 = fits[1][j]
            acc = abs(f0 - f1)
            if em is None:
                pr("    d_%d: fit %s (accuracy %.1e); recipe %s; |fit - recipe| = %.1e" % (j, mp.nstr(f0, 14), acc, mp.nstr(dp[j], 14), abs(f0 - dp[j])))
            else:
                K0 = cfgs[0][2]; K1 = cfgs[1][2]
                g0 = fits[0][K0 + j]; g1 = fits[1][K1 + j]
                pr("    d+_%d: fit %s (acc %.1e), |fit - recipe| = %.1e;   d-_%d: fit %s (acc %.1e), |fit - recipe| = %.1e" % (
                    j, mp.nstr(f0, 12), acc, abs(f0 - dp[j]), j, mp.nstr(g0, 12), abs(g0 - g1), abs(g0 - dm[j])))
        if name == "q = e^{i pi/3}":
            pr("    Corollary 79: the fitted d+_0 = %s, accuracy of the fit (two fits) %.1e, the fitted |d+_1| = %.4f with accuracy %.1e: d+_0 = 0 to %.0e" % (
                mp.nstr(fits[0][0], 5), abs(fits[0][0] - fits[1][0]), abs(fits[0][1]), abs(fits[0][1] - fits[1][1]), max(abs(fits[0][0]), abs(fits[0][0] - fits[1][0]))))
    pr("  [%.0f s]" % (time.time() - T0))


def block_offaxis():
    pr("== 24b.1 off the real axis: tau = t(1 + i sigma), sigma = +-1, +-3; |q_J - 1|, q_J = ((O e^{-E/tau} - sum_{j<J} d_j tau^j)/tau^J - d_J)/(tau d_{J+1}) ==")
    for name, zeta, Eplus, Eminus, dp, dm in (("q = i", I, I * V / 8, -I * V / 8, dpi, dmi),
                                              ("q = e^{i pi/3}", mp.expjpi(mp.mpf(1) / 3), I * V / 18, -I * V / 18, dp6, dm6),
                                              ("q = omega", om, mp.pi ** 2 / 180, None, dw, None)):
        for sg in (1, 3, -1, -3):
            if Eminus is None:
                E, d = Eplus, dp
            else:
                E, d = (Eplus, dp) if sg > 0 else (Eminus, dm)
            out = []
            tl = (mp.mpf("0.02"), mp.mpf("0.01"), mp.mpf("0.005"))
            if name == "q = e^{i pi/3}" and abs(sg) == 3:
                tl = tl + (mp.mpf("0.002"), mp.mpf("0.001"), mp.mpf("0.0005"))
            for t in tl:
                tau = t * (1 + I * sg)
                F = Oser(zeta * mp.exp(-tau), 200)
                main = mp.exp(E / tau)
                vals = []
                for J in (2, 4):
                    r = (F / main - mp.fsum(d[j] * tau ** j for j in range(J))) / tau ** J - d[J]
                    vals.append(abs(r / (tau * d[J + 1]) - 1))
                out.append((t, vals, float(t * mp.log(abs(F)))))
            pr("  %s sigma = %+d: " % (name, sg) + "  ".join("t=%s: J=2 %.2e, J=4 %.2e (t log|O| = %.4f)" % (mp.nstr(t, 2), v[0], v[1], lg) for t, v, lg in out))
    pr("  (|q_J - 1| must tend to 0 like |tau| where the expansion holds and the other terms are below tau^{J+1} e^{E/tau}: q = i and e^{i pi/3} with e^{+iV} for sigma > 0, e^{-iV} for sigma < 0; q = omega for |sigma| <= 1 (Theorem 228 (a); sigma = +-3 is outside it))")
    pr("  [%.0f s]" % (time.time() - T0))


def block_prec():
    mp.mp.dps = 90
    a, b, _ = coef_i(); c, _ = coef_omega(); d, e, _, _ = coef_six()
    mp.mp.dps = 60
    m = max(max(abs(a[j] - dpi[j]), abs(b[j] - dmi[j]), abs(c[j] - dw[j]), abs(d[j] - dp6[j]), abs(e[j] - dm6[j])) for j in range(JR + 1))
    pr("  recipe precision: the coefficients j <= %d at 60 and 90 digits agree to %.1e" % (JR, m))


if __name__ == "__main__":
    for b in sys.argv[1:] or ["const", "prec", "radial", "fit", "offaxis"]:
        dict(const=block_const, prec=block_prec, radial=block_radial, fit=block_fit, offaxis=block_offaxis)[b]()
