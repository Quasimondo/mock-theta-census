# 26c, Priority 1: v243 Theorem 262 and Theorem 261 (f) (negative base) for the four functions f, omega, chi, rho:
# the linear forms L_M = B_{M,M}(1/b) xi - A_{M,M}(1/b), xi = F_c(z_0; Q) at q = 1/b, computed directly, at
# b = 2, -2, 3, -3, -5, -7 and M = 6 .. 30. Printed: L_M != 0; log_|b| |B(1/b)| (should be O(log M));
# log_|b| |L_M| + E M^2 with E = delta (3/2 + 2) (should stay bounded); and the finite-M exponent 1 + alpha_M/beta_M with
# q_M = b^D B(1/b)/g_M(b), alpha_M = log|q_M|/M^2, beta_M = -log|q_M xi - p_M|/M^2 (D = deg B; limits 3, 3, 168/53, 168/53).
# g_M(b) | b^D B(1/b), b^D A(1/b) exactly in Z[w] (asserted). Also the Rogers-Fine forms of v243 Step 1 at q = 1/b against the definitions of f, omega, chi, rho.
import sys, time, math
import mpmath as mp
from flint import fmpz_poly
from pade262 import build, gM, SPECS, UNITS

def ev_poly(P, x):
    c = [int(v) for v in P.coeffs()]
    s = mp.mpf(0)
    for v in reversed(c): s = s * x + v
    return s

def ev_zw(Z, x, w): return ev_poly(Z.a, x) + ev_poly(Z.b, x) * w

def rev_int(P, b, D):
    """b^D P(1/b) as an exact integer (deg P <= D)"""
    c = [int(v) for v in P.coeffs()]
    s = 0
    for i, v in enumerate(c): s += v * b**(D - i)
    return s

def xi_series(name, b):
    delta, ec, ez = SPECS[name]
    w = mp.exp(2j * mp.pi / 3)
    u = lambda key: UNITS[key][0] + UNITS[key][1] * w
    qq = mp.mpf(1) / b; Q = qq**delta
    c = u(ec) * qq**(2 * delta - 1); z = u(ez) * qq
    s = mp.mpc(0); term = mp.mpc(1); n = 0
    while True:
        s += term
        n += 1; term = term * z / (1 - c * Q**(n - 1))
        if abs(term) < mp.mpf(10)**(-mp.mp.dps - 5): return s

def defs(name, qq):
    w = mp.exp(2j * mp.pi / 3)
    s = mp.mpc(0)
    for n in range(0, 4000):
        if name == "f": t = qq**(n * n) / mp.qp(-qq, qq, n)**2
        elif name == "omega": t = qq**(2 * n * n + 2 * n) / mp.qp(qq, qq**2, n + 1)**2
        elif name == "chi": t = qq**(n * n) * mp.qp(-qq, qq, n) / mp.qp(-qq**3, qq**3, n)
        else: t = qq**(2 * n * n + 2 * n) * mp.qp(qq, qq**2, n + 1) / mp.qp(qq**3, qq**6, n + 1)
        s += t
        if abs(t) < mp.mpf(10)**(-mp.mp.dps): break
    return s

if __name__ == "__main__":
    t0 = time.time()
    bs = [2, -2, 3, -3, -5, -7]; Ms = [6, 12, 18, 24, 30]
    target = {"f": 3, "omega": 3, "chi": mp.mpf(168) / 53, "rho": mp.mpf(168) / 53}
    mp.mp.dps = 60
    w = mp.exp(2j * mp.pi / 3)
    for name in SPECS:
        for b in (2, -3):
            qq = mp.mpf(1) / b; xi = xi_series(name, b)
            rf = {"f": 2 - xi, "omega": xi / (1 - qq), "chi": (1 + w) - w * xi, "rho": xi / (1 - qq * w)}[name]
            print("  Rogers-Fine form of %s at q = 1/%d against its definition: %.1e" % (name, b, float(abs(rf - defs(name, qq)))))
    for name in SPECS:
        delta = SPECS[name][0]; E = delta * (1.5 + 2)
        print("== %s (delta = %d; limit of the exponent %s) ==" % (name, delta, mp.nstr(target[name], 6)), flush=True)
        for M in Ms:
            D = build(name, M); g0, g1 = gM(name, M); g = g0 * g1
            Bp, Ap = D["B"], D["A"]; Dg = max(Bp.deg(), Ap.deg())
            row = []
            for b in bs:
                mp.mp.dps = int((E * M * M + 2 * delta * M) * math.log10(abs(b))) + 80
                w = mp.exp(2j * mp.pi / 3); x = mp.mpf(1) / b
                xi = xi_series(name, b)
                # exact: b^D B(1/b), b^D A(1/b) in Z[w]; the first version evaluated the polynomials in floating point at 1/b
                # and lost about as many digits as the coefficients have (the forms came out at the precision floor)
                Bi = (rev_int(Bp.a, b, Dg), rev_int(Bp.b, b, Dg)); Ai = (rev_int(Ap.a, b, Dg), rev_int(Ap.b, b, Dg))
                Bv = (mp.mpf(Bi[0]) + mp.mpf(Bi[1]) * w); Av = (mp.mpf(Ai[0]) + mp.mpf(Ai[1]) * w)
                LbD = Bv * xi - Av                       # b^D L_M
                lb = mp.log(abs(b))
                gi = int(g(b)); assert all(v % gi == 0 for v in Bi + Ai), "g_M(b) does not divide b^D B(1/b), b^D A(1/b)"
                gb = abs(mp.mpf(gi))
                qM = abs(Bv) / gb; lM = abs(LbD) / gb
                Bv = Bv / mp.mpf(abs(b))**Dg; L = LbD / mp.mpf(abs(b))**Dg
                al = mp.log(qM) / lb / M**2; be = -mp.log(lM) / lb / M**2
                row.append("b=%d: %.2f %.1f %.4f" % (b, float(mp.log(abs(Bv)) / lb), float(mp.log(abs(L)) / lb + E * M * M), float(1 + al / be)))
            print("  M = %2d: %s [%.0f s]" % (M, " | ".join(row), time.time() - t0), flush=True)
    print("(columns per b: log_|b| |B(1/b)|, log_|b| |L_M| + E M^2, 1 + alpha_M/beta_M)")
