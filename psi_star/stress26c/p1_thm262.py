# 26c, Priority 1: v243 Lemma P328 (b), (c) and Theorem 262, exactly, for M = 6, 12, ..., 36 (the 18 Dec check: M <= 24).
#  (1) P328 (c): for chi (d with gcd(d, 6) = 1, p = d) and rho (d = 2p even, 3 not dividing d), the exact Phi_d-valuations of
#      Q_M(z_M), P_M(z_M) in Z[w][q] against ceil(floor(M/p)/2) and floor(M/(2p)); how often the bound is attained;
#      and the control without the resonance (chi with z_M = -q^{M+1}, i.e. w^2 replaced by 1).
#  (2) Theorem 262: g_M = g^{(0)} g^{(1)} divides B_{M,M} and A_{M,M}; and gcd over Z[q] of the four components / g_M.
#  (3) the degrees deg B, deg A against D(1) M^2 = 5 delta M^2/2 + O(M); deg g_M / M^2 against 1/6, 1/3, 5/48, 5/24.
import sys, time, math
from flint import fmpz_poly
from zw import ZW
from pade262 import build, gM, SPECS, UNITS

if __name__ == "__main__":
    t0 = time.time()
    Ms = [int(x) for x in sys.argv[1].split(",")] if len(sys.argv) > 1 else [6, 12, 18, 24, 30, 36]
    cyc = fmpz_poly.cyclotomic
    for name in ("f", "omega", "chi", "rho"):
        for M in Ms:
            D = build(name, M); delta = D["delta"]
            g0, g1 = gM(name, M); g = g0 * g1
            divB = D["B"].divisible(g); divA = D["A"].divisible(g)
            G = fmpz_poly(0)
            from flint import fmpz_poly as FP
            G = D["B"].a
            for X in (D["B"].b, D["A"].a, D["A"].b): G = G.gcd(X) if X != 0 else G
            rest, r = divmod(G, g)
            extra = rest.degree() if r == 0 else None
            line = "  %-5s M = %2d: g | B: %s, g | A: %s; gcd(B, A)/g has degree %s; deg B = %d, deg A = %d (5 delta/2 M^2 = %d); deg g/M^2 = %.4f" % (
                name, M, divB, divA, extra, D["B"].deg(), D["A"].deg(), 5 * delta * M * M // 2, g.degree() / M**2)
            if name in ("chi", "rho"):
                att = tot = bad = 0
                ds = [d for d in range(1, M + 1) if (name == "chi" and d % 2 and d % 3) or (name == "rho" and d % 2 == 0 and d % 3)]
                for d in ds:
                    p = d if name == "chi" else d // 2
                    vQ = D["QM"].val(cyc(d)); vP = D["PM"].val(cyc(d))
                    bQ = math.ceil((M // p) / 2); bP = M // (2 * p)
                    tot += 2; bad += (vQ < bQ) + (vP < bP); att += (vQ == bQ) + (vP == bP)
                line += "; P328 (c): %d valuations, %d below the bound, %d equal to it" % (tot, bad, att)
            print(line, "[%.0f s]" % (time.time() - t0), flush=True)
    # control: chi without the resonance (z_0 = -q instead of -q w^2): Phi_5, Phi_7 should not divide Q_M
    import pade262
    pade262.SPECS["chi_nores"] = (1, "-w", "-1")
    for M in (20, 24):
        D = build("chi_nores", M)
        print("  control, chi with z_0 = -q (no resonance), M = %d: v_Phi5(Q_M) = %d (bound with resonance %d), v_Phi7(Q_M) = %d (%d)"
              % (M, D["QM"].val(cyc(5)), math.ceil((M // 5) / 2), D["QM"].val(cyc(7)), math.ceil((M // 7) / 2)))
    print("[%.0f s]" % (time.time() - t0))
