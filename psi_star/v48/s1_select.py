"""Which saddles are present?  For each residue r the partial sum S_r(w) = sum_(m = r mod L) q^(m(m+1)/2)/(q^2;q^2)_m, q = zeta e^(-w), is computed
   directly on rays w = rho e^(i theta) and fitted by least squares as  sum_c mu_c C_c e^(E_c/w)(1 + d_1 w + ...)  over all saddles c of that residue.
   Output: the multipliers mu_c (expected 0 or 1) with the size of each term on the ray, and the residual.
Usage: python3 s1_select.py p N [order] [rays, comma separated]"""
import sys
from roots import *
from mpmath import matrix, lu_solve, nstr, exp, cos, sin, mpc, mpf, qr_solve
p, N = int(sys.argv[1]), int(sys.argv[2]); order = int(sys.argv[3]) if len(sys.argv) > 3 else 10
rays = [float(a) for a in sys.argv[4].split(",")] if len(sys.argv) > 4 else [0, 0.6, -0.6, 1.2, -1.2]
ctx.prec = 400; mp.dps = 90
Np, L, t = setup(p, N)
cs = candidates(p, N, order)
for c in cs:
    c["Em"] = tomp(c["E"], 60); c["Cm"] = tomp(c["C"], 60); c["dm"] = [tomp(x, 60) for x in c["d"]]
def val(c, w):
    s = mpc(0)
    for k in range(order, -1, -1): s = s*w + c["dm"][k]
    return c["Cm"]*exp(c["Em"]/w)*s
print(f"zeta = e({p}/{N}): N' = {Np}, L = {L}, t = {t}, order {order}")
rhos = [mpf(1)/k for k in (30, 36, 44, 54, 66, 80, 100, 125)]
for th in rays:
    print(f" ray arg w = {th}")
    for r in range(L):
        cr = [c for c in cs if c["r"] == r and "nan" not in str(complex(c["C"]))]
        ws = [rho*mpc(cos(th), sin(th)) for rho in rhos]
        S = [direct(p, N, w, r, L)[0] for w in ws]
        A = matrix(len(ws), len(cr)); b = matrix(len(ws), 1)
        for i, w in enumerate(ws):
            scale = max(abs(val(c, w)) for c in cr)
            b[i] = S[i]/scale
            for j, c in enumerate(cr): A[i, j] = val(c, w)/scale
        mu, res = qr_solve(A, b)
        w = ws[-1]
        for j, c in enumerate(cr):
            print(f"   r={r} n={c['n']:+d} x0={complex(c['x0']):.4f} E={complex(c['Em']):.5f}  |term| at rho=1/125: {nstr(abs(val(c, w)), 3):>10s}   mu = {nstr(mu[j], 6)}")
        print(f"        |S_r| = {nstr(abs(S[-1]), 5)}, fit residual {nstr(res, 3)}")
