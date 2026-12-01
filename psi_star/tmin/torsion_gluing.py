# T6 of docs/related-tmin.md: the adjoint Reidemeister torsion of the three smallest closed hyperbolic 3-manifolds from gluing equations,
# against the one-loop term of the one-chiral state integrals.  Needs SnapPy (pip install snappy) and numpy.
#
# Cusped manifold, curve gamma on the cusp (Dimofte-Garoufalidis, arXiv:1202.6268, from memory):
#     tau_gamma = (1/2) det(A D_{z''} + B D_z^{-1}) prod_j z_j^{f''_j} z''_j^{-f_j},
# gluing equations sum_j (a log z_j + a' log z'_j + a'' log z''_j) = 2 pi i (edges), = log holonomy (curves), z' = 1/(1-z), z'' = 1 - 1/z,
# A = a - a', B = a'' - a' (all edges but one, and the row of gamma); (f, f', f'') an integer flattening: f + f' + f'' = 1 in each
# tetrahedron, every edge sum = 2, meridian and longitude sums = 0.
# Closed manifold M(p, q), filling curve alpha = p mu + q lambda (Mayer-Vietoris; Porti's surgery formula, from memory):
#     tau(M(p, q)) = tau_alpha / (4 sinh^2(l/2)),   tau_alpha: the row p mu + q lambda at the shapes of the filled structure,
#     with the flattening of the cusped manifold;  l = complex length of the core geodesic.
import warnings; warnings.filterwarnings('ignore')
import itertools, cmath, math
import numpy as np
import snappy
def int_solve(Mat, rhs):
    """an integer solution of Mat x = rhs (column reduction with a unimodular transform), or None"""
    m, n = len(Mat), len(Mat[0])
    H = [row[:] for row in Mat]; U = [[int(i == j) for j in range(n)] for i in range(n)]; piv = []; col = 0
    for r in range(m):
        while True:
            nz = [c for c in range(col, n) if H[r][c] != 0]
            if len(nz) <= 1: break
            c0 = min(nz, key=lambda c: abs(H[r][c]))
            for c in nz:
                if c == c0: continue
                f = H[r][c]//H[r][c0]
                for i in range(m): H[i][c] -= f*H[i][c0]
                for i in range(n): U[i][c] -= f*U[i][c0]
        nz = [c for c in range(col, n) if H[r][c] != 0]
        if nz:
            c0 = nz[0]
            for i in range(m): H[i][col], H[i][c0] = H[i][c0], H[i][col]
            for i in range(n): U[i][col], U[i][c0] = U[i][c0], U[i][col]
            piv.append((r, col)); col += 1
    y = [0]*n
    for r, c in piv:
        s = rhs[r] - sum(H[r][cc]*y[cc] for cc in range(c))
        if s % H[r][c] != 0: return None
        y[c] = s//H[r][c]
    if any(sum(H[r][c]*y[c] for c in range(n)) != rhs[r] for r in range(m)): return None
    return [sum(U[i][c]*y[c] for c in range(n)) for i in range(n)]
def setup(M):
    """one-cusped M (complete or filled): gluing data of the unfilled manifold, shapes of the present structure, flattening"""
    N = M.num_tetrahedra(); M0 = M.copy(); M0.dehn_fill((0, 0))
    G = M0.gluing_equations(); G = [[int(G[i, j]) for j in range(3*N)] for i in range(G.shape[0])]
    edges, mu, lam = G[:N], G[N], G[N + 1]
    z = [complex(s) for s in M.tetrahedra_shapes('rect')]
    Mat = []; rhs = []
    for j in range(N):
        r = [0]*(3*N); r[3*j] = r[3*j + 1] = r[3*j + 2] = 1; Mat.append(r); rhs.append(1)
    for e in edges: Mat.append(e[:]); rhs.append(2)
    Mat.append(mu[:]); rhs.append(0); Mat.append(lam[:]); rhs.append(0)
    fl = int_solve(Mat, rhs)
    return N, edges, mu, lam, z, [fl[3*j] for j in range(N)], [fl[3*j + 2] for j in range(N)]
def tau_curve(M, p, q, drop=None):
    """tau for the curve p mu + q lambda at the present structure of M"""
    N, edges, mu, lam, z, f, fpp = setup(M)
    zpp = [1 - 1/w for w in z]
    crv = [p*a + q*b for a, b in zip(mu, lam)]
    drop = N - 1 if drop is None else drop
    E = [e for k, e in enumerate(edges) if k != drop] + [crv]
    A = np.array([[r[3*j] - r[3*j + 1] for j in range(N)] for r in E], dtype=complex)
    B = np.array([[r[3*j + 2] - r[3*j + 1] for j in range(N)] for r in E], dtype=complex)
    d = np.linalg.det(A @ np.diag(zpp) + B @ np.diag([1/w for w in z]))
    return 0.5*d*np.prod([w**b for w, b in zip(z, fpp)])*np.prod([w**(-a) for w, a in zip(zpp, f)])
def closed_tau(name):
    M = snappy.Manifold(name)
    p, q = (int(round(t)) for t in M.cusp_info(0)['filling'])
    r, s = next((r, s) for r in range(-20, 21) for s in range(-20, 21) if p*s - q*r == 1)
    u, v = (complex(t) for t in M.cusp_info(0)['holonomies'])
    l = r*u + s*v
    return tau_curve(M, p, q)/(4*cmath.sinh(l/2)**2), l, M
if __name__ == "__main__":
    print("1. checks of the one-loop formula on cusped manifolds")
    M = snappy.Manifold('m004')
    print(f"   figure-eight knot, meridian: tau = {tau_curve(M, 1, 0):.10f} (dropping the other edge: {tau_curve(M, 1, 0, drop=0):.10f});  sqrt(-3)/2 = {cmath.sqrt(-3)/2:.10f}")
    print(f"   5_2 knot (m015), meridian: tau = {tau_curve(snappy.Manifold('m015'), 1, 0):.10f}   [compare the Weeks manifold in 2.]")
    for name in ('m004', 'm003', 'm007'):
        for fill in ((5.0, 1.0), (7.3, 2.1)):
            M = snappy.Manifold(name); M.dehn_fill(fill); u, v = (complex(t) for t in M.cusp_info(0)['holonomies'])
            M1 = snappy.Manifold(name); M1.dehn_fill((fill[0] + 1e-5, fill[1])); u1, v1 = (complex(t) for t in M1.cusp_info(0)['holonomies'])
            print(f"   {name}, incomplete structure {fill}:  tau_lambda/tau_mu = {tau_curve(M, 0, 1)/tau_curve(M, 1, 0):.7f},  dv/du (finite difference) = {(v1 - v)/(u1 - u):.7f}")
    print("2. closed manifolds: the torsion from different surgery descriptions")
    groups = {"Vol3 (1.0149416064)": ['m007(3,1)', 'm010(-1,2)', 'm207(1,1)'], "Weeks (0.9427073627)": ['m003(-3,1)', 'm003(2,1)'], "Thurston (0.9813688289)": ['m004(5,1)', 'm003(-2,3)']}
    tau = {}
    for g, names in groups.items():
        ref = snappy.Manifold(names[0])
        for nm in names:
            t, l, M = closed_tau(nm)
            print(f"   {g:24s} {nm:11s} H_1 = {str(M.homology()):12s} isometric to the first: {M.is_isometric_to(ref)}   tau = {t.real:+.10f} {t.imag:+.10f} i   |tau| = {abs(t):.10f}   core length {l.real:.6f} {l.imag:+.6f} i")
        tau[g.split()[0]] = closed_tau(names[0])[0]
    print("3. the one-chiral integrals I_kappa(u) = int e^{-kappa pi i y^2 + 2 pi u y}/Phi_b(y) dy, u = c (b + 1/b): saddles X^kappa (1 + X) = e^{-2 pi i c},")
    print("   H = kappa + X/(1 + X), one-loop term e^{-i pi/4} (H X^{-2c})^{-1/2}; D = Bloch-Wigner function")
    def D(zz): return np.imag(complex(__import__('mpmath').polylog(2, zz))) + cmath.phase(1 - zz)*math.log(abs(zz))
    for kappa, c, name, cM in ((1, 0.5, 'Vol3', 1), (2, 1.0, 'Weeks', 2), (3, 1.0, 'Thurston', 2)):
        eps = cmath.exp(-2j*math.pi*c)
        roots = [X for X in np.roots([1, 1] + [0]*(kappa - 1) + [-eps]) if abs(X.imag) > 1e-9]
        X = max(roots, key=lambda X: D(-X)); H = kappa + X/(1 + X); hx = H*X**(-2*c)
        t = tau[name]
        diff = min(abs(cM*t - s*w) for s in (1, -1) for w in (hx, np.conj(hx)))
        print(f"   kappa = {kappa}, c = {c}: X = {X:.8f}, D(-X) = {D(-X):.10f}, H X^(-2c) = {hx:.8f};   {cM} tau({name}) = {cM*t:.8f};   difference up to sign and conjugation: {diff:.1e}")
        Y0 = cmath.log(X); S0 = kappa*Y0**2/2 - complex(__import__('mpmath').polylog(2, -X)) + 2j*math.pi*c*Y0
        par, fill = {'Vol3': ('m007', (3, 1)), 'Weeks': ('m003', (-3, 1)), 'Thurston': ('m003', (-2, 3))}[name]
        Mc = snappy.Manifold(par); Mc.chern_simons(); Mc.dehn_fill(fill); cs = float(Mc.chern_simons())   # through the cusped manifold
        print(f"      S0 = kappa Y0^2/2 - Li2(-X) + 2 pi i c Y0, Y0 = log X:  S0 = {S0:.10f};  Re S0/pi^2 = {S0.real/math.pi**2:.8f};  SnapPy cs = {cs:.8f};  12 (Re S0/pi^2 + 2 cs) = {12*(S0.real/math.pi**2 + 2*cs):.6f},  12 (Re S0/pi^2 - 2 cs) = {12*(S0.real/math.pi**2 - 2*cs):.6f}")
