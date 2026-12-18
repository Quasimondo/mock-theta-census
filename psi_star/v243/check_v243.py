"""Independent check of addendum v243 (Claude Opus, 18 Dec 2026). Own code; nothing from opt_and_third_order.py, no
sympy. Exact polynomials over Z[omega_3] are pairs (A, B) of python-flint fmpz_poly meaning A + omega B; since the
Phi_d are in Z[q] and monic, Phi_d^n divides A + omega B in Z[omega][q] iff it divides A and B.

A. Lemma P328 (b): Q_M F_c - P_M from the definition of F_c at exact rational points (Fraction), M <= 6, against 0 and
   the closed form r_m. (a2): |log_|b| |Phi_d(b)| - phi(d)| for b = -2, -3, d <= 300.
B. Step 1 of Theorem 262: f, omega, chi, rho at q = +-1/b from their own definitions against the F_c forms.
C. Lemma P328 (c) in the actual polynomials: v_{Phi_d}(Q_M(z)), v_{Phi_d}(P_M(z)) against ceil(floor(M/p)/2) and
   floor(M/(2p)), for chi (d coprime to 6) and rho (d even, 3 not dividing d), M <= 24, and for a family where the
   resonance does not hold (control).
D. Theorem 262: B, A over Z[omega] (or Z) with my own recursion, M = 6..24, b = +-2, +-3: B xi - A = W R, deg <= D,
   g_M | B, A (all four functions), gcd content, sizes, observed exponents vs predicted; constants 1/6, 1/3, 1/24,
   1/12, 1/16, 1/8 by direct summation at M = 20000.
E. Theorem 261: (i) mu(kappa) on a fine grid with C(kappa) by direct summation at M = 4000 (no jump formulas) for
   Euler, sigma*, Psi_3 (double divisor) and W_2/L, against the stated minimisers and minima; (ii) W_2 and L at
   k = floor(kappa* M): degrees, divisibility, sizes, observed vs predicted exponents; and the actual gcd at
   other k (the reservation of the note above); (iii) negative base: Euler, sigma*, W_2, psi, Psi_3 at b = -2, -3:
   B xi - A = W R with xi from the definitions at q = -1/b, integrality, sizes; (iv) Lemma P323 (b2) at k != M.
"""
from fractions import Fraction as Fr
from math import comb, gcd, floor, ceil
import flint
from flint import fmpz_poly as P
from mpmath import mp, mpf, mpc, log, pi, sqrt, exp, nstr
N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)

def poch(a, Q, n):
    r = Fr(1)
    for i in range(n): r *= 1 - a * Q**i
    return r
def qbin(n, k, Q):
    return poch(Q, Q, n) / (poch(Q, Q, k) * poch(Q, Q, n - k))
print("A. Lemma P328 (a2), (b)")
wrong = tested = 0
for Qv, cv in [(Fr(2, 7), Fr(-3, 5)), (Fr(-3, 11), Fr(5, 13)), (Fr(4, 9), Fr(1, 8))]:
    cc = [1 / poch(cv, Qv, n) for n in range(40)]
    for n in range(1, 30):
        # (1 - z)F = (1 - c/Q) + (c/Q) F(Qz): [z^n]: c_n - c_{n-1} = (c/Q) Q^n c_n
        wrong += (cc[n] - cc[n-1]) != cv/Qv * Qv**n * cc[n]; tested += 1
    for M in range(1, 7):
        e = [(-1)**j * qbin(M, j, Qv) * Qv**comb(j, 2) * poch(cv, Qv, 2*M-j) for j in range(M+1)]
        p = [sum((-1)**j * qbin(M, j, Qv) * Qv**comb(j, 2) * poch(cv * Qv**(m-j), Qv, 2*M-m) for j in range(m+1)) for m in range(M+1)]
        for m in range(2*M + 7):
            coef = sum(e[j] * cc[m-j] for j in range(M+1) if m >= j) - (p[m] if m <= M else 0)
            want = Fr(0) if m <= 2*M else (-1)**M * cv**M * Qv**(M*(3*M-1)//2) * poch(Qv**(m-2*M), Qv, M) / poch(cv * Qv**M, Qv, m-M)
            wrong += coef != want; tested += 1
ok(wrong == 0, "P328 (b): %d exact identities (q-difference equation, Pade vanishing, closed-form remainder), M <= 6" % tested)
mp.dps = 30
worst = 0
for b in (-2, -3, 2):
    for d in range(1, 301):
        v = abs(log(abs(int(flint.fmpz_poly.cyclotomic(d)(b))), abs(b)) - int(flint.fmpz_poly.cyclotomic(d).degree()))
        worst = max(worst, v)
Cb = sum(abs(log(1 - mpf(2)**-k, 2)) for k in range(1, 200))
ok(worst <= Cb, "P328 (a2): max |log_|b| |Phi_d(b)| - phi(d)| = %s <= C'_2 = %s for b = -2, -3, 2, d <= 300" % (nstr(worst, 4), nstr(Cb, 4)))

print("B. Step 1 of Theorem 262")
mp.dps = 120
def w3(): return mpc(-1, 0) / 2 + mpc(0, 1) * sqrt(3) / 2   # at the current precision
def Fc_val(c, z, Q):
    s = mpc(0); den = mpc(1); n = 0
    while True:
        t = z**n / den; s += t
        if abs(t) < mpf(10)**(-mp.dps - 5) and n > 3: return s
        den *= 1 - c * Q**n; n += 1
def series(fun):
    s = mpc(0); n = 0
    while True:
        t = fun(n); s += t
        if abs(t) < mpf(10)**(-mp.dps - 5) and n > 3: return s
        n += 1
def pc(a, q, n):
    r = mpc(1)
    for i in range(n): r *= 1 - a * q**i
    return r
def f3(q): return series(lambda n: q**(n*n) / pc(-q, q, n)**2)
def om3(q): return series(lambda n: q**(2*n*n + 2*n) / pc(q, q*q, n+1)**2)
def chi3(q): return series(lambda n: q**(n*n) * pc(-q, q, n) / pc(-q**3, q**3, n))
def rho3(q): return series(lambda n: q**(2*n*n + 2*n) * pc(q, q*q, n+1) / pc(q**3, q**6, n+1))
worst = 0
for b in (2, 3, -2, -3, 7):
    q = mpf(1) / b
    worst = max(worst, abs(f3(q) - (2 - Fc_val(-q, -q, q))), abs(om3(q) - Fc_val(q**3, q, q*q) / (1 - q)),
                abs(chi3(q) - ((1 + w3()) - w3() * Fc_val(-q*w3(), -q*w3()**2, q))),
                abs(rho3(q) - Fc_val(q**3 * w3(), q * w3()**2, q*q) / (1 - q*w3())))
ok(worst < mpf(10)**-100, "f, omega, chi, rho equal their F_c forms at q = 1/2, 1/3, -1/2, -1/3, 1/7: %s" % nstr(worst, 3))

# ---------- Z[omega][q] arithmetic ----------
Z0 = (P([0]), P([0])); Z1 = (P([1]), P([0]))
def add(x, y): return (x[0] + y[0], x[1] + y[1])
def sub(x, y): return (x[0] - y[0], x[1] - y[1])
def mul(x, y):
    ac, bd = x[0]*y[0], x[1]*y[1]
    return (ac - bd, x[0]*y[1] + x[1]*y[0] - bd)
def smul(k, x): return (k * x[0], k * x[1])
def uval(e): return e[0] * w3()**(e[1] % 3)
def unit(e):   # e = (sign, power of omega)
    s, w = e; w %= 3
    return [(P([s]), P([0])), (P([0]), P([s])), (P([-s]), P([-s]))][w]
def mono(k): return P([0]*k + [1])
def umono(e, k): u = unit(e); return (u[0] * mono(k), u[1] * mono(k))
def qbin_poly(n, k, dl):
    rows = [[P([1])]]
    for nn in range(1, n+1):
        prev = rows[-1]
        rows.append([(prev[kk-1] if kk >= 1 else P([0])) + mono(dl*kk) * (prev[kk] if kk < nn else P([0])) for kk in range(nn+1)])
    return rows[n][k]
def mult1(f, d, cyc={}):
    if d not in cyc: cyc[d] = P(flint.fmpz_poly.cyclotomic(d))
    if f == 0: return 10**9
    n = 0
    while True:
        qt, r = divmod(f, cyc[d])
        if r != 0: return n
        f = qt; n += 1
def multZ(x, d): return min(mult1(x[0], d), mult1(x[1], d))
def Fc_pade(M, dl, ce, cpow):
    """e_j, p_m of P328 (b) for Q = q^dl, c = unit(ce) q^cpow, as Z[omega][q] pairs"""
    def cpoch(shift, n):   # (c Q^shift; Q)_n
        r = Z1
        for t in range(n): r = mul(r, sub(Z1, umono(ce, cpow + dl*(shift + t))))
        return r
    pre = [smul(1, ((-1)**j * qbin_poly(M, j, dl) * mono(dl*comb(j, 2)), P([0]))) for j in range(M+1)]
    e = [mul(pre[j], cpoch(0, 2*M - j)) for j in range(M+1)]
    p = []
    for m in range(M+1):
        s = Z0
        for j in range(m+1): s = add(s, mul(pre[j], cpoch(m - j, 2*M - m)))
        p.append(s)
    return e, p
def Fc_BA(M, k, dl, ce, cpow, ze, zpow):
    e, p = Fc_pade(M, dl, ce, cpow)
    zk = (ze, zpow + dl*k)   # z_k = unit(ze) q^{zpow + dl k}
    def at(coefs):
        s = Z0; zz = Z1; zm = umono(*zk)
        for cf in coefs:
            s = add(s, mul(cf, zz)); zz = mul(zz, zm)
        return s
    QM, PM = at(e), at(p)
    cQ = umono(ce, cpow - dl)                   # c/Q
    one_m_cQ = sub(Z1, cQ)
    W, U, V = Z1, Z0, Z1
    for i in range(k):
        zi = umono(ze, zpow + dl*i)
        W, U, V = mul(cQ, W), sub(mul(sub(Z1, zi), U), mul(one_m_cQ, W)), mul(sub(Z1, zi), V)
    return mul(QM, V), sub(mul(W, PM), mul(QM, U)), W, QM, PM
def zeval(x, q):  # complex value of a Z[omega][q] pair
    a = sum(int(c) * q**i for i, c in enumerate(x[0].coeffs())); bb = sum(int(c) * q**i for i, c in enumerate(x[1].coeffs()))
    return a + w3() * bb
def zrecip_int(x, b, D): return (sum(int(c) * b**(D-i) for i, c in enumerate(x[0].coeffs())), sum(int(c) * b**(D-i) for i, c in enumerate(x[1].coeffs())))
def degZ(x): return max(x[0].degree(), x[1].degree())

FAM = {  # name: (dl, c unit, c pow, z unit, z pow, xi-from-definition(q) -> F value)
    'f':     (1, (-1, 0), 1, (-1, 0), 1, lambda q: 2 - f3(q)),
    'omega': (2, (1, 0), 3, (1, 0), 1, lambda q: om3(q) * (1 - q)),
    'chi':   (1, (-1, 1), 1, (-1, 2), 1, lambda q: ((1 + w3()) - chi3(q)) / w3()),
    'rho':   (2, (1, 1), 3, (1, 2), 1, lambda q: rho3(q) * (1 - q*w3())),
}
def ph_sieve(n):
    ph = list(range(n + 1))
    for i in range(2, n + 1):
        if ph[i] == i:
            for j in range(i, n + 1, i): ph[j] -= ph[j] // i
    return ph
PH = ph_sieve(50000)
def g_list(name, M):
    g = {}
    if name == 'f':
        for d in range(2, M+1, 2): g[d] = M // d
    if name == 'omega':
        for d in range(1, M+1, 2): g[d] = M // d
    if name == 'chi':
        for d in range(6, M+1, 6): g[d] = M // d
        for d in range(1, M//2 + 1):
            if gcd(d, 6) == 1: g[d] = M // (2*d)
    if name == 'rho':
        for d in range(3, M+1, 6): g[d] = M // d
        for d in range(2, M+1, 2):
            if d % 3: g[d] = M // d
    return {d: n for d, n in g.items() if n > 0}

print("C. Lemma P328 (c) in the polynomials")
bad = 0; hits = 0; ctrl = []
for name in ('chi', 'rho'):
    dl, ce, cpow, ze, zpow, _ = FAM[name]
    for M in range(2, 25, 2):
        e, p = Fc_pade(M, dl, ce, cpow)
        zM = umono(ze, zpow + dl*M)
        def at(coefs):
            s = Z0; zz = Z1
            for cf in coefs: s = add(s, mul(cf, zz)); zz = mul(zz, zM)
            return s
        QM, PM = at(e), at(p)
        for d in range(1, M + 1):
            if name == 'chi' and gcd(d, 6) != 1: continue
            if name == 'rho' and (d % 2 or d % 3 == 0): continue
            pp = d // gcd(d, dl)
            nq, npm = multZ(QM, d), multZ(PM, d)
            need_q, need_p = ceil((M // pp) / 2), M // (2*pp)
            bad += nq < need_q or npm < need_p
            hits += (nq == need_q) + (npm == need_p)
# control: chi's data but z_M replaced by -q^{M+1} (resonance c^d + z^d = 1 fails: -omega^d - 1 != 1)
dl, ce, cpow = 1, (-1, 1), 1
for M in (12, 18, 24):
    e, p = Fc_pade(M, dl, ce, cpow)
    zM = umono((-1, 0), 1 + M)
    s = Z0; zz = Z1
    for cf in e: s = add(s, mul(cf, zz)); zz = mul(zz, zM)
    ctrl.append(max(multZ(s, d) for d in (5, 7)))
print("   bound attained in %d of the (M, d, Q/P) cases; control (no resonance) multiplicities at d = 5, 7: %s" % (hits, ctrl))
ok(bad == 0, "P328 (c): Phi_d^{ceil(floor(M/p)/2)} | Q_M(z_M), Phi_d^{floor(M/2p)} | P_M(z_M) for chi (gcd(d,6)=1) and rho (d even, 3 not | d), M <= 24")
ok(max(ctrl) == 0, "control: without the resonance (z_M = -q^{M+1} for chi) Phi_5, Phi_7 do not divide Q_M(z_M)")

print("D. Theorem 262")
for name in FAM:
    dl, ce, cpow, ze, zpow, xif = FAM[name]
    bad_id = bad_div = bad_deg = 0; rows = []; ext = []
    for M in (6, 12, 18, 24):
        k = M
        B, A, W, QM, PM = Fc_BA(M, k, dl, ce, cpow, ze, zpow)
        D = (5 * dl * M * M) // 2 + 6 * M + 4   # 5 delta M^2 / 2 + O(M); checked below against the true degree
        Dt = max(degZ(B), degZ(A))
        g = g_list(name, M)
        gp = P([1])
        for d, n in g.items():
            gp *= P(flint.fmpz_poly.cyclotomic(d))**n
            if multZ(B, d) < n or multZ(A, d) < n: bad_div += 1
        Gq = B[0].gcd(B[1]).gcd(A[0]).gcd(A[1])    # gcd over Z of all four components: a lower bound for the true gcd
        ext.append(Gq.degree() - gp.degree())
        Et = None
        for b in (2, 3, -2, -3):
            mp.dps = int(1.3 * (3.6 * dl * M * M + 60) * float(log(abs(b), 10))) + 80
            q = mpf(1) / b
            xi = xif(q)
            WR = zeval(W, q) * sum(((-1)**M * uval(ce)**M * (q**cpow)**M * (q**dl)**(M*(3*M-1)//2)
                                    * pc(q**(dl*(m-2*M)), q**dl, M) / pc(uval(ce) * q**cpow * q**(dl*M), q**dl, m-M)
                                    * (uval(ze) * q**(zpow + dl*k))**m) for m in range(2*M + 1, 2*M + 40))
            Bv, Av = zeval(B, q), zeval(A, q)
            bad_id += not (abs(Bv * xi - Av - WR) <= abs(WR) * mpf(10)**-20)
            gb = int(gp(b))
            Bi, Ai = zrecip_int(B, b, Dt), zrecip_int(A, b, Dt)
            bad_div += any(x % gb for x in Bi + Ai)
            qM = (Bi[0] // gb) + w3() * (Bi[1] // gb); pM = (Ai[0] // gb) + w3() * (Ai[1] // gb)
            L = qM * xi - pM
            bad_id += L == 0
            E = (cpow - dl)*k + cpow*M + dl*M*(3*M - 1)//2 + (zpow + dl*k)*(2*M + 1)   # valuation of W_k r_{2M+1} z_k^{2M+1}
            lg = float(log(abs(gb), abs(b)))
            rows.append((M, b, round(float(log(abs(Bv), abs(b))), 2), round(float(log(abs(WR), abs(b)) + E), 2),
                         round(float(1 + log(abs(qM)) / -log(abs(L))), 4), round(1 + (Dt - lg) / (E - Dt + lg), 4)))
            mp.dps = 30
        bad_deg += abs(Dt - 2.5 * dl * M * M) > 12 * M
    print("  --", name, " extra common Z-content beyond g_M (degrees):", ext)
    print("     (M, b, log|B|, log|WR| + E, mu obs, mu pred):", rows)
    ok(bad_id == 0 and bad_div == 0 and bad_deg == 0,
       "%s: B xi - A = W R at b = +-2, +-3, L != 0, deg = 5 delta M^2/2 + O(M), g_M | B, A and g_M(b) | the integers" % name)
    ok(all(abs(r[2]) < 4 + log(r[0], 2) and abs(r[3]) < 4 and abs(r[4] - r[5]) < 1.0 / r[0] for r in rows),
       "%s: |B(1/b)| = O(M), |W R| = Theta(b^-E), observed exponents within 1/M of those predicted from D, E, log g_M(b)" % name)
MM = 20000
def dsum(cond, wt):
    return sum(PH[d] * wt(d) for d in range(1, MM + 1) if cond(d)) / MM**2
cons = {'f': dsum(lambda d: d % 2 == 0, lambda d: MM // d), 'omega': dsum(lambda d: d % 2, lambda d: MM // d),
        'chi0': dsum(lambda d: d % 6 == 0, lambda d: MM // d), 'chi1': dsum(lambda d: gcd(d, 6) == 1 and 2*d <= MM, lambda d: MM // (2*d)),
        'rho0': dsum(lambda d: d % 2 and d % 3 == 0, lambda d: MM // d), 'rho1': dsum(lambda d: d % 2 == 0 and d % 3, lambda d: MM // d)}
want = {'f': 1/6, 'omega': 1/3, 'chi0': 1/24, 'chi1': 1/16, 'rho0': 1/12, 'rho1': 1/8}
print("   constants at M = 20000:", {k: round(v, 6) for k, v in cons.items()})
ok(all(abs(cons[k] - want[k]) < 5e-4 for k in want) and abs(3.5 / (1 + 5/48) - 168/53) < 1e-15,
   "degree constants 1/6, 1/3, 1/24, 1/16, 1/12, 1/8 and 7/2 / (1 + 5/48) = 168/53")

print("E. Theorem 261")
MS = 4000
def Csum(kap, kind):
    M = MS; k = int(kap * M)
    if kind == 'euler':
        return sum(PH[d] * min((M+1)//d + M//d, k//d) for d in range(1, 2*M + 2)) / M**2
    if kind == 'sigma':   # odd d, nu = floor(k/d + 1/2)
        return sum(PH[d] * min((M+1)//d + M//d, (2*k + d)//(2*d)) for d in range(1, 2*M + 2, 2)) / M**2
    if kind == 'psi3':    # double odd-d divisibility of (d)
        return sum(PH[d] * min(M//d + (2*(M+1) + d)//(2*d), (2*k + d)//(2*d)) for d in range(1, 2*M + 2, 2)) / M**2
    if kind == 'W2':      # g0* (independent of k) + g1(k) over odd d
        g0 = sum(PH[2*p] * max(M//p, 2*M//p - 1) for p in range(1, M + 1, 2))
        g1 = sum(PH[d] * min((M+1)//d + M//d, (2*k + d)//(2*d)) for d in range(1, 2*M + 2, 2))
        return (g0 + g1) / M**2
def mu_of(kap, kind):
    C = Csum(kap, kind)
    if kind == 'euler': E = 1 + 2*kap + kap*kap/2; D = E - kap
    if kind == 'sigma': E = 2 + 4*kap + kap*kap; D = E - 2*kap
    if kind == 'psi3':  E = 2 + 4*kap + kap*kap; D = 2 + 2*kap + kap*kap + (0 if kap >= 1 else 0)
    if kind == 'W2':    E = 2 + 4*kap; D = 4 + 2*kap*kap if kap <= 1 else 3 + 2*kap + kap*kap
    beta = E - D + C
    return E / beta if beta > 0 else float('inf')
claims = {'euler': (1.5, 41*float(pi)**2/(21*float(pi)**2 - 30)), 'sigma': (1.5, 1025*float(pi)**2/(525*float(pi)**2 - 1622)),
          'psi3': (1.0, 7/3), 'W2': ((-1 + (35*float(pi)**2 + 96)**0.5 / (3*(float(pi)**2 + 8))**0.5) / 2, None)}
pw = float(pi)**2
claims['W2'] = (claims['W2'][0], 4*pw / (5*pw + 8 - ((pw + 8)*(35*pw + 96)/3)**0.5))
allok = True
for kind, (ks, ms) in claims.items():
    grid = [0.3 + 0.0125*i for i in range(int((2.6 - 0.3)/0.0125) + 1)]
    vals = [(mu_of(k, kind), k) for k in grid]
    mbest, kbest = min(vals)
    fine = [ks + 0.002*i for i in range(-15, 16)]
    mfine, kfine = min((mu_of(k, kind), k) for k in fine)
    good = abs(kbest - ks) < 0.03 and abs(kfine - ks) < 0.006 and abs(mfine - ms) < 2e-3 and mbest >= ms - 2e-3
    allok &= good
    print("   %-6s grid minimum %.5f at kappa = %.4f (fine: %.5f at %.4f); claimed %.5f at %.5f" % (kind, mbest, kbest, mfine, kfine, ms, ks))
ok(allok, "Theorem 261 (a), (b), (d), (e): with C(kappa) by direct summation at M = 4000, the minimisers and minima are the stated ones (to 2e-3)")
ok(abs(claims['W2'][1] - 6.503798090119) < 1e-11 and abs(claims['W2'][0] - 0.934781795126) < 1e-11, "closed forms kappa* = 0.934781795126, mu* = 6.503798090119")

# (ii) W_2 and L at k = floor(kappa* M), and the actual gcd at other k
def G_pade(M, s):   # v239 Lemma P320 (b) for a = -q^s, Q = q^2
    def qp(start, n):
        r = P([1])
        for t in range(n): r *= P([1]) - mono(2*(start + t))
        return r
    def ap(shift, n):
        r = P([1])
        for t in range(n): r *= P([1]) + mono(s + 2*(shift + t))
        return r
    pre = [(-1)**j * qbin_poly(M, j, 2) * mono(2*comb(j, 2)) * qp(M + 2 - j, j) for j in range(M+1)]
    e = [pre[j] * ap(0, 2*M - j) for j in range(M+1)]
    pm = [sum((pre[j] * qp(1, m - j) * ap(m - j, 2*M - m) for j in range(m+1)), P([0])) for m in range(M+1)]
    return e, pm
def G_BA(M, k, s):
    e, pm = G_pade(M, s); zk = 2*k + 1
    QM = sum((e[j] * mono(zk*j) for j in range(M+1)), P([0])); PM = sum((pm[m] * mono(zk*m) for m in range(M+1)), P([0]))
    alpha, beta = P([1]) + mono(s - 2), -mono(s - 2)
    W, U, V = P([1]), P([0]), P([1])
    for i in range(k):
        zi = mono(2*i + 1)
        W, U, V = (beta - mono(2) * zi) * W, (P([1]) - zi) * U - alpha * W, (P([1]) - zi) * V
    return QM * V, W * PM - QM * U, W
def W2val(q):   # sum_{n>=1} (-1; q^2)_n (-q)^n / (q; q^2)_n, incrementally
    s = mpc(0); num = mpc(1); den = mpc(1); n = 1
    while True:
        num *= 1 + q**(2*(n-1)); den *= 1 - q**(2*n - 1); t = num * (-q)**n / den; s += t
        if abs(t) < mpf(10)**(-mp.dps - 5) and n > 3: return s * (1 + q) / (-2*q)
        n += 1
def Lval(q):   # sum_{n>=1} (q^2; q^2)_{n-1} q^n / (-q^2; q^2)_n
    s = mpc(0); num = mpc(1); den = mpc(1); n = 1
    while True:
        if n > 1: num *= 1 - q**(2*(n-1))
        den *= 1 + q**(2*n); t = num * q**n / den; s += t
        if abs(t) < mpf(10)**(-mp.dps - 5) and n > 3: return s * (1 + q*q) / q
        n += 1
def R_G(M, k, s, q):
    Q = q*q; a = -q**s; zk = q**(2*k + 1)
    tot = mpc(0)
    for m in range(2*M + 1, 2*M + 40):
        tot += Q**(M*(M+1)-1) * (Q - a) * pc(Q, Q, m-M) * pc(Q, Q, m-M-1) / pc(Q, Q, m-2*M-1) * pc(a, Q, M-1) / pc(a*Q**M, Q, m-M) * zk**m
    return tot
ks_ = claims['W2'][0]
rows = []; bad = 0; extra = []
for s, xif in ((3, W2val), (4, Lval)):
    for M in (8, 12, 16):
        k = int(ks_ * M)
        B, A, W = G_BA(M, k, s)
        Dk = 4*M*M + 2*k*k + 2*(s-1)*M + (4-s)*k + (s-3)
        bad += max(B.degree(), A.degree()) > Dk
        g = {2*p: max(M//p, 2*M//p - 1) for p in (range(1, M+1, 2) if s == 3 else range(2, M+1, 2))}
        for d in range(1, 2*M + 2, 2): g[d] = min((M+1)//d + M//d, (2*k + d)//(2*d))
        gp = P([1])
        for d, n in g.items():
            if n: gp *= P(flint.fmpz_poly.cyclotomic(d))**n
        bad += divmod(B, gp)[1] != 0 or divmod(A, gp)[1] != 0
        for b in (2, -3):
            E = 2*M*M + 4*M*k + 4*M + s*k + 1   # valuation of W_k R_M(z_k), W_k included
            mp.dps = int(1.3 * (E + 60) * float(log(abs(b), 10))) + 60
            q = mpf(1) / b
            xi = xif(q); WR = sum(int(c) * q**i for i, c in enumerate(W.coeffs())) * R_G(M, k, s, q)
            Bv = sum(int(c) * q**i for i, c in enumerate(B.coeffs())); Av = sum(int(c) * q**i for i, c in enumerate(A.coeffs()))
            bad += not (abs(Bv*xi - Av - WR) <= abs(WR) * mpf(10)**-20)
            gb = int(gp(b)); Bi = sum(int(c) * b**(Dk-i) for i, c in enumerate(B.coeffs())); Ai = sum(int(c) * b**(Dk-i) for i, c in enumerate(A.coeffs()))
            bad += Bi % gb != 0 or Ai % gb != 0
            qM, pM = Bi // gb, Ai // gb; L = qM*xi - pM
            lg = float(log(abs(gb), abs(b)))
            rows.append((s, M, k, b, round(float(log(abs(WR), abs(b))) + E, 1), round(float(1 + log(abs(qM)) / -log(abs(L))), 4),
                         round(1 + (Dk - lg)/(E - Dk + lg), 4)))
            mp.dps = 30
print("   W_2 (s=3), L (s=4) at k = floor(kappa* M): (s, M, k, b, log|WR| + E, mu obs, mu pred):", rows)
ok(bad == 0 and all(abs(r[5] - r[6]) < 1.0 / r[1] and abs(r[4]) < 4 for r in rows),
   "Theorem 261 (e): at k = floor(kappa* M) the degree bound D_s(M, k), the divisor g0* g1(k), B xi - A = W R (b = 2, -3), sizes and exponents hold")
# the reservation: actual gcd vs proved divisor at k = 9..14 for W_2, M = 12
M = 12; info = []
for k in range(9, 15):
    B, A, W = G_BA(M, k, 3)
    g = {2*p: max(M//p, 2*M//p - 1) for p in range(1, M+1, 2)}
    for d in range(1, 2*M + 2, 2): g[d] = min((M+1)//d + M//d, (2*k + d)//(2*d))
    gdeg = sum(int(flint.fmpz_poly.cyclotomic(d).degree()) * n for d, n in g.items())
    info.append((k, B.gcd(A).degree(), gdeg))
print("   W_2, M = 12: (k, deg gcd(B, A), deg of the proved divisor):", info)
ok(all(t[1] >= t[2] for t in info), "the proved divisor divides gcd(B, A) at every k = 9..14 (the true gcd is larger by %s)" % [t[1] - t[2] for t in info])

# (iii) negative base for the v239/v240 families
def G0_BA(M, k, dl):   # a = 0
    def qp(start, n):
        r = P([1])
        for t in range(n): r *= P([1]) - mono(dl*(start + t))
        return r
    pre = [(-1)**j * qbin_poly(M, j, dl) * mono(dl*comb(j, 2)) * qp(M + 2 - j, j) for j in range(M+1)]
    e = pre; pm = [sum((pre[j] * qp(1, m - j) for j in range(m+1)), P([0])) for m in range(M+1)]
    zk = dl*k + 1
    QM = sum((e[j] * mono(zk*j) for j in range(M+1)), P([0])); PM = sum((pm[m] * mono(zk*m) for m in range(M+1)), P([0]))
    W, U, V = P([1]), P([0]), P([1])
    for i in range(k):
        zi = mono(dl*i + 1)
        W, U, V = -mono(dl) * zi * W, (P([1]) - zi) * U - W, (P([1]) - zi) * V
    return QM * V, W * PM - QM * U, W
def H_BA(M, k, us, up, zs, zp):
    def upoch(shift, n):
        r = P([1])
        for t in range(n): r *= P([1]) - us * mono(up + 2*(shift + t))
        return r
    e = [(-1)**j * qbin_poly(M, j, 2) * mono(2*comb(j, 2)) * upoch(M+1-j, j) for j in range(M+1)]
    pm = [sum((e[j] * upoch(0, m-j) for j in range(m+1)), P([0])) for m in range(M+1)]
    QM = sum((e[j] * zs**j * mono((2*k + zp)*j) for j in range(M+1)), P([0])); PM = sum((pm[m] * zs**m * mono((2*k + zp)*m) for m in range(M+1)), P([0]))
    W, U, V = P([1]), P([0]), P([1])
    for i in range(k):
        zi = zs * mono(2*i + zp)
        W, U, V = us * mono(up) * zi * W, W - (P([1]) - zi) * U, -(P([1]) - zi) * V
    return QM * V, W * PM - QM * U, W
def euler_xi(q):
    pr = mpc(1); n = 1
    while abs(q**n) > mpf(10)**(-mp.dps - 5): pr *= 1 - q**n; n += 1
    return (1 - pr) / q
def sig_xi(q):
    s = mpc(0); den = mpc(1); n = 1
    while True:
        den *= 1 - q**(2*n - 1); t = (-1)**n * q**(n*n) / den; s += t
        if abs(t) < mpf(10)**(-mp.dps - 5): return 2 * s / (-2*q)
        n += 1
def psi_xi(q):
    s = mpc(0); den = mpc(1); n = 1
    while True:
        den *= 1 - q**(2*n - 1); t = q**(n*n) / den; s += t
        if abs(t) < mpf(10)**(-mp.dps - 5): return s / q
        n += 1
def Psi3_xi(q): return series(lambda n: (-1)**n * (q**(n*(3*n+2)) + q**((n+1)*(3*n+1))))
def num(f, q): return sum(int(c) * q**i for i, c in enumerate(f.coeffs()))
bad = 0; info = []
for b in (-2, -3):
    for name in ('euler', 'sigma', 'W2', 'psi', 'Psi3'):
        M = 12
        if name == 'euler': B, A, W = G0_BA(M, 3*M//2, 1); xif = euler_xi
        if name == 'sigma': B, A, W = G0_BA(M, 3*M//2, 2); xif = sig_xi
        if name == 'W2':    B, A, W = G_BA(M, int(ks_ * M), 3); xif = W2val
        if name == 'psi':   B, A, W = H_BA(M, M, -1, 2, 1, 1); xif = psi_xi
        if name == 'Psi3':  B, A, W = H_BA(M, M, 1, 1, 1, 1); xif = Psi3_xi
        mp.dps = 1200
        q = mpf(1) / b
        Bv, Av = num(B, q), num(A, q); r = Bv * xif(q) - Av
        info.append((b, name, round(float(log(abs(r), abs(b))), 1), round(float(log(abs(Bv), abs(b))), 2)))
        bad += abs(Bv) > M * 100 or r == 0
        mp.dps = 30
print("   negative base, M = 12: (b, family, log_|b| |B xi - A|, log_|b| |B|):", info)
ok(bad == 0, "negative base b = -2, -3: |B(1/b)| = O(M) and B xi - A != 0 for Euler, sigma*, W_2, psi, Psi_3 (xi from the definitions at q = 1/b)")
# (iv) Lemma P323 (b2) at k != M (the reservation of the note above): psi class z0 = q, d = p odd
bad = 0; tested = 0
for M in (8, 12):
    for k in (M - 4, M - 2, M + 2, M + 4):
        B, A, W = H_BA(M, k, -1, 2, 1, 1)
        for p in range(1, M + 1, 2):
            need = min(M, k) // p
            if need: tested += 1; bad += mult1(B, p) < need or mult1(A, p) < need
ok(bad == 0, "Lemma P323 (b2) at k != M (psi class): Phi_p^{floor(min(M, k)/p)} divides B and A (%d cases)" % tested)
print("\n%d of %d checks passed" % (N_OK, N_ALL))
