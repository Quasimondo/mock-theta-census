"""Checks of formulas in C. Wheeler, Modular q-difference equations and quantum invariants of
hyperbolic three-manifolds, thesis, Bonn 2023 (local: papers/Wheeler_thesis_Bonn_2023.pdf).
Printed page numbers; PDF page = printed + 6.  Run: python check_wheeler_thesis.py [part]
Parts: A (Ch. 7 q-series: 7.104, 7.106, 7.107, 7.109-7.112, 7.116), B (6.48, Thm 2, Thm 3), C (8.199, 8.202).
Thesis theta (7.68): theta(x;q) = sum_k (-1)^k q^{k(k+1)/2} x^k = (q;q)(qx;q)(1/x;q)."""
import sys
import mpmath as mp
mp.mp.dps = 30
part = sys.argv[1] if len(sys.argv) > 1 else 'ABC'
e = lambda z: mp.exp(2j * mp.pi * z)
inf = lambda a, q: mp.qp(a, q)                       # (a;q)_infinity
def poch(a, q, n):                                   # (a;q)_n for any integer n, |q|<1
    return inf(a, q) / inf(a * q**n, q)
def theta(x, q):
    return inf(q, q) * inf(q * x, q) * inf(1 / x, q)
def rep(name, val, tol=mp.mpf(10)**-20):
    ok = abs(val) < tol
    print(f"{'PASS' if ok else 'FAIL'}  {name}: {mp.nstr(abs(val), 3)}")
    return ok

# ---------- power series helpers (exact integers / rationals) ----------
N = 40
def ps_mul(a, b):
    c = [0] * N
    for i, x in enumerate(a):
        if x:
            for j in range(N - i):
                c[i + j] += x * b[j]
    return c
def ps_inv(a):
    from fractions import Fraction
    b = [Fraction(0)] * N; b[0] = Fraction(1, 1) / a[0]
    for n in range(1, N):
        b[n] = -sum(a[k] * b[n - k] for k in range(1, n + 1)) / a[0]
    return b
def ps_poch(sgn, start, n):          # prod_{j=start}^{start+n-1} (1 + sgn q^j)
    p = [0] * N; p[0] = 1
    for j in range(start, start + n):
        f = [0] * N; f[0] = 1
        if j < N: f[j] += sgn
        p = ps_mul(p, f)
    return p

if 'A' in part:
    q = mp.mpc('0.31', '0.22')
    # (7.104): f_m + f_{m+1} - q^{m+1} f_{m+2} = 2, f_m = sum q^{k^2+km}/(-q;q)_k
    f = lambda m: mp.nsum(lambda k: q**(k*k + k*m) / poch(-q, q, int(k)), [0, mp.inf])
    for m in range(3):
        rep(f"(7.104) m={m}", f(m) + f(m + 1) - q**(m + 1) * f(m + 2) - 2)
    # (7.106) against f_0 at q = e^{-h}: compare with the series in both sign conventions
    def f0_real(qq):                 # finite products; terms decay like qq^{k^2}
        tot, den, k = mp.mpf(0), mp.mpf(1), 0
        while True:
            t = qq**(k*k) / den
            tot += t
            if k > 5 and abs(t) < mp.mpf(10)**-28: return tot
            k += 1; den *= (1 + qq**k)
    for h in (mp.mpf('0.02'), mp.mpf('0.01')):
        qq = mp.exp(-h)
        val = f0_real(qq)
        for s in (1, -1):
            hh = s * h
            ser = 2 + 4*hh + 36*hh**2 + mp.mpf(1640)/3*hh**3
            print(f"      (7.106) h={h}, q=e^(-h), series in {'+' if s>0 else '-'}h: f_0 - series = {mp.nstr(val - ser, 5)}  (h^4 = {mp.nstr(h**4,3)})")
    import sympy as sp
    hb, m = sp.symbols('hbar m')
    fm = lambda mm: 2 + (4 + 2*mm)*hb + (36 + 18*mm + 3*mm**2)*hb**2 + (sp.Rational(1640, 3) + 269*mm + 53*mm**2 + sp.Rational(13, 3)*mm**4)*hb**3
    for sgn in (1, -1):
        expr = fm(m) + fm(m + 1) - sp.exp(sgn*(m + 1)*hb) * fm(m + 2) - 2
        ser = sp.expand(sp.series(expr, hb, 0, 4).removeO())
        print(f"      (7.106) in (7.104) with q = e^({'+' if sgn>0 else '-'}hbar): residual up to hbar^3 =", sp.factor(ser))
    # same with the m^3 term the printed m^4 may stand for
    fm3 = lambda mm: 2 + (4 + 2*mm)*hb + (36 + 18*mm + 3*mm**2)*hb**2 + (sp.Rational(1640, 3) + 269*mm + 53*mm**2 + sp.Rational(13, 3)*mm**3)*hb**3
    for sgn in (1, -1):
        expr = fm3(m) + fm3(m + 1) - sp.exp(sgn*(m + 1)*hb) * fm3(m + 2) - 2
        ser = sp.expand(sp.series(expr, hb, 0, 4).removeO())
        print(f"      (7.106) with 13/3 m^3 instead of m^4, q = e^({'+' if sgn>0 else '-'}hbar): residual =", sp.factor(ser))
    # (7.107): full-lattice sum as an exact q-series; fit an eta-type product prod (1-q^n)^{c_n}
    S = [0] * N
    for k in range(0, 8):
        if k*k < N:
            # 1/(-q;q)_k
            inv = ps_inv(ps_poch(1, 1, k))
            for i in range(N - k*k): S[k*k + i] += inv[i]
    for m in range(1, 9):            # k = -m: 1/(-q;q)_{-m} = (-q^{1-m};q)_m = 2 prod_{j=1}^{m-1}(1+q^{-j})
        # q^{m^2} * 2 * prod_{j=1}^{m-1} q^{-j}(1+q^j) = 2 q^{m^2 - m(m-1)/2} prod (1+q^j)
        sh = m*m - m*(m - 1)//2
        if sh < N:
            p = ps_poch(1, 1, m - 1)
            for i in range(N - sh): S[sh + i] += 2 * p[i]
    print("      (7.107) sum_{k in Z} q^{k^2}/(-q;q)_k =", [int(x) for x in S[:16]])
    # closed form found here (not in the thesis): S * (q;q)^3/(q^2;q^2) = sum_n (10n+1) q^{n(5n+1)/2}
    th = [0] * N
    for n in range(-10, 11):
        ee = n*(5*n + 1)//2
        if 0 <= ee < N: th[ee] += 10*n + 1
    qq3 = ps_mul(ps_mul(ps_poch(-1, 1, N), ps_poch(-1, 1, N)), ps_poch(-1, 1, N))
    q2 = [0] * N; q2[0] = 1
    for jj in range(2, N, 2):
        f_ = [0] * N; f_[0] = 1; f_[jj] = -1; q2 = ps_mul(q2, f_)
    lhs = ps_mul(ps_mul(S, qq3), ps_inv(q2))
    ok = all(lhs[n] == th[n] for n in range(N))
    print(f"{'PASS' if ok else 'FAIL'}  (7.107) sum_Z q^(k^2)/(-q;q)_k = (q^2;q^2)/(q;q)^3 * sum_n (10n+1) q^(n(5n+1)/2), to q^{N-1}")
    # (7.109) with F_0 read as F_+ : t F(t) + (1+qt) F(qt) - q^2 t F(q^2 t) - q^4 t F(q^3 t) = 2 - 2q
    Fp = lambda t: mp.nsum(lambda n: q**(n*n) * poch(q, q, int(n)) / poch(q, q, int(2*n)) * t**(-n - 1), [0, mp.inf])
    for t in (mp.mpc(1.7, 0.4), mp.mpc(-0.9, 2.1)):
        for c2 in (2, 3):
            val = t*Fp(t) + (1 + q*t)*Fp(q*t) - q**c2*t*Fp(q**2*t) - q**4*t*Fp(q**3*t) - (2 - 2*q)
            print(f"{'PASS' if abs(val) < 1e-20 else 'DIFF'}  (7.109) F_+ (for F_0), coefficient q^{c2} t F(q^2 t) {'(as printed)' if c2 == 2 else '(corrected)'}, t={mp.nstr(t, 3)}: {mp.nstr(abs(val), 3)}")
    # (7.110): f_- coefficients satisfy (7.109) termwise
    a_ = lambda n: 2 * (-1)**n * q**(-n*(n + 1)//2) * poch(q, q, 2*n + 1) / poch(q, q, n)
    rep("(7.110) constant term a_0 = 2-2q", a_(0) - (2 - 2*q))
    for c2 in (2, 3):
        worst = max(abs(a_(n - 1)*(1 + q**n - q**(c2 + 2*(n - 1)) - q**(3*n + 1)) + a_(n)*q**n) / abs(a_(n)*q**n) for n in range(1, 12))
        print(f"{'PASS' if worst < 1e-20 else 'DIFF'}  (7.110) f_- solves (7.109) coefficientwise (n=1..11), coefficient q^{c2} {'(as printed)' if c2 == 2 else '(corrected)'}: {mp.nstr(worst, 3)}")
    # (7.112) for B1 f_- = 2 sum (q;q)_{2n+1}/(q;q)_n xi^n
    b = lambda n: 2 * poch(q, q, 2*n + 1) / poch(q, q, n)
    worst = max(abs(b(n) - b(n-1) - q**n*b(n) + (q**2 + q**3)*q**(2*(n-1))*b(n-1) - q**5*q**(4*(n-1))*b(n-1)) for n in range(1, 15))
    rep("(7.112) coefficientwise, n=1..14", worst)
    # (7.116) vs the eps^{-2} coefficient in (7.114)
    T = [0] * N
    for k in range(0, 8):
        for l in range(0, 8):
            sh = (k + l)**2 + l*l + l
            if sh < N:
                p = ps_mul(ps_inv(ps_poch(-1, 1, k)), ps_inv(ps_poch(-1, 1, l)))
                for i in range(N - sh): T[sh + i] += p[i]
    qinf3 = ps_inv(ps_mul(ps_mul(ps_poch(-1, 1, N), ps_poch(-1, 1, N)), ps_poch(-1, 1, N)))
    T = [-2 * x for x in ps_mul(T, qinf3)]
    printed = [-2, -8, -26, -72, -182, -422, -930, -1948]
    print("      (7.116) series:", [int(x) for x in T[:8]], " printed eps^-2 coeff (7.114):", printed,
          "MATCH" if [int(x) for x in T[:8]] == printed else "DIFFER")

if 'B' in part:
    q = mp.mpc('0.27', '0.19'); x = mp.mpc('0.63', '-0.41')
    def G(m, x, q):   # (6.47)
        s = mp.nsum(lambda k: q**(k*k + k*m) * x**(2*k + m) / poch(q*x, q, int(k)), [-mp.inf, mp.inf])
        return inf(q*x, q) / inf(q, q) * s
    for m in range(2):
        rep(f"(6.48) m={m}", G(m, x, q) - G(m + 1, x, q) - q**(m + 1) * G(m + 2, x, q))
    def F(m, x, q):   # (6.49)
        def term(k):
            k = int(k)
            return ((-1)**k * q**(2*k*m) * x**(5*k) * q**(k*(5*k - 1)//2) * (1 - q**(2*k + m) * x**2)
                    * poch(q**(m + 1) * x, q, k - 1) / poch(q*x, q, k))
        return x**(2*m) * inf(q*x, q) / inf(q**(m + 1)*x, q) * mp.nsum(term, [-mp.inf, mp.inf])
    for m in range(3):
        lhs = G(m, x, q)
        rhs = -inf(q, q)**2 / (x**3 * q * theta(-x, q) * theta(mp.sqrt(q)*x, q) * theta(-mp.sqrt(q)*x, q)) * F(m, x, q)
        rep(f"Theorem 2 (6.50) m={m}, thesis theta", lhs / rhs - 1, mp.mpf(10)**-15)
    # Theorem 3 (7.82): g = (q^{-1/60} G_0, q^{11/60} G_1) (7.80)-(7.81)
    def g(z, tau):
        X, Q = e(z), e(tau)
        return mp.matrix([e(-tau/60) * G(0, X, Q), e(11*tau/60) * G(1, X, Q)])
    tau = mp.mpc('0.11', '1.07')
    s1, s2 = mp.sin(mp.pi/5), mp.sin(2*mp.pi/5)
    Mpr = 2/mp.sqrt(5) * mp.matrix([[s2, s1], [s1, -s2]])     # as printed
    Mcl = 2/mp.sqrt(5) * mp.matrix([[s1, s2], [s2, -s1]])     # swapped diagonal, for comparison
    for z in (mp.mpf(0), mp.mpc('0.13', '0.05')):
        L = g(z/tau, -1/tau); R = g(z, tau)
        for name, M in (("printed", Mpr), ("swapped", Mcl)):
            for idx in (1, 2):
                v = M * R * e(idx * z**2 / tau)
                print(f"      (7.82) S, z={z}, matrix {name}, factor e({idx} z^2/tau): residual {mp.nstr(mp.norm(L - v), 3)}")
        rep(f"(7.82) T, z={z}", mp.norm(g(z, tau + 1) - mp.matrix([e(-mp.mpf(1)/60)*R[0], e(mp.mpf(11)/60)*R[1]])))
        rep(f"(7.82) z+1, z={z}", mp.norm(g(z + 1, tau) - R))
        rep(f"(7.82) z+tau, z={z}", mp.norm(g(z + tau, tau) - e(-tau) * e(-2*z) * R))

if 'C' in part:
    # (8.194): Phi_gamma(u;tau) = (e(gamma tau) e(u/(c tau+d)); e(gamma tau))_inf / (e(u); e(tau))_inf
    def Phi(gm, u, tau, shift=False):   # shift=True: (8.194) as printed; False: as in line 1 of (8.202)
        a, b, c, d = gm
        gt = (a*tau + b) / (c*tau + d)
        return inf((e(gt) if shift else 1) * e(u / (c*tau + d)), e(gt)) / inf(e(u), e(tau))
    tau = mp.mpc('0.23', '0.81'); u = mp.mpc('0.17', '0.06')
    u1 = lambda tau_: u
    print("      (8.194) as printed: Phi_T(u) =", mp.nstr(Phi((1, 1, 0, 1), u, tau, True), 10), "; 1/(1-e(u)) =", mp.nstr(1/(1 - e(u)), 10))
    for shift in (False, True):
        for bfac in ('b r', 'b'):
            for gm in ((1, 0, 2, 1), (2, 1, 3, 2), (1, 1, 3, 4), (3, -1, 4, -1)):
                a, b, c, d = gm
                rhs = 1
                for r in range(abs(c)):
                    arc = (a*r) % abs(c)
                    rhs *= Phi((0, -1, 1, 0), arc*tau + d*mp.mpf(arc - a*r)/c + (b*r if bfac == 'b r' else b) + u, c*tau + d, shift)
                val = Phi(gm, u, tau, shift) / rhs - 1
                print(f"{'PASS' if abs(val) < 1e-15 else 'DIFF'}  (8.202) gamma={gm}, '+ {bfac}', {'printed (8.194) with shift' if shift else 'no shift'}: {mp.nstr(abs(val), 3)}")
    def mul(g1, g2):
        a, b, c, d = g1; A, B, C, D = g2
        return (a*A + b*C, a*B + b*D, c*A + d*C, c*B + d*D)
    for shift in (False, True):
        for g1, g2 in (((0, -1, 1, 0), (1, 1, 0, 1)), ((1, 0, 2, 1), (1, 1, 1, 2))):
            A, B, C, D = g2
            lhs = Phi(mul(g1, g2), u, tau, shift)
            rhs = Phi(g1, u/(C*tau + D), (A*tau + B)/(C*tau + D), shift) * Phi(g2, u, tau, shift)
            val = lhs / rhs - 1
            print(f"{'PASS' if abs(val) < 1e-15 else 'DIFF'}  (8.199) {g1}*{g2}, {'printed (8.194) with shift' if shift else 'no shift'}: {mp.nstr(abs(val), 3)};"
                  f" ratio vs 1-e(u/(c'tau+d')): {mp.nstr(abs(lhs/rhs - (1 - e(u/(C*tau + D)))), 3)}")
