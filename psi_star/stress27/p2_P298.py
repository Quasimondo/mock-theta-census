# 27, Priority 2: v230 Lemma P298 (a) at the conjugate saddle u^sigma = pi - i log(phi) (y* = -1/phi).
# Part 1: the procedure of the proof carried out EXACTLY over K = Q[y, (1+y/2)^{-1}]: with w = 1 + y/2 = beta, K is the ring of
#   Laurent polynomials Q[w, 1/w]; every coefficient is kept as (polynomial in w) / w^e. This gives rho_j as exact elements of K.
# Part 2: independently, T_j at u^sigma from the functions themselves (Phi^(-1) of the text with Li2(e^{-iu}) and the factor A),
#   Taylor coefficients by Cauchy sums on a circle (no derivative identities), the coordinate s and the Beta-integral formula of the
#   proof, eps_i from mpmath's polylog of negative order; 110 digits.
# Then: rationality (PSLQ of the numeric T_j on 1, sqrt5), agreement with the exact rho_j(-1/phi), beta_1 at y = e^{2 pi i/3},
#   (b) for alpha_1, alpha_2 and (c) exactly for j <= J.
import sys, time
from flint import fmpq_poly, fmpq, fmpz
import mpmath as mp

J = int(sys.argv[1]) if len(sys.argv) > 1 else 20
N = 2 * J + 2                       # series length in X and S

def bern(n):
    from sympy import bernoulli, Rational
    b = bernoulli(n); return fmpq(int(b.p), int(b.q))

class L:                            # P(w) / w^e
    __slots__ = ("P", "e")
    def __init__(s, P, e=0): s.P = P; s.e = e
    def __add__(s, o):
        if s.e == o.e: return L(s.P + o.P, s.e)
        if s.e > o.e: return L(s.P + o.P * fmpq_poly([0] * (s.e - o.e) + [1]), s.e)
        return L(s.P * fmpq_poly([0] * (o.e - s.e) + [1]) + o.P, o.e)
    def __neg__(s): return L(-s.P, s.e)
    def __sub__(s, o): return s + (-o)
    def __mul__(s, o):
        if isinstance(o, L): return L(s.P * o.P, s.e + o.e)
        return L(s.P * o, s.e)
    def iszero(s): return s.P == 0
    def norm(s):
        P, e = s.P, s.e
        while e > 0 and P != 0 and P[0] == 0: P = fmpq_poly(P.coeffs()[1:]); e -= 1
        return L(P, e)
    def ev(s, wv):                   # value at w = wv (mpmath number)
        c = s.P.coeffs(); v = mp.mpf(0)
        for k in reversed(c): v = v * wv + mp.mpf(int(k.p)) / int(k.q)
        return v / wv ** s.e

ZERO = L(fmpq_poly([0])); ONE = L(fmpq_poly([1]))
def C(q): return L(fmpq_poly([q]))
Y = L(fmpq_poly([-2, 2]))           # y = 2w - 2
W = L(fmpq_poly([0, 1]))
WINV = L(fmpq_poly([1]), 1)

def smul(a, b, n=None):
    n = n or N; r = [ZERO] * n
    for i, ai in enumerate(a[:n]):
        if ai.iszero(): continue
        for k in range(min(len(b), n - i)):
            if not b[k].iszero(): r[i + k] = r[i + k] + ai * b[k]
    return [x.norm() for x in r]
def srecip(a, n=None):              # a[0] = 1
    n = n or N; r = [ONE] + [ZERO] * (n - 1)
    for m in range(1, n):
        acc = ZERO
        for k in range(1, m + 1):
            if k < len(a) and not a[k].iszero(): acc = acc + a[k] * r[m - k]
        r[m] = (-acc).norm()
    return r
def ssqrt(a, n=None):               # a[0] = 1
    n = n or N; r = [ONE] + [ZERO] * (n - 1)
    for m in range(1, n):
        acc = a[m] if m < len(a) else ZERO
        for k in range(1, m): acc = acc - r[k] * r[m - k]
        r[m] = (acc * fmpq(1, 2)).norm()
    return r

def pk_polys(n):                    # p_k(y) as polynomials in y, k = 0..n
    y = fmpq_poly([0, 1]); p = [y]
    for k in range(n): p.append(y * (1 + y) * p[-1].derivative())
    return p

def exact(Jv):
    t0 = time.time()
    n = 2 * Jv + 2                  # one more than needed: u'(s) loses one order
    ys = fmpq_poly([-2, 2])         # y in terms of w
    p = pk_polys(n + 2)
    beta = W
    # c_k = p_k(y*) / (beta (k+2)!)
    from math import factorial
    c = [ONE] + [L(p[k](ys) * fmpq(1, factorial(k + 2)), 1) for k in range(1, n)]
    r = ssqrt(c, n)                 # S = X r(X)
    # Lagrange: [S^m] X = (1/m) [X^{m-1}] r^{-m}
    ri = srecip(r, n); pw = [ONE] + [ZERO] * (n - 1); Xs = [ZERO] * n
    for m in range(1, n):
        pw = smul(pw, ri, n); Xs[m] = (pw[m - 1] * fmpq(1, m)).norm()
    # powers of X(S)
    Xp = [[ONE] + [ZERO] * (n - 1)]
    for m in range(1, n): Xp.append(smul(Xp[-1], Xs, n))
    def comp(f):                    # f(X(S))
        out = [ZERO] * n
        for k in range(min(len(f), n)):
            if f[k].iszero(): continue
            for i in range(n):
                if not Xp[k][i].iszero(): out[i] = out[i] + f[k] * Xp[k][i]
        return [x.norm() for x in out]
    # y(X) = y* e^X / (1 - y*(e^X - 1)), to length n + 2 Jv
    M = n + 2 * Jv
    eX = [C(fmpq(1, factorial(k))) for k in range(M)]
    den = [ONE] + [(-Y * fmpq(1, factorial(k))).norm() for k in range(1, M)]
    yX = smul([Y * e for e in eX], srecip(den, M), M)
    # L_m = p_m(y(X)) = (d/dX)^m y(X)
    def der(f): return [(f[k] * k).norm() for k in range(1, len(f))]
    Lm = [yX]
    for m in range(1, 2 * Jv): Lm.append(der(Lm[-1]))
    # f_m(X), m odd = 2k-1: B_{2k} 2^{2k-1} p_{2k-2}(y(X)) / (2k)!
    f = {}
    for k in range(1, Jv + 1):
        co = bern(2 * k) * 2 ** (2 * k - 1) / factorial(2 * k)
        f[2 * k - 1] = [(x * co).norm() for x in Lm[2 * k - 2][:n]]
    eps = [[ONE] + [ZERO] * (n - 1)]
    for i in range(1, Jv + 1):
        acc = [ZERO] * n
        for m in range(1, i + 1):
            if m in f:
                pr = smul(f[m], eps[i - m], n)
                acc = [(a + b * m).norm() for a, b in zip(acc, pr)]
        eps.append([(x * fmpq(1, i)).norm() for x in acc])
    # A/A* = e^{X/2} (1 - y*(e^X - 1))^{-1/2}
    eh = [C(fmpq(1, 2 ** k * factorial(k))) for k in range(n)]
    AA = smul(eh, srecip(ssqrt(den[:n], n), n), n)
    dX = der(Xs) + [ZERO]
    base = smul(comp(AA), dX, n)
    rho = []
    mb = [ONE]; 
    for m in range(1, Jv + 1): mb.append((mb[-1] * (-WINV)).norm())   # (-beta)^{-m}
    dfact = [1]
    for m in range(1, Jv + 1): dfact.append(dfact[-1] * (2 * m - 1))
    G = [smul(base, comp(eps[i]), n) for i in range(Jv + 1)]
    for j in range(Jv + 1):
        acc = ZERO
        for m in range(0, j + 1):
            i = j - m; acc = acc + G[i][2 * m] * mb[m] * dfact[m]
        rho.append(acc.norm())
    print("exact procedure over Q[w, 1/w] for j <= %d: %.1f s" % (Jv, time.time() - t0), flush=True)
    return rho

# ---------- Part 2: direct numerics at u^sigma ----------
def direct(Jv, dps=110, form=1):
    mp.mp.dps = dps
    n = 2 * Jv + 2                  # one more than needed: u'(s) loses one order
    phi = (1 + mp.sqrt(5)) / 2
    us = mp.pi - 1j * mp.log(phi)
    Phi = lambda u: -(u - mp.pi) ** 2 / 4 - mp.polylog(2, mp.exp(-1j * u)) / 2 - mp.pi ** 2 / 12
    A = lambda u: mp.exp(1j * u / 2) / mp.sqrt(1 - mp.exp(1j * u))
    if form == 2:   # the form of the setting: -u^2/2 + Li2(e^{iu})/2 + l(u), principal Li2 (= the sheet with Li2 - 2 pi i log z), l = pi u; c = -3
        Phi = lambda u: -u ** 2 / 2 + mp.polylog(2, mp.exp(1j * u)) / 2 + mp.pi * u
        A = lambda u: -3 * mp.exp(1j * u / 2) / mp.sqrt(1 - mp.exp(1j * u))
    def epsv(u):                    # eps_i(u), i <= Jv, from exp(sum B_{2k} (2 tau)^{2k-1} Li_{2-2k}(z) / (2k)!)
        z = mp.exp(1j * u)
        fm = [mp.mpf(0)] * (Jv + 1)
        for k in range(1, Jv // 2 + 2):
            if 2 * k - 1 <= Jv: fm[2 * k - 1] = mp.bernoulli(2 * k) * 2 ** (2 * k - 1) * mp.polylog(2 - 2 * k, z) / mp.factorial(2 * k)
        e = [mp.mpc(1)] + [0] * Jv
        for i in range(1, Jv + 1): e[i] = sum(m * fm[m] * e[i - m] for m in range(1, i + 1)) / i
        return e
    # Taylor coefficients in x = u - u* by Cauchy sums: radius r, K points
    r = mp.mpf("0.6"); K = 384
    pts = [us + r * mp.expjpi(mp.mpf(2 * k) / K) for k in range(K)]
    vP = [Phi(u) for u in pts]; vA = [A(u) for u in pts]; vE = [epsv(u) for u in pts]
    def coeffs(vals, m):
        return [sum(vals[k] * mp.expjpi(-mp.mpf(2 * k * q) / K) for k in range(K)) / K / r ** q for q in range(m)]
    tP = coeffs(vP, n + 3); tA = coeffs(vA, n)
    tE = [coeffs([v[i] for v in vE], n) for i in range(Jv + 1)]
    beta = -2 * tP[2]               # -Phi''(u*) ; Phi(u*) - Phi(u) = -sum_{k>=2} tP[k] x^k
    print("   direct: |Phi'(u*)| = %s, beta = %s, 1 - 1/(2 phi) = %s" % (mp.nstr(abs(tP[1]), 3), mp.nstr(beta, 12), mp.nstr(1 - 1 / (2 * phi), 12)))
    # s^2/2 = Phi(u*) - Phi(u) = (beta/2) x^2 (1 + q(x)); s = sqrt(beta) x sqrt(1+q); invert
    q = [mp.mpc(1)] + [-tP[k + 2] / (beta / 2) for k in range(1, n + 1)]
    def ser_sqrt(a):
        rr = [mp.mpc(1)] + [0] * (len(a) - 1)
        for m in range(1, len(a)): rr[m] = (a[m] - sum(rr[k] * rr[m - k] for k in range(1, m))) / 2
        return rr
    def ser_mul(a, b, m): return [sum(a[i] * b[k - i] for i in range(k + 1) if i < len(a) and k - i < len(b)) for k in range(m)]
    def ser_rec(a, m):
        rr = [1 / a[0]] + [0] * (m - 1)
        for k in range(1, m): rr[k] = -sum(a[i] * rr[k - i] for i in range(1, k + 1) if i < len(a)) / a[0]
        return rr
    sb = mp.sqrt(beta); rq = ser_sqrt(q[:n])     # s = sb * x * rq(x)
    ri = ser_rec(rq, n); pw = [mp.mpc(1)] + [0] * (n - 1); xs = [0] * n    # x as series in s: [s^m] x = (1/m)[x^{m-1}] (sb rq)^{-m}
    for m in range(1, n):
        pw = ser_mul(pw, ri, n); xs[m] = pw[m - 1] / m / sb ** m
    xp = [[mp.mpc(1)] + [0] * (n - 1)]
    for m in range(1, n): xp.append(ser_mul(xp[-1], xs, n))
    comp = lambda f: [sum(f[k] * xp[k][i] for k in range(len(f))) for i in range(n)]
    du = [(i + 1) * xs[i + 1] for i in range(n - 1)] + [0]
    a_s = ser_mul(comp(tA), du, n)               # a(s) = A(u(s)) u'(s)
    h = [ser_mul(a_s, comp(tE[i]), n) for i in range(Jv + 1)]
    df = lambda m: mp.mpf(1) if m == 0 else mp.fprod(range(1, 2 * m, 2))
    bj = [sum(df(m) * h[j - m][2 * m] for m in range(j + 1)) for j in range(Jv + 1)]
    return [b / bj[0] for b in bj]

if __name__ == "__main__":
    rho = exact(J)
    mp.mp.dps = 110
    phi = (1 + mp.sqrt(5)) / 2
    wv = lambda yv: 1 + yv / 2
    print("rho_j as Laurent polynomials in w = 1 + y/2: degree range in w and denominators")
    for j in range(0, J + 1, max(1, J // 10)):
        P = rho[j].P; e = rho[j].e
        dn = max([int(c.q) for c in P.coeffs()] + [1])
        print("   j = %2d: w^-%d * (poly of degree %d), largest denominator of a coefficient %s digits" % (j, e, P.degree(), len(str(dn))))
    print("rho_j is a polynomial in 1/w = (1 + y/2)^{-1} of degree exactly 3j (no positive power of w), for all j <= %d: %s" % (
        J, all(x.e == 3 * j and x.P.degree() <= x.e and x.P[0] != 0 for j, x in enumerate(rho))))
    vphi = [x.ev(wv(phi)) for x in rho]; vcon = [x.ev(wv(-1 / phi)) for x in rho]
    print("rho_j(phi), j<=5:", [mp.nstr(v, 7) for v in vphi[:6]])
    print("rho_j(-1/phi), j<=5:", [mp.nstr(v, 7) for v in vcon[:6]])
    T = direct(J)
    err = max(abs(T[j] - vcon[j]) for j in range(J + 1))
    print("direct T_j at u^sigma against exact rho_j(-1/phi), j <= %d: max |diff| = %s" % (J, mp.nstr(err, 3)))
    print("   relative per j:", [mp.nstr(abs(T[j] - vcon[j]) / abs(vcon[j]), 2) for j in range(0, J + 1, 4)])
    # exact values in Q(sqrt5): rho_j(-1/phi) = a_j + b_j sqrt5 (w = 1 - 1/(2 phi) = (5 - sqrt5)/4)
    def q5mul(x, y): return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
    def q5inv(x): d = x[0] ** 2 - 5 * x[1] ** 2; return (x[0] / d, -x[1] / d)
    def q5ev(el, wq):
        v = (fmpq(0), fmpq(0))
        for k in reversed(el.P.coeffs()): v = q5mul(v, wq); v = (v[0] + k, v[1])
        wi = q5inv(wq)
        for _ in range(el.e): v = q5mul(v, wi)
        return v
    wcon = (fmpq(5, 4), fmpq(-1, 4)); wphi = (fmpq(5, 4), fmpq(1, 4))
    ex = [q5ev(x, wcon) for x in rho]
    for j in (1, 2, 3, 10, 20):
        if j <= J: print("   rho_%d(-1/phi) = %s + %s sqrt5" % (j, ex[j][0], ex[j][1]))
    s5 = mp.sqrt(5)
    dex = max(abs(T[j] - (mp.mpf(int(ex[j][0].p)) / int(ex[j][0].q) + mp.mpf(int(ex[j][1].p)) / int(ex[j][1].q) * s5)) / abs(T[j]) for j in range(J + 1))
    print("direct T_j against the exact element of Q(sqrt5), j <= %d: max relative diff %s; |T_j| ranges %s .. %s" % (J, mp.nstr(dex, 3), mp.nstr(min(abs(t) for t in T), 3), mp.nstr(max(abs(t) for t in T), 3)))
    print("   imaginary parts of the direct T_j: max %s" % mp.nstr(max(abs(mp.im(t)) for t in T), 3))
    # PSLQ, blind: the relation found from the direct value alone, and whether it is the exact one
    mp.mp.dps = 68; good = []
    for j in range(J + 1):
        rr = mp.pslq([mp.re(T[j]), 1, s5], maxcoeff=10 ** 20, maxsteps=10 ** 6)
        if rr and rr[0] != 0:
            a = fmpq(-rr[1], rr[0]); b = fmpq(-rr[2], rr[0])
            good.append((j, (a, b) == ex[j]))
        else: good.append((j, None))
    print("PSLQ (68 digits, coefficients <= 1e20) of the direct T_j on (1, sqrt5): exact relation recovered for j in %s; none found for j in %s; wrong relation for %s" % (
        [j for j, g in good if g], [j for j, g in good if g is None], [j for j, g in good if g is False]))
    # (c) exactly in Q(sqrt5)
    exphi = [q5ev(x, wphi) for x in rho]
    from math import factorial as fa
    okc = all(ex[j] == tuple(sum(((fmpq(-1, 4) ** k / fa(k)) * (-1) ** (j - k) * exphi[j - k][t] for k in range(j + 1)), fmpq(0)) for t in (0, 1)) for j in range(J + 1))
    print("(c) exactly in Q(sqrt5) for j <= %d: %s" % (J, okc))
    print("(b) Galois: rho_j(phi) is the conjugate of rho_j(-1/phi) for all j <= %d: %s" % (J, all(exphi[j] == (ex[j][0], -ex[j][1]) for j in range(J + 1))))
    mp.mp.dps = 110
    # beta_1 at y = e^{2 pi i/3}: [tau^1] e^{tau/8} sum rho_j tau^j = 1/8 + rho_1
    yv = mp.expjpi(mp.mpf(2) / 3); w3 = wv(yv)
    b1 = mp.mpf(1) / 8 + rho[1].ev(w3)
    print("beta_1 from rho_1 at y = e^{2 pi i/3}: %s; -(17 sqrt3/216) i = %s; diff %s" % (mp.nstr(b1, 15), mp.nstr(-17 * mp.sqrt(3) / 216 * 1j, 15), mp.nstr(abs(b1 + 17 * mp.sqrt(3) / 216 * 1j), 3)))
    b2 = mp.mpf(1) / 128 + rho[1].ev(w3) / 8 + rho[2].ev(w3)
    print("   |beta_2| = %s (text 0.138921)" % mp.nstr(abs(b2), 9))
    print("   rho_1(y) =", rho[1].P, "/ w^%d" % rho[1].e)
    # (b): alpha_1 = -sqrt5/40, alpha_2 = 69/3200
    a1 = mp.mpf(1) / 8 + vphi[1]; a2 = mp.mpf(1) / 128 + vphi[1] / 8 + vphi[2]
    print("(b) at phi: alpha_1 + sqrt5/40 = %s, alpha_2 - 69/3200 = %s" % (mp.nstr(a1 + mp.sqrt(5) / 40, 3), mp.nstr(a2 - mp.mpf(69) / 3200, 3)))
    # (c): sum rho_j(-1/phi) tau^j = e^{-tau/4} sum rho_j(phi) (-tau)^j
    T2 = direct(J, form=2)
    print("second setting (-u^2/2 + Li2(e^{iu})/2 + pi u, c = -3) against the first: max relative diff %s" % mp.nstr(max(abs(T2[j] - T[j]) / abs(T[j]) for j in range(J + 1)), 3))
    errc = max(abs(vcon[j] - sum((-mp.mpf(1) / 4) ** k / mp.factorial(k) * vphi[j - k] * (-1) ** (j - k) for k in range(j + 1))) for j in range(J + 1))
    errn = abs(vcon[1] + vphi[1])
    print("(c) without the factor e^{-tau/4} at j = 1: rho_1(-1/phi) = %s, -rho_1(phi) = %s" % (mp.nstr(vcon[1], 6), mp.nstr(-vphi[1], 6)))
