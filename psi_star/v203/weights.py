"""
addendum v203: the weights psi_r of v202 in closed form, and Observation M80 of v202 (they are the weights of the formal Bailey transform).

 1  Lemma P223: psi~_r(x) = sum_t (-1)^t Q^(t^2) (-Q;Q)_(r-1-2t) [r-1-t; t]_(Q^2) x^(-(r-1-2t)), against the recurrence of v202, r <= RMAX
 2  the step of its proof: [n;t] = [n-1;t] + B^(-t) ([n-1;t-1] - (1 - B^(n-t+1)) [n;t-1]) for Gaussian binomials in base B, n <= 9
 3  Corollary 66: sum_t (-1)^t Q^(t^2) (-Q;Q)_(r-1-2t) [r-1-t; t]_(Q^2) = gamma~_r, r <= RMAX
 4  Lemma P224 (i): the images of W_(j,j'), W_(j,j'+1), W_(j+1,j') satisfy the relation of the weights (symbolic in x, q, u = q^j, v = q^j')
 5  Lemma P224 (ii): T[Z_q W_(j,j')] = (1/x + q x) T[W_(j,j')] (symbolic)
 6  the same two statements with the products written out, j, j' <= 3
 7  Corollary 65: T psi_r = x^(1-r) (1 - q^r x^(2r))/(1 - q x^2), r <= 8, with T computed on the basis W_(J,0)
 8  Observation M81: the homogeneous solutions of the lattice relation as constant terms with a theta function

usage: python3 weights.py [RMAX]     (default 12)
"""
import sys, time
import sympy as sp
T0 = time.time(); OK = True
RMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12
def report(name, ok):
    global OK
    OK = OK and bool(ok)
    print("%-4s %s" % ("ok" if ok else "FAIL", name)); sys.stdout.flush()
Q, q, x, u, v, B = sp.symbols('Q q x u v B')
def poch(a, n, base):
    r = sp.Integer(1)
    for i in range(n): r *= (1 - a * base**i)
    return r
def gauss(n, t, base):
    if t < 0 or t > n: return sp.Integer(0)
    return sp.cancel(poch(base**(n - t + 1), t, base) / poch(base, t, base))
# ---------------------------------------------------------------- 1
PS = [sp.Integer(0), sp.Integer(1)]
for r in range(1, RMAX):
    p = PS[r]
    PS.append(sp.expand(sp.cancel((x / Q + 1 / x) * p - (x / Q - Q / x) * p.subs(x, x / Q) - PS[r - 1] / Q)))
def closed(r):
    return sum((-1)**t * Q**(t * t) * poch(-Q, r - 1 - 2 * t, Q) * gauss(r - 1 - t, t, Q**2) * x**(-(r - 1 - 2 * t)) for t in range(0, (r - 1) // 2 + 1))
report("1  Lemma P223: the closed form of psi~_r against the recurrence of v202, 1 <= r <= %d" % RMAX,
       all(sp.expand(sp.cancel(closed(r) - PS[r])) == 0 for r in range(1, RMAX + 1)))
ok = True
for n in range(1, 10):
    for t in range(1, n + 1):
        ok = ok and sp.cancel(gauss(n, t, B) - gauss(n - 1, t, B) - B**(-t) * (gauss(n - 1, t - 1, B) - (1 - B**(n - t + 1)) * gauss(n, t - 1, B))) == 0
report("2  [n;t] = [n-1;t] + B^(-t) ([n-1;t-1] - (1 - B^(n-t+1)) [n;t-1]), 1 <= t <= n <= 9", ok)
gt = lambda n: sum(Q**sp.Rational(b * (2 * n - 1 - b), 2) for b in range(n))
report("3  Corollary 66: psi~_r(1) in closed form equals gamma~_r, 1 <= r <= %d" % RMAX,
       all(sp.expand(sp.cancel(closed(r).subs(x, 1) - gt(r))) == 0 for r in range(1, RMAX + 1)))
# ---------------------------------------------------------------- 4, 5: with the common factor c_J x^(-J-1) (x q^(1-j))_(2j) (-x q^(1-j'))_(2j') taken out; u = q^j, v = q^j', q^J = uv
cratio = q * u * v / (1 + q * u * v)                                   # c_(J+1)/c_J
im_j_jp1 = cratio * (1 + x / v) * (1 + x * q * v)                     # image of W_(j,j'+1) / (c_J x^(-J-1) A B)
im_jp1_j = cratio * (1 - x / u) * (1 - x * q * u)                     # image of W_(j+1,j')
im_j_j = x                                                            # image of W_(j,j')
report("4  Lemma P224 (i): T W_(j,j'+1) - T W_(j+1,j') = (q^(j+1) + q^(j'+1)) T W_(j,j'), symbolically",
       sp.cancel(im_j_jp1 - im_jp1_j - (q * u + q * v) * im_j_j) == 0)
# Z_q W_(j,j') = (1 + q^(-J-1)) X_1 + q^(-J) (v - u) W_(j,j'),  X_1 = (v W_(j+1,j') + u W_(j,j'+1))/(u + v)
lhs = (1 + 1 / (q * u * v)) * (v * im_jp1_j + u * im_j_jp1) / (u + v) + (v - u) / (u * v) * im_j_j
report("5  Lemma P224 (ii): T[Z_q W_(j,j')] = (1/x + q x) T W_(j,j'), symbolically", sp.cancel(lhs - (1 + q * x * x)) == 0)
# ---------------------------------------------------------------- 6: written out
def W(j, jp): return x**(-(j + jp)) * poch(x * q, j, q) * poch(-x * q, jp, q)
def Im(j, jp):
    J = j + jp
    return q**sp.Rational(J * (J + 1), 2) / poch(-q, J, q) * x**(-J) * poch(x * q**(1 - j), 2 * j, q) * poch(-x * q**(1 - jp), 2 * jp, q)
def Zq(f): return (q * x + 1 / x) * f - (q * x - 1 / (q * x)) * f.subs(x, q * x)
ok = True
for j in range(0, 4):
    for jp in range(0, 4):
        J = j + jp
        ok = ok and sp.cancel(W(j, jp + 1) - W(j + 1, jp) - (q**(j + 1) + q**(jp + 1)) * W(j, jp)) == 0
        ok = ok and sp.cancel(Im(j, jp + 1) - Im(j + 1, jp) - (q**(j + 1) + q**(jp + 1)) * Im(j, jp)) == 0
        X1 = (q**jp * W(j + 1, jp) + q**j * W(j, jp + 1)) / (q**j + q**jp)
        ok = ok and sp.cancel(Zq(W(j, jp)) - (1 + q**(-J - 1)) * X1 - q**(-J) * (q**jp - q**j) * W(j, jp)) == 0
        X1i = (q**jp * Im(j + 1, jp) + q**j * Im(j, jp + 1)) / (q**j + q**jp)
        ok = ok and sp.cancel((1 + q**(-J - 1)) * X1i + q**(-J) * (q**jp - q**j) * Im(j, jp) - (1 / x + q * x) * Im(j, jp)) == 0
report("6  the relation of the weights, its image, the form of Z_q W_(j,j') and the intertwining, written out for j, j' <= 3", ok)
# ---------------------------------------------------------------- 7
def Tmap(f, R):                                                        # f a Laurent polynomial in 1/x with exponents in [1-R, 0]; expand in W_(J,0), J < R
    f = sp.expand(f); out = 0
    for J in range(R - 1, -1, -1):
        c = sp.cancel(f.coeff(x, -J))                                  # W_(J,0) = x^(-J) (xq)_J = x^(-J) + higher powers
        if c != 0:
            out += c * Im(J, 0); f = sp.expand(f - c * W(J, 0))
    assert sp.expand(f) == 0
    return out
ok = True
for r in range(1, 9):
    psi_r = sp.expand(PS[r].subs(Q, 1 / q))
    D = sum(x**(1 - r) * (q * x * x)**t for t in range(r))
    ok = ok and sp.cancel(Tmap(psi_r, r) - D) == 0
report("7  Corollary 65: T psi_r = x^(1-r) (1 - q^r x^(2r))/(1 - q x^2), 1 <= r <= 8", ok)
# ---------------------------------------------------------------- 8: Observation M81 (series in s = Q^(1/2), below s^LEN)
LEN = 120
def gbin(n, k):                                                        # Gaussian binomial in Q as {Q-exponent: coefficient}
    p = sp.Poly(sp.expand(gauss(n, k, Q)), Q)
    return {int(m[0]): int(c) for m, c in p.terms()}
def tau(N):
    if N % 3 == 2: return None
    return (-1 if (N // 3) % 2 else 1, N * (N + 2) // 3)
def theta(N):                                                          # CT[Theta E z^N] (Lemma P123 of v148), {s-exponent: coefficient}
    N = abs(N); r = {}
    for K, sg in ((N, 1), (N - 2, -1)):
        t = tau(K)
        if t: r[t[1]] = r.get(t[1], 0) + sg * t[0]
    return r
def hom(kap):                                                          # Q^(kappa/2) CT[Theta E H_kappa sum_n s^(n^2) z^n]
    out = [0] * LEN
    for n in range(-12, 13):
        for mm in range(kap + 1):
            for te, tv in theta(n + kap - 2 * mm).items():
                for be, bv in gbin(kap, mm).items():
                    e = kap + n * n + te + 2 * be
                    if e < LEN: out[e] += tv * bv
    assert all(c == 0 for c in out[1::2])
    return out[0::2]
Hh = [hom(k) for k in range(0, 9)]
def mulpoly(a, d):                                                     # a times sum_e d[e] Q^e
    out = [0] * len(a)
    for e, c in d.items():
        for i, y in enumerate(a):
            if y and i + e < len(a): out[i + e] += c * y
    return out
report("8  Observation M81: h_kappa = Q^(kappa/2) CT[Theta E H_kappa sum_n s^(n^2) z^n] satisfies h_(kappa+2) = (Q^2 + Q^(kappa+2)) h_kappa, kappa <= 6, below Q^%d; h_0 = 2 + 2Q - 2Q^2 - ..., h_1 = 4Q - 4Q^5 - ..." % (LEN // 2),
       all(Hh[k + 2] == mulpoly(Hh[k], {2: 1, k + 2: 1}) if k > 0 else Hh[2] == mulpoly(Hh[0], {2: 2}) for k in range(0, 7)) and Hh[0][:3] == [2, 2, -2] and Hh[1][:6] == [0, 4, 0, 0, 0, -4])
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", OK)
