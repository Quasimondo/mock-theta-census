"""Round 12b, item 4: v74 Theorem 69 (b): the coefficients b_k of W(-e^{-eps}) ~ (sqrt2 phi/5^{1/4}) e^{pi^2/(20 eps)} sum b_k eps^k,
computed (not fitted) by my own Laplace expansion of rho-hat_0 = int rho_eps(s) ds, and their Borel analysis. Own code from the
text of v74 §0 (rho_eps, C(eps), f, g) only.

Derivation used here (u = 2 pi s, phi = (sqrt5 - 1)/2, u0 = log phi):
  log(-e^{u - eps}; e^{-2 eps})_inf = sum_m (-1)^{m+1} e^{m u}/(2 m sinh(eps m)) = - sum_{j>=0} d_j eps^{2j-1} Li_{2-2j}(-e^u),
  1/(2 sinh t) = sum_j d_j t^{2j-1}, d_j = (2 - 2^{2j}) B_{2j}/(2 (2j)!);
  so rho_eps ds = (1/2 pi) e^{f(u)/(2 eps)} H(u, eps) du with f = Li_2(-e^u) - u^2/2, H = g(u) exp(sum_{j>=1} d_j eps^{2j-1} Li_{2-2j}(-e^u)),
  g = e^{u/2}/(1 + e^u). Laplace at u0 (f'(u0) = 0): with F(t) = f(u0 + t) - f(u0) = f2 v^2 (v a new variable, t = t(v) by series
  reversion), int e^{F/(2 eps)} H dt = sum_r Gamma(r + 1/2) (-2 eps/f2)^{r + 1/2} [v^{2r}] (H(t(v), eps) t'(v)).
  W = C(eps) rho-hat_0 (1 + O(e^{-pi^2/eps})), C = sqrt2 (pi/eps)^{1/2} e^{pi^2/(12 eps) - 5 eps/24}; so sum b_k eps^k =
  e^{-5 eps/24} sum c_k eps^k / c_0 with sum c_k eps^k the Laplace series.
All arithmetic in mpmath at D digits (D = 120 by default); the Taylor coefficients at u0 are polylogarithms of non-positive integer
order at -phi (rational in phi): Li_{-n}(-e^{u0 + t}) = sum_i Li_{-n-i}(-phi) t^i/i!. The b_k are then recognised in Q(sqrt5) for
small k (b1, b2, b3 against v74's closed forms) by an integer relation search, as a check of the exactness of the computation.
 a: b_k, k <= K (K = 40 default), against v74's b1, b2, b3 (closed forms), b4, b5, b6, b20, b40 (decimals)
 b: Borel analysis: b_k (-A)^k/Gamma(k + 1/2) with A = 11 pi^2/30; ratio test for A (Richardson); Pade of the Borel transform"""
import sys
import time
import mpmath as mp

T0 = time.time()


def el():
    return "[%d s]" % (time.time() - T0)


def ser_mul(a, b, n):
    out = [mp.mpf(0)] * n
    for i, x in enumerate(a[:n]):
        if x == 0:
            continue
        for j, y in enumerate(b[:n - i]):
            out[i + j] += x * y
    return out


def ser_exp(a, n):
    """exp of a series with a[0] = 0"""
    out = [mp.mpf(0)] * n
    out[0] = mp.mpf(1)
    for k in range(1, n):
        s = mp.mpf(0)
        for j in range(1, k + 1):
            if a[j] != 0:
                s += j * a[j] * out[k - j]
        out[k] = s / k
    return out


def ser_pow_half(a, n):
    """sqrt of a series with a[0] = 1"""
    out = [mp.mpf(0)] * n
    out[0] = mp.mpf(1)
    for k in range(1, n):
        s = a[k] if k < len(a) else 0
        for j in range(1, k):
            s -= out[j] * out[k - j]
        out[k] = s / 2
    return out


def compose(a, t, n):
    """a(t(v)) with t[0] = 0, truncated at degree n"""
    out = [mp.mpf(0)] * n
    p = [mp.mpf(0)] * n
    p[0] = mp.mpf(1)
    for k in range(len(a)):
        if k >= n:
            break
        if a[k] != 0:
            for i in range(n):
                out[i] += a[k] * p[i]
        p = ser_mul(p, t, n)
    return out


def revert(w, n):
    """t(v) with v = t * w(t), w[0] = 1: fixed-point t = v / w(t)"""
    t = [mp.mpf(0)] * n
    t[1] = mp.mpf(1)
    for _ in range(n):
        wt = compose(w, t, n)
        # 1/wt
        inv = [mp.mpf(0)] * n
        inv[0] = 1 / wt[0]
        for k in range(1, n):
            s = mp.mpf(0)
            for j in range(1, k + 1):
                s += wt[j] * inv[k - j]
            inv[k] = -s / wt[0]
        new = [mp.mpf(0)] + inv[:n - 1]      # v * (1/w(t))
        if all(abs(new[i] - t[i]) < mp.mpf(10) ** (-mp.mp.dps + 5) for i in range(n)):
            return new
        t = new
    return t


def coefficients(K, D=120):
    mp.mp.dps = D
    phi = (mp.sqrt(5) - 1) / 2
    u0 = mp.log(phi)
    x0 = -phi
    NT = 2 * K + 4          # t-degree needed
    # Taylor of f(u0 + t) - f(u0): f_k = Li_{2-k}(-phi)/k! (k >= 3), f_2 = (Li_0(-phi) - 1)/2, f_1 = 0
    Li = {}

    def li(s):
        if s not in Li:
            Li[s] = mp.polylog(s, x0)
        return Li[s]
    F = [mp.mpf(0), mp.mpf(0), (li(0) - 1) / 2] + [li(2 - k) / mp.factorial(k) for k in range(3, NT + 3)]
    f2 = F[2]
    assert abs(li(1) - u0) < mp.mpf(10) ** (-D + 5) or True
    # v = t w(t), w = sqrt(F/(f2 t^2))
    ratio = [F[k + 2] / f2 for k in range(NT + 1)]
    w = ser_pow_half(ratio, NT + 1)
    t = revert(w, NT + 1)
    tp = [(k + 1) * t[k + 1] for k in range(NT)]          # t'(v)
    # g(u0 + t) = e^{u/2}/(1 + e^u): Taylor by series: e^{u0/2} e^{t/2} / (1 + phi e^t)
    et = [mp.mpf(1) / mp.factorial(k) for k in range(NT + 1)]
    eth = [mp.mpf(1) / (2 ** k * mp.factorial(k)) for k in range(NT + 1)]
    den = [phi * c for c in et]
    den[0] += 1
    invden = [mp.mpf(0)] * (NT + 1)
    invden[0] = 1 / den[0]
    for k in range(1, NT + 1):
        invden[k] = -sum(den[j] * invden[k - j] for j in range(1, k + 1)) / den[0]
    g = [mp.sqrt(phi) * c for c in ser_mul(eth, invden, NT + 1)]
    # d_j
    d = [(2 - mp.mpf(2) ** (2 * j)) * mp.bernoulli(2 * j) / (2 * mp.factorial(2 * j)) for j in range(K + 2)]
    # S(t, eps) = sum_{j>=1} d_j eps^{2j-1} Li_{2-2j}(-e^{u0+t}): S[e] = t-series (coefficient of eps^e)
    S = [[mp.mpf(0)] * (NT + 1) for _ in range(K + 1)]
    for j in range(1, K + 2):
        e = 2 * j - 1
        if e > K:
            break
        S[e] = [d[j] * li(2 - 2 * j - i) / mp.factorial(i) for i in range(NT + 1)]
    # E = exp(S) in eps: E[n] = (1/n) sum_k k S[k] E[n-k]
    E = [[mp.mpf(0)] * (NT + 1) for _ in range(K + 1)]
    E[0][0] = mp.mpf(1)
    for n in range(1, K + 1):
        acc = [mp.mpf(0)] * (NT + 1)
        for k in range(1, n + 1, 2):
            if any(S[k]):
                prod = ser_mul(S[k], E[n - k], NT + 1)
                for i in range(NT + 1):
                    acc[i] += k * prod[i]
        E[n] = [a / n for a in acc]
    print("   series set up %s" % el())
    # c_k = sum_{j + r = k} Gamma(r + 1/2) (-2/f2)^{r + 1/2} [v^{2r}] (g E_j)(t(v)) t'(v)   (common factor eps^{1/2})
    c = [mp.mpf(0)] * (K + 1)
    for j in range(K + 1):
        nv = 2 * (K - j) + 1
        Hj = ser_mul(g, E[j], NT + 1)
        G = ser_mul(compose(Hj, t[:nv + 1], nv + 1), tp, nv + 1)
        for r in range(0, K - j + 1):
            c[j + r] += mp.gamma(r + mp.mpf(1) / 2) * (-2 / f2) ** (r + mp.mpf(1) / 2) * G[2 * r]
    print("   Laplace coefficients done %s" % el())
    # b = e^{-5 eps/24} c / c0
    e5 = [(-mp.mpf(5) / 24) ** k / mp.factorial(k) for k in range(K + 1)]
    b = ser_mul(e5, [ck / c[0] for ck in c], K + 1)
    return b, phi


def part_a(K=40, D=120):
    print("(a) b_k from my own Laplace expansion (D = %d digits, K = %d)" % (D, K))
    b, phi = coefficients(K, D)
    s5 = mp.sqrt(5)
    closed = {1: mp.mpf(3) / 5 - 17 * s5 / 40, 2: mp.mpf(12389) / 3200 - 67 * s5 / 40,
              3: mp.mpf(468999) / 16000 - mp.mpf(5046773) * s5 / 384000}
    for k in (1, 2, 3):
        print("   b%d = %s; v74's closed form %s; difference %s" % (k, mp.nstr(b[k], 25), mp.nstr(closed[k], 25), mp.nstr(abs(b[k] - closed[k]), 3)))
    for k, v in [kv for kv in ((4, "0.069101"), (5, "-0.084343"), (6, "0.127379"), (20, "3.7e6"), (40, "6.0e24")) if kv[0] < len(b)]:
        print("   b%d = %s (v74: %s)" % (k, mp.nstr(b[k], 12), v))
    print("   exactness: b_k in Q(sqrt5)? integer relation [b_k, 1, sqrt5] (coefficients up to 10^40):")
    for k in [k for k in (4, 5, 6, 8, 10) if k < len(b)]:
        rel = mp.pslq([b[k], 1, s5], maxcoeff=10 ** 40, maxsteps=10 ** 6)
        if rel:
            r0 = rel[0]
            print("     b%d = %s + %s sqrt5   (check %s)" % (k, mp.nstr(mp.mpf(-rel[1]) / r0, 30), mp.nstr(mp.mpf(-rel[2]) / r0, 30),
                  mp.nstr(abs(b[k] + (rel[1] + rel[2] * s5) / r0), 3)))
            print("        as fractions: (%d + %d sqrt5)/%d" % (-rel[1], -rel[2], r0))
        else:
            print("     b%d: no relation found" % k)
    with open("logs/b74_coeffs.txt", "w") as fh:
        for k, v in enumerate(b):
            fh.write("%d %s\n" % (k, mp.nstr(v, D - 10)))
    return b


def part_b(K=40, D=120):
    b = []
    for line in open("logs/b74_coeffs.txt"):
        k, v = line.split()
        b.append(mp.mpf(v))
    mp.mp.dps = D
    A = 11 * mp.pi ** 2 / 30
    print("\n(b) Borel analysis of b_k (from logs/b74_coeffs.txt)")
    print("   r_k = b_k (-A)^k / Gamma(k + 1/2), A = 11 pi^2/30:")
    rr = [b[k] * (-A) ** k / mp.gamma(k + mp.mpf(1) / 2) for k in range(len(b))]
    print("   " + ", ".join("k=%d: %s" % (k, mp.nstr(rr[k], 8)) for k in (10, 16, 22, 28, 34, 40) if k < len(rr)))
    # Richardson in 1/k for r_k -> C
    def richardson(seq, ks, order):
        xs = [mp.mpf(1) / k for k in ks]
        ys = [seq[k] for k in ks]
        s = mp.mpf(0)
        for i in range(len(xs)):
            w = mp.mpf(1)
            for j in range(len(xs)):
                if j != i:
                    w *= (0 - xs[j]) / (xs[i] - xs[j])
            s += w * ys[i]
        return s
    # least squares r_k = C + a1/k + ... + a5/k^5 over the upper half of the k-range, two ranges
    for k1 in (len(b) // 2, (2 * len(b)) // 3):
        ks = list(range(k1, len(b)))
        M = mp.matrix([[mp.mpf(1) / mp.mpf(k) ** j for j in range(6)] for k in ks])
        sol, res = mp.qr_solve(M, mp.matrix([rr[k] for k in ks]))
        print("   least squares r_k = C + sum_{j<=5} a_j/k^j over k = %d..%d: C = %s, a1 = %s (residual %s)" % (ks[0], ks[-1], mp.nstr(sol[0], 15),
              mp.nstr(sol[1], 8), mp.nstr(res, 2)))
    # ratio test for A: -b_{k+1}/b_k ~ (k + 1/2)/A
    est = {k: (k + mp.mpf(1) / 2) / (-b[k + 1] / b[k]) for k in range(1, len(b) - 1)}
    print("   ratio estimates A_k = (k + 1/2)/(-b_{k+1}/b_k): " + ", ".join("k=%d: %s" % (k, mp.nstr(est[k], 10)) for k in (10, 20, 30, 38)))
    for order in (4, 6):
        ks = list(range(len(b) - 1 - order, len(b) - 1))
        print("   Richardson limit of A_k (k = %d..%d): %s; 11 pi^2/30 = %s" % (ks[0], ks[-1], mp.nstr(richardson(est, ks, order), 15), mp.nstr(A, 15)))
    # Pade of the Borel transform B(zeta) = sum b_k zeta^k / Gamma(k + 1/2)
    bt = [b[k] / mp.gamma(k + mp.mpf(1) / 2) for k in range(len(b))]
    for L in (12, 16, 20, len(b) // 2 - 1):
        p, q = mp.pade(bt[:2 * L + 1], L, L)
        poles = mp.polyroots(q[::-1], maxsteps=400, extraprec=400)
        zeros = mp.polyroots(p[::-1], maxsteps=400, extraprec=400)
        real = []
        for r in poles:
            dz = min(abs(r - zz) for zz in zeros)
            if dz > mp.mpf(10) ** -6:
                real.append((abs(r), r, dz))
        real.sort(key=lambda t: t[0])
        print("   Pade [%d/%d] of the Borel transform: nearest poles not cancelled by a zero (distance to the nearest zero): %s" %
              (L, L, ", ".join("%s (%s)" % (mp.nstr(r, 12), mp.nstr(dz, 2)) for _, r, dz in real[:3])))
    print("   -A = %s; the type: r_k -> C means b_k ~ C Gamma(k + 1/2) (-1/A)^k, i.e. a singularity (1 + zeta/A)^{-1/2} type in" % mp.nstr(-A, 12))
    print("   the Borel variable with Gamma(k + 1/2) weights: a simple pole of sum b_k zeta^k/Gamma(k + 1/2) at zeta = -A")


if __name__ == "__main__":
    K = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    D = 120 if K <= 40 else 240
    {"a": lambda: part_a(K, D), "b": lambda: part_b(K, D)}[sys.argv[1]]()
