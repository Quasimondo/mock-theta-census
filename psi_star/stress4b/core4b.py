"""Round 4b core: exact integer power series (lists of Python ints, truncated at N) and the multiple-precision helpers
of round 4 (direct summation of Nahm-type sums, polynomial interpolation at Chebyshev nodes)."""
import mpmath as mp

I = mp.mpc(0, 1)
PI = mp.pi


# ------------------------------------------------------------------ exact series, truncated at N
def mul(a, b, N):
    out = [0] * N
    for i, x in enumerate(a[:N]):
        if x:
            bi = b[:N - i]
            for j, y in enumerate(bi):
                if y:
                    out[i + j] += x * y
    return out


def times_fac(v, e, sg, N):
    """v * (1 + sg q^e), in place on a copy"""
    w = list(v)
    for i in range(N - 1, e - 1, -1):
        w[i] += sg * w[i - e]
    return w


def div_fac(v, e, sg, N):
    """v / (1 + sg q^e)"""
    w = list(v)
    for i in range(e, N):
        w[i] -= sg * w[i - e]
    return w


def one(N):
    return [1] + [0] * (N - 1)


def shift_add(out, v, e, c=1):
    N = len(out)
    if e < N:
        for i in range(N - e):
            if v[i]:
                out[i + e] += c * v[i]


def nahm(N, expo, dens, sign=lambda m: 1):
    """sum_m sign(m) q^{expo(m)} / prod_{j<m-th step} (dens(j)) with dens(m) = list of (e, sg): the m-th step divides by
    prod (1 + sg q^e)."""
    out = [0] * N
    v = one(N)
    m = 0
    while expo(m) < N:
        shift_add(out, v, expo(m), sign(m))
        m += 1
        for e, sg in dens(m):
            v = div_fac(v, e, sg, N)
    return out


def O_ser(N):
    """O(q) = sum q^{m(m+1)/2}/(q^2;q^2)_m"""
    return nahm(N, lambda m: m * (m + 1) // 2, lambda m: [(2 * m, -1)])


def v1_ser(N):
    """v1(q) = sum q^{m(m+1)/2}/(-q^2;q^2)_m"""
    return nahm(N, lambda m: m * (m + 1) // 2, lambda m: [(2 * m, 1)])


def P_ser(N):
    """P(q) = sum_{m>=1} (-1)^{m-1} q^{2m^2}/(-q;q^2)_{2m}"""
    out = [0] * N
    v = one(N)          # 1/(-q;q^2)_{2m}
    m = 0
    while 2 * m * m < N:
        if m >= 1:
            shift_add(out, v, 2 * m * m, (-1) ** (m - 1))
        # next: divide by (1 + q^{4m+1})(1 + q^{4m+3})
        v = div_fac(div_fac(v, 4 * m + 1, 1, N), 4 * m + 3, 1, N)
        m += 1
    return out


def theta4_ser(N):
    out = [0] * N
    n = 0
    while n * n < N:
        out[n * n] += 1 if n == 0 else 2 * (-1) ** n
        n += 1
    return out


def neg(v):
    """f(q) -> f(-q)"""
    return [x if i % 2 == 0 else -x for i, x in enumerate(v)]


# ------------------------------------------------------------------ multiple precision
def G(s, q, tol_digits):
    """G(s; q) = sum s^m q^{m(m+1)/2}/(q^2;q^2)_m (O = G(1; q)), to 10^-tol_digits below the largest term."""
    tot, t, m, mx = mp.mpf(0), mp.mpf(1), 0, mp.mpf(0)
    q2 = q * q
    qm, q2m = mp.mpf(1), mp.mpf(1)
    while True:
        tot += t
        a = abs(t)
        if a > mx:
            mx = a
        m += 1
        qm *= q
        q2m *= q2
        t = t * s * qm / (1 - q2m)
        if m > 10 and abs(t) < mx * mp.mpf(10) ** (-tol_digits):
            return tot


def v1(q, tol_digits):
    tot, t, m, mx = mp.mpf(0), mp.mpf(1), 0, mp.mpf(0)
    q2 = q * q
    qm, q2m = mp.mpf(1), mp.mpf(1)
    while True:
        tot += t
        a = abs(t)
        if a > mx:
            mx = a
        m += 1
        qm *= q
        q2m *= q2
        t = t * qm / (1 + q2m)
        if m > 10 and abs(t) < mx * mp.mpf(10) ** (-tol_digits):
            return tot


def theta4(q, tol_digits):
    tot, n = mp.mpf(1), 1
    while True:
        t = 2 * (-1) ** n * q ** (n * n)
        tot += t
        if n > 3 and abs(t) < mp.mpf(10) ** (-tol_digits):
            return tot
        n += 1


def fit_series(fun, ea, eb, D, dps):
    """fun at D+1 Chebyshev nodes in [ea, eb] (real), interpolating polynomial; returns its monomial coefficients."""
    with mp.workdps(dps):
        ea, eb = mp.mpf(ea), mp.mpf(eb)
        nodes = [(ea + eb) / 2 + (eb - ea) / 2 * mp.cos(PI * (2 * j + 1) / (2 * (D + 1))) for j in range(D + 1)]
        A = mp.matrix(D + 1, D + 1)
        rhs = mp.matrix(D + 1, 1)
        for i, e in enumerate(nodes):
            t = e / eb
            for j in range(D + 1):
                A[i, j] = t ** j
            rhs[i] = fun(e)
        sol = mp.lu_solve(A, rhs)
        return [sol[j] / eb ** j for j in range(D + 1)]


def rayfit(F, zeta, Phi, th, t1, t2, D, dps, pref=None):
    """F(zeta e^{-w}) e^{-Phi/w} / pref(w) on the ray w = t e^{i th}, t in [1/t1, 1/t2]: coefficients in w."""
    with mp.workdps(dps):
        zeta = zeta() if callable(zeta) else mp.mpc(zeta)
        Phi = Phi() if callable(Phi) else Phi
        u = mp.exp(I * mp.mpf(th))
        def f(t):
            w = t * u
            val = F(zeta * mp.exp(-w)) * mp.exp(-Phi / w)
            return val / pref(w) if pref else val
        cc = fit_series(f, mp.mpf(1) / t1, mp.mpf(1) / t2, D, dps)
        return [cc[j] / u ** j for j in range(D + 1)]
