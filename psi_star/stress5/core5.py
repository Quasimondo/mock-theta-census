"""Round 5 core: direct summation of O(q) = sum q^{m(m+1)/2}/(q^2;q^2)_m with the precision set from a first pass
(log10 of the largest term over the sum), partial sums by residue class, interpolation at Chebyshev nodes on rays.
Nothing here comes from psi_star/v48."""
import math
import cmath
import mpmath as mp

I = mp.mpc(0, 1)
PI = mp.pi


def e(t):
    return mp.exp(2 * PI * I * t)


def _loss(q, modulus=None, residue=None):
    """first pass in double precision: log10(max |term| / |partial sum|) is not available in double, so return
    log10 of the largest term and the number of terms; the caller adds the loss measured at low precision."""
    qc = complex(q)
    lt, mx, m = 0.0, 0.0, 0
    lq = cmath.log(qc)
    while True:
        m += 1
        # log|t_m| = log|t_{m-1}| + m log|q| - log|1 - q^{2m}|
        q2m = cmath.exp(2 * m * lq)
        lt += m * lq.real - math.log(abs(1 - q2m))
        mx = max(mx, lt)
        if m > 20 and lt < mx - 60 * math.log(10) and lt < -60 * math.log(10):
            return mx / math.log(10), m
        if m > 10 ** 6:
            raise RuntimeError("too many terms")


def O_direct(q, digits=40, modulus=None, residue=None, extra=15):
    """O(q) (or the partial sum over m = residue mod modulus) to about `digits` correct digits.
    Precision = digits + log10(largest term) - log10|sum| + extra, the last measured in a second pass."""
    big, _ = _loss(q)
    # pass 1 at modest precision to measure |sum|
    def run(dps):
        with mp.workdps(dps):
            qq = mp.mpc(q) if not isinstance(q, mp.mpc) else q
            tot, t, m, mx = mp.mpf(0), mp.mpf(1), 0, mp.mpf(1)
            q2 = qq * qq
            qm, q2m = mp.mpf(1), mp.mpf(1)
            if modulus is None or residue == 0:
                tot = mp.mpf(1)
            while True:
                m += 1
                qm *= qq
                q2m *= q2
                t = t * qm / (1 - q2m)
                a = abs(t)
                if a > mx:
                    mx = a
                if modulus is None or m % modulus == residue:
                    tot += t
                if m > 20 and a < mx * mp.mpf(10) ** (-(dps + 5)):
                    return tot, mx
    # iterate: the loss measured at a precision that is too low is itself too low (the sum is then noise)
    dps = int(max(big, 0)) + 30
    while True:
        s_, mx = run(dps)
        loss = float(mp.log10(mx / abs(s_))) if s_ != 0 else dps
        need = int(digits + max(loss, 0) + extra)
        if need <= dps:
            with mp.workdps(int(digits + max(loss, 0) + 5)):
                return +s_, loss
        dps = need + 10


def growth(F, ths, ts):
    """fit log|F(t e^{i th})| = B/t + a log t + c + d t over the given t (len 4 or more, least squares)"""
    out = []
    for th in ths:
        rows, rhs = [], []
        for t in ts:
            w = mp.mpf(t) * mp.exp(I * mp.mpf(th))
            v = F(w)
            rows.append([1 / mp.mpf(t), mp.log(t), 1, mp.mpf(t)])
            rhs.append(mp.log(abs(v)))
        with mp.workdps(60):
            A = mp.matrix(rows)
            b = mp.matrix(rhs)
            sol = mp.lu_solve(A.T * A, A.T * b) if len(ts) > 4 else mp.lu_solve(A, b)
        out.append((th, sol[0], sol[1]))
    return out


def fit_series(fun, ea, eb, D, dps):
    with mp.workdps(dps):
        ea, eb = mp.mpf(ea), mp.mpf(eb)
        nodes = [(ea + eb) / 2 + (eb - ea) / 2 * mp.cos(PI * (2 * j + 1) / (2 * (D + 1))) for j in range(D + 1)]
        A = mp.matrix(D + 1, D + 1)
        rhs = mp.matrix(D + 1, 1)
        for i, x in enumerate(nodes):
            t = x / eb
            for j in range(D + 1):
                A[i, j] = t ** j
            rhs[i] = fun(x)
        sol = mp.lu_solve(A, rhs)
        return [sol[j] / eb ** j for j in range(D + 1)]


def rayfit(F, Phi, th, t1, t2, D, dps, shift=0):
    """coefficients c_j of F(w) e^{-Phi/w} w^{-shift} = sum c_j w^j, fitted on w = t e^{i th}, t in [1/t1, 1/t2].
    Phi is a callable (evaluated at the working precision)."""
    with mp.workdps(dps):
        P = Phi()
        u = mp.exp(I * mp.mpf(th))
        def f(t):
            w = t * u
            return F(w) * mp.exp(-P / w) / w ** shift
        cc = fit_series(f, mp.mpf(1) / t1, mp.mpf(1) / t2, D, dps)
        return [cc[j] / u ** j for j in range(D + 1)]


def classes(N):
    return [p for p in range(1, N) if math.gcd(p, N) == 1 and 2 * p < N] if N > 2 else [1] if N == 2 else [0]


def predicted(N):
    """v48's exponents at a root of order N"""
    Cl = mp.clsin(2, PI / 3)
    if N % 2:
        return [PI ** 2 / (20 * N * N)]
    return [2 * I * Cl / (N * N), -2 * I * Cl / (N * N)]
