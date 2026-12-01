"""Round 9, exact Laurent series with integer (or Fraction) coefficients, truncated at a fixed absolute exponent LIM.

A series is a dict {exponent: coefficient}. Every series that enters a product as the second factor is a power series
(valuation >= 0), computed to order LIM - (smallest exponent of the first factor), so all results are exact below LIM.
Own code; the definitions are typed in from addendum-v76 (nu_i, Upsilon_i, beta, N_I, Theta^(I), theta_k, eps, eps')."""
from fractions import Fraction as Fr

EPS = (1, 1, -1, -1)
EPSP = (1, -1, -1, 1)


def ps_inv_poch(m, L, step=1):
    """1/(q^step; q^step)_m as a list of length L (exponents 0 .. L-1); m < 0 gives 0."""
    s = [0] * L
    if m < 0 or L <= 0:
        return s
    s[0] = 1
    for k in range(1, m + 1):
        e = k * step
        for n in range(e, L):
            s[n] += s[n - e]
    return s


def ps_poch_inf(a, d, L, sign=1):
    """(sign q^a; q^d)_inf = prod_{k>=0} (1 - sign q^{a + k d}) to length L"""
    s = [0] * max(L, 1)
    s[0] = 1
    e = a
    while e < L:
        for n in range(L - 1, e - 1, -1):
            s[n] -= sign * s[n - e]
        e += d
    return s


def ps_mul(a, b, L):
    out = [0] * L
    for i, x in enumerate(a[:L]):
        if x:
            for j in range(0, L - i):
                if b[j]:
                    out[i + j] += x * b[j]
    return out


def ps_inv(a, L):
    out = [Fr(0)] * L
    out[0] = Fr(1) / a[0]
    for n in range(1, L):
        out[n] = -sum(a[k] * out[n - k] for k in range(1, min(n, len(a) - 1) + 1)) / a[0]
    return out


def add_mono_ps(D, c, e, ps, LIM):
    """D += c q^e * ps (ps a power series list, used up to exponent LIM)"""
    for n, x in enumerate(ps):
        if e + n >= LIM:
            break
        if x:
            D[e + n] = D.get(e + n, 0) + c * x


def lmul(D, ps, LIM):
    """Laurent dict times power series list, exact below LIM if ps has length >= LIM - min(D)"""
    out = {}
    for e, c in D.items():
        if c:
            add_mono_ps(out, c, e, ps, LIM)
    return out


def clean(D):
    return {e: c for e, c in D.items() if c}


def diff(A, B, LIM):
    """list of exponents < LIM where A and B differ"""
    keys = set(A) | set(B)
    return sorted(e for e in keys if e < LIM and A.get(e, 0) != B.get(e, 0))


# ---- integer lattice (base q) ----

def beta(n):
    """beta_n as a Laurent polynomial dict: sum_{m=0}^n q^{-m(m+1)/2}, beta_{-1} = 0, beta_{-n-2} = -beta_n"""
    if n == -1:
        return {}
    if n < -1:
        return {e: -c for e, c in beta(-n - 2).items()}
    D = {}
    for m in range(n + 1):
        e = -m * (m + 1) // 2
        D[e] = D.get(e, 0) + 1
    return D


def alpha(n):
    """alpha_n = sum_{m=0}^n (-1)^m q^{-m(m+1)/2}, alpha_{-1} = 0, alpha_{-n-2} = alpha_n"""
    if n == -1:
        return {}
    if n < -1:
        return alpha(-n - 2)
    D = {}
    for m in range(n + 1):
        e = -m * (m + 1) // 2
        D[e] = D.get(e, 0) + (-1) ** m
    return D


def weighted_sum(i, LIM, weight):
    """sum_{j>=0} (-1)^j q^{j^2 + i j} w_{j+i-1} / (q;q)_j, w a Laurent polynomial (dict) or None for w = 1"""
    D = {}
    j = 0
    while True:
        base = j * j + i * j
        w = {0: 1} if weight is None else weight(j + i - 1)
        if w:
            lo = base + min(w)
            if lo >= LIM and j > abs(i) + 2:
                break
            ps = ps_inv_poch(j, LIM - lo)
            for e, c in w.items():
                add_mono_ps(D, (-1) ** j * c, base + e, ps, LIM)
        elif base >= LIM and j > abs(i) + 2:
            break
        j += 1
    return clean(D)


def nu_def(i, LIM):
    return weighted_sum(i, LIM, None)


def ups_def(i, LIM):
    return weighted_sum(i, LIM, beta)


def psi_def(i, LIM):
    return weighted_sum(i, LIM, alpha)


def nu_closed(i, LIM):
    """(q;q^2)_inf q^{-i(i-1)/2} sum_k (-1)^k q^{k^2+k}/(q;q)_{i+2k}"""
    s = {}
    k = (-i) // 2 - 1
    sh = -i * (i - 1) // 2
    while True:
        e = k * k + k + sh
        if e >= LIM and k >= 0 and 2 * k + i > 0:
            break
        if i + 2 * k >= 0 and e < LIM:
            add_mono_ps(s, 1 - 2 * (k % 2), e, ps_inv_poch(i + 2 * k, LIM - e), LIM)
        k += 1
    lo = min(s) if s else 0
    return clean(lmul(s, ps_poch_inf(1, 2, LIM - lo), LIM))


def ups_closed(i, LIM):
    """(q^2;q^2)_inf q^{-i(i-1)/2} sum_k (-1)^k q^{k^2}/(q;q)_{i-1+2k}"""
    s = {}
    k = (1 - i) // 2 - 1
    sh = -i * (i - 1) // 2
    while True:
        e = k * k + sh
        if e >= LIM and k >= 0 and 2 * k + i - 1 > 0:
            break
        if i - 1 + 2 * k >= 0 and e < LIM:
            add_mono_ps(s, 1 - 2 * (k % 2), e, ps_inv_poch(i - 1 + 2 * k, LIM - e), LIM)
        k += 1
    lo = min(s) if s else 0
    return clean(lmul(s, ps_poch_inf(2, 2, LIM - lo), LIM))


# ---- half-integer lattice (base t, q = t^2) ----

def theta_k(k):
    """theta_k = sum_{|n|<=k} t^{-n^2} (k >= 0), theta_{-k-1} = -theta_k"""
    if k < 0:
        return {e: -c for e, c in theta_k(-k - 1).items()}
    D = {}
    for n in range(-k, k + 1):
        D[-n * n] = D.get(-n * n, 0) + 1
    return D


def half_sum(I, LIM, weighted):
    """sum_{j>=0} (-1)^j t^{2j^2+(2I+1)j} [theta_{j+I}] / (t^2;t^2)_j, in t"""
    D = {}
    j = 0
    while True:
        base = 2 * j * j + (2 * I + 1) * j
        w = theta_k(j + I) if weighted else {0: 1}
        lo = base + min(w)
        if lo >= LIM and j > abs(I) + 2:
            break
        ps = ps_inv_poch(j, LIM - lo, step=2)
        for e, c in w.items():
            add_mono_ps(D, (-1) ** j * c, base + e, ps, LIM)
        j += 1
    return clean(D)


def half_closed(I, LIM, weighted):
    """(phi) t^{-I^2}/Pi sum_{m>=0} eps_{I-m} t^{(I-m)(I-m-1)/2}/(t^2;t^2)_m (eps' and no phi for N_I), in t;
    1/Pi = 1/(-t;t^2)_inf = (t;t^2)_inf (-t^2;t^2)_inf (Euler), phi = sum t^{n^2}"""
    sg = EPS if weighted else EPSP
    s = {}
    m = 0
    while True:
        N = I - m
        e = N * (N - 1) // 2 - I * I
        if e >= LIM and m > abs(I) + 3:
            break
        if e < LIM:
            add_mono_ps(s, sg[N % 4], e, ps_inv_poch(m, LIM - e, step=2), LIM)
        m += 1
    lo = min(s) if s else 0
    L = LIM - lo
    f = ps_mul(ps_poch_inf(1, 2, L), ps_poch_inf(2, 2, L, sign=-1), L)       # 1/Pi
    if weighted:
        ph = [0] * L
        n = 0
        while n * n < L:
            ph[n * n] += 1 if n == 0 else 2
            n += 1
        f = ps_mul(f, ph, L)
    return clean(lmul(s, f, LIM))


def v_nu(i):
    return min(k * k + k for k in range((-i) // 2 - 1, abs(i) + 3) if i + 2 * k >= 0) - i * (i - 1) // 2


def v_ups(i):
    return min(k * k for k in range((1 - i) // 2 - 1, abs(i) + 3) if i - 1 + 2 * k >= 0) - i * (i - 1) // 2


def v_half(I):
    return min((I - m) * (I - m - 1) // 2 for m in range(0, 2 * abs(I) + 4)) - I * I


def v_def(i, weight):
    """lowest exponent among the terms of the defining sum (before cancellation)"""
    lo = None
    for j in range(0, 3 * abs(i) + 6):
        w = {0: 1} if weight is None else weight(j + i - 1)
        if w:
            e = j * j + i * j + min(w)
            lo = e if lo is None else min(lo, e)
    return lo


def v_half_def(I, weighted):
    lo = None
    for j in range(0, 3 * abs(I) + 6):
        w = theta_k(j + I) if weighted else {0: 1}
        e = 2 * j * j + (2 * I + 1) * j + min(w)
        lo = e if lo is None else min(lo, e)
    return lo
