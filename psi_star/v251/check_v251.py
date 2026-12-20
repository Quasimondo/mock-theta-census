"""Independent check of addendum v251 (Claude Opus, 20 Dec 2026). Own code from the text of v251 and of v101 §1, v154,
v196 §3-4 (definitions); nothing from proof_blr_habiro_allk.py. Exact parts with python-flint (Laurent polynomials as
q^o * fmpz_poly); numerical parts in double precision with binary scaling where needed.

A. Lemma P340 (1) in Z[q, 1/q, x], coefficient by coefficient in x, kappa <= 8, M <= 9; (2) pi_kappa(1; q) against
   the recurrence of v154 (with h_kappa = sum_m [kappa; m] q^m), kappa <= 40.  Theorem 276 (1) for kappa <= 10,
   M <= 14.  Consistency: v_kappa(1; Q) - pi_kappa as power series equals 2u_{-kappa} from u_0 = -P_1,
   u_{-1} = -Q P_3 (single sums of the paper) and the three-term relation, below Q^60, kappa <= 8.
B. Theorem 276 (2), (3) numerically: v_kappa(x; zeta e^-t) summed in full (g_l = (Q)_l H_{kappa+l}(x) by the
   Rogers-Szego recurrence) for every primitive zeta of order m <= 5, kappa <= 5, x in {1/2, 0.7i, 1}, t = 1e-2, 1e-3
   (and 1e-4 for m <= 4, kappa <= 3); limits v_kappa^(m)(x; zeta) (both closed forms) resp. 2 G_kappa^(m)(zeta).
   Also the three-term relation for 2u_{-kappa} at these points (Route A against Route B).
C. Lemma P341: (1) the x-congruence, the exact Cohen quotient identity for sigma^(M)(1/q) and Cohen's congruence,
   the KZ congruence, M <= 12; (2) the block bound for |(zeta e^-t)_n| at m <= 8, all primitive roots, a grid of
   t in (0, 1/m] and n up to 40m/t; factor-1 radial limits of sigma, sigma*, U(-1; q) and of the x-family at
   x = e^{i theta} (|x| = 1), m <= 6.
D. Theorem 277: (1) exactly, kappa <= 10, M <= 9; (2) V_{-kappa}(zeta e^-t) for kappa <= 6, m <= 6, t down to 1e-4.
E. Theorem 278 for both families against the multiple sums H_n(k, l; b; q) of BLR (1.1) as written in v101 §1, read
   at 1/q, with the rule of v101 §1 / v196 §4 and the truncations 2u^(M+c), 2V^(M+c): exact (q)_c divisibility of
   every inner j-sum and the congruences mod (q)_M resp. (q^2; q^2)_M, k = 1..4 (k = 4 beyond v251).
   Controls: u in place of 2u (F_1), and 2 rule(F_4) in place of rule(F_4), must fail.
"""
import math, cmath, time, sys
import numpy as np
from flint import fmpz_poly as FP

T0 = time.time()
N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)

# ---------------------------------------------------------------- Laurent polynomials q^o * p(q)
class L:
    __slots__ = ('o', 'p')
    def __init__(s, p, o=0):
        s.p = p if isinstance(p, FP) else FP(p); s.o = o
    def __add__(s, t):
        if isinstance(t, int): t = L(FP([t]))
        if s.p == 0: return t
        if t.p == 0: return s
        o = min(s.o, t.o)
        return L(s.p.left_shift(s.o - o) + t.p.left_shift(t.o - o), o)
    __radd__ = __add__
    def __neg__(s): return L(-s.p, s.o)
    def __sub__(s, t): return s + (-t if isinstance(t, L) else -t)
    def __rsub__(s, t): return (-s) + t
    def __mul__(s, t):
        if isinstance(t, int): return L(s.p*t, s.o)
        return L(s.p*t.p, s.o + t.o)
    __rmul__ = __mul__
    def subs_inv(s):                       # q -> 1/q
        c = s.p.coeffs()
        if not c: return L(FP([]))
        return L(FP(c[::-1]), -s.o - (len(c) - 1))
    def divisible(s, P): return s.p % P == 0
    def exdiv(s, P):
        qq, r = divmod(s.p, P); assert r == 0; return L(qq, s.o)
    def ev(s, z):                          # numerical value at complex z
        c = s.p.coeffs(); v = 0j
        for a in reversed(c): v = v*z + int(a)
        return v*z**s.o
ZERO = L(FP([])); ONE = L(FP([1]))
def mono(e, c=1): return L(FP([c]), e)

_poch = {0: FP([1])}
def poch(n):                               # (q; q)_n
    if n not in _poch: _poch[n] = poch(n - 1)*(FP([1]) - FP([0, 1]).left_shift(n - 1))
    return _poch[n]
_poch2 = {0: FP([1])}
def poch2(n):                              # (q^2; q^2)_n
    if n not in _poch2: _poch2[n] = poch2(n - 1)*(FP([1]) - FP([1]).left_shift(2*n))
    return _poch2[n]
_poch4 = {0: FP([1])}
def poch4(n):                              # (q^4; q^4)_n
    if n not in _poch4: _poch4[n] = poch4(n - 1)*(FP([1]) - FP([1]).left_shift(4*n))
    return _poch4[n]
_qb = {}
def qbin(n, i):
    if i < 0 or i > n or n < 0: return FP([])
    if (n, i) not in _qb: _qb[(n, i)] = poch(n)//(poch(i)*poch(n - i))
    return _qb[(n, i)]
def Lp(p): return L(p)

# ---------------------------------------------------------------- A. Lemma P340, Theorem 276 (1)
print("A. Lemma P340, Theorem 276 (1)")
# polynomials in x with L coefficients: dict xexp -> L
def xadd(a, b):
    r = dict(a)
    for k, v in b.items(): r[k] = r[k] + v if k in r else v
    return r
def xscale(a, c): return {k: v*c for k, v in a.items()}
def xshift(a, e): return {k + e: v for k, v in a.items()}
def xsubs_qx(a): return {k: v*mono(k) for k, v in a.items()}          # x -> q x
def Hx(n): return {i: Lp(qbin(n, i)) for i in range(n + 1)}           # Rogers-Szego H_n(x; q)
_pix = {0: {}}
def pix(k):                                                         # pi_k(x; q) of Lemma P340
    if k not in _pix:
        a = pix(k - 1)
        _pix[k] = xadd(xadd(xscale(xsubs_qx(a), mono(1)), xshift(xscale(a, mono(1)), 1)), {k - 1: mono(k)})
    return _pix[k]
def vx(k, M):                                                       # v_k^(M)(x; q)
    r = {}
    for l in range(M):
        r = xadd(r, xscale(Hx(k + l), L(poch(l), k + l + 1)))
    return r
bad = 0; ncase = 0
for M in range(1, 10):
    PM = poch(M)
    for k in range(0, 9):
        lhs = vx(k, M)
        rhs = xadd(pix(k), {k + n: L(poch(n), -n*(n + 1) - k*n) for n in range(M)})
        diff = xadd(lhs, xscale(rhs, -1))
        ncase += 1
        if not all(v.divisible(PM) for v in diff.values()): bad += 1
ok(bad == 0, "Lemma P340 (1): v_k^(M)(x) = pi_k(x) + x^k sum_{n<M} (q)_n q^{-n(n+1)-kn} x^n mod (q)_M, coefficientwise in x, "
   "%d cases (k <= 8, M <= 9)" % ncase)
# Lemma P340 (2) against v154
def hk(k): return sum((Lp(qbin(k, m))*mono(m) for m in range(k + 1)), ZERO)
pi154 = [ZERO, mono(1)]
for k in range(0, 40): pi154.append(mono(k + 2)*pi154[k] + mono(1)*pi154[k + 1] + mono(k + 2)*(ONE + hk(k)))
def at1(a): return sum(a.values(), ZERO)
def eqL(a, b): d = a - b; return d.p == 0
good = all(eqL(at1(pix(k)), pi154[k]) for k in range(0, 41))
ok(good, "Lemma P340 (2): pi_k(1; q) = pi_k of v154 (pi_{k+2} = q^{k+2} pi_k + q pi_{k+1} + q^{k+2}(1 + h_k)) for k <= 40")
# Theorem 276 (1)
_H1 = {}
def H1(n):
    if n not in _H1: _H1[n] = sum((qbin(n, i) for i in range(n + 1)), FP([]))
    return _H1[n]
def v1(k, M): return sum((L(poch(l)*H1(k + l), k + l + 1) for l in range(M)), ZERO)
_TU = {}
def twou(k, M):                                                      # 2u_{-k}^(M)
    if (k, M) not in _TU: _TU[(k, M)] = v1(k, M) - pi154[k]
    return _TU[(k, M)]
def Gk(k, M): return sum((L(poch(n), -n*(n + 1) - k*n) for n in range(M)), ZERO)
bad = sum(not (twou(k, M) - Gk(k, M)).divisible(poch(M)) for k in range(11) for M in range(1, 15))
ok(bad == 0, "Theorem 276 (1): 2u_{-k}^(M) = G_k^(M) mod (q)_M for k <= 10, M <= 14 (154 cases)")
# consistency with the lattice values from P_1, P_3 (power series below Q^NS)
NS = 60
def trunc(a, n=NS):
    # power series part of a Laurent polynomial with o >= 0, below q^n
    c = [int(x) for x in a.p.coeffs()]
    out = [0]*n
    for i, x in enumerate(c):
        e = a.o + i
        if 0 <= e < n: out[e] += x
        assert e >= 0
    return np.array(out, dtype=object)
P1 = np.zeros(NS, dtype=object); P3s = np.zeros(NS, dtype=object)
for n in range(0, NS):
    P1 = P1 + trunc(L(poch(n)*H1(n), n + 1))
    if n >= 1: P3s = P3s + trunc(L(poch(n - 1)*H1(n), n))
# 2u_0 = -2 P_1 = sum (q)_n q^{n+1} h_n ;  2u_{-1} = -2 Q P_3 = -Q (1 - sum ...)
def shift(a, e): return np.concatenate([np.zeros(e, dtype=object), a[:NS - e]])
U = [P1.copy(), -shift(np.array([1] + [0]*(NS - 1), dtype=object) - P3s, 1)]
for k in range(0, 8):
    two = np.array([2] + [0]*(NS - 1), dtype=object)
    U.append(shift(U[k] - two, k + 2) + shift(U[k + 1], 1))
good = all(all(trunc(v1(k, NS) - pi154[k]) == U[k]) for k in range(9))
ok(good, "v_k(1; Q) - pi_k = 2u_{-k} as power series below Q^%d, k <= 8, with u_0 = -P_1, u_{-1} = -Q P_3 from the single "
   "sums of the paper and 2u_{-k-2} = Q^{k+2}(2u_{-k} - 2) + Q 2u_{-k-1}" % NS)

# ---------------------------------------------------------------- B. Theorem 276 (2), (3) numerically
print("B. Theorem 276 (2), (3) numerically", flush=True)
def Hnum(n, x, Q):                         # H_n(x; Q) by the Rogers-Szego recurrence, small n
    hm, h = 0j, 1 + 0j
    for j in range(n):
        hm, h = h, (1 + x)*h - x*(1 - Q**j)*hm
    return h
def v_num(k, x, Q, nmax):
    # v_k(x; Q) = Q^k sum_l g_l Q^{l+1}, g_l = (Q)_l H_{k+l}(x); common binary scale 2^E on (g_{l-1}, g_l)
    g0 = Hnum(k, x, Q); g1 = (1 - Q)*Hnum(k + 1, x, Q)
    s = g0*Q + g1*Q**2; E = 0; gm1, g = g0, g1; Ql = Q                  # Ql = Q^l for l = 1
    for l in range(1, nmax):
        Ql1 = Ql*Q
        gm1, g = g, (1 - Ql1)*((1 + x)*g - x*(1 - Q**k*Ql)*(1 - Ql)*gm1)
        Ql = Ql1
        a = max(abs(g), abs(gm1))
        if a and (a < 1e-150 or a > 1e150):
            e = math.frexp(a)[1]
            g = complex(math.ldexp(g.real, -e), math.ldexp(g.imag, -e)); gm1 = complex(math.ldexp(gm1.real, -e), math.ldexp(gm1.imag, -e))
            E += e
        f = math.ldexp(1.0, E) if -1070 < E < 1020 else (0.0 if E <= -1070 else float('inf'))
        s += f*g*Ql*Q
    return Q**k*s
def pinum(k, x, Q):                        # pi_k(x; Q) from the recurrence of Lemma P340, as a function of x
    if k == 0: return 0j
    return Q*pinum(k - 1, Q*x, Q) + Q*x*pinum(k - 1, x, Q) + Q**k*x**(k - 1)
def poch_num(n, z):
    p = 1 + 0j
    for i in range(1, n + 1): p *= 1 - z**i
    return p
def vterm(k, x, z, m):                     # v_k^(m)(x; zeta), two closed forms
    a = z**k*sum(poch_num(l, z)*z**(l + 1)*Hnum(k + l, x, z) for l in range(m))
    b = pinum(k, x, z) + x**k*sum(poch_num(n, z)*z**(-n*(n + 1) - k*n)*x**n for n in range(m))
    return a, b
def Gnum(k, z, m): return sum(poch_num(n, z)*z**(-n*(n + 1) - k*n) for n in range(m))
roots = [(m, h, cmath.exp(2j*math.pi*h/m)) for m in range(1, 6) for h in range(m) if math.gcd(h, m) == 1]
closed_ok = True; worst = {}; recur_ok = True
for (m, h, z) in roots:
    for x in (0.5, 0.7j, 1.0):
        for k in range(6):
            a, b = vterm(k, x, z, m)
            closed_ok &= abs(a - b) < 1e-9*(1 + abs(a))
for (m, h, z) in roots:
    for t in (1e-2, 1e-3, 1e-4):
        if t == 1e-4 and m > 4: continue
        Q = z*math.exp(-t); nmax = int(60/t) + 200
        for x in (0.5, 0.7j, 1.0):
            kmax = 3 if t == 1e-4 else 5
            if t == 1e-4 and x == 0.7j: continue
            vals = []
            for k in range(kmax + 1):
                v = v_num(k, x, Q, nmax)
                vals.append(v)
                if x == 1.0:
                    lim = 2*Gnum(k, z, m); val = v - pinum(k, 1.0, Q)
                else:
                    lim = vterm(k, x, z, m)[0]; val = v
                worst.setdefault((m, h, x), {})[(t, k)] = abs(val - lim)
            if x == 1.0:                   # three-term relation of the 2u_{-k} at Q (Route A vs Route B)
                tu = [vals[k] - pinum(k, 1.0, Q) for k in range(kmax + 1)]
                for k in range(kmax - 1):
                    r = Q**(k + 2)*(tu[k] - 2) + Q*tu[k + 1]
                    recur_ok &= abs(r - tu[k + 2]) < 1e-7*(1 + abs(r))
ok(closed_ok, "v_k^(m)(x; zeta) = zeta^k sum_{l<m} (zeta)_l zeta^{l+1} H_{k+l}(x; zeta) = pi_k(x; zeta) + x^k sum_{n<m} ... (Lemma P340 at q = zeta), "
   "every primitive zeta of order <= 5, k <= 5, x = 1/2, 0.7i, 1")
ok(recur_ok, "2u_{-k-2} = Q^{k+2}(2u_{-k} - 2) + Q 2u_{-k-1} with 2u = v_k(1; Q) - pi_k summed in full at the radial points")
rows_ok = True
for key, d in sorted(worst.items(), key=lambda kv: (kv[0][0], kv[0][1], str(kv[0][2]))):
    m, h, x = key
    ks = sorted(set(k for (t, k) in d))
    line = []
    for t in (1e-2, 1e-3, 1e-4):
        e = [d[(t, k)] for k in ks if (t, k) in d]
        if e: line.append("t=%g: %.2g" % (t, max(e)))
    # decrease from 1e-2 to 1e-3 for each k, and small at the smallest t
    # the error falls roughly like t: at least a factor 3 per decade between the two smallest t, for every k
    ts = sorted(set(t for (t, k) in d))
    for k in ks:
        if (ts[0], k) in d and (ts[1], k) in d:
            g = d[(ts[0], k)] < max(d[(ts[1], k)]/3, 1e-9)
            if not g: print("   (slow: m=%d h=%d x=%s k=%d: %.3g at t=%g, %.3g at t=%g)" % (m, h, x, k, d[(ts[1], k)], ts[1], d[(ts[0], k)], ts[0]))
            rows_ok &= g
    print("   m=%d h=%d x=%s: max_k |v_k - limit| (x != 1), |2u_{-k} - 2G_k^(m)(zeta)| (x = 1): %s" % (m, h, x, ", ".join(line)))
ok(rows_ok, "Theorem 276 (2), (3): |x| < 1 tends to v_k^(m)(x; zeta) (factor 1), x = 1 to 2 G_k^(m)(zeta) (factor 2), errors falling about like t")

# ---------------------------------------------------------------- C. Lemma P341
print("C. Lemma P341", flush=True)
bad = 0
for M in range(1, 13):
    PM = poch(M)
    # x-congruence: sum_{n<M} (q)_n q^{n+1} (-xq)_n = sum_{i<M} (q)_i q^{-i(i+1)/2} x^i mod (q)_M
    lhs = {}
    for n in range(M):
        ex = {0: ONE}                                               # (-xq)_n as polynomial in x
        for j in range(1, n + 1): ex = xadd(ex, xshift(xscale(ex, mono(j)), 1))
        lhs = xadd(lhs, xscale(ex, L(poch(n), n + 1)))
    rhs = {i: L(poch(i), -i*(i + 1)//2) for i in range(M)}
    d = xadd(lhs, xscale(rhs, -1))
    bad += not all(v.divisible(PM) for v in d.values())
    # sigma^(M)(1/q) exactly; Cohen's congruence; KZ
    sig_inv = ONE + sum((L(poch(n), -(n + 1)*(n + 2)//2) for n in range(M)), ZERO)
    closed = sum((L(poch(i), -i*(i + 1)//2)*2 for i in range(M)), ZERO) + L(poch(M), -M*(M + 1)//2)
    bad += not eqL(sig_inv, closed)
    sigs = sum((L(poch2(n), n + 1)*(-2) for n in range(M)), ZERO)
    bad += not (sig_inv + sigs).divisible(PM)
    U = sum((L(poch(n)*poch(n), n + 1) for n in range(M)), ZERO)
    KZ = sum((L(poch(i), 0).subs_inv() for i in range(M)), ZERO)
    bad += not (U - KZ).divisible(PM)
    # the inverse sign of the x = -1 identity: (q^{-1}; q^{-1})_i = (-1)^i q^{-i(i+1)/2} (q)_i
    bad += not all(eqL(L(poch(i)).subs_inv(), L(poch(i)*((-1)**i), -i*(i + 1)//2)) for i in range(M))
ok(bad == 0, "Lemma P341 (1): x-congruence, sigma^(M)(1/q) = 2 sum (q)_i q^{-i(i+1)/2} + (q)_M q^{-M(M+1)/2} exactly, Cohen "
   "sigma^(M)(1/q) + sigma*^(M)(q) = 0 and U(-1) = sum (1/q; 1/q)_i mod (q)_M, M <= 12")
# block bound
worst = 0.0; npts = 0
for m in range(1, 9):
    cm = 1.0 if m <= 4 else math.sin(2*math.pi/m)
    for h in range(m):
        if math.gcd(h, m) != 1: continue
        z = cmath.exp(2j*math.pi*h/m)
        for t in [1/m, 0.5/m, 0.2/m, 0.05/m, 0.01/m, 0.002/m]:
            Q = z*math.exp(-t); nmax = int(40*m/t) + 10
            ks = np.arange(1, nmax + 1)
            logp = np.cumsum(np.log(np.abs(1 - Q**ks)))
            ns = np.unique(np.concatenate([np.arange(1, min(nmax, 400)), np.geomspace(1, nmax, 300).astype(int)]))
            for n in ns:
                j = n//m
                lb = (m - 1)*math.log(2) + 2*m/cm + float(np.sum(np.log1p(-np.exp(-m*m*t*np.arange(1, j + 1))))) if j else (m - 1)*math.log(2) + 2*m/cm
                worst = max(worst, logp[n - 1] - lb); npts += 1
ok(worst <= 1e-9, "Lemma P341 (2) block bound log|(zeta e^-t)_n| <= log(2^{m-1} e^{2m/c_m} prod_s (1 - e^{-m^2 s t})) at %d points "
   "(m <= 8, every primitive root, t from 1/m down to 0.002/m), max(lhs - rhs) = %.3g" % (npts, worst))
def sig_num(Q, nmax):
    ks = np.arange(1, nmax + 1); pq = np.concatenate([[1], np.cumprod(1 - Q**ks)])[:nmax]
    n = np.arange(nmax)
    return 1 + np.sum((-1.0)**n*Q**(n + 1)*pq)
def sigs_num(Q, nmax):
    ks = np.arange(1, nmax + 1); pq2 = np.concatenate([[1], np.cumprod(1 - Q**(2*ks))])[:nmax]
    n = np.arange(nmax)
    return -2*np.sum(Q**(n + 1)*pq2)
def xfam_num(x, Q, nmax):
    ks = np.arange(1, nmax + 1); pp = np.concatenate([[1], np.cumprod((1 - Q**ks)*(1 + x*Q**ks))])[:nmax]
    n = np.arange(nmax)                    # (Q)_n (-xQ)_n as one product: the two factors separately overflow
    return np.sum(pp*Q**(n + 1))
def sig_term(z, M): return 1 + sum((-1)**n*z**(n + 1)*poch_num(n, z) for n in range(M))
def sigs_term(z, M):
    return -2*sum(z**(n + 1)*np.prod([1 - z**(2*i) for i in range(1, n + 1)]) for n in range(M))
def xfam_term(x, z, m): return sum(poch_num(i, z)*z**(-i*(i + 1)//2)*x**i for i in range(m))
lim_ok = True; rel_ok = True; report = []
for m in range(1, 7):
    for h in range(m):
        if math.gcd(h, m) != 1: continue
        z = cmath.exp(2j*math.pi*h/m)
        st = sig_term(z, 2*m + 2); sst = sigs_term(z, 2*m + 2)
        rel_ok &= abs(st + sigs_term(1/z, 2*m + 2)) < 1e-9 and abs(sst + sig_term(1/z, 2*m + 2)) < 1e-9
        rel_ok &= abs(sig_term(z, m) - st) < 1e-9 and abs(sigs_term(z, m) - sst) < 1e-9   # terminating at level m
        errs = []
        for t in (1e-2, 1e-3, 1e-4):
            Q = z*math.exp(-t); nmax = int(50/t)
            e1 = abs(sig_num(Q, nmax) - st); e2 = abs(sigs_num(Q, nmax) - sst)
            ex = max(abs(xfam_num(cmath.exp(1j*th), Q, nmax) - xfam_term(cmath.exp(1j*th), z, m)) for th in (0, 1.0, 2.5, math.pi))
            errs.append(max(e1, e2, ex))
        lim_ok &= errs[2] < errs[1]/5 and errs[1] < errs[0]
        report.append("m=%d h=%d: %s" % (m, h, "/".join("%.1e" % e for e in errs)))
print("   max error of sigma, sigma*, x-family (|x| = 1, 4 points) at t = 1e-2/1e-3/1e-4:"); [print("     " + r) for r in report]
ok(rel_ok, "sigma^term(zeta) = -sigma*^term(1/zeta) and sigma*^term(zeta) = -sigma^term(1/zeta), terminating at level m, m <= 6")
ok(lim_ok, "Lemma P341 (2): factor-1 radial limits of sigma, sigma*, and of sum (Q)_n Q^{n+1} (-xQ)_n at |x| = 1 (incl. U(-1) at x = -1), m <= 6")

# ---------------------------------------------------------------- D. Theorem 277
print("D. Theorem 277", flush=True)
def sub_q2(a):                             # q -> q^2 for L
    c = a.p.coeffs(); r = [0]*(2*len(c))
    for i, x in enumerate(c): r[2*i] = x
    return L(FP(r), 2*a.o)
def sub_mq(a):                             # q -> -q
    c = [int(x)*(-1)**(i + a.o) for i, x in enumerate(a.p.coeffs())]
    return L(FP(c), a.o)
_V = {}
def twoV(k, M):                            # 2V_{-k}^(M)(q) as defined in v251 §3
    if (k, M) in _V: return _V[(k, M)]
    if k == 0:
        r = sum((L(poch4(n), 2*n + 2)*2 for n in range(M)), ZERO)
    elif k == 1:
        sig = ONE + sum((L(poch(n), n + 1)*((-1)**n) for n in range(2*M)), ZERO)   # sigma^(2M)(q)
        r = -(mono(1)*sub_mq(sig))
    else:
        j = k - 2
        r = (mono(2) + mono(j + 2))*twoV(j, M) - mono(j + 2)*2
    _V[(k, M)] = r; return r
def Fk(k, M): return sum((L(poch2(n), -n*(n + 1) - k*n) for n in range(M)), ZERO)
# check the base cases against the sigma's: 2V_0 = -sigma*(q^2), 2V_{-1} = -q sigma(-q)
bad = 0
for M in range(1, 10):
    ss = sum((L(poch2(n), n + 1)*(-2) for n in range(M)), ZERO)
    bad += not eqL(twoV(0, M), -sub_q2(ss))
    for k in range(11):
        bad += not (twoV(k, M) - Fk(k, M)*2).divisible(poch2(M))
ok(bad == 0, "Theorem 277 (1): 2V_{-k}^(M) = 2F_{-k}^(M) mod (q^2; q^2)_M, k <= 10, M <= 9")
def V_num(kmax, Q, nmax):
    V = [-0.5*sigs_num(Q*Q, nmax), -0.5*Q*sig_num(-Q, 2*nmax)]
    for j in range(kmax - 1): V.append((Q**2 + Q**(j + 2))*V[j] - Q**(j + 2))
    return V
def F_term(k, z, m): return sum(z**(-n*(n + 1) - k*n)*np.prod([1 - z**(2*i) for i in range(1, n + 1)]) for n in range(m))
lim_ok = True; report = []
for m in range(1, 7):
    for h in range(m):
        if math.gcd(h, m) != 1: continue
        z = cmath.exp(2j*math.pi*h/m)
        errs = []
        for t in (1e-2, 1e-3, 1e-4):
            Q = z*math.exp(-t); V = V_num(6, Q, int(50/t))
            errs.append(max(abs(V[k] - F_term(k, z, m)) for k in range(7)))
        lim_ok &= errs[2] < errs[1]/5 and errs[1] < errs[0]
        report.append("m=%d h=%d: %s" % (m, h, "/".join("%.1e" % e for e in errs)))
print("   max_k<=6 |V_{-k}(zeta e^-t) - F_{-k}^(m)(zeta)| at t = 1e-2/1e-3/1e-4:"); [print("     " + r) for r in report]
ok(lim_ok, "Theorem 277 (2): V_{-k}(zeta e^-t) -> F_{-k}^(m)(zeta) (factor 1), k <= 6, m <= 6, errors falling about like t")

# ---------------------------------------------------------------- E. Theorem 278
print("E. Theorem 278", flush=True)
def cs(ns, ell, b):                        # c_i = sum_{r<=i} (2 n_r + chi_r) - b i, chi_r = 1 for r < ell
    out = []; s = 0
    for i, n in enumerate(ns, 1):
        s += 2*n + (1 if i < ell else 0) - b; out.append(s)
    return out
def tuples(length, upper):
    if length == 0: yield (); return
    def rec(pre, lo):
        if len(pre) == length: yield tuple(pre); return
        for v in range(lo, upper + 1): yield from rec(pre + [v], v)
    yield from rec([], 0)
_Hk = {}
def Hk(n, k, ell, b):                      # H_n(k, ell; b; q) of BLR (1.1), as in v101 §1
    key = (n, k, ell, b)
    if key in _Hk: return _Hk[key]
    tot = FP([])
    for ns in tuples(k - 1, n):
        c = cs(ns, ell, b)
        if any(ci < 0 for ci in c): continue
        nn = list(ns) + [n]; term = FP([1]); e = 0
        for i in range(k - 1):
            e += nn[i]**2 + (1 - b)*nn[i]
            term = term*qbin(nn[i + 1] - nn[i] + c[i], nn[i + 1] - nn[i])
        tot += term.left_shift(e)
    _Hk[key] = tot; return tot
def F_pos(fam, k, ell, M):                 # F_fam^(M)(k, ell; 1/q) as Laurent polynomials, v251 §4
    r = ZERO
    if fam in (1, 2):
        for n in range(M):
            pp = poch(n) if fam == 1 else poch2(n)
            r = r + L(pp, -n*(n + 1))*L(Hk(n, k, ell, 0)).subs_inv()
    else:
        for n in range(1, M + 1):
            pp = poch(n - 1) if fam == 3 else poch2(n - 1)
            r = r + L(pp, -n*n)*L(Hk(n, k, ell, 1)).subs_inv()*(-1 if fam == 3 else -2)
    return r
def rule(fam, k, ell, M, lat):
    """the rule of v101 §1 (fam 1, 3) / v196 §4 (fam 2, 4) with lattice values lat(kappa, level) standing for
    2u_{-kappa}^(level) or 2V_{-kappa}^(level); returns (sum, all inner sums divisible by (q)_c)"""
    b = 0 if fam in (1, 2) else 1
    upper = M - 1 if b == 0 else M
    tot = ZERO; div_ok = True
    for ns in tuples(k - 1, upper):
        if k == 1: c, m, cl = 0, 0, []
        else:
            cl = cs(ns, ell, b)
            if any(ci < 0 for ci in cl): continue
            c, m = cl[-1], ns[-1]
        if b == 0: e0 = -sum(n*n + n for n in ns)
        else: e0 = -sum(n*n for n in ns)
        e0 += -sum((ns[i + 1] - ns[i])*cl[i] for i in range(k - 2)) + m*c
        pre = ONE
        for i in range(k - 2): pre = pre*Lp(qbin(ns[i + 1] - ns[i] + cl[i], cl[i]))
        inner = ZERO
        for j in range(c + 1):
            ex = j*(j - 1)//2 + (1 - m)*j + (0 if b == 0 else j - c - 1)
            kap = c - j if b == 0 else c + 1 - j
            inner = inner + Lp(qbin(c, j))*mono(ex, (-1)**j)*lat(kap, M + c)
        if not inner.divisible(poch(c)): div_ok = False; continue
        tot = tot + mono(e0)*pre*inner.exdiv(poch(c))
    if b == 1: tot = -tot
    return tot, div_ok
lat_u = lambda kap, lev: twou(kap, lev)
lat_V = lambda kap, lev: twoV(kap, lev)
plan = {1: 9, 2: 6, 3: 4, 4: 3}
for fam in (1, 3, 2, 4):
    res = []; allok = True
    for k, Mmax in plan.items():
        for ell in range(1, k + 1):
            for M in range(1, Mmax + 1):
                if fam in (2, 4) and k == 4 and M > 2: continue
                r, dv = rule(fam, k, ell, M, lat_u if fam in (1, 3) else lat_V)
                F = F_pos(fam, k, ell, M)
                if fam in (1, 3): good = dv and (r - F).divisible(poch(M))
                else: good = dv and ((r - F*2) if fam == 2 else (r - F)).divisible(poch2(M))
                allok &= good; res.append((k, ell, M))
    name = {1: "2R_{k,l}^(M) = F_1^(M)(k,l;1/q) mod (q)_M", 3: "2R^(3)_{k,l}^(M) = F_3^(M)(k,l;1/q) mod (q)_M",
            2: "2 rule^(M)(F_2(k,l)) = 2F_2^(M)(k,l;1/q) mod (q^2;q^2)_M", 4: "rule^(M)(F_4(k,l)) = F_4^(M)(k,l;1/q) mod (q^2;q^2)_M"}[fam]
    ok(allok, "Theorem 278: %s, inner j-sums divisible by (q)_c; %d cases, k <= 4 (largest M per k: %s)" %
       (name, len(res), ", ".join("k=%d: %d" % (k, max(M for (kk, l, M) in res if kk == k)) for k in plan)))
# controls
rr, _ = rule(1, 2, 1, 4, lambda kap, lev: twou(kap, lev))
half_fail = not (rr - F_pos(1, 2, 1, 4)*2).divisible(poch(4))            # u in place of 2u: 2*(2R) vs F, i.e. R vs F
r4, _ = rule(4, 2, 1, 4, lat_V)
f4_fail = not (r4*2 - F_pos(4, 2, 1, 4)).divisible(poch2(4))
ok(half_fail and f4_fail, "controls fail as they should: R (not 2R) against F_1 (k = 2, M = 4); 2 rule(F_4) against F_4 (k = 2, M = 4)")

print("\n%d of %d checks passed in %.1f s" % (N_OK, N_ALL, time.time() - T0))
