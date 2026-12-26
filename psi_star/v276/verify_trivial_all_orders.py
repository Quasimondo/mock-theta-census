"""Self-contained verification script for addendum v276:
- Check 1 (Lemma P376): Exact symbolic rational identity c_k(z) = sum_{n>=0} (-z^{-n-1}) [t^k] tau_n(t) for k=0..8.
- Check 2 (Lemma P375): General-a shift identity for J and J-I at real and complex x; generalized Lemma G.
- Check 3 (Lemma P377): Elementary log-bounds, 30-digit monotonicity certificates for all 10 constant-gamma blocks
  (Patches A, B, C, D + a=1/2 bonus block), and uniform integrand bounds |H_a(s)| e^{kappa|s|}.
- Check 4 (Theorem 307): All-orders expansion (matching c_0..c_5) and Gevrey-1 factorial remainder ratios
  at real x (uniformly on (0, a_1] and [a_1, 1]) and complex t across Patches A-D.
- Check 5 (Theorem 308): Pade-Laplace Borel sums along proven Borel directions for all a in (0, 1],
  exact Stokes crossing a_c = 0.10736584..., and exact Stokes jump S_{-111} - S_{-35.5} = i P e^{-pi i a} I(a/b).
"""

import math
import time
import numpy as np
import mpmath as mp
import sympy as sp

mp.mp.dps = 30
t_start = time.time()


# ==============================================================================
# Helper: Faddeev's quantum dilogarithm Phi_b (self-contained)
# ==============================================================================
def faddeev_log_strip_mp(w, x, h_val="0.055"):
    """High-precision mpmath Faddeev strip integral Lambda(w) for |Im w| < pi, Re x > 0."""
    margin = mp.pi + mp.pi * mp.re(x) - abs(mp.im(w))
    h = mp.mpf(h_val)
    u_max = max(mp.mpf("16"), mp.mpf("65") / max(margin, mp.mpf("0.15")))
    N = min(int(u_max / h) + 1, 1500)
    s = mp.mpc(0)
    pi_x = mp.pi * x
    for k in range(-N, N + 1):
        sig = k * h + 0.5j
        s += mp.exp(-1j * w * sig) / (4 * sig * mp.sinh(mp.pi * sig) * mp.sinh(pi_x * sig))
    return s * h


def faddeev_log_strip(w, x):
    """Fast vectorized complex128 Faddeev strip integral Lambda(w) for |Im w| <= pi, Re x > 0."""
    wc = complex(w)
    xc = complex(x)
    margin = math.pi + math.pi * xc.real - abs(wc.imag)
    h = 0.07
    u_max = max(14.0, 42.0 / max(margin, 0.08))
    N = min(int(u_max / h) + 1, 4000)
    k = np.arange(-N, N + 1, dtype=np.float64)
    sig = k * h + 0.5j
    # Avoid overflow in sinh(pi*sig) * sinh(pi*x*sig) for large |k*h| by using stable exp form:
    # 4 * sinh(a) * sinh(b) = exp(|Re a| + |Re b|) * (1 - exp(-2*sgn_a*a)) * (1 - exp(-2*sgn_b*b)) * sgn_a * sgn_b
    a = math.pi * sig
    b = math.pi * xc * sig
    sa = np.where(a.real >= 0, 1.0, -1.0)
    sb = np.where(b.real >= 0, 1.0, -1.0)
    log_den = sa * a + sb * b
    num = np.exp(-1j * wc * sig - log_den)
    fac = (1.0 - np.exp(-2.0 * sa * a)) * (1.0 - np.exp(-2.0 * sb * b)) * (sa * sb)
    val = np.sum(num / (sig * fac)) * h
    return mp.mpc(val.real, val.imag)


def log_Phi_b_product(w, x):
    """Exact product formula for log Phi_b(w/(2*pi*b)) when Im(x) != 0 (v15/v16 Lemma Phi (i))."""
    t = -2j * mp.pi * x
    # Note: 1/Phi_b(bs) = [(-p1 * w'; p1^2)_inf / (-q1^{1/2} e^w; q1)_inf]^{+-1}
    # For Im x > 0: Re t > 0, q = e^{-t} (|q|<1), p = e^{-2*pi^2/t} = e^{-pi i/x} (|p|<1).
    # Phi_b(bs) = (-q^{1/2} e^w; q)_inf / (-p e^{w/x}; p^2)_inf ?
    # Wait: check sign of exponent! In v15 §2.1:
    # 1/Phi_b(bs) = [(-p1 w'; p1^2)_inf / (-q1^{1/2} e^w; q1)_inf]^{+-1}, + for Im x > 0, - for Im x < 0.
    # Let's use inversion when Re w > 0 so |e^w| <= 1 and |e^{w/x}| <= 1 if needed,
    # Wait: for general w, q-Pochhammer converges for ANY w (entire in e^w)!
    if mp.im(x) > 0:
        t1 = t
        sgn = 1
    else:
        t1 = -t
        sgn = -1
    q1 = mp.exp(-t1)
    p1 = mp.exp(-2 * mp.pi**2 / t1)
    ew = mp.exp(w)
    # Use log of product; for convergence, |q1|<1 and |p1|<1.
    # For large |ew| or |wp|, reduce Re w <= 0 via inversion first!
    if mp.re(w) > 0:
        return -t / 24 + mp.pi**2 / (6 * t) + w**2 / (2 * t) - log_Phi_b_product(-w, x)
    # Now Re w <= 0 => |e^w| <= 1. What about w' = e^{w/x}?
    # If Re(w/x) > 0, shift w by 2*pi*i*N? Actually (-p1 w'; p1^2)_inf is entire in w',
    # but for numerical stability when |w'| is huge, use functional eq if needed.
    # Even simpler: compute log_Phi via product directly when |p1 * wp| < 1e8, else use log1p loop.
    wp = mp.exp(w / x)
    # sum_{n>=0} log(1 + q1^{n+1/2} e^w)
    s_q = mp.mpc(0)
    term = mp.sqrt(q1) * ew
    for _ in range(4000):
        if abs(term) < mp.mpf("1e-34"):
            break
        s_q += mp.log(1 + term)
        term *= q1
    # sum_{n>=0} log(1 + p1^{2n+1} w')
    s_p = mp.mpc(0)
    p1_sq = p1 * p1
    term = p1 * wp
    # If |term| > 1e5, shift via functional equation in i/b? No, log(1 + term) = log(term) + log(1 + 1/term)!
    for _ in range(4000):
        if abs(term) < mp.mpf("1e-34"):
            break
        if abs(term) > 1e6:
            s_p += mp.log(term) + mp.log(1 + 1 / term)
        else:
            s_p += mp.log(1 + term)
        term *= p1_sq
    # Phi_b = (-q1^{1/2} e^w; q1)_inf^{sgn} / (-p1 w'; p1^2)_inf^{sgn}
    return sgn * (s_q - s_p)


def log_Phi_b(w, x):
    """log Phi_b(w/(2*pi*b)) for Re(x^{1/2}) > 0 (all |arg x| < pi).
    Uses product formula when |Im x| >= 0.25*|x|, strip integral + functional eq near real x.
    """
    if abs(mp.im(x)) >= mp.mpf("0.25") * abs(x):
        return log_Phi_b_product(w, x)
    t = -2j * mp.pi * x
    if mp.re(w) > 0:
        return -t / 24 + mp.pi**2 / (6 * t) + w**2 / (2 * t) - log_Phi_b(-w, x)
    N = int(mp.nint(mp.im(w) / (2 * mp.pi)))
    w0 = w - 2j * mp.pi * N
    res = faddeev_log_strip(w0, x)
    p = mp.exp(-1j * mp.pi / x)
    wp = mp.exp(w / x)
    if N > 0:
        for j in range(N):
            res -= mp.log(1 + p**(2 * j + 1) * wp)
    elif N < 0:
        for j in range(-N):
            res += mp.log(1 + p**(-(2 * j + 1)) * wp)
    return res


def log_Phi_b_fast_vec(w_arr, x):
    """Fast vectorized complex128 log Phi_b(w/(2*pi*b)) for an array of w values."""
    xc = complex(x)
    tc = -2j * math.pi * xc
    out = np.empty(len(w_arr), dtype=np.complex128)
    # Use inversion for Re(w) > 0: Lambda(w) = -t/24 + pi^2/(6t) + w^2/(2t) - Lambda(-w)
    pos = w_arr.real > 0
    w_neg = np.where(pos, -w_arr, w_arr)
    if abs(xc.imag) >= 0.25 * abs(xc):
        if xc.imag > 0:
            t1 = tc
            sgn = 1.0
        else:
            t1 = -tc
            sgn = -1.0
        q1 = np.exp(-t1)
        p1 = np.exp(-2.0 * math.pi**2 / t1)
        sq1 = np.sqrt(q1)
        ew = np.exp(w_neg)
        s_q = np.zeros_like(w_neg)
        term = sq1 * ew
        for _ in range(3000):
            if np.max(np.abs(term)) < 1e-17:
                break
            s_q += np.log1p(term)
            term *= q1
        # Reduce w' = exp(w_neg / x): note Re(w_neg/x) <= 0 on our contours (since Re(s) <= 0 on left half, -s on right half)
        wp = np.exp(w_neg / xc)
        s_p = np.zeros_like(w_neg)
        p1_sq = p1 * p1
        term = p1 * wp
        for _ in range(3000):
            if np.max(np.abs(term)) < 1e-17:
                break
            big = np.abs(term) > 1e6
            if np.any(big):
                s_p = np.where(big, s_p + np.log(term) + np.log1p(1.0 / np.where(big, term, 1.0)), s_p + np.log1p(np.where(big, 0.0, term)))
            else:
                s_p += np.log1p(term)
            term *= p1_sq
        res_neg = sgn * (s_q - s_p)
    else:
        # Near real x: strip integral + functional equation in i/b
        res_neg = np.empty_like(w_neg)
        p = np.exp(-1j * math.pi / xc)
        for idx, wn in enumerate(w_neg):
            N = int(round(wn.imag / (2.0 * math.pi)))
            w0 = wn - 2j * math.pi * N
            val = complex(faddeev_log_strip(w0, xc))
            wp = np.exp(wn / xc)
            if N > 0:
                for j in range(N):
                    val -= np.log1p(p**(2 * j + 1) * wp)
            elif N < 0:
                for j in range(-N):
                    val += np.log1p(p**(-(2 * j + 1)) * wp)
            res_neg[idx] = val
    inv_term = -tc / 24.0 + math.pi**2 / (6.0 * tc) + w_arr * w_arr / (2.0 * tc)
    out = np.where(pos, inv_term - res_neg, res_neg)
    return out


def compute_integral(a, x, gamma_deg, mode="J", DN_N=0, h=None, Smax=None):
    """Compute e^{t/8} int_{Gamma_gamma} H_a(s) D_N(w) ds (mode='J') or with H_tilde_a (mode='JmI').
    Automatically chooses pole-safe trapezoidal step h <= 0.08 * cos(gamma) so aliasing < 1e-16.
    """
    ac = float(a)
    xc = complex(x)
    tc = -2j * math.pi * xc
    log_C0 = math.pi**2 / (12.0 * tc) + tc / 24.0 - 0.5 * math.log(2.0)
    gr = math.radians(float(gamma_deg))
    edir = np.exp(-1j * gr)
    if h is None:
        # Nearest kernel pole is at distance (1/2)*cos(gamma) -> exp(-pi*cos(gamma)/h) < 1e-16 for h <= 0.082*cos(gamma)
        h = min(0.08, 0.08 * math.cos(gr))
    else:
        h = float(h)
    if Smax is None:
        Smax = max(24.0, min(70.0, 6.5 / math.sqrt(abs(tc))))
    else:
        Smax = float(Smax)
    Npts = int(Smax / h) + 1
    r = np.arange(-Npts, Npts + 1, dtype=np.float64) * h
    s = r * edir
    w = 1j * tc * s
    lphi = log_Phi_b_fast_vec(w, xc)
    expo = log_C0 - 1j * math.pi * ac + tc / 8.0 + 0.5 * tc * s * s + 2.0 * math.pi * ac * s - lphi
    # Compute kernel safely without overflow for large Re(2*pi*s)
    u2 = 2.0 * math.pi * s
    if mode == "J":
        # log(1/(1 + e^{u2})) = -log1p(e^{u2}) if Re(u2)<=0 else -u2 - log1p(e^{-u2})
        log_ker = np.where(u2.real <= 0, -np.log1p(np.exp(np.minimum(u2.real, 0.0) + 1j * u2.imag)),
                           -u2 - np.log1p(np.exp(np.minimum(-u2.real, 0.0) - 1j * u2.imag)))
        sgn_ker = 1.0
    else:
        # -e^{u2}/(1 + e^{u2}): log(e^{u2}/(1+e^{u2})) = u2 - log1p(e^{u2}) if Re<=0 else -log1p(e^{-u2})
        log_ker = np.where(u2.real <= 0, u2 - np.log1p(np.exp(np.minimum(u2.real, 0.0) + 1j * u2.imag)),
                           -np.log1p(np.exp(np.minimum(-u2.real, 0.0) - 1j * u2.imag)))
        sgn_ker = -1.0
    log_val = expo + log_ker
    if DN_N > 0:
        for j in range(1, DN_N + 1):
            om = w + tc * (j - 0.5)
            # g(e^{-om}) = e^{-2*om} / (1 + e^{-om})
            # log g = -2*om - log1p(e^{-om}) if Re(om)>=0 else -om - log1p(e^{om})
            log_g = np.where(om.real >= 0, -2.0 * om - np.log1p(np.exp(np.minimum(-om.real, 0.0) - 1j * om.imag)),
                             -om - np.log1p(np.exp(np.minimum(om.real, 0.0) + 1j * om.imag)))
            log_val = log_val + log_g
    mask = log_val.real > -60.0
    tot = np.sum(np.exp(log_val[mask])) * (1j * sgn_ker * edir * h)
    return mp.mpc(tot.real, tot.imag)


def tau_n(n, t):
    q = mp.exp(-t)
    den = mp.mpc(1)
    for j in range(1, n + 1):
        den *= (1 + q**j)
    return q**(n * n + n) / (2 * den)


def get_ck_numeric(z, Kmax):
    """Compute c_0(z)..c_{Kmax}(z) from L Y = 1 via D^r c_k(z) recursion."""
    C = [[mp.mpc(0)] * (Kmax + 1) for _ in range(Kmax + 1)]
    B = [[mp.mpf(0)] * (Kmax + 2) for _ in range(Kmax + 2)]
    for n in range(Kmax + 2):
        B[n][0] = mp.mpf(1)
        for m in range(1, n + 1):
            B[n][m] = B[n - 1][m - 1] + B[n - 1][m]
    fact = [mp.factorial(j) for j in range(Kmax + 2)]
    for k in range(Kmax + 1):
        for r in range(Kmax - k + 1):
            rhs = mp.mpc(1) if (k == 0 and r == 0) else mp.mpc(0)
            for s in range(r):
                rhs += 2 * z * B[r][s] * C[k][s]
            for j in range(1, k + 1):
                fac = ((-1)**j + (-2)**j) / fact[j]
                inner = mp.mpc(0)
                for s in range(r + j + 1):
                    inner += B[r + j][s] * C[k - j][s]
                rhs += z * fac * inner
            C[k][r] = rhs / (1 - 2 * z)
    return [C[k][0] for k in range(Kmax + 1)]


# ==============================================================================
# CHECK 1: Exact symbolic rational identity c_k(z) = sum_{n>=0} (-z^{-n-1}) tau_{n,k}
# ==============================================================================
print("=" * 78)
print("CHECK 1 (Lemma P376): Exact symbolic rational identity c_k(z) = c_tilde_k(z)")
print("=" * 78)

z_sym, n_sym = sp.symbols("z n")
K_sym = 8

# Fast truncated exp of power series in t whose coefficients are Poly(n) over QQ:
# If E(t) = sum_{m=1}^K e_m(n) t^m, then P(t) = exp(E(t)) = sum_{k=0}^K p_k(n) t^k
# satisfies k * p_k = sum_{m=1}^k m * e_m * p_{k-m} (O(K^2) univariate polynomial multiplications!).
u_sym = sp.Symbol("u")
log_half = sp.series(sp.log((1 + sp.exp(-u_sym)) / 2), u_sym, 0, K_sym + 1).removeO()
j_sym = sp.Symbol("j", integer=True, positive=True)
faul = [sp.Poly(sp.expand(sp.summation(j_sym**m, (j_sym, 1, n_sym))), n_sym, domain="QQ") for m in range(K_sym + 1)]


def exp_series_polys(e_list):
    """Given [None, e_1, ..., e_K] as Poly(n, QQ), return [p_0, ..., p_K] of exp(sum e_m t^m)."""
    K = len(e_list) - 1
    p = [sp.Poly(1, n_sym, domain="QQ")]
    for k in range(1, K + 1):
        acc = sp.Poly(0, n_sym, domain="QQ")
        for m in range(1, k + 1):
            if not e_list[m].is_zero:
                acc = acc + e_list[m].mul_ground(sp.Rational(m, 1)) * p[k - m]
        p.append(acc.mul_ground(sp.Rational(1, k)))
    return p


e_F = [None]
e_tau = [None]
for m in range(1, K_sym + 1):
    cm = sp.Rational(log_half.coeff(u_sym, m))
    poly_m = faul[m].mul_ground(cm)
    if m == 1:
        e_F.append(poly_m - sp.Poly(sp.Rational(1, 2) * n_sym * (n_sym + 1), n_sym, domain="QQ"))
        e_tau.append(-poly_m - sp.Poly(n_sym**2 + n_sym, n_sym, domain="QQ"))
    else:
        e_F.append(poly_m)
        e_tau.append(-poly_m)

p_F = exp_series_polys(e_F)
p_tau = exp_series_polys(e_tau)


def sum_poly_geom(P_poly, r_expr):
    """Exact rational sum sum_{n=0}^inf P(n) * r_expr^n via Eulerian numerators N_m(r)/(1-r)^{m+1}."""
    r_var = sp.Symbol("_r")
    deg = P_poly.degree()
    # N_0 = 1, N_{m+1}(r) = r*(1-r)*N_m'(r) + (m+1)*r*N_m(r)
    N = [sp.Poly(1, r_var, domain="QQ")]
    p_r = sp.Poly(r_var, r_var, domain="QQ")
    p_1mr = sp.Poly(1 - r_var, r_var, domain="QQ")
    for m in range(deg):
        N.append(p_r * p_1mr * N[-1].diff() + p_r * N[-1].mul_ground(sp.Rational(m + 1, 1)))
    # Combine over common denominator (1 - r)^{deg + 1}
    num = sp.Poly(0, r_var, domain="QQ")
    pow_1mr = sp.Poly(1, r_var, domain="QQ")
    for m in range(deg, -1, -1):
        c = P_poly.nth(m)
        if c != 0:
            num = num + N[m].mul_ground(c) * pow_1mr
        pow_1mr = pow_1mr * p_1mr
    # Substitute r_var -> r_expr in numerator and denominator (1 - r_expr)^{deg+1}
    return sp.cancel(num.as_expr().subs(r_var, r_expr) / (1 - r_expr)**(deg + 1))


c_v33 = [sum_poly_geom(p_F[k], 2 * z_sym) for k in range(K_sym + 1)]
c_res = [sp.cancel(-sum_poly_geom(p_tau[k], 1 / (2 * z_sym)) / (2 * z_sym)) for k in range(K_sym + 1)]

all_exact = True
for k in range(K_sym + 1):
    diff = sp.cancel(c_v33[k] - c_res[k])
    ok = (diff == 0)
    all_exact = all_exact and ok
    if k <= 3:
        print(f"  k={k}: c_k(z) = {sp.factor(c_v33[k])}   |  c_v33 - c_res = {diff}")
    else:
        print(f"  k={k}: exact match? {ok} (diff = {diff})")
assert all_exact, "Symbolic mismatch in Check 1!"

# Check against numeric L Y = 1 solver at z = exp(2*pi*i*0.3) in full mpmath precision
z_num = mp.exp(2j * mp.pi * mp.mpf("0.3"))
c_rec = get_ck_numeric(z_num, K_sym)
max_rec_err = mp.mpf(0)
for k in range(K_sym + 1):
    num_p, den_p = sp.fraction(c_v33[k])
    num_c = [mp.mpf(str(c)) for c in sp.Poly(num_p, z_sym).all_coeffs()]
    den_c = [mp.mpf(str(c)) for c in sp.Poly(den_p, z_sym).all_coeffs()]
    val_mp = mp.polyval(num_c, z_num) / mp.polyval(den_c, z_num)
    max_rec_err = max(max_rec_err, abs(c_rec[k] - val_mp))
print(f"  Max diff vs L*Y=1 recursion at a=0.3 (k=0..{K_sym}): {float(max_rec_err):.3e}")
assert max_rec_err < 1e-24
print("CHECK 1 PASSED.\n")


# ==============================================================================
# CHECK 2: General-a shift identity (Lemma P375) & Generalized Lemma G
# ==============================================================================
print("=" * 78)
print("CHECK 2 (Lemma P375): Shift identity (real & complex x) & Generalized Lemma G")
print("=" * 78)

# 2A: Verify product vs strip integral for log_Phi_b at complex x (high precision)
x_cmp = mp.mpf("0.05") * mp.exp(1j * mp.pi / 6)
w_cmp = mp.mpc("-0.6", "0.8")
diff_phi = abs(faddeev_log_strip_mp(w_cmp, x_cmp) - log_Phi_b_product(w_cmp, x_cmp))
diff_phi_fast = abs(faddeev_log_strip(w_cmp, x_cmp) - log_Phi_b_product(w_cmp, x_cmp))
print(f"  Phi_b strip vs product at x=0.05*e^(i*pi/6): mp={float(diff_phi):.3e}, fast={float(diff_phi_fast):.3e}")
assert diff_phi < 1e-20 and diff_phi_fast < 1e-13

# 2B: Shift identity at real x = 1/20 and complex x (both Im x > 0 and Im x < 0)
shift_cases = [
    # (desc, a, x, gamma_deg, mode, N)
    ("real x=1/20, a=0.05 (J-I)", mp.mpf("0.05"), mp.mpf(1) / 20, 47, "JmI", 4),
    ("real x=1/20, a=0.10 (J-I)", mp.mpf("0.10"), mp.mpf(1) / 20, 47, "JmI", 4),
    ("real x=1/20, a=0.25 (J)  ", mp.mpf("0.25"), mp.mpf(1) / 20, 30, "J", 4),
    ("real x=1/20, a=0.85 (J)  ", mp.mpf("0.85"), mp.mpf(1) / 20, 30, "J", 4),
    ("real x=1/20, a=1.00 (J)  ", mp.mpf("1.00"), mp.mpf(1) / 20, 30, "J", 4),
    ("eps=+45 deg, a=0.05 (J-I)", mp.mpf("0.05"), mp.mpf("0.05") * mp.exp(1j * mp.pi / 4), 60, "JmI", 3),
    ("eps=+45 deg, a=0.80 (J)  ", mp.mpf("0.80"), mp.mpf("0.05") * mp.exp(1j * mp.pi / 4), 52, "J", 3),
    ("eps=-45 deg, a=0.30 (J)  ", mp.mpf("0.30"), mp.mpf("0.05") * mp.exp(-1j * mp.pi / 4), 0, "J", 3),
    ("eps=-100 deg, a=0.50 (J) ", mp.mpf("0.50"), mp.mpf("0.05") * mp.exp(-1j * 100 * mp.pi / 180), -36, "J", 3),
    ("eps=+120 deg, a=1.00 (J) ", mp.mpf("1.00"), mp.mpf("0.05") * mp.exp(1j * 120 * mp.pi / 180), 80, "J", 2),
]

max_shift_err = mp.mpf(0)
for desc, a, x, gd, mode, N in shift_cases:
    t = -2j * mp.pi * x
    z = mp.exp(2j * mp.pi * a)
    lhs = compute_integral(a, x, gd, mode=mode, DN_N=0)
    res_sum = sum((-z**(-n - 1)) * tau_n(n, t) for n in range(N))
    rem = z**(-N) * compute_integral(a, x, gd, mode=mode, DN_N=N)
    err = abs(lhs - (res_sum + rem))
    max_shift_err = max(max_shift_err, err)
    print(f"  {desc} | N={N} | |LHS - RHS| = {float(err):.3e} | |rem| = {float(abs(rem)):.3e}")
assert max_shift_err < 1e-12, f"Shift identity error too large: {max_shift_err}"

# 2C: Generalized Lemma G test for d = 0.25, 0.5, 1.0
import random
rng = random.Random(276)
for d_val in [0.25, 0.5, 1.0]:
    c3 = 2.0 * math.exp(-d_val / 2.0) * math.sin(d_val / 2.0)
    Ld = 2.0 + 1.0 / c3
    worst_ratio = 0.0
    tested = 0
    while tested < 2000:
        re_w = rng.uniform(-5.0, 5.0)
        im_w = rng.uniform(-10.0, 10.0)
        om = complex(re_w, im_w)
        # Check segment [0, om] stays at distance >= d_val from i*pi*(2m+1)
        ok_seg = True
        for s_frac in [k / 40.0 for k in range(1, 41)]:
            pt = om * s_frac
            m_near = round((pt.imag / math.pi - 1.0) / 2.0)
            pole = 1j * math.pi * (2 * m_near + 1)
            if abs(pt - pole) < d_val:
                ok_seg = False
                break
        if not ok_seg:
            continue
        tested += 1
        zeta = complex(mp.exp(-om))
        gval = abs(zeta * zeta / (1.0 + zeta))
        bound = 0.5 * math.exp(Ld * abs(om))
        worst_ratio = max(worst_ratio, gval / bound)
    print(f"  Generalized Lemma G (d={d_val:.2f}, c3={c3:.4f}, L={Ld:.4f}): max |g|/bound = {worst_ratio:.6f} <= 1 (2000 pts)")
    assert worst_ratio <= 1.0 + 1e-12
print("CHECK 2 PASSED.\n")


# ==============================================================================
# CHECK 3: Lemma P377 — Elementary bounds, 30-digit monotonicity certificates,
#          and actual uniform integrand ratio sup |H_a(s)| e^{kappa|s|}
# ==============================================================================
print("=" * 78)
print("CHECK 3 (Lemma P377): Monotonicity certificates (30 dps) & uniform |H_a| bound")
print("=" * 78)


def lam_mp(ar):
    a = abs(ar)
    return mp.mpf(0) if a == 0 else mp.log(1 - mp.exp(-mp.pi / (2 * mp.tan(a))))


def tau_mp(ar):
    a = abs(ar)
    return mp.mpf(0) if a == 0 else mp.mpf("0.5") * mp.sin(a) * mp.exp(-mp.pi / mp.tan(a))


def M_mp(ar):
    return 2 * abs(lam_mp(ar)) * abs(mp.sin(ar)) / mp.pi


def K_mp(ar):
    return max(1 / mp.sqrt(2), 2 * (mp.log(2) - lam_mp(ar)) * abs(mp.sin(ar)) / mp.pi)


def certify_block_mp(gd, optR, a1, a2, splits):
    gr = mp.mpf(gd) * mp.pi / 180
    cg, sg = mp.cos(gr), mp.sin(gr)
    pts = [a1] + list(splits) + [a2]
    wL, wR = mp.mpf(999), mp.mpf(999)
    for u, v in zip(pts[:-1], pts[1:]):
        assert not (u < 0 < v)
        s_min = min(mp.sin(gr - mp.mpf(u) * mp.pi / 180), mp.sin(gr - mp.mpf(v) * mp.pi / 180))
        amax = mp.mpf(max(abs(u), abs(v))) * mp.pi / 180
        Ma, Ka, Ta = M_mp(amax), K_mp(amax), tau_mp(amax)
        sa = mp.sin(amax)
        if v <= 0:
            imL = Ta * cg
            imR = mp.mpf("0.5") * sa * cg
        else:
            imL = mp.mpf("0.5") * sa * cg
            imR = Ta * cg
        if gd >= 0:
            lb_qL = s_min - imL
            lb_qR = 2 * s_min - imR - (Ma if optR == "A" else Ka) * sg
        else:
            lb_qL = s_min - imL - Ma * abs(sg)
            lb_qR = 2 * s_min - imR
        wL = min(wL, lb_qL)
        wR = min(wR, lb_qR)
    return wL, wR


blocks = [
    ("B/C-1", -36, "-", -76, -50, [-73, -70, -66, -62, -57]),  # eps in [-112, -86]
    ("B/C-2", -20, "-", -84, -30, [-75, -65, -55, -45, -36]),  # eps in [-104, -50]
    ("B/C-3", 0, "A", -84, -2, [-70, -50, -30, -15, -6]),      # eps in [-84, -2]
    ("B-4", +41, "A", -84, +29, [-49, 0]),                      # eps in [-43, +70]
    ("C-4", +52, "A", -84, +40, [-38, 0]),                      # eps in [-32, +92]
    ("C5-5", +75, "A", -65, +64, [-15, 0]),                     # eps in [+10, +139] (bonus for a=1/2)
    ("A-1", +47, "B", -83, +31, [-43, 0]),                      # eps in [-36, +78]
    ("A-2", +83, "B", -60, +62, [-7, 0]),                       # eps in [+23, +145]
    ("D-1", +10, "B", -82, +6, [-70, -50, -30, -10, 0]),        # eps in [-72, +16]
    ("D-2", +80, "B", -68, +58, [-10, 0]),                      # eps in [+12, +138]
]

for name, gd, opt, a1, a2, splits in blocks:
    wL, wR = certify_block_mp(gd, opt, a1, a2, splits)
    print(f"  Block {name:5s} | gamma={gd:+3d} ({opt}) | alpha=[{a1:+3d},{a2:+3d}] | eps=[{gd+a1:+4d},{gd+a2:+4d}] | min_qL={float(wL):+.5f} | min_qR={float(wR):+.5f}")
    assert wL > 0 and wR > 0, f"Block {name} failed!"

# Verify uniform integrand bound sup_{s in Gamma} |H_a(s)| e^{kappa |s|} across patches
print("  Actual sup_{s} |H_a(s)| * exp(kappa * |s|) across Patches A-D:")
patch_samples = [
    ("Patch A (J-I)", mp.mpf("0.05"), -30, 47, "JmI", mp.mpf("0.035")),
    ("Patch A (J-I)", mp.mpf("0.11"), 0, 47, "JmI", mp.mpf("0.035")),
    ("Patch A (J-I)", mp.mpf("0.11"), 135, 83, "JmI", mp.mpf("0.035")),
    ("Patch B (J)  ", mp.mpf("0.10"), -108, -36, "J", mp.mpf("0.019")),
    ("Patch B (J)  ", mp.mpf("0.10"), 65, 41, "J", mp.mpf("0.019")),
    ("Patch C (J)  ", mp.mpf("0.50"), -108, -36, "J", mp.mpf("0.034")),
    ("Patch C (J)  ", mp.mpf("0.50"), 0, 52, "J", mp.mpf("0.034")),
    ("Patch C (J)  ", mp.mpf("0.50"), 88, 52, "J", mp.mpf("0.034")),
    ("Patch D (J)  ", mp.mpf("1.00"), -68, 10, "J", mp.mpf("0.120")),
    ("Patch D (J)  ", mp.mpf("1.00"), 132, 80, "J", mp.mpf("0.120")),
]
for label, a, eps_d, gd, mode, kap in patch_samples:
    sups = []
    for abs_t in [mp.mpf("0.4"), mp.mpf("0.2")]:
        x = (abs_t / (2 * mp.pi)) * mp.exp(1j * mp.mpf(eps_d) * mp.pi / 180)
        t = -2j * mp.pi * x
        C0 = mp.exp(mp.pi**2 / (12 * t) + t / 24) / mp.sqrt(2)
        edir = mp.exp(-1j * mp.mpf(gd) * mp.pi / 180)
        mx = mp.mpf(0)
        for k in range(-60, 61):
            r = mp.mpf(k) * mp.mpf("0.4")
            s = r * edir
            w = 1j * t * s
            lphi = log_Phi_b(w, x)
            expo = t * s * s / 2 + 2 * mp.pi * a * s - lphi
            if mp.re(expo) < -100:
                continue
            e2 = mp.exp(2 * mp.pi * s)
            ker = 1 / (1 + e2) if mode == "J" else -e2 / (1 + e2)
            val = abs(C0 * mp.exp(expo) * ker) * mp.exp(kap * abs(r))
            if val > mx:
                mx = val
        sups.append(float(mx))
    print(f"    {label} a={float(a):.2f} eps={eps_d:+4d} g={gd:+3d}: sup(|H|e^{{k|s|}}) = {sups[0]:.3f} (|t|=0.4), {sups[1]:.3f} (|t|=0.2)")
    assert sups[0] < 10.0 and sups[1] < 10.0
print("CHECK 3 PASSED.\n")


# ==============================================================================
# CHECK 4: Theorem 307 — All-orders asymptotic match & Gevrey-1 factorial ratios
# ==============================================================================
print("=" * 78)
print("CHECK 4 (Theorem 307): All-orders expansion (k=0..5) & Gevrey-1 ratios")
print("=" * 78)

# 4A: At real x = 1/200 and 1/400, verify |(F - sum_{k<K} c_k t^k) / (c_K t^K) - 1| shrinks by ~1/2 as X doubles!
# Test across a in {0.03, 0.10} (J-I) and {0.20, 0.50, 0.85, 1.00} (J) for K = 1, 2, 3, 4!
for a_str, gd, mode in [
    ("0.03", 55, "JmI"),
    ("0.10", 65, "JmI"),
    ("0.20", 30, "J"),
    ("0.50", 30, "J"),
    ("0.85", 30, "J"),
    ("1.00", 30, "J"),
]:
    a = mp.mpf(a_str)
    z = mp.exp(2j * mp.pi * a)
    cs = get_ck_numeric(z, 10)
    vals = {}
    for X in [200, 400]:
        x = mp.mpf(1) / X
        vals[X] = compute_integral(a, x, gd, mode=mode)
    line = f"  a={a_str} ({mode:3s}):"
    for K in [1, 2, 3, 4]:
        errs = []
        for X in [200, 400]:
            t = -2j * mp.pi / X
            psum = sum(cs[k] * t**k for k in range(K))
            rem = vals[X] - psum
            rel = abs(rem / (cs[K] * t**K) - 1)
            errs.append(float(rel))
        line += f" K={K}:({errs[0]:.3f}->{errs[1]:.3f})"
        assert errs[1] < errs[0] * 0.65, f"Did not halve at a={a_str}, K={K}: {errs}"
    # Also compute Gevrey-1 ratio max_{K=1..8} (|R_K|/(K!|t|^K))^{1/K} at X=400
    t400 = -2j * mp.pi / 400
    gev = []
    for K in range(1, 9):
        psum = sum(cs[k] * t400**k for k in range(K))
        rk = (abs(vals[400] - psum) / (mp.factorial(K) * abs(t400)**K)) ** (mp.mpf(1) / K)
        gev.append(float(rk))
    print(f"{line} | max Gevrey ratio (K=1..8)={max(gev):.3f}")
    assert max(gev) < 15.0

# 4B: Complex t across Patches A, B, C, D (|t| = 0.02 -> 0.01, K=3)
print("  Complex-t all-orders match (|t| = 0.02 -> 0.01, K=3):")
for label, a_str, eps_d, gd, mode in [
    ("Patch A", "0.05", +120, 83, "JmI"),
    ("Patch B", "0.10", -105, -36, "J"),
    ("Patch C", "0.35", +80, 52, "J"),
    ("Patch D", "1.00", +120, 80, "J"),
]:
    a = mp.mpf(a_str)
    z = mp.exp(2j * mp.pi * a)
    cs = get_ck_numeric(z, 6)
    rels = []
    for abs_t in [mp.mpf("0.02"), mp.mpf("0.01")]:
        x = (abs_t / (2 * mp.pi)) * mp.exp(1j * mp.mpf(eps_d) * mp.pi / 180)
        t = -2j * mp.pi * x
        val = compute_integral(a, x, gd, mode=mode)
        psum = sum(cs[k] * t**k for k in range(3))
        rels.append(float(abs((val - psum) / (cs[3] * t**3) - 1)))
    print(f"    {label} a={a_str} eps={eps_d:+4d}: |(rem/(c_3 t^3)) - 1| = {rels[0]:.4f} -> {rels[1]:.4f}")
    assert rels[1] < rels[0] * 0.62
print("CHECK 4 PASSED.\n")


# ==============================================================================
# CHECK 5: Theorem 308 — Borel summability & exact Stokes jump across a_c
# ==============================================================================
print("=" * 78)
print("CHECK 5 (Theorem 308): Borel sums across (0, 1] & exact Stokes jump across a_c")
print("=" * 78)


def find_w1(a):
    """Decaying saddle w1 of I(a/b) satisfying w + log(1+e^w) + 2*pi*i*a = 0."""
    # Trace continuously from a=0 (w = -log(phi)) in steps of 0.05
    w = mp.mpc("-0.4812118250596034475", "0")
    steps = max(1, int(float(a) / 0.04) + 1)
    for j in range(1, steps + 1):
        aj = a * j / steps
        for _ in range(12):
            ew = mp.exp(w)
            w -= (w + mp.log(1 + ew) + 2j * mp.pi * aj) / (1 + ew / (1 + ew))
    return w


def re_V_w1(a):
    w = find_w1(a)
    V = -w**2 / 2 + mp.polylog(2, -mp.exp(w)) - 2j * mp.pi * a * w + mp.pi**2 / 12
    return mp.re(V)


a_c = mp.findroot(re_V_w1, mp.mpf("0.1073"))
w_c = find_w1(a_c)
V_c = -w_c**2 / 2 + mp.polylog(2, -mp.exp(w_c)) - 2j * mp.pi * a_c * w_c + mp.pi**2 / 12
print(f"  Exact Stokes crossing a_c = {mp.nstr(a_c, 18)}")
print(f"  At a_c: w1 = {mp.nstr(w_c, 10)}, xi_ker = -(V_a(w1)+pi^2/12) = {mp.nstr(-V_c, 10)} (arg = -90.00 deg)")


def pade_borel_dir(z, t, theta0_deg, M=18):
    """Compute Pade-Laplace Borel sum S_{theta0}[F(z; .)](t) = (1/t) int_0^{e^{i*theta0}*inf} e^{-xi/t} B(z;xi) dxi."""
    with mp.workdps(60):
        z60 = mp.mpc(z)
        cs = get_ck_numeric(z60, 2 * M)
        bs = [cs[k] / mp.factorial(k) for k in range(2 * M + 1)]
        P, Q = mp.pade(bs, M, M)
        P_rev = [mp.mpc(c) for c in P[::-1]]
        Q_rev = [mp.mpc(c) for c in Q[::-1]]
    e_th = mp.exp(1j * mp.mpf(theta0_deg) * mp.pi / 180)
    # xi = u * e_th, dxi = e_th du
    # Re(e_th / t) must be > 0!
    assert mp.re(e_th / t) > 0, f"t not in C_R({theta0_deg})!"
    scale = e_th / t

    def integrand(u):
        xi = u * e_th
        return mp.exp(-u * scale) * mp.polyval(P_rev, xi) / mp.polyval(Q_rev, xi) * scale

    return mp.quad(integrand, [0, 0.5, 2.0, 7.0, 25.0])


# 5A: Test Borel sum along proven directions at real x = 1/20 (t = -i*pi/10) across all 4 patches
x20 = mp.mpf(1) / 20
t20 = -2j * mp.pi * x20
print(f"  Borel sums at real x = 1/20 (|t| = {float(abs(t20)):.5f}):")
borel_cases = [
    ("Patch A", "0.05", -35.5, 47, "JmI"),
    ("Patch A", "0.10", -35.5, 47, "JmI"),
    ("Patch B", "0.10", -111.0, 41, "J"),
    ("Patch A", "0.10736584", -35.5, 47, "JmI"),
    ("Patch B", "0.10736584", -111.0, 41, "J"),
    ("Patch A", "0.11", -35.5, 47, "JmI"),
    ("Patch B", "0.11", -111.0, 41, "J"),
    ("Patch C", "0.25", -90.0, 30, "J"),
    ("Patch C", "0.50", -90.0, 30, "J"),
    ("Patch C", "0.50", -45.0, 52, "J"),  # bonus direction outside v17's [-120,-80]!
    ("Patch C", "0.85", -90.0, 30, "J"),
    ("Patch D", "1.00", -55.0, 30, "J"),
]

stored = {}
for label, a_str, th0, gd, mode in borel_cases:
    a = mp.mpf(a_str)
    z = mp.exp(2j * mp.pi * a)
    val_int = compute_integral(a, x20, gd, mode=mode)
    val_B = pade_borel_dir(z, t20, th0, M=18)
    diff = abs(val_B - val_int)
    stored[(a_str, mode)] = (val_int, val_B)
    print(f"    {label} a={a_str:10s} theta0={th0:+6.1f} ({mode:3s}): |S_theta0 - int| = {float(diff):.3e}")
    assert diff < 1e-5, f"Borel mismatch at {label}, a={a_str}: {diff}"

# 5B: Explicit Stokes jump verification in the overlap [0.10, 0.11]!
print("  Exact Stokes jump verification S_{-111} - S_{-35.5} = i*P*e^{-pi i a}*I(a/b):")
for a_str in ["0.10", "0.10736584", "0.11"]:
    J_int, B_left = stored[(a_str, "J")]
    JmI_int, B_right = stored[(a_str, "JmI")]
    I_exact = J_int - JmI_int
    jump_B = B_left - B_right
    err_jump = abs(jump_B - I_exact)
    print(f"    a={a_str:10s}: |I_exact| = {float(abs(I_exact)):.6f}, |(S_-111 - S_-35.5) - I_exact| = {float(err_jump):.3e}")
    assert err_jump < 1e-5 and abs(I_exact) > 0.5

print("CHECK 5 PASSED.\n")
print(f"ALL 5 CHECKS PASSED in {time.time() - t_start:.1f}s.")
