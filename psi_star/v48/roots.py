"""Addendum v48.  O(q) = sum_m q^(m(m+1)/2)/(q^2;q^2)_m  near a root of unity:  q = zeta e^(-w),  zeta = e(p/N).
   Split m = L k + r  (N' = order of zeta^2, L = the smallest multiple of N' with N | L^2, t = L/N').  With Q = e^(-h), h = 2 L w:
       zeta^(m(m+1)/2) = zeta^(r(r+1)/2) s^k,   s = zeta^(L(L+2r+1)/2),
       q^(m(m+1)/2)   -> Q^(A k^2/2 + B k + r(r+1)/(4L)),   A = L/2, B = (2r+1)/4,
       1/(q^2;q^2)_m  = [1/(q^2;q^2)_inf] prod_(j=1..L) (c_j Q^(a_j + k); Q)_inf,   c_j = zeta^(2j), a_j = j/L + [j <= r].
   The summand vanishes at k = -1, -2, ... (the factor j = L), so by Poisson the sum over k is a sum over n of integrals over the whole line with
   s^k -> e^(-lam_n u/h), lam_n = log s + 2 pi i n, u = -h k.  Each integral is expanded at a saddle of
       Phi(u) = - sum_j Li_2(c_j e^u) - A u^2/2 - lam u,      e^(u0) = x0,   (1 - x0^N')^t = (+-) s x0^(L/2).
   series():  the Laplace expansion at one saddle to any order (ball arithmetic, python-flint), by the recursion  i F_i = sum_k k E_k F_(i-k)  for exp of
   a series in t = sqrt(h) whose coefficients are polynomials in v = (u - u0)/t.
   candidates(): all saddles for all residues r, each with its exponent E (coefficient of 1/w), constant C and series 1 + d_1 w + ...:
       contribution = C e^(E/w) (1 + d_1 w + d_2 w^2 + ...).
   Which of them are present in a given direction of w is decided numerically in s1_select.py."""
from fractions import Fraction as Fr
from functools import lru_cache
from math import comb, gcd
import cmath
from flint import acb, arb, acb_poly, ctx

@lru_cache(None)
def bern(n):
    if n == 0: return Fr(1)
    return -sum(comb(n + 1, j)*bern(j) for j in range(n))/(n + 1)
def bernpoly(k, x): return sum(comb(k, j)*bern(j)*x**(k - j) for j in range(k + 1))
def cq(fr): return acb(fr.numerator)/fr.denominator
def e(fr):
    fr = Fr(fr) % 1
    return (acb(0, 2)*acb.pi()*cq(fr)).exp()
def mid(z): return acb(z.real.mid(), z.imag.mid())
def dedekind(h, k):
    s = Fr(0)
    for mu in range(1, k):
        x = Fr(h*mu, k); f = x - (x.numerator//x.denominator)
        if f != 0: s += Fr(mu, k)*(f - Fr(1, 2))
    return s

def series(A, B, lam, factors, x0, order, cutsafe=True):
    """sum_k s^k Q^(A k^2/2 + B k) prod_f (c_f Q^(a_f + k); Q)_inf  ~  (1/h) e^(Phi0/h) g0 sqrt(2 pi h/D) (1 + a_1 h + ... + a_order h^order)
       factors: list of (c (acb), a (Fraction));  A, B Fractions;  lam, x0 acb."""
    S = 2*order
    nf = len(factors)
    ys = []                                              # Taylor coefficients of y_f(u0 + d) = c x/(1 - c x), y' = y(1 + y)
    for c, a in factors:
        y = [c*x0/(1 - c*x0)]
        for n in range(S + 3):
            conv = acb(0)
            for i in range(n + 1): conv += y[i]*y[n - i]
            y.append((y[n] + conv)/(n + 1))
        ys.append(y)
    u0 = mid(x0).log() if cutsafe else x0.log()
    dPhi = -cq(A)*u0 - lam; Phi0 = -cq(A)*u0*u0/2 - lam*u0; D = cq(A); lg0 = cq(B)*u0
    for (c, a), y in zip(factors, ys):
        lg = mid(1 - c*x0).log() if cutsafe else (1 - c*x0).log()
        dPhi += lg; Phi0 -= (mid(c*x0) if cutsafe else c*x0).polylog(2); D += y[0]; lg0 += cq(bernpoly(1, 1 - a))*lg
    E = [[acb(0)]*(3*i + 1) for i in range(S + 1)]       # E[i][j]: coefficient of t^i v^j
    for j in range(3, S + 3):                            # Phi/h beyond the Gaussian: Phi^(j)/j! = - sum_f y_(f,j-2)/(j(j-1))
        E[j - 2][j] -= sum((y[j - 2] for y in ys), acb(0))/(j*(j - 1))
    E[1][1] += cq(B)
    for (c, a), y in zip(factors, ys):
        b1 = cq(bernpoly(1, 1 - a))
        for j in range(1, S + 1): E[j][j] -= b1*y[j - 1]/j
        k = 2
        while 2*k - 2 <= S:
            bk = bernpoly(k, 1 - a)
            if bk != 0:
                cf = -cq(bk); fk = 1
                for i in range(2, k + 1): fk *= i
                cf = cf/fk
                ff = 1                                   # (k-2+j)!/j!
                for i in range(1, k - 1): ff *= i
                for j in range(0, S - (2*k - 2) + 1):
                    E[2*k - 2 + j][j] += cf*ff*y[k - 2 + j]
                    ff = ff*(k - 1 + j)//(j + 1) if (ff*(k - 1 + j)) % (j + 1) == 0 else Fr(ff*(k - 1 + j), j + 1)
            k += 1
    Ep = [acb_poly([x if not isinstance(x, Fr) else cq(x) for x in row]) for row in E]
    F = [acb_poly([1])]
    for i in range(1, S + 1):
        acc = acb_poly([0])
        for k in range(1, i + 1): acc += Ep[k]*F[i - k]*k
        F.append(acc*(acb(1)/i))
    out = []
    for n in range(1, order + 1):
        P = F[2*n]; val = acb(0); df = acb(1); Dp = acb(1)
        for j in range(0, P.degree() + 1, 2):
            if j > 0: df = df*(j - 1); Dp = Dp*D
            val += P[j]*df/Dp
        out.append(val)
    return dict(dPhi=dPhi, Phi0=Phi0, D=D, g0=lg0.exp(), a=out)

def setup(p, N):
    Np = N//gcd(N, 2); L = Np
    while (L*L) % N: L += Np
    return Np, L, L//Np

def candidates(p, N, order, residues=None, principal=False, sign=None):
    """all saddles: list of dicts r, x0, n (Poisson index), E, C, d = [1, d_1, ...] (series in w)."""
    Np, L, t = setup(p, N)
    zeta = Fr(p, N)
    hh = Fr(2*p, N); hh = hh - (hh.numerator//hh.denominator)
    omega = e(dedekind(hh.numerator, hh.denominator)/2) if hh != 0 else acb(1)       # 1/(x;x)_inf = omega sqrt(z) exp(pi(1/z - z)/(12k)) (1 + ...)
    pi = acb.pi(); out = []
    for r in (range(L) if residues is None else residues):
        es = (zeta*Fr(L*(L + 2*r + 1), 2)) % 1
        if es > Fr(1, 2): es -= 1
        lam0 = acb(0, 2)*pi*cq(es)
        factors = [(e(2*zeta*j), Fr(j, L) + (1 if j <= r else 0)) for j in range(1, L + 1)]
        A = Fr(L, 2); B = Fr(2*r + 1, 4)
        pre = e(zeta*Fr(r*(r + 1), 2)); shift = Fr(1, 12) + Fr(r*(r + 1), 2)
        seen = []
        for m in range(t):
            sig = mid(e((2*es + m)/t))
            disc = mid(mid((2 + sig)*(2 + sig) - 4).sqrt())
            for y in (((2 + sig) + disc)/2, ((2 + sig) - disc)/2):
                x1 = mid((mid(y).log()/Np).exp())
                for kk in range(Np):
                    x0 = mid(x1*e(Fr(kk, Np)))
                    d0 = -cq(A)*x0.log() - lam0
                    for c, a in factors: d0 += mid(1 - c*x0).log()
                    nn = d0/(acb(0, 2)*pi)
                    nr = float(nn.real.mid())
                    if abs(nr - round(nr)) > 1e-9 or abs(float(nn.imag.mid())) > 1e-9: continue
                    if any(abs(complex(x0) - z) < 1e-12 for z in seen): continue
                    seen.append(complex(x0))
                    lam = lam0 + acb(0, 2)*pi*round(nr)
                    zx = complex(x0)
                    if principal and not (abs(cmath.phase(zx)) < cmath.pi/(2*Np) and abs(zx) < 1 + 1e-9): continue
                    if sign is not None and (zx.imag < -1e-12) != (sign > 0) and abs(zx.imag) > 1e-12: continue
                    res = series(A, B, lam, factors, x0, order)
                    Eexp = res["Phi0"]/(2*L) + pi*pi/(12*Np*Np)
                    C = omega*pre*res["g0"]/mid(res["D"]*t).sqrt()
                    # series in w: (1 + sum a_n (2L w)^n) exp(-shift w)
                    a = [acb(1)] + [res["a"][n - 1]*(2*L)**n for n in range(1, order + 1)]
                    ex = [acb(1)]
                    for n in range(1, order + 1): ex.append(ex[-1]*(-cq(shift))/n)
                    d = [sum((a[i]*ex[n - i] for i in range(n + 1)), acb(0)) for n in range(order + 1)]
                    out.append(dict(r=r, x0=x0, n=round(nr), E=Eexp, C=C, d=d, dPhi=res["dPhi"]))
    return out

# ---- direct evaluation (mpmath)
from mpmath import mp, mpf, mpc, exp as mexp, pi as mpi
def tomp(z, digits=None):
    digits = digits or mp.dps
    return mpc(mpf(z.real.mid().str(digits, radius=False)), mpf(z.imag.mid().str(digits, radius=False)))
def direct(p, N, w, residue=None, L=None):
    """O(zeta e^(-w)) (or its part with m = r mod L), summed directly; the caller sets mp.dps high enough for the cancellation."""
    q = mexp(2j*mpi*mpf(p)/N - w); q2 = q*q
    tot = mpc(0); term = mpc(1); m = 0; q2m = mpc(1); qm = mpc(1)
    small = mpf(10)**(-mp.dps - 5); big = mpf(0)
    while True:
        if residue is None or m % L == residue: tot += term
        big = max(big, abs(term))
        m += 1; qm *= q; q2m *= q2
        term = term*qm/(1 - q2m)
        if abs(term) < small*max(abs(tot), 1) and m > 20: break
    return tot, big

def expansion(p, N, order, sign=None):
    """The expansion of O(zeta e^(-w)) in every direction |arg w| < pi/2 (selection rule of s1_select.py, s2_hyp.py: only the principal saddles):
       returns a list of (E, [c_0, c_1, ..., c_order]) with  O(zeta e^(-w)) ~ sum over the list of  e^(E/w) (c_0 + c_1 w + c_2 w^2 + ...).
       N odd: one entry, E = pi^2/(20 N^2).  N even: two entries, E = +- i Cl_2(pi/3)/(2 (N/2)^2)  (sign=+1 or -1 computes only one of them)."""
    cs = candidates(p, N, order, principal=True, sign=sign)
    groups = {}
    for c in cs:
        key = 0 if abs(complex(c["x0"]).imag) < 1e-12 else (1 if complex(c["x0"]).imag < 0 else -1)
        g = groups.setdefault(key, dict(E=c["E"], c=[acb(0)]*(order + 1)))
        g["c"] = [g["c"][k] + c["C"]*c["d"][k] for k in range(order + 1)]
    return [(groups[k]["E"], groups[k]["c"]) for k in sorted(groups, reverse=True)]
def direct_auto(p, N, w, digits=30, residue=None, L=None):
    """direct() with the working precision chosen from the size of the largest term (a first pass at 20 digits measures it)"""
    from mpmath import log10
    old = mp.dps
    try:
        mp.dps = 20
        tot, big = direct(p, N, w, residue, L)
        need = int(log10(big)) + 5
        for _ in range(2):                        # the sum itself may be much smaller than the largest term
            mp.dps = need + digits + 10
            tot, big = direct(p, N, w, residue, L)
            lost = int(log10(big/abs(tot))) + 5 if tot != 0 else need
            if lost <= need: break
            need = lost
        return tot, lost
    finally:
        mp.dps = old
