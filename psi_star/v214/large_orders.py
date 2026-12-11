#!/usr/bin/env python3
"""
Addendum v214: the large orders of the coefficients alpha_j (q = 1) and beta_j (q = -1) of the odd-even partitions.

Part A  the recipe (S) of v45/v213 in exact arithmetic to the order N (default 60), by the recursion n E_n = sum k P_k E_(n-k)
        for e^S = sum h^(n/2) E_n(x), t = sqrt(h) x; the field is Q[y]/(y^2 + y - e), e = 1 (y = (sqrt5 - 1)/2) or e = -1 (y = e^(-2 pi i/3)).
        Checks: against ../v45/formal.py to the order 10; the parity of Corollary 76 of v213 to the order N.
Part B  Observation M86: c_j = kappa * sum_{k<K} (-1)^k c_k Gamma(j-k) / S^(j-k) (the series against itself), with
        S = i Cl2(pi/3) at q = -1 and S = -2 pi^2/5 at q = 1; kappa is computed from c_j and compared with 1/(2 pi), resp. 1/pi.
Part C  Lemma P255: the saddles of the potentials on all sheets, numerically (the derivative vanishes, the values).
Part D  the same recursion with the Bernoulli terms dropped (the leading amplitude alone): its rate of growth (no check; printed).
Usage: python3 large_orders.py [N]        (about 1 minute for N = 60; python-flint, mpmath)
"""
import sys, os, time
from fractions import Fraction as Fr
from math import factorial
from flint import fmpq_poly, fmpq
from mpmath import mp, mpf, mpc, pi, sqrt, gamma, clsin, polylog, log, exp, nstr
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'v45'))
import formal
N = int(sys.argv[1]) if (__name__ == "__main__" and len(sys.argv) > 1) else 60
T0 = time.time(); ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name + (("   " + extra) if extra else "")); sys.stdout.flush()

def fq(fr): return fmpq(fr.numerator, fr.denominator)
def engine(e, N, bern=True):
    """a_j(1/2, 1/4; y), j = 0..N, as pairs (u, v) of Fractions meaning u + v*y, where y^2 = -y + e"""
    def fmul(a, b): return (a[0]*b[0] + e*a[1]*b[1], a[0]*b[1] + a[1]*b[0] - a[1]*b[1])
    M = 2*N
    # p_n(y) as integer polynomials, then reduced to the field
    pl = [[0, 1]]
    for n in range(M + 1):
        p = pl[-1]; dp = [k*p[k] for k in range(1, len(p))]
        out = [0]*(len(dp) + 2)
        for k, c in enumerate(dp): out[k + 1] += c; out[k + 2] += c
        pl.append(out)
    def red(p):
        v = (Fr(0), Fr(0))
        for c in reversed(p): v = fmul(v, (Fr(0), Fr(1))); v = (v[0] + c, v[1])
        return v
    pv = [red(p) for p in pl]
    A, B = Fr(1, 2), Fr(1, 4)
    def mono(val, deg): return (fmpq_poly([0]*deg + [fq(val[0])]), fmpq_poly([0]*deg + [fq(val[1])]))
    def padd(a, b): return (a[0] + b[0], a[1] + b[1])
    def pmul(a, b):
        qq = a[1]*b[1]
        return (a[0]*b[0] + e*qq, a[0]*b[1] + a[1]*b[0] - qq)
    zero = (fmpq_poly([0]), fmpq_poly([0]))
    P = [None]*(M + 1)
    for n in range(1, M + 1):
        t = zero
        c = pv[n]; f = Fr(-1, factorial(n + 2)); t = padd(t, mono((c[0]*f, c[1]*f), n + 2))            # phi_(n+2) = -p_n
        if n == 1: t = padd(t, mono((B, Fr(1, 2)), 1))                                                 # l_1 = B + y/2
        else:
            c = pv[n - 1]; f = Fr(1, 2*factorial(n)); t = padd(t, mono((c[0]*f, c[1]*f), n))          # l_n = p_(n-1)/2
        if bern:
            if n == 2: t = padd(t, mono((Fr(-1, 24), Fr(0)), 0))
            k = 1
            while 4*k - 2 <= n:
                m = n - 4*k + 2; c = pv[n - 2*k]; f = -formal.bernoulli(2*k)/factorial(2*k)/factorial(m)
                t = padd(t, mono((c[0]*f, c[1]*f), m)); k += 1
        P[n] = t
    E = [(fmpq_poly([1]), fmpq_poly([0]))]
    for n in range(1, M + 1):
        acc = zero
        for k in range(1, n + 1):
            pk = (P[k][0]*k, P[k][1]*k); acc = padd(acc, pmul(pk, E[n - k]))
        E.append((acc[0]*fmpq(1, n), acc[1]*fmpq(1, n)))
    d2 = Fr(1, 4) + e; Dm = (Fr(1, 2), Fr(1)); out = []
    for j in range(N + 1):
        u = Fr(0); v = Fr(0); pe = E[2*j]
        deg = max(pe[0].degree(), pe[1].degree()); df = 1
        for m in range(0, deg//2 + 1):
            if m > 0: df *= (2*m - 1)
            c = (Fr(int(pe[0][2*m].p), int(pe[0][2*m].q)), Fr(int(pe[1][2*m].p), int(pe[1][2*m].q)))
            if m % 2 == 0: w = (c[0]*df/d2**(m//2), c[1]*df/d2**(m//2))
            else:
                w = fmul(c, Dm); w = (w[0]*df/d2**((m + 1)//2), w[1]*df/d2**((m + 1)//2))
            u += w[0]; v += w[1]
        out.append((u, v))
    return out

def main():
    global N
    print("A. exact coefficients to the order %d" % N)
    co = {}
    for name, e in (("q = 1", 1), ("q = -1", -1)):
        co[name] = engine(e, N); print("     %s: done   [%.0f s]" % (name, time.time() - T0)); sys.stdout.flush()
    ok = True
    for name, e, d, yb in (("q = 1", 1, 5, (Fr(-1, 2), Fr(1, 2))), ("q = -1", -1, -3, (Fr(-1, 2), Fr(-1, 2)))):
        formal.QF.d = d; ref = formal.coeffs(Fr(1, 2), Fr(1, 4), formal.QF(*yb), 10)[0]
        for j in range(1, 11):
            u, v = co[name][j]                                   # u + v y,  y = yb[0] + yb[1] sqrt(d)
            ok &= (u + v*yb[0] == ref[j - 1].a) and (v*yb[1] == ref[j - 1].b)
    report("the recursion against formal.coeffs of v45 for j <= 10 at both points", ok)
    okp = True
    for name in co:
        for j, (u, v) in enumerate(co[name]):
            # y = -1/2 + r, r = (sqrt d)/2 times a sign: u + v y = (u - v/2) + v r; rational iff v = 0, a multiple of r iff u = v/2
            okp &= (v == 0) if j % 2 == 0 else (u == v/2)
    report("the parity (Corollary 76 of v213) for j <= %d at both points" % N, okp)

    mp.dps = 70
    V = clsin(2, pi/3)
    def tofloat(name):
        out = []
        for j, (u, v) in enumerate(co[name]):
            y = (sqrt(5) - 1)/2 if name == "q = 1" else mpc(-0.5, -sqrt(3)/2)
            out.append((mpf(u.numerator)/u.denominator + (mpf(v.numerator)/v.denominator)*y)*mpf(2)**j)
        return out
    al = tofloat("q = 1"); be = tofloat("q = -1")
    print("     alpha_1, alpha_2 = %s, %s;   beta_1, beta_2 = %s, %s" % (nstr(al[1], 15), nstr(al[2], 15), nstr(be[1], 15), nstr(be[2], 15)))

    print("B. Observation M86: the series against itself")
    def kappa(c, S, j, K):
        den = sum((-1)**k*c[k]*gamma(j - k)/S**(j - k) for k in range(K))
        return c[j]/den
    okB = True
    for name, c, S, target, tname in (("q = -1", be, mpc(0, 1)*V, 1/(2*pi), "1/(2 pi)"), ("q = 1", al, -2*pi**2/5, 1/pi, "1/pi")):
        print("     %s, S = %s" % (name, nstr(S, 12)))
        for j in sorted(set(x for x in (20, 30, 40, 50, N) if x <= N)):
            row = []
            for K in (1, 2, 4, 8, j//2):
                row.append(kappa(c, S, j, K))
            print("       j = %2d: kappa with K = 1, 2, 4, 8, j/2 terms: %s" % (j, "  ".join(nstr(x, 8 if i < 4 else 24) for i, x in enumerate(row))))
        kN = kappa(c, S, N, N//2); kN1 = kappa(c, S, N - 1, (N - 1)//2)
        err = abs(kN - target)/target
        print("       kappa(j = %d) - %s = %s (relative);   kappa(%d) - kappa(%d) = %s" % (N, tname, nstr(err, 3), N, N - 1, nstr(abs(kN - kN1), 3)))
        okB &= err < mpf(10)**(-min(15, N//4))
    report("kappa = 1/(2 pi) at q = -1 and 1/pi at q = 1, with the partner series (-1)^k c_k", okB)

    print("C. Lemma P255: the saddles on all sheets")
    mp.dps = 40
    okC = True
    def Li2(w): return polylog(2, w)
    # q = -1: Phi^(a,b)(u) = -u^2/2 + Li2(w)/2 - pi a (u + pi/2) + 2 pi^2 b, w = i e^(iu);  q = 1: Phi^(a,b)(u) = -u^2/2 + Li2(e^(iu))/2 - pi a u + 2 pi^2 b
    A1 = mpc(0, 1)*V/2; A0 = pi**2/20; ell = log((1 + sqrt(5))/2)
    for a in range(-3, 4):
        if a % 2 == 0: u = -pi*a - pi/6; w = exp(mpc(0, 1)*pi/3); val_pred = A1 + pi**2*(a*a//2 - a//2)
        else: u = -pi*a + pi/6; w = exp(-mpc(0, 1)*pi/3); val_pred = A1.conjugate() + pi**2*(a*(a - 1)//2)
        okC &= abs(mpc(0, 1)*exp(mpc(0, 1)*u) - w) < mpf(10)**(-30)
        okC &= abs(-u - mpc(0, 0.5)*log(1 - w) - pi*a) < mpf(10)**(-30)
        val = -u*u/2 + Li2(w)/2 - pi*a*(u + pi/2)
        okC &= abs(val - val_pred) < mpf(10)**(-30)
        if a % 2 == 0: u = -pi*a + mpc(0, 1)*ell; w = 2/(1 + sqrt(5)); val_pred = A0 + pi**2*a*a/2
        else: u = -pi*a - mpc(0, 1)*ell; w = -(1 + sqrt(5))/2; val_pred = -A0 + pi**2*a*a/2
        okC &= abs(exp(mpc(0, 1)*u) - w) < mpf(10)**(-30)
        okC &= abs(-u - mpc(0, 0.5)*log(1 - w) - pi*a) < mpf(10)**(-30)
        val = -u*u/2 + Li2(w)/2 - pi*a*u
        okC &= abs(val - val_pred) < mpf(10)**(-30)
    report("the saddles and their values for -3 <= a <= 3 at q = -1 and q = 1 (b = 0)", okC, "nearest differences: Cl2 = %s at q = -1, 2 pi^2/5 = %s at q = 1" % (nstr(V, 10), nstr(2*pi**2/5, 10)))

    print("D. the leading amplitude alone (the Bernoulli terms dropped)")
    Nd = min(N, 40)
    for name, e, y in (("q = -1", -1, mpc(-0.5, -sqrt(3)/2)), ("q = 1", 1, (sqrt(5) - 1)/2)):
        c0 = engine(e, Nd, bern=False)
        c = [(mpf(u.numerator)/u.denominator + (mpf(v.numerator)/v.denominator)*y)*mpf(2)**j for j, (u, v) in enumerate(c0)]
        print("     %s: |c_j/c_(j-1)|/(j-1) for j = %d, %d, %d: %s;   1/that: %s" % (name, Nd - 20, Nd - 10, Nd,
              "  ".join(nstr(abs(c[j]/c[j - 1])/(j - 1), 6) for j in (Nd - 20, Nd - 10, Nd)), "  ".join(nstr((j - 1)/abs(c[j]/c[j - 1]), 6) for j in (Nd - 20, Nd - 10, Nd))))
    print("time %.0f s" % (time.time() - T0))
    print("all checks passed:", all(ALL))

if __name__ == "__main__":
    main()
