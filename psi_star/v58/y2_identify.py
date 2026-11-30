"""Addendum v58: the function Y of v57 is a second-order mock theta function.
   Im u > 0;  R = e^(pi i u),  Rt = e^(-pi i/u);  c(u) = e^(pi i/4) u^(-1/2);  alpha = -pi i u, beta = pi i/u (alpha beta = pi^2, R = e^(-alpha), Rt = e^(-beta)).
   McIntosh's second-order functions:
     mu(q) = sum (-1)^n q^(n^2) (q;q^2)_n/(-q^2;q^2)_n^2,   A(q) = sum q^((n+1)^2) (-q;q^2)_n/(q;q^2)_(n+1)^2,
     U0(q) = sum q^(n^2) (-q;q^2)_n/(-q^4;q^4)_n,          U1(q) = sum q^((n+1)^2) (-q;q^2)_n/(-q^2;q^4)_(n+1).
   y(R) = mu(-R)/4 - A(R),   Yhat(u) = R^(-1/8) y(R)   (the Y of v57 is Y(tau) = Yhat(-tau)).
   N2(u) = k2 int_0^(i inf) g2(w) (w + u)^(-1/2) dw  (v57),   K(alpha) = int_0^inf e^(-alpha x^2/2) cosh(alpha x/2)/cosh(alpha x) dx  (McIntosh).
   (a) exact power series to q^120:  mu(q) + 4A(-q) = (q;q^2)^5 (q^2;q^2)  [= (q;q)^5/(q^2;q^2)^4],   U0 - 2 U1 = mu;  first terms of 4y, and of the termwise images at 1/q
   (b) the quoted formula (Andrews; McIntosh 2007):  q^(-1/8) A(q) = sqrt(pi/(16 alpha)) q1^(-1/8) mu(-q1) - sqrt(alpha/(2 pi)) K(alpha),  at real and complex alpha;
       and the two other formulas quoted there, with B(q) = sum q^(n(n+1)) (-q^2;q^2)_n/(q;q^2)_(n+1)^2 and J(alpha) = int_0^inf e^(-alpha x^2)/cosh(alpha x) dx:
         q^(-1/8) mu(q) = sqrt(8 pi/alpha) q1^(1/2) B(q1) + sqrt(2 alpha/pi) J(alpha/2),    q^(-1/8) A(-q) = sqrt(pi/(2 alpha)) q1^(1/2) B(-q1) - sqrt(alpha/(8 pi)) J(alpha/2)
   (c) N2(u) = sqrt2 int_0^inf e^(pi i u w^2/2) cosh(pi w/2)/cosh(pi w) dw = (alpha/pi) sqrt2 ... K(beta);   N2(u) = c(u) N2(-1/u)
   (d) the law of Y:  Yhat(u) + c(u) Yhat(-1/u) = N2(u);  the two halves  a - c m' = -N2/2,  m - c a' = N2/2  (a = R^(-1/8) A(R), m = R^(-1/8) mu(-R)/4)
   (e) the continued law of the sign-twist pair (v39, v57):  G = N + M G'  for the q-series vector  G = (t/2) V- + (1/2)[s0 + (-R;R^2)_inf y(R)] V+
   (g) a solution of the homogeneous law:  h(u) = R^(-1/8) theta(R) [(R;R^2)^8 - 16 R (-R^2;R^2)^8]/(-R;R^2)^8,  theta(R) = (-R;R^2)^5 (R^2;R^2):  h + c h' = 0;  and theta itself is even
   (f) the other side (Proposition P7 of v53, rho = -1):  for Im u < 0, Re u > 0,  F(u) = sum_{m odd > 0} (-2/m) e^(-pi i m^2 u/8)  satisfies  F(u) + c(u) F(-1/u) = N2(u)
Usage: python3 y2_identify.py [a b c d e f g]"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "v57"))
from mpmath import mp, mpf, mpc, exp, pi, sqrt, cosh, nstr, quad, qp
import w1_twist as W
I = mpc(0, 1)
parts = sys.argv[1:] or ["a", "b", "c", "d", "e", "f", "g"]
c = lambda u: exp(I*pi/4)/sqrt(u)

def ser(term, q):
    s = mpc(0); n = 0
    while True:
        t = term(n); s += t
        if n > 5 and abs(t) < mpf(10)**(-mp.dps - 6): return s
        n += 1
def mu(q): return ser(lambda n: (-1)**n*q**(n*n)*qp(q, q*q, n)/qp(-q*q, q*q, n)**2, q)
def A(q): return ser(lambda n: q**((n + 1)**2)*qp(-q, q*q, n)/qp(q, q*q, n + 1)**2, q)
def B(q): return ser(lambda n: q**(n*(n + 1))*qp(-q*q, q*q, n)/qp(q, q*q, n + 1)**2, q)
def y(R): return mu(-R)/4 - A(R)
def Yhat(u): return exp(-I*pi*u/8)*y(exp(I*pi*u))
def K(alpha):                                   # McIntosh's Mordell integral, on the real axis as defined
    X = sqrt(2*(mp.dps + 12)*mpf(2.31)/alpha.real) + 2
    return quad(lambda x: exp(-alpha*x*x/2)*cosh(alpha*x/2)/cosh(alpha*x), [0, 1, 2, 4, 8, max(X, 9)])
def J(alpha):
    X = sqrt((mp.dps + 12)*mpf(2.31)/alpha.real) + 2
    return quad(lambda x: exp(-alpha*x*x)/cosh(alpha*x), [0, 1, 2, 4, 8, max(X, 9)])
def N2(u): return W.k2*W.Pi2(-u)
def N2cosh(u): return sqrt(2)*quad(lambda w: exp(I*pi*u*w*w/2)*cosh(pi*w/2)/cosh(pi*w), [0, 1, 2, 4, 8, 16, 40])

if __name__ == "__main__":
    if "a" in parts:
        Nn = 120
        def mul(a, b):
            r = [0]*(Nn + 1)
            for i, x in enumerate(a):
                if x:
                    for j, z in enumerate(b[:Nn + 1 - i]): r[i + j] += x*z
            return r
        def inv(a):
            r = [0]*(Nn + 1); r[0] = 1
            for n in range(1, Nn + 1): r[n] = -sum(a[k]*r[n - k] for k in range(1, n + 1) if a[k])
            return r
        one = [1] + [0]*Nn
        def f1(s, j):                              # 1 + s q^j
            r = one[:]
            if 1 <= j <= Nn: r[j] += s
            return r
        def poch(s, start, step, n):               # (s q^start; q^step)_n as a series
            r = one[:]
            for i in range(n):
                if start + step*i <= Nn: r = mul(r, f1(-s, start + step*i))
            return r
        def series(term):                          # term(n) -> (sign, exponent, numerator series, denominator series)
            out = [0]*(Nn + 1); n = 0
            while True:
                sg, e, num, den = term(n)
                if e > Nn and n > 3: return out
                if e <= Nn:
                    p = mul(num, inv(den))
                    for i in range(Nn + 1 - e): out[e + i] += sg*p[i]
                n += 1
        sq = lambda a: mul(a, a)
        neg = lambda a: [(-1)**i*x for i, x in enumerate(a)]
        smu = series(lambda n: ((-1)**n, n*n, poch(1, 1, 2, n), sq(poch(-1, 2, 2, n))))
        sA = series(lambda n: (1, (n + 1)**2, poch(-1, 1, 2, n), sq(poch(1, 1, 2, n + 1))))
        sU0 = series(lambda n: (1, n*n, poch(-1, 1, 2, n), poch(-1, 4, 4, n)))
        sU1 = series(lambda n: (1, (n + 1)**2, poch(-1, 1, 2, n), poch(-1, 2, 4, n + 1)))
        odd = poch(1, 1, 2, Nn); th = mul(poch(1, 2, 2, Nn), mul(sq(sq(odd)), odd))        # (q;q^2)^5 (q^2;q^2)
        e1 = poch(1, 1, 1, Nn); e2 = inv(poch(1, 2, 2, Nn)); th2 = mul(mul(sq(sq(e1)), e1), sq(sq(e2)))
        print(f"(a) to q^{Nn}:  mu(q) + 4A(-q) = (q;q^2)^5 (q^2;q^2): {[x + 4*z for x, z in zip(smu, neg(sA))] == th};  = (q;q)^5/(q^2;q^2)^4: {th == th2};  U0 - 2 U1 = mu: {[x - 2*z for x, z in zip(sU0, sU1)] == smu}")
        y4 = [x - 4*z for x, z in zip(neg(smu), sA)]
        print("    4y(q) = mu(-q) - 4A(q) =", y4[:16])
        mu1 = series(lambda n: (1, 2*n, poch(1, 1, 2, n), sq(poch(-1, 2, 2, n))))
        A1 = series(lambda n: (1, 2*n + 1, poch(-1, 1, 2, n), sq(poch(1, 1, 2, n + 1))))
        print("    termwise at 1/q:  mu ->", mu1[:14]); print("                      A  ->", A1[:14])
        print("    mu(-1/q) - 4A(1/q) termwise ->", [x - 4*z for x, z in zip(neg(mu1), A1)][:14], " (not a sparse series)")
    mp.dps = 30
    us = [mpc("0.2", "0.9"), mpc("-0.35", "1.1"), mpc("0.5", "0.8"), mpc("0", "1"), mpc("0", "0.6")]
    if "b" in parts:
        print(f"(b) |q^(-1/8) A(q) - sqrt(pi/(16 alpha)) q1^(-1/8) mu(-q1) + sqrt(alpha/(2 pi)) K(alpha)|   ({mp.dps} digits)")
        for al in [mpf(1), mpf("2.5"), mpf("0.6"), mpc("1.3", "0.8"), mpc("0.9", "-1.1")]:
            q = exp(-al); q1 = exp(-pi*pi/al)
            d = exp(al/8)*A(q) - sqrt(pi/(16*al))*exp(pi*pi/al/8)*mu(-q1) + sqrt(al/(2*pi))*K(mpc(al))
            d1 = exp(al/8)*mu(q) - sqrt(8*pi/al)*exp(-pi*pi/al/2)*B(q1) - sqrt(2*al/pi)*J(mpc(al)/2)
            d3 = exp(al/8)*A(-q) - sqrt(pi/(2*al))*exp(-pi*pi/al/2)*B(-q1) + sqrt(al/(8*pi))*J(mpc(al)/2)
            print(f"   alpha = {nstr(al, 4)}: {nstr(abs(d), 3)};   the formula for mu: {nstr(abs(d1), 3)},  for A(-q): {nstr(abs(d3), 3)}", flush=True)
    if "c" in parts:
        print("(c) |N2 - sqrt2 int_0^inf e^(pi i u w^2/2) cosh(pi w/2)/cosh(pi w) dw|,  |N2 - sqrt(alpha/(2 pi)) K(alpha) - c sqrt(beta/(2 pi)) K(beta)|,  |N2(u) - c(u) N2(-1/u)|:")
        for u in us[:4]:
            al = -I*pi*u; be = I*pi/u; n2 = N2(u)
            print(f"   u = {nstr(u, 3)}: {nstr(abs(n2 - N2cosh(u)), 3)}, {nstr(abs(n2 - sqrt(al/(2*pi))*K(al) - c(u)*sqrt(be/(2*pi))*K(be)), 3)}, {nstr(abs(n2 - c(u)*N2(-1/u)), 3)}", flush=True)
    if "d" in parts:
        print("(d) |Yhat(u) + c(u) Yhat(-1/u) - N2(u)|,  |a - c m' + N2/2|,  |m - c a' - N2/2|,  |(m + a) - c (m + a)'|:")
        a = lambda u: exp(-I*pi*u/8)*A(exp(I*pi*u)); m = lambda u: exp(-I*pi*u/8)*mu(-exp(I*pi*u))/4
        for u in us:
            n2 = N2(u); v = -1/u
            print(f"   u = {nstr(u, 3)}: {nstr(abs(Yhat(u) + c(u)*Yhat(v) - n2), 3)}, {nstr(abs(a(u) - c(u)*m(v) + n2/2), 3)}, {nstr(abs(m(u) - c(u)*a(v) - n2/2), 3)}, {nstr(abs(m(u) + a(u) - c(u)*(m(v) + a(v))), 3)}", flush=True)
    if "e" in parts:
        mp.dps = 22
        print(f"(e) the law G = N + M G' for G = (t/2) V- + (1/2)[s0 + (-R;R^2)_inf (mu(-R)/4 - A(R))] V+   ({mp.dps} digits; N, M by the formulas of v55, v56):")
        def G(tau):
            R = exp(-pi*I*tau)
            return W.tails(R, W.EPSP)/2*W.Vm(R) + (W.tails(R, W.EPS) + qp(-R, R*R)*y(R))/2*W.Vp(R)
        for tau in [mpc("0.3", "-0.6"), mpc("-0.2", "-0.5"), mpc("0.7", "-0.9")]:
            P = W.Pt(tau); g = G(tau)
            print(f"   tau = {nstr(tau, 3)}: |G - N - M G'| = {W.mx(g - P.N - P.M*G(-1/tau))},  G = ({nstr(g[0], 12)}, {nstr(g[1], 12)})", flush=True)
    if "f" in parts:
        mp.dps = 30
        print(f"(f) below the axis: |F(u) + c(u) F(-1/u) - N2(u)|,  F(u) = sum (-2/m) e^(-pi i m^2 u/8) = Q^(1/8) sum eps_n Q^(n(n+1)/2), Q = e^(-pi i u)   ({mp.dps} digits):")
        def F(u):
            s = mpc(0)
            for m in range(1, 4000, 2):
                t = exp(-I*pi*m*m*u/8)
                if abs(t) < mpf(10)**(-mp.dps - 8): break
                s += W.chi8(m)*t
            return s
        def N2low(u):                              # the period integral on the imaginary axis, which passes -u on the right when Re u > 0
            y0 = -u.imag
            return W.k2*quad(lambda s: W.g2(I*s)/sqrt(I*s + u)*I, [0, mpf(1)/20, y0/2, y0, 2*y0, 4, 20, 80, 300])
        for u in [mpc("0.4", "-0.7"), mpc("0.9", "-0.5"), mpc("0.25", "-1.2")]:
            print(f"   u = {nstr(u, 3)}: {nstr(abs(F(u) + c(u)*F(-1/u) - N2low(u)), 3)},  F = {nstr(F(u), 12)}", flush=True)
    if "g" in parts:
        mp.dps = 30
        print("(g) |h + c h'| for the odd weakly holomorphic form h,  |th - c th'| for th = R^(-1/8) theta(R):")
        def th(u):
            R = exp(I*pi*u); return exp(-I*pi*u/8)*qp(-R, R*R)**5*qp(R*R, R*R)
        def h(u):
            R = exp(I*pi*u); return th(u)*(qp(R, R*R)**8 - 16*R*qp(-R*R, R*R)**8)/qp(-R, R*R)**8
        for u in us[:3]:
            print(f"   u = {nstr(u, 3)}: {nstr(abs(h(u) + c(u)*h(-1/u)), 3)}, {nstr(abs(th(u) - c(u)*th(-1/u)), 3)}   (|h| = {nstr(abs(h(u)), 5)})")
