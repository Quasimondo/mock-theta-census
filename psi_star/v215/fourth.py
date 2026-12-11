#!/usr/bin/env python3
"""
Addendum v215: the odd-even partitions at the fourth roots of unity.   O(q) = sum_m q^(m(m+1)/2)/(q^2; q^2)_m,  q = i e^(-tau),  Q = e^(-2 tau).
  G_c(tau) = sum_m c^m e^(-tau m(m+1)/2)/(-Q; -Q)_m,      O(i e^(-tau)) = (1/2)[z G_z + G_(z^3) - z G_(-z) + G_(-z^3)],  z = e^(i pi/4).

Part A  Lemma P256: i^(m(m+1)/2), the decomposition (direct sums) and the integral over the real line (quadrature) at two points
Part B  Lemma P257: the product 1/(w; -Q)_inf against Li_2(w^2)/(8 tau) - (1/2) log(1 - w) + the Bernoulli terms, remainder of the order tau^(2K-1)
Part C  Lemma P258: the inequalities for the exponent on grids
Part D  the recipe (R4): the coefficients b_j (c = z, -z) and d_j^+, d_j^-; the closed forms of d_0^+-; the closed forms of v48 for j <= 3
Part E  Lemma P259 (a): G_c against its expansion in the sector, J = 1..5; (b): the bound for sigma < 0
Part F  Corollary 77: O(i e^(-t)) against the two exponentials, J = 1..5
Usage: python3 fourth.py        (about 1 minute; mpmath)
"""
import sys, time
from math import factorial
from mpmath import mp, mpf, mpc, pi, sqrt, exp, log, polylog, clsin, quad, nstr, bernoulli, cos, sin, re, im
mp.dps = 60
T0 = time.time(); ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name + (("   " + extra) if extra else "")); sys.stdout.flush()
I = mpc(0, 1); z8 = exp(I*pi/4); V = clsin(2, pi/3); lam = sqrt(15)

def G(c, tau, tol=None):
    tol = tol or mpf(10)**(-mp.dps + 5)
    Q = exp(-2*tau); tot = mpc(0); poch = mpc(1); m = 0
    while True:
        term = c**m*exp(-tau*m*(m + 1)/2)/poch; tot += term
        if m > 10 and abs(term) < tol*max(abs(tot), 1): break
        m += 1; poch *= 1 - (-Q)**m
    return tot
def O(q):
    tot = mpc(0); poch = mpc(1); m = 0
    while True:
        term = q**(m*(m + 1)//2)/poch; tot += term
        if m > 10 and abs(term) < mpf(10)**(-mp.dps + 5)*max(abs(tot), 1): break
        m += 1; poch *= 1 - q**(2*m)
    return tot

print("A. Lemma P256")
ok = all(abs(I**(m*(m + 1)//2) - (z8**(3*m) if m % 2 == 0 else z8**(m + 1))) < mpf(10)**(-50) for m in range(32))
report("i^(m(m+1)/2) = z^(3m) for even m and z^(m+1) for odd m, m < 32", ok)
worst = 0
for tau in (mpc('0.3', '0.2'), mpc('0.05', '-0.12'), mpf('0.08')):
    lhs = O(I*exp(-tau)); rhs = (z8*G(z8, tau) + G(z8**3, tau) - z8*G(-z8, tau) + G(-z8**3, tau))/2
    worst = max(worst, abs(lhs - rhs)/abs(lhs))
    worst = max(worst, abs(G(z8**3, tau) - G(-z8, tau.conjugate()).conjugate())/abs(G(z8**3, tau)))
report("the decomposition of O(i e^(-tau)) and G_(z^3)(tau) = conj G_(-z)(conj tau) at three tau", worst < mpf(10)**(-45), "largest relative difference %s" % nstr(worst, 3))
mp.dps = 25
def qpinv(w, Qh, n=400):
    p = mpc(1); f = mpc(1)
    for k in range(n):
        p *= 1 - w*f; f *= Qh
        if abs(f) < mpf(10)**(-30): break
    return 1/p
worst = 0
for c, tau in ((z8, mpc('0.35', '0.2')), (-z8**3, mpc('0.3', '-0.1'))):
    Q = exp(-2*tau)
    val = quad(lambda u: exp(-u*u/(2*tau))*qpinv(c*exp(-tau/2 + I*u), -Q), [-8, -4, -2, -1, 0, 1, 2, 4, 8])/sqrt(2*pi*tau)
    worst = max(worst, abs(val - G(c, tau))/abs(val))
report("G_c(tau) = (2 pi tau)^(-1/2) int e^(-u^2/(2 tau))/(c e^(-tau/2 + iu); -Q)_inf du at two (c, tau)", worst < mpf(10)**(-18), "largest relative difference %s" % nstr(worst, 3))
mp.dps = 60

print("B. Lemma P257")
def Lineg(n, w):                       # Li_(-n)(w), n >= 0, as a polynomial in y = w/(1 - w)
    y = w/(1 - w); p = [mpf(0), mpf(1)]
    for _ in range(n):
        dp = [k*p[k] for k in range(1, len(p))]; out = [mpf(0)]*(len(dp) + 2)
        for k, cf in enumerate(dp): out[k + 1] += cf; out[k + 2] += cf
        p = out
    return sum(cf*y**k for k, cf in enumerate(p))
def logprod(w, tau):                   # log 1/(w; -Q)_inf from the product (also on |w| = 1)
    Q = exp(-2*tau); tot = mpc(0); f = mpc(1)
    while abs(f) > mpf(10)**(-mp.dps - 3):
        tot -= log(1 - w*f); f *= -Q
    return tot
mp.dps = 30
okB = True; rows = []
for w in (exp(I*pi/6), -exp(I*pi/6), mpf('0.9')*exp(2j), exp(I*mpf('2.2'))):
    for sg in (0, 1, 3.8, -2):
        for t in (mpf('0.002'), mpf('0.001')):
            tau = t*(1 + I*sg); lp = logprod(w, tau); row = []
            for K in (1, 2, 3):
                term = lambda k: bernoulli(2*k)/factorial(2*k)*((4*tau)**(2*k - 1)*Lineg(2*k - 2, w) - (4**(2*k - 1) - 2**(2*k - 1))*tau**(2*k - 1)*Lineg(2*k - 2, -w))
                RK = lp - (polylog(2, w*w)/(8*tau) - log(1 - w)/2 + sum(term(k) for k in range(1, K)))
                row.append(abs(RK/term(K) - 1)/abs(tau))
            rows.append(max(row)); okB &= max(row) < 2
report("R_K^(4) divided by the term with k = K is 1 + O(|tau|) (K = 1, 2, 3; four w, sigma = 0, 1, 3.8, -2; t = 0.002, 0.001)", okB, "largest deviation/|tau| = %s   [%.0f s]" % (nstr(max(rows), 3), time.time() - T0))
mp.dps = 60

print("C. Lemma P258")
mp.dps = 20
def Phi4(u): return -u*u/2 + polylog(2, I*exp(2*I*u))/8
okC = True; mx = mpf(-10); mxb = mpf(-10)
for k in range(-400, 401):
    u = mpf(k)/50
    P = Phi4(u); r = re(P) + mpf(3)/8*(u + pi/12)**2
    okC &= r < mpf(10)**(-15)
    if -pi/4 <= u <= 3*pi/4: okC &= abs(r) < mpf(10)**(-15)
    okC &= abs(im(P) - clsin(2, 2*u + pi/2)/8) < mpf(10)**(-15)
    for s10 in range(0, 39):
        s = mpf(s10)/10
        val = (re(P) - s*im(P))/(1 + s*s); mxb = max(mxb, val); okC &= val <= V/32 + mpf(10)**(-15)
u0 = -pi/12
okC &= abs(Phi4(u0) - I*V/8) < mpf(10)**(-15)
okC &= abs(mp.diff(Phi4, u0)) < mpf(10)**(-10) and abs(mp.diff(Phi4, u0, 2) + sqrt(3)/2*exp(I*pi/6)) < mpf(10)**(-8)
report("Re Phi <= -(3/8)(u + pi/12)^2 with equality on [-pi/4, 3 pi/4], Im Phi = Cl2(2u + pi/2)/8, the saddle, and (b) on a grid", okC, "largest (Re Phi - s Im Phi)/(1 + s^2) = %s, V/32 = %s" % (nstr(mxb, 5), nstr(V/32, 5)))
mp.dps = 60

print("D. the recipe (R4)")
NJ = 8
def padd(a, b):
    n = max(len(a), len(b)); return [(a[k] if k < len(a) else 0) + (b[k] if k < len(b) else 0) for k in range(n)]
def pmul(a, b):
    out = [mpc(0)]*(len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0: continue
        for j, y in enumerate(b): out[i + j] += x*y
    return out
def mono(c, d): return [mpc(0)]*d + [mpc(c)]
def recipe(w0, NJ):
    M = 2*NJ; P = [None]*(M + 1)
    for n in range(1, M + 1):
        t = mono(2**(n - 1)*Lineg(n, w0*w0)/factorial(n + 2), n + 2)
        if n == 1: t = padd(t, mono(mpf(1)/2 + Lineg(0, w0)/2, 1))
        else: t = padd(t, mono(Lineg(n - 1, w0)/(2*factorial(n)), n))
        if n == 2: t = padd(t, mono(mpf(1)/8, 0))
        k = 1
        while 4*k - 2 <= n:
            m = n - 4*k + 2
            cf = bernoulli(2*k)/factorial(2*k)*(4**(2*k - 1)*Lineg(2*k - 2 + m, w0) - (4**(2*k - 1) - 2**(2*k - 1))*Lineg(2*k - 2 + m, -w0))/factorial(m)
            t = padd(t, mono(cf, m)); k += 1
        P[n] = t
    E = [[mpc(1)]]
    for n in range(1, M + 1):
        acc = [mpc(0)]
        for k in range(1, n + 1): acc = padd(acc, [k*x for x in pmul(P[k], E[n - k])])
        E.append([x/n for x in acc])
    P2 = -1 - w0*w0/(2*(1 - w0*w0)); out = []
    for j in range(NJ + 1):
        e = E[2*j]; tot = mpc(0); df = 1
        for m in range(0, (len(e) - 1)//2 + 1):
            if m > 0: df *= 2*m - 1
            tot += e[2*m]*df/P2**m
        out.append(tot)
    return out
b = {}; cc = {}
for name, c in (("z", z8), ("-z", -z8)):
    w0 = c*exp(-I*pi/12); b[name] = recipe(w0, NJ); cc[name] = sqrt(2/sqrt(3))*exp(-I*pi/8)/sqrt(1 - w0)
dp = [(z8*cc["z"]*b["z"][j] - z8*cc["-z"]*b["-z"][j])/2 for j in range(NJ + 1)]
dm = [((cc["-z"]*b["-z"][j]).conjugate() + (cc["z"]*b["z"][j]).conjugate())/2 for j in range(NJ + 1)]
print("     b_1, b_2 (c = z):  %s, %s" % (nstr(b["z"][1], 15), nstr(b["z"][2], 15)))
print("     b_1, b_2 (c = -z): %s, %s" % (nstr(b["-z"][1], 15), nstr(b["-z"][2], 15)))
print("     d_0^+ = %s,  d_0^- = %s" % (nstr(dp[0], 20), nstr(dm[0], 20)))
s3 = sqrt(3)
okD = abs(dp[0] - I*(3*(2 + s3))**(-mpf(1)/4)) < mpf(10)**(-50) and abs(dm[0] - (3*(2 - s3))**(-mpf(1)/4)) < mpf(10)**(-50)
report("d_0^+ = i (3(2 + sqrt 3))^(-1/4), d_0^- = (3(2 - sqrt 3))^(-1/4)", okD)
v48p = [1, -(mpf(1)/3 + 77*s3/216)*I, -mpf(89449)/31104 - 647*s3/648, (mpf(1281421)/93312 + mpf(1342779241)*s3/100776960)*I]
v48m = [1, -(mpf(1)/3 - 77*s3/216)*I, -mpf(89449)/31104 + 647*s3/648, (mpf(1281421)/93312 - mpf(1342779241)*s3/100776960)*I]
err = max(max(abs(dp[j]/dp[0] - v48p[j]) for j in range(4)), max(abs(dm[j]/dm[0] - v48m[j]) for j in range(4)))
report("d_j^+-/d_0^+- for j = 1, 2, 3 are the closed forms of v48 (N = 4)", err < mpf(10)**(-45), "largest difference %s" % nstr(err, 3))

print("E. Lemma P259")
okE = True; worst = 0
for name, c in (("z", z8), ("-z", -z8)):
    for sg in (0, 0.5, 1, 2, 3.8):
        for t in (mpf('0.02'), mpf('0.01')):
            tau = t*(1 + I*sg)
            val = G(c, tau)*exp(-I*V/(8*tau))/cc[name]
            for J in range(1, 6):
                r = (val - sum(b[name][j]*tau**j for j in range(J)))/(b[name][J]*tau**J) - 1
                worst = max(worst, abs(r)/abs(tau)); okE &= abs(r) < 60*abs(tau)
report("(G_c e^(-iV/(8 tau))/c_c - sum_(j<J) b_j tau^j)/(b_J tau^J) = 1 + O(|tau|), J = 1..5, c = z, -z, sigma = 0, 0.5, 1, 2, 3.8, t = 0.02, 0.01", okE, "largest deviation/|tau| = %s   [%.0f s]" % (nstr(worst, 3), time.time() - T0))
okb = True; mxr = mpf(-100)
for c in (z8, -z8):
    for sg in (-0.3, -1, -2, -3.8):
        for t in (mpf('0.02'), mpf('0.01'), mpf('0.005')):
            tau = t*(1 + I*sg); ratio = log(abs(G(c, tau)))*t
            mxr = max(mxr, ratio); okb &= ratio < V/32 + t*log(1/t)*3
report("(b): t log|G_c(tau)| <= V/32 + 3 t log(1/t) for sigma = -0.3, -1, -2, -3.8, t = 0.02, 0.01, 0.005", okb, "largest t log|G_c| = %s, V/32 = %s" % (nstr(mxr, 4), nstr(V/32, 4)))

print("F. Corollary 77")
okF = True; rows = []
for t in (mpf('0.04'), mpf('0.02'), mpf('0.01')):
    val = O(I*exp(-t)); row = []
    for J in range(1, 6):
        ap = exp(I*V/(8*t))*sum(dp[j]*t**j for j in range(J)) + exp(-I*V/(8*t))*sum(dm[j]*t**j for j in range(J))
        size = (abs(dp[J]) + abs(dm[J]))*t**J
        row.append(abs(val - ap)/size); okF &= abs(val - ap) < 1.5*size
    rows.append("t = %s: %s" % (t, " ".join(nstr(x, 3) for x in row)))
report("|O(i e^(-t)) - the two exponentials with J terms| <= 1.5 (|d_J^+| + |d_J^-|) t^J, J = 1..5", okF, ";  ".join(rows))
val = O(I*exp(-mpf('0.01'))); print("     O(i e^(-0.01)) = %s;  two terms: %s" % (nstr(val, 12), nstr(exp(I*V/mpf('0.08'))*dp[0] + exp(-I*V/mpf('0.08'))*dm[0], 12)))
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", all(ALL))
