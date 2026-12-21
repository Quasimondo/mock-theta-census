"""Scripts of addendum v254 (Claude Opus, 21 Dec 2026): F(z; q) at the odd roots of unity e^{2 pi i/X}.

 1. The block multiplier: term_{n+X}(zeta) = 2 z^X term_n(zeta) exactly, X odd (mpmath).
 2. Radial behaviour of F(z; zeta e^{-t}) on |z| = 1: tends to S_X(z)/(1 - 2z^X) when |arg z^X| > theta_c, grows when
    |arg z^X| < theta_c (theta_c = 0.6746). And for |z| < 1 with |2 z^X| < 1: the radial limit exists and equals
    S_X(z)/(1 - 2z^X) (the case used in the proof of Theorem 282).
 3. The dual series W(T; p) at x = 1/X + i eps: the reduction to W_delta(theta) (with T = -z^X e^{+(2a-1) delta}),
    the saddle data, theta_c, the Gaussian amplitude and the ratio W(p^2 T)/W(T) (Observation M102).
 4. Theorem 282 at real a: the right side by quadrature (own Faddeev function, faddeev.py) against S_X(z)/(1 - 2z^X),
    X = 3 ... 15, both sectors; and at complex a.
 5. Lemma P344: I((a-1)/b) + z^X I(a/b) = z^X I((a+1)/b) at odd X (and the even form fails).
 6. Theorem 283 (numerically): S_X(z)/Pi(a, X) - 1 = O(1/X) for X = 101 ... 1601 (python-flint ball arithmetic), both sectors.
"""
import math, cmath, time, sys, os
import numpy as np
from mpmath import mp, mpc, mpf, exp, pi, sqrt, log, polylog, findroot, nstr, fprod, re, arg
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
T0 = time.time()
N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
mp.dps = 30

def term(z, q, n):
    return z**n*q**(n*(n + 1)//2)*fprod([1 + q**j for j in range(1, n + 1)])
def SX(z, X):
    zeta = exp(2j*pi/X); return sum(term(z, zeta, n) for n in range(X))
def Fsum(z, q, N):
    s = mpc(0); pr = mpc(1); qp = mpc(1); zn = mpc(1); qq = mpc(1)
    for n in range(N):
        s += zn*qq*pr; qp *= q; pr *= 1 + qp; zn *= z; qq *= qp
    return s

# 1
w = 0
for X in (1, 3, 5, 7, 9, 15):
    zeta = exp(2j*pi/X); z = mpc(0.3, 0.8)
    for n in range(2*X):
        w = max(w, abs(term(z, zeta, n + X) - 2*z**X*term(z, zeta, n)))
ok(w < 1e-25, "1. term_{n+X}(zeta) = 2 z^X term_n(zeta) for odd X <= 15 (max err %s)" % nstr(w, 3))

# 2
thc = mpf('0.674599479768')
good = True; rows = []
for X in (3, 5, 7):
    zeta = exp(2j*pi/X)
    for th in (mpf('0.3'), mpf('0.6'), mpf('0.8'), pi/2, mpf('2.5')):
        z = exp(1j*th/X); pred = SX(z, X)/(1 - 2*z**X)
        errs = []; mags = []
        for t in (1e-2, 2.5e-3, 6.25e-4):
            q = zeta*exp(-mpf(t)); v = Fsum(z, q, int(60/(X*X*t)) + 10*X)
            errs.append(abs(v - pred)); mags.append(abs(v))
        rows.append((X, th, errs, mags))
        if th > thc: good &= errs[2] < errs[0]
        else: good &= mags[2] > 10*mags[0]
for X, th, errs, mags in rows:
    print("   X=%d arg z^X=%.2f (%s): |F - S/(1-2z^X)| at t = 1e-2, 2.5e-3, 6.25e-4: %s" % (X, th, 'endpoint' if th > thc else 'saddle', ", ".join(nstr(e, 3) for e in errs)))
ok(good, "2a. on |z| = 1: F(z; zeta e^-t) -> S_X(z)/(1 - 2z^X) for |arg z^X| > theta_c (slowly near theta_c), grows for |arg z^X| < theta_c")
e2 = {1e-3: 0, 1e-4: 0, 1e-5: 0}
for X in (3, 5, 9):
    zeta = exp(2j*pi/X)
    for zabs_target in (mpf('0.45'), mpf('0.3')):
        r = (zabs_target/2)**(mpf(1)/X)                   # |2 z^X| = zabs_target < 1
        for ph in (0.1, 1.3, 2.9):
            z = r*exp(1j*ph); pred = SX(z, X)/(1 - 2*z**X)
            for t in e2:
                v = Fsum(z, zeta*exp(-mpf(t)), int(40/(X*t)) + 200*X)
                e2[t] = max(e2[t], abs(v - pred)/abs(pred))
ok(e2[1e-5] < e2[1e-4]/5 < e2[1e-3]/25, "2b. |2z^X| < 1: |F(z; zeta e^{-t})/(S_X(z)/(1 - 2z^X)) - 1| = %s at t = 1e-3, 1e-4, 1e-5 (X = 3, 5, 9; falls like t: the limit used in the proof)"
   % ", ".join(nstr(e2[t], 3) for t in e2))

# 3
def Wexact(T, p, K):
    s = 0; pr = mpc(1)
    for k in range(K):
        s += (-T)**k*p**(k*k + k)*pr; pr *= 1 - p**(2*k + 1)
    return s
def Wd(th, d, a, K):
    s = 0; pr = mpf(1)
    for k in range(K):
        s += exp(1j*k*th - d*(k*k + 2*(1 - a)*k))*pr; pr *= 1 + exp(-(2*k + 1)*d)
    return s
red = 0
for X, a in ((3, mpf('0.3')), (5, mpf('0.17')), (7, mpf('0.62'))):
    eps = mpf('0.001'); x = 1/mpf(X) + 1j*eps; p = exp(-1j*pi/x); T = exp(1j*pi*(2*a - 1)/x); z = exp(2j*pi*a)
    d = pi*X**2*eps; th = arg(z**X); K = int(14/d) + 50
    red = max(red, abs(Wexact(T, p, K) - Wd(th, d, a, K))/abs(Wexact(T, p, K)), abs(T + z**X*exp((2*a - 1)*d)))
def S(u, th): return -u*u + 1j*th*u + (polylog(2, -exp(-2*u)) - polylog(2, -1))/2
def Yp(th): return (exp(1j*th) + sqrt(exp(2j*th) + 4*exp(1j*th)))/2
s0 = S(log(Yp(mpf(0)))/2, mpf(0)); spi = S(log(Yp(pi))/2, pi)
from mpmath import clsin
thc2 = findroot(lambda th: re(S(log(Yp(th))/2, th)), 0.67)
ok(red < 0.05 and abs(s0 - pi**2/120) < 1e-25 and abs(spi - (-pi**2/6 + 0.5j*clsin(2, pi/3))) < 1e-25 and abs(thc2 - thc) < 1e-11,
   "3a. reduction to W_delta (relative %s at eps = 1e-3, T = -z^X e^{+(2a-1) delta}); S(theta = 0) = pi^2/120; S(theta = pi) = -pi^2/6 + (i/2) Cl_2(pi/3); theta_c = %s"
   % (nstr(red, 2), nstr(thc2, 12)))
th = pi/6; Y = Yp(th); u = log(Y)/2; amp = []; rat = []
for d in (mpf('0.0125'), mpf('0.00625')):
    K = int(16/d); w0 = Wd(th, d, 1, K); w1 = Wd(th, d, 0, K)        # a = 1 and a = 0: T and p^2 T
    amp.append(abs(w0/(sqrt(pi*(Y + 1)/(d*(Y + 2)))*exp(S(u, th)/d)) - 1)); rat.append(abs(w1/w0 - 1/Y))
tr = []
for th in (mpf('0.55'), mpf('0.80')):
    tr.append([abs(Wd(th, mpf(d), 1, int(16/d)) - 1/(1 - 2*exp(1j*th))) for d in (0.01, 0.0025)])
ok(amp[1] < 1e-3 and rat[1] < 5e-3 and tr[0][1] > 10*tr[0][0] and tr[1][1] < tr[1][0]/10,
   "3b. theta = pi/6: Gaussian amplitude to %s, ratio W(p^2T)/W(T) - 1/Y_+ = %s; theta = 0.55 grows, theta = 0.80 tends to 1/(1 - 2e^{i theta})"
   % (nstr(amp[1], 2), nstr(rat[1], 2)))

# 4, 5: state integrals
from faddeev import P_of, logI, logJ, saddles
def rhs(av, X, Ilog=None):
    lP = cmath.log(P_of(X)); pre = lP + 1j*math.pi/2 - 1j*math.pi*av
    w0, w1, wp = saddles(av); zX = cmath.exp(2j*math.pi*av*X)
    J = cmath.exp(pre + logJ(av, X)); Im1 = cmath.exp(pre + logI(av - 1, X, w0)); I0 = cmath.exp(pre + logI(av, X, w1))
    return J - (Im1 - zX*I0)/(1 - 2*zX)
w4 = 0; n4 = 0; nsad = 0
for X in (3, 5, 7, 9, 15):
    for av in (0.05, 0.3, 0.45, 0.7, 0.9):
        ref = complex(SX(exp(2j*pi*av), X)/(1 - 2*exp(2j*pi*av*X)))
        w4 = max(w4, abs(rhs(av, X) - ref)/abs(ref)); n4 += 1
        nsad += abs(cmath.phase(cmath.exp(2j*math.pi*av*X))) < float(thc)
ok(w4 < 1e-9, "4. Theorem 282 at real a: right side by quadrature = S_X(z)/(1 - 2z^X), %d cases (%d in the saddle sector), X = 3 ... 15 (max rel err %.1e)" % (n4, nsad, w4))
w5o = 0; w5e = 1e9
for X in (5, 7, 9, 11):
    for av in (0.02, 0.07, 0.12):
        w0, w1, wp = saddles(av); zX = cmath.exp(2j*math.pi*av*X)
        lm = logI(av - 1, X, w0); l0 = logI(av, X, w1); lp = logI(av + 1, X, wp)
        w5o = max(w5o, abs(cmath.exp(lm - lp)/zX + cmath.exp(l0 - lp) - 1))
        w5e = min(w5e, abs(cmath.exp(lm - lp)/zX - cmath.exp(l0 - lp) - 1))
ok(w5o < 1e-10 and w5e > 0.5, "5. Lemma P344: I((a-1)/b) + z^X I(a/b) = z^X I((a+1)/b) at odd X = 5 ... 11, a = 0.02, 0.07, 0.12 (max err %.1e; the even form misses by >= %.2f)" % (w5o, w5e))

# 6: Theorem 283
from flint import acb, arb, ctx
from scipy.special import spence
def Wof(a):
    s = cmath.sqrt(1 + 4*cmath.exp(-2j*math.pi*a)); W1 = (-1 + s)/2; W2 = (-1 - s)/2
    return W1 if W1.imag > 0 else W2
def logPi(a, X):
    W = Wof(a); w0 = cmath.log(W); t = -2j*math.pi/X
    V = -w0*w0/2 - 2j*math.pi*(a - 1)*w0 + complex(spence(1 + cmath.exp(w0)))
    return cmath.log(1 + W) + 0.5*cmath.log(W) + 0.5*cmath.log(math.pi/(t*(1 + 2*W))) + (V + math.pi**2/12)/t
def logS(a, X):
    ctx.prec = int(0.6*X) + 300
    I = acb(0, 1); q = (2*arb.pi()*I/X).exp(); z = (2*arb.pi()*I*arb(a)).exp()
    s = acb(0); p = acb(1); zn = acb(1); qt = acb(1); qn = acb(1)
    for n in range(X):
        s += zn*qt*p; qn *= q; p *= 1 + qn; zn *= z; qt *= qn
    assert float(s.rad()) < 1e-12*float(abs(s).mid())
    return complex(s.log())
good6 = True; lines = []
for a in (0.21, 0.33, 0.5, 0.62, None):
    errs = []
    for X in (101, 201, 401, 801, 1601):
        av = a if a is not None else (X//4)/X + 0.02/X          # None: |arg z^X| = 0.126, saddle sector
        errs.append(abs(cmath.exp(logS(av, X) - logPi(av, X)) - 1))
    good6 &= all(errs[i + 1] < 0.6*errs[i] for i in range(4)) and errs[-1]*1601 < 2
    lines.append("a=%s: %s" % ('X/4 + 0.02 over X' if a is None else a, ", ".join("%.2e" % e for e in errs)))
print("   |S_X(z)/Pi - 1| at X = 101, 201, 401, 801, 1601:\n     " + "\n     ".join(lines))
ok(good6, "6. Theorem 283: S_X(z) = Pi(a, X)(1 + O(1/X)), X|S_X/Pi - 1| about 1.3 ... 1.6, both sectors")
print("\n%d of %d checks passed in %.1f s" % (N_OK, N_ALL, time.time() - T0))
