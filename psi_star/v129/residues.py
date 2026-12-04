"""Addendum v129: the residues of the kernel integral below the real axis (Lemma P105; Proposition Q (iv) of v30).

b = sqrt x (Re b > 0), q = e^(2 pi i x), z = e^(2 pi i a), u = a/b.  The integrand of J(u):
    f(y) = e^(-pi i y^2 + 2 pi u y) / (Phi_b(y) (1 + e^(2 pi y/b))),      poles of the kernel: y_k = i b (k + 1/2), k in Z.
Lemma P105: for Im x != 0, with C = -(b/(2 pi)) e^(pi i x/4) z^(1/2) / Phi_b(ib/2):
    Res_{y_k} f = C z^k q^(k(k+1)/2) (-q;q)_k   (k >= 0),        Res_{y_(-m-1)} f = C z^(-m-1) q^(m^2+m) / (2 (-q;q)_m)   (m >= 0).

For Im x < 0:  Phi_b(y) = (-e^(pi i/x) e^(2 pi y/b); e^(2 pi i/x))_inf / (-e^(-pi i x) e^(2 pi b y); e^(-2 pi i x))_inf.

 1. Phi_b by this product against Faddeev's integral (psi_star/v30/fad.py, Lam_mp), two points in the strip.
 2. The functional equation Phi_b(y - ib/2) = (1 + e^(2 pi b y)) Phi_b(y + ib/2) at three points.
 3. The residues at y_k, k = -5 .. 5, by a contour integral over a small circle, against the formula of Lemma P105 (two x, two a).
 4. Growth: |r_k| / (|z|^k |q|^(k(k+1))) for r_k = z^k q^(k(k+1)/2) (-q;q)_k tends to prod |1 + q^-j|;
    |z^(-m-1) q^(m^2+m)/(2(-q;q)_m)| / (|z|^(-m-1) |q|^(m(m+1)/2)) tends to 1/(2 prod |1 + q^-j|).

python3 residues.py      (about a minute)
"""
import sys, os
from mpmath import mp, mpf, mpc, exp, pi, sqrt, qp, quad, log
mp.dps = 34
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v30"))
import fad
I = mpc(0, 1)
ok = True
def check(c):
    global ok
    ok = ok and bool(c)
    return "   ok" if c else "   FAILED"
def Phi(y, x):
    b = sqrt(x)
    assert x.imag < 0
    return qp(-exp(pi*I/x)*exp(2*pi*y/b), exp(2*pi*I/x))/qp(-exp(-pi*I*x)*exp(2*pi*b*y), exp(-2*pi*I*x))
def f(y, x, a):
    b = sqrt(x); u = a/b
    return exp(-pi*I*y*y + 2*pi*u*y)/(Phi(y, x)*(1 + exp(2*pi*y/b)))

print("1. the product for Im x < 0 against Faddeev's integral")
for x, y in ((mpc("0.5", "-0.15"), mpc("0.1", "0.2")), (mpc("0.8", "-0.3"), mpc("-0.3", "0.1"))):
    b = sqrt(x); w = 2*pi*b*y
    d = abs(log(Phi(y, x)) - fad.Lam_mp(w, x))
    d = min(d, abs(d - 2*pi))
    print("   x = %s, y = %s: |log Phi (product) - log Phi (integral)| = %s" % (mp.nstr(x, 4), mp.nstr(y, 3), mp.nstr(d, 3)) + check(d < mpf(10)**(-25)))
print("2. the functional equation")
x = mpc("0.5", "-0.15"); b = sqrt(x)
for y in (mpc("0.1", "0.2"), mpc("-0.7", "0.9"), mpc("1.3", "-0.4")):
    d = abs(Phi(y - I*b/2, x)/((1 + exp(2*pi*b*y))*Phi(y + I*b/2, x)) - 1)
    print("   y = %s: relative difference %s" % (mp.nstr(y, 3), mp.nstr(d, 3)) + check(d < mpf(10)**(-28)))
print("3. the residues")
def qpoch(a_, q_, n):
    r = mpc(1)
    for j in range(n): r *= (1 - a_*q_**j)
    return r
for x, a in ((mpc("0.5", "-0.15"), mpc("0.3", "0.1")), (mpc("0.8", "-0.3"), mpc("0.6", "-0.05"))):
    b = sqrt(x); q = exp(2*pi*I*x); z = exp(2*pi*I*a)
    C = -(b/(2*pi))*exp(pi*I*x/4)*exp(pi*I*a)/Phi(I*b/2, x)
    rad = abs(b)/4
    worst = mpf(0)
    for k in range(-5, 6):
        yk = I*b*(k + mpf(1)/2)
        num = quad(lambda th: f(yk + rad*exp(I*th), x, a)*rad*exp(I*th), [0, pi/2, pi, 3*pi/2, 2*pi])/(2*pi)
        if k >= 0: cl = C*z**k*q**(k*(k + 1)//2)*qpoch(-q, q, k)
        else:
            m = -k - 1; cl = C*z**(-m - 1)*q**(m*m + m)/(2*qpoch(-q, q, m))
        worst = max(worst, abs(num/cl - 1))
    print("   x = %s (|q| = %s), a = %s: largest relative difference over k = -5 .. 5: %s" % (mp.nstr(x, 4), mp.nstr(abs(q), 4), mp.nstr(a, 3), mp.nstr(worst, 3)) + check(worst < mpf(10)**(-20)))
print("4. growth of the two series of residues, x = 0.5 - 0.15i, a = 0.3 + 0.1i")
x = mpc("0.5", "-0.15"); a = mpc("0.3", "0.1"); q = exp(2*pi*I*x); z = exp(2*pi*I*a)
lim = abs(qp(-1/q, 1/q))
for k in (5, 10, 20, 40):
    up = abs(qpoch(-q, q, k))/abs(q)**(k*(k + 1)/mpf(2))
    lo = abs(q)**(k*(k + 1)/mpf(2))/(2*abs(qpoch(-q, q, k)))
    print("   k = %2d: |(-q;q)_k|/|q|^(k(k+1)/2) = %s (limit %s);  lower terms over |z|^(-k-1)|q|^(k(k+1)/2): %s (limit %s);  log|r_k| = %s"
          % (k, mp.nstr(up, 12), mp.nstr(lim, 12), mp.nstr(lo, 12), mp.nstr(1/(2*lim), 12), mp.nstr(k*log(abs(z)) + k*(k + 1)*log(abs(q)) + log(up), 6)))
print("   " + ("ok" if abs(up/lim - 1) < mpf(10)**(-15) else "FAILED")); ok = ok and abs(up/lim - 1) < mpf(10)**(-15)
print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
