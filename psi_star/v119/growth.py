"""Addendum v119, Observation M24: the growth of U(+-1), V(+-1) of Lemma P98 at p = -exp(-t), t = r exp(-i alpha) (python-flint acb, 4000 bits, midpoints).

   U(T) = sum_n (-T)^n p^n (p;q)_n X_n,  V(T) likewise with Y_n, summed directly with X_n, Y_n from their recurrence.
   Printed: v(alpha) = (6/pi^2) 4 d log|.| / d(1/r) from r = 0.005 and 0.0075, against cos(alpha) + 1.23402 sin(alpha)
   (the real exponent of (p;p^2)_inf plus the imaginary exponent 2 Cl_2(pi/3) of the growing blocks).

python3 growth.py        (half a minute)
"""
import math
from flint import acb, ctx as fctx
def UV(t, prec=4000, cut=80):
    fctx.prec = prec
    lp = acb(0, 1)*acb.pi() - t; p = lp.exp().mid(); p2 = (p*p).mid()
    nmax = int(cut/float(t.real)) + 10
    Xm, X0 = acb(0), acb(1); Ym, Y0 = acb(1), acb(0)
    poch = acb(1); pn = acb(1); podd = p; pw = p             # (p;q)_n, p^n, p^(2n+1), p^(n+1)
    U = [acb(0), acb(0)]; V = [acb(0), acb(0)]
    for n in range(0, nmax):
        c = (pn*poch).mid(); sgn = -1 if n % 2 else 1
        U[0] = (U[0] + sgn*c*X0).mid(); U[1] = (U[1] + c*X0).mid()       # T = +1, T = -1
        V[0] = (V[0] + sgn*c*Y0).mid(); V[1] = (V[1] + c*Y0).mid()
        Xm, X0 = X0, (Xm - pw*X0).mid(); Ym, Y0 = Y0, (Ym - pw*Y0).mid()  # X_(n+1) = X_(n-1) - p^(n+1) X_n
        poch = (poch*(1 - podd)).mid(); podd = (podd*p2).mid(); pn = (pn*p).mid(); pw = (pw*p).mid()
    return U + V
def L(v): return float(abs(v).log())
ok = True
print("alpha | U(1)  U(-1)  V(1)  V(-1) | cos(alpha) + 1.23402 sin(alpha)")
for al in (0.0, 0.6, 0.9, 1.2, 1.4):
    r1, r2 = 0.005, 0.0075
    a = UV(acb(r1*math.cos(al), -r1*math.sin(al))); b = UV(acb(r2*math.cos(al), -r2*math.sin(al)))
    v = [(L(a[i]) - L(b[i]))/(1/r1 - 1/r2)*24/math.pi**2 for i in range(4)]
    pred = math.cos(al) + 1.23402*math.sin(al)
    if al > 0: ok = ok and all(abs(x - pred) < 0.002 for x in v)
    print("  %.1f | %7.4f %7.4f %7.4f %7.4f | %.4f" % (al, v[0], v[1], v[2], v[3], pred), flush=True)
print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
