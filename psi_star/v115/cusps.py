"""Addendum v115, Observation M22: the growth of G'(1), G'(-1) at roots of unity (python-flint acb, 300 bits, midpoints only).

   p = e(h/k) exp(-t).  G'(eps) = (1-p) sum_n (-eps)^(n+1) p^n (p;p^2)_n a_n  (form (d) of Lemma P96), with a_n from the
   recurrence a_n = a_(n+2) + p^(n+2) a_(n+1) run downwards from a_n = 1 at n = 90/Re t.

 0. the evaluator against the power series (4000 coefficients) at three points
 1. radial approach, t = tau/k^2, tau = 0.016, 0.020, 0.025, 0.032:  log|G'| = (pi^2/6) x/(k^2 t) + b log t + c.
    Printed: x and b from the three smallest tau, the error of the prediction at the fourth, and the two-point slopes.
 2. tilted rays, t = r exp(-i alpha), r = 0.02/k^2 and 0.03/k^2:  v(alpha) = (6/pi^2) k^2 d log|G'| / d(1/r),
    against x cos(alpha) (a real exponent) and (6/pi^2) 2 Cl_2(pi/3) sin|alpha| = 1.23400 sin|alpha| (an imaginary exponent).

python3 cusps.py        (about six minutes)
"""
import math, os, sys, time
import mpmath as mp
from flint import acb, arb, ctx as fctx
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
def Gprime(h, k, t, cut=90):
    """t an acb with positive real part; returns G'(1), G'(-1) at p = e(h/k) exp(-t)"""
    fctx.prec = 300
    lp = acb(0, 2)*acb.pi()*h/k - t
    nmax = int(cut/float(t.real)) + 10
    p = lp.exp().mid(); pinv = (1/p).mid(); p2 = (p*p).mid(); p2inv = (pinv*pinv).mid()
    poch = acb(1); pw = p
    for n in range(nmax): poch = (poch*(1 - pw)).mid(); pw = (pw*p2).mid()        # (p;p^2)_nmax, pw = p^(2 nmax + 1)
    a2 = acb(1); a1 = acb(1); pn = (lp*nmax).exp().mid(); podd = (pw*p2inv).mid()
    S_all = acb(0); S_alt = acb(0)
    for n in range(nmax, -1, -1):
        a0 = (a2 + pn*p2*a1).mid()
        term = (pn*poch*a0).mid()
        S_all = (S_all + term).mid(); S_alt = (S_alt + (term if n % 2 else -term)).mid()
        a2, a1 = a1, a0
        if n > 0: poch = (poch/(1 - podd)).mid(); podd = (podd*p2inv).mid(); pn = (pn*pinv).mid()
    return (1 - p)*S_alt, (1 - p)*S_all
if __name__ == "__main__":
    from common import Gprime_series
    print("0. evaluator against the power series to p^4000"); t0 = time.time()
    Gs = Gprime_series(4000); co = {e: [int(Gs[e][i]) for i in range(4000)] for e in (1, -1)}
    mp.mp.dps = 40
    def ev(c, z):
        r = mp.mpc(0)
        for x in reversed(c): r = r*z + x
        return r
    ok = True
    for h, k, t in ((0, 1, 0.05), (1, 7, 0.04), (3, 28, 0.03)):
        a, b = Gprime(h, k, acb(t)); z = mp.exp(2j*mp.pi*h/k - mp.mpf(t))
        d = max(abs(complex(a) - complex(ev(co[1], z)))/abs(complex(a)), abs(complex(b) - complex(ev(co[-1], z)))/abs(complex(b)))
        ok = ok and d < 1e-12
        print("   %d/%d, t = %.2f: relative difference %.1e" % (h, k, t, d))
    print("   ", "agrees" if ok else "FAILS", "  (%.0f s)" % (time.time() - t0), flush=True)
    print("1. radial approach.  cusp | eps = +1: x, b, error at the fourth tau, two-point slopes | eps = -1: the same")
    taus = [0.016, 0.020, 0.025, 0.032]
    for h, k in ((0,1),(1,3),(1,5),(2,5),(1,7),(2,7),(3,7),(1,9),(1,15),(1,2),(1,4),(1,6),(1,8),(3,8),(1,10),(3,10),(1,12),(1,14),(3,14),(5,14),(1,16),(1,20),(1,28),(5,28)):
        t0 = time.time(); ts = [tau/(k*k) for tau in taus]
        vals = [Gprime(h, k, acb(t)) for t in ts]; row = []
        for idx in (0, 1):
            L = [float(abs(v[idx]).log()) for v in vals]
            A = mp.matrix([[1/t, mp.log(t), 1] for t in ts[:3]]); sol = mp.lu_solve(A, mp.matrix(L[:3]))
            pred = sol[0]/ts[3] + sol[1]*mp.log(ts[3]) + sol[2]
            x2 = ["%.3f" % float((L[i] - L[i + 1])/(1/ts[i] - 1/ts[i + 1])*6*k*k/mp.pi**2) for i in range(3)]
            row.append("x = %7.4f  b = %7.2f  err %.0e  slopes %s" % (float(sol[0]*6*k*k/mp.pi**2), float(sol[1]), float(abs(pred - L[3])), " ".join(x2)))
        print("   %2d/%-2d | %s | %s   (%.0f s)" % (h, k, row[0], row[1], time.time() - t0), flush=True)
    print("2. tilted rays.  cusp, alpha | v for eps = +1, -1 | 0.3 cos(alpha), cos(alpha), 1.23400 sin(alpha)")
    V = 6/math.pi**2*2*float(mp.clsin(2, mp.pi/3))
    print("   (6/pi^2) 2 Cl_2(pi/3) = %.5f" % V)
    for h, k in ((0, 1), (1, 3), (1, 2), (1, 4), (1, 6)):
        for al in (0.0, 0.3, 0.6, 0.9, 1.2, 1.4, 1.5):
            t0 = time.time(); r1, r2 = 0.02/(k*k), 0.03/(k*k)
            a = Gprime(h, k, acb(r1*math.cos(al), -r1*math.sin(al)), 80); b = Gprime(h, k, acb(r2*math.cos(al), -r2*math.sin(al)), 80)
            v = [float(abs(a[i]).log() - abs(b[i]).log())/(1/r1 - 1/r2)*6*k*k/math.pi**2 for i in (0, 1)]
            print("   %d/%d  %.1f | %8.4f %8.4f | %7.4f %7.4f %7.4f   (%.0f s)" % (h, k, al, v[0], v[1], 0.3*math.cos(al), math.cos(al), V*math.sin(al), time.time() - t0), flush=True)
