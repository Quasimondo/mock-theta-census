"""Addendum v115, Observation M22 (iv): the full sums S_+ = G(1), S_- = -G(-1) of v113 on tilted rays at p = -1 and p = i, summed directly.

   G(eps) = sum_{r,s>=0} eps^r p^(r^2 + r - r s + s(s+1)/2) / ((p^3;p^2)_r (p^2;p^2)_s),   p = e(h/k) exp(-t),  t = r0 exp(-i alpha)
 0. the evaluator against the power series of G(+-1) to p^600 at one point
 1. v(alpha) = (6/pi^2) k^2 d log|G| / d(1/r0) from r0 = 0.02/k^2, 0.03/k^2, against 1.23402 sin(alpha)

python3 splus.py        (half a minute)
"""
import math, os, sys, time
import mpmath as mp
from flint import acb, ctx as fctx
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
def Gfull(h, k, t, cut=80):
    fctx.prec = 400
    lp = acb(0, 2)*acb.pi()*h/k - t
    p = lp.exp().mid(); lim = cut/float(t.real)
    smax = int(2*math.sqrt(lim)) + 4
    out = [acb(0), acb(0)]
    # 1/(p^2;p^2)_s and 1/(p^3;p^2)_r
    inv2 = [acb(1)]; inv3 = [acb(1)]
    for s in range(1, 2*smax + 2): inv2.append((inv2[-1]/(1 - (lp*(2*s)).exp())).mid())
    for r in range(1, 2*smax + 2): inv3.append((inv3[-1]/(1 - (lp*(2*r + 1)).exp())).mid())
    for s in range(0, 2*smax):
        for r in range(0, 2*smax):
            e = r*r + r - r*s + s*(s + 1)//2
            if e > lim: 
                if 2*r > s: break
                continue
            term = ((lp*e).exp()*inv3[r]*inv2[s]).mid()
            out[0] = (out[0] + term).mid(); out[1] = (out[1] + (term if r % 2 == 0 else -term)).mid()
    return out[0], out[1]            # G(1), G(-1)
if __name__ == "__main__":
    from flint import fmpz_series, ctx
    N = 600; ctx.cap = N
    q = fmpz_series([0, 1], N); one = fmpz_series([1], N); zero = fmpz_series([0], N)
    i2 = [one]; i3 = [one]
    for s in range(1, 80): i2.append(i2[-1]/(one - q**(2*s))); i3.append(i3[-1]/(one - q**(2*s + 1)))
    ser = {1: zero, -1: zero}
    for s in range(0, 60):
        for r in range(0, 60):
            e = r*r + r - r*s + s*(s + 1)//2
            if e < N:
                tm = q**e*i3[r]*i2[s]; ser[1] += tm; ser[-1] += tm if r % 2 == 0 else -tm
    mp.mp.dps = 40
    def ev(c, z):
        x = mp.mpc(0)
        for a in reversed(c): x = x*z + a
        return x
    z = mp.exp(2j*mp.pi/7 - mp.mpf('0.2')); a = Gfull(1, 7, acb('0.2'))
    d = max(abs(complex(a[0]) - complex(ev([int(ser[1][i]) for i in range(N)], z))), abs(complex(a[1]) - complex(ev([int(ser[-1][i]) for i in range(N)], z))))
    print("0. evaluator against the series at p = e(1/7) exp(-0.2): difference %.1e" % d, "  G(1) =", [int(ser[1][i]) for i in range(8)])
    V = 6/math.pi**2*2*float(mp.clsin(2, mp.pi/3))
    print("1. cusp, alpha | v for G(1), G(-1) | cos(alpha), %.5f sin(alpha)" % V)
    for h, k in ((1, 2), (1, 4), (0, 1)):
        for al in (0.0, 0.6, 0.9, 1.2, 1.4):
            t0 = time.time(); r1, r2 = 0.02/(k*k), 0.03/(k*k)
            a = Gfull(h, k, acb(r1*math.cos(al), -r1*math.sin(al))); b = Gfull(h, k, acb(r2*math.cos(al), -r2*math.sin(al)))
            v = [float(abs(a[i]).log() - abs(b[i]).log())/(1/r1 - 1/r2)*6*k*k/math.pi**2 for i in (0, 1)]
            print("   %d/%d  %.1f | %8.4f %8.4f | %7.4f %7.4f   (%.0f s)" % (h, k, al, v[0], v[1], math.cos(al), V*math.sin(al), time.time() - t0), flush=True)
