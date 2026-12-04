"""Addendum v116, Observation M23 (b), (c) and the real exponent 5/7 (python-flint acb with midpoints; mpmath).

   p = -exp(-t), t = r exp(-i alpha), T = 2t, kappa = 2^(1/2) 3^(-1/4), sigma = -sign(alpha) the growing sign.
 1. G'(eps) summed directly (form (iv) of Lemma P96) against the endpoint term
      -eps (1 + p0) (kappa/2) e^(-sigma i pi/6) e^(sigma i Cl_2/T) [ 1/(1 - 2 eps e^(-sigma i pi/6)) - sigma i/(1 + 2 eps e^(-sigma i pi/6)) ]
 2. G(eps) (the series S_+, -S_- of v113) summed directly from its definition against
      (kappa/2) e^(sigma i Cl_2/T) [ 1/(1 - (eps/2) e^(sigma i pi/6)) + sigma i/(1 + (eps/2) e^(sigma i pi/6)) ]
    Printed: |quotient - 1| for r = 0.01, 0.005, 0.0025; it halves with r.  (For G at alpha = 1.5 only r = 0.01, 0.005.)
 3. the stationary point of the double sum on the cubic y^3 + y^2 - 2y - 1 = 0: y = 2 cos(2 pi/7), x = y^2, z = 1/y - 1, and the value (5/14) pi^2/6 there

python3 sums.py        (about ten minutes)
"""
import math
import mpmath as mp
from flint import acb, ctx as fctx
def to_mp(v): return mp.mpc(mp.mpf(v.real.mid().str(60, radius=False)), mp.mpf(v.imag.mid().str(60, radius=False)))
def Gprime(t, prec, cut=80):
    """G'(1), G'(-1) at p = -exp(-t)"""
    fctx.prec = prec
    lp = acb(0, 1)*acb.pi() - t
    nmax = int(cut/float(t.real)) + 10
    p = lp.exp().mid(); pinv = (1/p).mid(); p2 = (p*p).mid(); p2inv = (pinv*pinv).mid()
    poch = acb(1); pw = p
    for n in range(nmax): poch = (poch*(1 - pw)).mid(); pw = (pw*p2).mid()
    a2 = acb(1); a1 = acb(1); pn = (lp*nmax).exp().mid(); podd = (pw*p2inv).mid()
    S_all = acb(0); S_alt = acb(0)
    for n in range(nmax, -1, -1):
        a0 = (a2 + pn*p2*a1).mid()
        term = (pn*poch*a0).mid()
        S_all = (S_all + term).mid(); S_alt = (S_alt + (term if n % 2 else -term)).mid()
        a2, a1 = a1, a0
        if n > 0: poch = (poch/(1 - podd)).mid(); podd = (podd*p2inv).mid(); pn = (pn*pinv).mid()
    return to_mp((1 - p)*S_alt), to_mp((1 - p)*S_all)
def Gfull(t, prec, cut=80):
    """G(1), G(-1) at p = -exp(-t), from the definition"""
    fctx.prec = prec
    lp = acb(0, 1)*acb.pi() - t; lim = cut/float(t.real); smax = int(2*math.sqrt(lim)) + 4
    inv2 = [acb(1)]; inv3 = [acb(1)]
    for s in range(1, 2*smax + 2): inv2.append((inv2[-1]/(1 - (lp*(2*s)).exp())).mid())
    for r in range(1, 2*smax + 2): inv3.append((inv3[-1]/(1 - (lp*(2*r + 1)).exp())).mid())
    out = [acb(0), acb(0)]
    for s in range(0, 2*smax):
        for r in range(0, 2*smax):
            e = r*r + r - r*s + s*(s + 1)//2
            if e > lim:
                if 2*r > s: break
                continue
            term = ((lp*e).exp()*inv3[r]*inv2[s]).mid()
            out[0] = (out[0] + term).mid(); out[1] = (out[1] + (term if r % 2 == 0 else -term)).mid()
    return to_mp(out[0]), to_mp(out[1])
mp.mp.dps = 50
Cl = mp.clsin(2, mp.pi/3); kap = mp.sqrt(2)/mp.mpf(3)**mp.mpf('0.25')
def predGp(eps, t, sg):
    w = mp.exp(-sg*1j*mp.pi/6)
    return -eps*(1 + mp.exp(-t))*kap/2*w*mp.exp(sg*1j*Cl/(2*t))*(1/(1 - 2*eps*w) - sg*1j/(1 + 2*eps*w))
def predG(eps, t, sg):
    w = mp.exp(sg*1j*mp.pi/6)
    return kap/2*mp.exp(sg*1j*Cl/(2*t))*(1/(1 - eps*w/2) + sg*1j/(1 + eps*w/2))
ok = True
rs = (0.01, 0.005, 0.0025)
print("1. G'(eps) against the endpoint term: |quotient - 1| at r = 0.01, 0.005, 0.0025")
for al in (0.9, 1.2, 1.4, 1.5, -1.2):
    sg = -1 if al > 0 else 1; rows = {1: [], -1: []}
    for r in rs:
        t = mp.mpc(r*math.cos(al), -r*math.sin(al)); g = Gprime(acb(r*math.cos(al), -r*math.sin(al)), 4000)
        for i, eps in ((0, 1), (1, -1)): rows[eps].append(abs(g[i]/predGp(eps, t, sg) - 1))
    for eps in (1, -1):
        print("   alpha %5.2f  eps %+d | %s" % (al, eps, "  ".join("%.3e" % float(v) for v in rows[eps])), flush=True)
        ok = ok and rows[eps][2] < 0.01 and rows[eps][2] < 0.6*rows[eps][1] < 0.36*rows[eps][0]
print("2. G(eps) against its endpoint term: |quotient - 1| at r = 0.01, 0.005, 0.0025")
for al in (1.2, 1.4, 1.5, -1.2):
    sg = -1 if al > 0 else 1; rows = {1: [], -1: []}
    for r in (rs if al != 1.5 else rs[:2]):       # at alpha = 1.5, r = 0.0025 the truncation of the double sum used here is not sufficient
        t = mp.mpc(r*math.cos(al), -r*math.sin(al)); g = Gfull(acb(r*math.cos(al), -r*math.sin(al)), 4000, 120)
        for i, eps in ((0, 1), (1, -1)): rows[eps].append(abs(g[i]/predG(eps, t, sg) - 1))
    for eps in (1, -1):
        print("   alpha %5.2f  eps %+d | %s" % (al, eps, "  ".join("%.3e" % float(v) for v in rows[eps])), flush=True)
        ok = ok and rows[eps][-1] < 0.01 and rows[eps][1] < 0.6*rows[eps][0]
print("3. the stationary point on the cubic")
y = 2*mp.cos(2*mp.pi/7); x = y*y; z = 1/y - 1
lx = mp.log(x); lz = mp.log(-z) + 1j*mp.pi                       # z < 0
best = None
for sig in (1, -1):
    for kapn in (0, 1):
        for j1 in range(-2, 3):
            for j2 in range(-2, 3):
                for b2 in (-1, 0, 1):
                    LX = lx + 2j*mp.pi*j1; LZ = lz + 2j*mp.pi*j2
                    V = mp.pi**2/12 + mp.polylog(2, -z) - kapn*1j*mp.pi*LZ - LX*LX/4 - sig*1j*mp.pi/2*LX - LX*LZ/2 + mp.pi**2/6 - (mp.polylog(2, x) + 2j*mp.pi*b2*LX)
                    dx = -LX/2 - sig*1j*mp.pi/2 - LZ/2 + mp.log(1 - x); dz = -mp.log(1 + z) - kapn*1j*mp.pi - LX/2
                    stat = min(abs(mp.exp(dx) - 1), abs(mp.exp(dx) + 1)) + min(abs(mp.exp(dz) - 1), abs(mp.exp(dz) + 1))
                    if stat < mp.mpf(10)**(-40) and abs(mp.im(V)) < mp.mpf(10)**(-40) and abs(mp.re(V)) < 3: best = V
print("   y^3 + y^2 - 2y - 1 = %s;  x = %s, z = %s" % (mp.nstr(y**3 + y*y - 2*y - 1, 3), mp.nstr(x, 12), mp.nstr(z, 12)))
print("   V = %s,  (5/14) pi^2/6 = %s,  difference %s" % (mp.nstr(mp.re(best), 25), mp.nstr(mp.pi**2/6*5/14, 25), mp.nstr(abs(best - mp.pi**2/6*5/14), 3)))
ok = ok and abs(best - mp.pi**2/6*5/14) < mp.mpf(10)**(-40)
print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
