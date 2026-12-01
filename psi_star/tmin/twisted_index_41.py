# T6 of docs/related-tmin.md, the factor 2: which multiple of the adjoint torsion has integer power sums over all characters?
# M = 4_1(p), surgery p on the figure-eight knot.  Characters on the geometric component of the A-polynomial,
#     l + 1/l = m^4 - m^2 - 2 - m^-2 + m^-4   (m, l eigenvalues of meridian and longitude),   filling: m^p l = 1.
# Torsion for the longitude: tau_lambda = 2 m^2 - 1 + 2 m^-2 (= sqrt(17 + 4 tr lambda); 3 at the complete structure);
# for the curve mu^p lambda: tau_lambda (1 + p dlog m/dlog l); closed manifold: divide by (m - 1/m)^2 (core = meridian^-1).
# If H^1(M; Z/2) = Z/2 (p even) the characters m and -m differ by the character of order 2 and are counted once.
import sys
from mpmath import *
mp.dps = 40
def f(m): return m**4 - m**2 - 2 - m**-2 + m**-4
def mfp(m): return 4*m**4 - 2*m**2 + 2*m**-2 - 4*m**-4
def chars(p):
    d = max(p, 4); co = [mpf(0)]*(2*d + 1)
    co[d + p] += 1; co[d - p] += 1
    for e, c in ((4, -1), (2, 1), (0, 2), (-2, 1), (-4, -1)): co[d + e] += c
    out = []
    for m in polyroots(co[::-1], maxsteps=4000, extraprec=600):
        if abs(m*m - 1) < 1e-10: continue                   # the point (-1, -1): the complete structure, not a character of M
        if any(abs(m - 1/m2) < 1e-15 or abs(m - m2) < 1e-15 for m2 in out): continue   # (m, l) ~ (1/m, 1/l)
        out.append(m)
    return out
def tau_closed(m, p):
    l = m**(-p)
    return (2*m*m - 1 + 2/(m*m))*(1 + p*(l - 1/l)/mfp(m))/(m - 1/m)**2
if __name__ == "__main__":
    for p in (5, 6, 7, 9, 10, 11):
        ms = chars(p)
        if p % 2 == 0:
            assert not any(abs(m*m + 1) < 1e-10 for m in ms)      # no character fixed by m -> -m  (p = 2 mod 4)
            orb = []
            for m in ms:
                if not any(abs(m + m2) < 1e-12 or abs(m + 1/m2) < 1e-12 for m2 in orb): orb.append(m)
            note = f"{len(ms)} characters, {len(orb)} orbits under m -> -m"; ms = orb
        else: note = f"{len(ms)} characters"
        ts = [tau_closed(m, p) for m in ms]
        geo = max(ts, key=lambda t: abs(im(t)))
        print(f"p = {p}: H_1 = Z/{p}; {note}")
        print("   tau:", ", ".join(nstr(chop(t), 11) for t in ts))
        for c in (1, 2):
            print(f"   sum over them of ({c} tau)^(g-1), g = 0, 2, 3, 4: ", ", ".join(nstr(chop(fsum((c*t)**(g - 1) for t in ts)), 14) for g in (0, 2, 3, 4)))
    print("the one-chiral integral with kappa = 3, c = 1: vacua X^4 + X^3 - 1 = 0, H X^-2 = X (4X + 3); against 2 tau of 4_1(5)")
    ts = sorted([2*tau_closed(m, 5) for m in chars(5)], key=lambda t: (re(t), im(t)))
    hs = sorted([chop((3 + X/(1 + X))/X**2) for X in polyroots([1, 1, 0, 0, -1])], key=lambda t: (re(t), im(t)))
    for a, b in zip(hs, ts): print("   H X^-2 =", nstr(a, 14), "   2 tau =", nstr(chop(b), 14), "   difference", nstr(abs(a - b), 3))
    print("the one-loop term is the derivative of the saddle polynomial: P = X^(kappa+1) + X^kappa - e, e = e^(-2 pi i c):  H X^(-2c) = P'(X) X^(1-2c)/e")
    for kappa, c in ((1, mpf(1)/2), (2, mpf(1)), (3, mpf(1))):
        e = exp(-2j*pi*c)
        for X in polyroots([1, 1] + [0]*(kappa - 1) + [-e]):
            lhs = (kappa + X/(1 + X))*X**(-2*c); rhs = ((kappa + 1)*X**kappa + kappa*X**(kappa - 1))*X**(1 - 2*c)/e
            assert abs(lhs - rhs) < 1e-30
        print(f"   kappa = {kappa}, c = {nstr(c, 2)}: checked at all roots;  product over the roots of H X^(-2c) = {nstr(chop(fprod((kappa + X/(1 + X))*X**(-2*c) for X in polyroots([1, 1] + [0]*(kappa - 1) + [-e]))), 12)}")
    print("the examples printed in arXiv:1909.11612 (as read): Bethe equation in z, w = 2 e^(-2 S_1); here z = -1/X, w = -+ H X^-2")
    for name, P, w, k in (("4_1(5): z^4 + z - 1, w = (3z - 4)/z^2; printed indices 0, 4, -1, 65, -97 for g = 0..4", [1, 0, 0, 1, -1], lambda z: (3*z - 4)/z**2, 3),
                          ("Weeks: z^3 - z + 1, w = (2z - 3)/z; printed w^3 - 3 w^2 - 23 = 0", [1, 0, -1, 1], lambda z: (2*z - 3)/z, 2)):
        zs = polyroots(P); ws = [w(z) for z in zs]; Xs = [-1/z for z in zs]
        print("   " + name)
        print("      sum of w^(g-1), g = 0, 1, 2, 3, 4:", ", ".join(nstr(chop(fsum(x**(g - 1) for x in ws)), 12) for g in range(5)), ";  product of the w:", nstr(chop(fprod(ws)), 12))
        print("      X = -1/z solves X^kappa (1 + X) = 1:", nstr(max(abs(X**k*(1 + X) - 1) for X in Xs), 3), ";  max | |w| - |H X^-2| | =", nstr(max(abs(abs(w(z)) - abs((k + X/(1 + X))/X**2)) for z, X in zip(zs, Xs)), 3))
    if len(sys.argv) > 1 and sys.argv[1] == "snappy":
        from torsion_gluing import closed_tau
        for p in (5, 6, 7):
            t = closed_tau(f"m004({p},1)")[0]; g = max([tau_closed(m, p) for m in chars(p)], key=lambda t: abs(im(t)))
            print(f"   gluing equations, m004({p},1): tau = {complex(t):.10f};  A-polynomial, geometric character: {nstr(g, 11)}")
