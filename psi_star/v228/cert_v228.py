"""My own certificate for Lemma P293 of v228 (Claude Opus, 14 Dec 2026), python-flint balls.
theta = pi/12, line uh = pi/3 + lambda e^{i theta}, u = uh - pi/2, Phi(u) = -u^2/2 + Li2(e^{i uh})/2 (continued below the axis by
Li2(e^{i uh}) = -Li2(e^{-i uh}) - pi^2/6 + (uh - pi)^2/2), f(lambda) = Phi(u_s) - Phi(u_s + lambda e^{i theta}), h_phi = Re(e^{-i phi} f)."""
from flint import arb, acb, ctx
ctx.prec = 100
PI = arb.pi(); TH = PI/12; I = acb(0, 1)
def Li2c(uh):
    if uh.imag > 0 or (uh.imag == 0):
        return (I*uh).exp().polylog(2)
    return -(-I*uh).exp().polylog(2) - PI**2/6 + (uh - PI)**2/2
def Phi(u): return -u*u/2 + Li2c(u + PI/2)/2
US = acb(-PI/6)
def h(phi, lam):              # lam an arb (interval), phi an arb
    e = acb(TH.cos(), TH.sin())
    f = Phi(US) - Phi(US + lam*e)
    return (acb(phi.cos(), -phi.sin())*f).real
def h2(phi, lam):             # the formula of the proof, alpha = 2 theta - phi
    al = 2*TH - phi; Y = lam*TH.sin(); X = PI/3 + lam*TH.cos()
    return 3*al.cos()/4 + (al.cos()*Y.sinh() - al.sin()*X.sin())/(4*(Y.cosh() - X.cos()))
def iv(a, b): return arb(a).union(arb(b))
def cert_interval(fun, lo, hi, maxn=200000):
    """lower(fun(box)) > 0 on [lo, hi] by bisection; returns (ok, boxes, smallest width)"""
    stack = [(arb(lo), arb(hi))]; n = 0; small = 1e9
    while stack:
        a, b = stack.pop(); n += 1
        if n > maxn: return False, n, small
        if fun(a, b).lower() > 0: small = min(small, float(b - a)); continue
        m = (a + b)/2; stack += [(a, m), (m, b)]
    return True, n, small
