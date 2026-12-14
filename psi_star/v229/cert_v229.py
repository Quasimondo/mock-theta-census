"""My own enclosures for Lemma P296 of v229 (Claude Opus, 14 Dec 2026), python-flint balls.
f(u) = iV/2 - Phi(u), Phi(u) = -u^2/2 + Li2(e^{i uh})/2 (continued below the axis), uh = u + pi/2; psi0 = arctan(5/2), v0 = 0.39 e^{i psi0}."""
from flint import arb, acb, ctx
ctx.prec = 140
PI = arb.pi(); I = acb(0, 1)
V = acb(arb(1)/2, arb(3).sqrt()/2).polylog(2).imag
PSI = arb(5)/2; PSI = PSI.atan(); E = acb(PSI.cos(), PSI.sin()); V0 = arb('0.39')*E
def Li2c(uh):
    if uh.imag > 0: return (I*uh).exp().polylog(2)
    if uh.imag < 0: return -(-I*uh).exp().polylog(2) - PI**2/6 + (uh - PI)**2/2
    raise ValueError('ball straddles the real axis')
def f(u): return I*V/2 - (-u*u/2 + Li2c(u + PI/2)/2)
def fp(u):                    # f' = u + (i/2) log(1 - e^{i uh}) continued: d/duh Li2(e^{i uh}) = -i log(1 - e^{i uh})
    uh = u + PI/2
    if uh.imag > 0: L = (1 - (I*uh).exp()).log()
    else: L = (1 - (-I*uh).exp()).log() + I*(uh - PI)     # log(1 - z) = log(-z) + log(1 - 1/z), log(-z) = i(uh - pi)
    return u + I*L/2
def newton_ball(m, rad):
    """interval Newton: N(B) = m - (f(m) - v0)/f'(B) inside B proves one solution in B"""
    B = acb(arb(m.real.mid(), rad), arb(m.imag.mid(), rad))
    N = m - (f(m) - V0)/fp(B)
    return N, (abs(N.real - m.real) + N.real.rad() < rad) and (abs(N.imag - m.imag) + N.imag.rad() < rad)
def iv(a, b): return arb(a).union(arb(b))
def g(u, phi): return (acb(phi.cos(), -phi.sin())*(f(u) - V0)).real
def cert(fun, lo, hi, maxn=200000):
    stack = [(arb(lo), arb(hi))]; n = 0; small = 1e9
    while stack:
        a, b = stack.pop(); n += 1
        if n > maxn: return False, n, small
        if fun(a, b).lower() > 0: small = min(small, float(b - a)); continue
        m = (a + b)/2; stack += [(a, m), (m, b)]
    return True, n, small
