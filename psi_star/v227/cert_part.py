from flint import arb, ctx
import time
ctx.prec = 80
PI = arb.pi()
def iv(lo, hi):           # the arb interval [lo, hi] from two arbs
    return arb(lo).union(arb(hi))
def Fbox(pa, pb, la, lb):
    c = iv(arb(pb).cos(), arb(pa).cos()); s = iv(arb(pa).sin(), arb(pb).sin())   # monotone on [0, pi/2]
    lam = iv(arb(la), arb(lb))
    Y = lam*s; X = 5*PI/3 + lam*c
    absl = iv(arb(0) if (la <= 0 and lb >= 0) else (la if la > 0 else -lb), max(abs(la), abs(lb)))
    return c*(2*Y.exp() + (-Y).exp()) - 3*c*X.cos() - s*X.sin() - arb('1.2')*(-absl).exp()*(Y.cosh() - X.cos())
def certify(pa=PI/12, pb=PI/2, la=arb(-20), lb=arb(20), maxboxes=10**6):
    stack = [(pa, pb, la, lb)]; n = 0; done = 0; minside = 1e9
    while stack:
        a, b, c, d = stack.pop(); n += 1
        if n > maxboxes: return False, n, done, minside
        F = Fbox(a, b, c, d)
        if F.lower() > 0: done += 1; minside = min(minside, float(b - a), float(d - c)); continue
        if float((b - a)/(pb - pa)) > float((d - c)/(lb - la)): m = (a + b)/2; stack += [(a, m, c, d), (m, b, c, d)]
        else: m = (c + d)/2; stack += [(a, b, c, m), (a, b, m, d)]
    return True, n, done, minside
