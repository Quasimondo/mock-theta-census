"""L15: Zagier, Quantum modular forms (Clay Math. Proc. 11 (2010) 659-675), Example 1, p. 663-664,
read from page images: small values of sigma at roots of unity and the expansion of sigma(e^{-t})."""
import sympy as sp
q, t = sp.symbols('q t')
def sig(x, K):      # Zagier (8), first line, terminating at a root of unity
    s, p = 1, 1
    for n in range(K):
        s += (-1)**n * x**(n+1) * p; p *= 1 - x**(n+1)
    return sp.nsimplify(sp.expand(s))
def sigstar(x, K):
    s, p = 0, 1
    for n in range(K):
        s += x**(n+1) * p; p *= 1 - x**(2*n+2)
    return sp.expand(-2*s)
w = sp.Rational(-1, 2) + sp.sqrt(3)*sp.I/2
for name, x, K in [('1', 1, 3), ('-1', -1, 4), ('w', w, 6), ('i', sp.I, 8), ('-i', -sp.I, 8)]:
    a = sp.simplify(sig(x, K)); b = sp.simplify(-sigstar(1/x if x != 1 else 1, K))
    print('sigma(%s) = %s ; -sigma*(1/%s) = %s' % (name, sp.simplify(sp.expand(a)), name, sp.simplify(sp.expand(b))))
print('printed: sigma(w) = 2w+6 ->', sp.simplify(2*w + 6), '; check w^2 version', sp.simplify(sig(w**2, 6)))
# sigma(e^{-t}) as a power series: k large enough terms, each term O(t^n)
M = 8
x = sp.exp(-t)
s, p = 0, 1
for n in range(M + 1):
    s += (-1)**n * x**(n+1) * p; p *= 1 - x**(n+1)
ser = sp.series(1 + s, t, 0, 7).removeO()
print('sigma(e^-t) =', sp.expand(ser))
print('printed:     2 - 2t + 5t^2 - 55/3 t^3 + 1073/12 t^4 - 32671/60 t^5 + 286333/72 t^6')
