# Control: do 2-power denominators cancel for any sum  sum (-1)^n q^{e(n)}/(-q;q)_n  expanded in u = q-1?
import mpmath as mp
mp.mp.dps = 80; K = 14
def coeffs(e):
    f = lambda u: mp.nsum(lambda n: (-1)**int(n)*(1+u)**e(int(n))/mp.qp(-(1+u),1+u,int(n)), [0, mp.inf]) if False else \
        sum((-1)**n*(1+u)**e(n)/mp.qp(-(1+u),1+u,n) for n in range(400))
    return mp.taylor(f, 0, K, method='step', h=mp.mpf('1e-4')) if False else mp.taylor(f, 0, K)
for lab, e in [('1/2 f1*: e=n^2+n', lambda n: n*n+n), ('control e=n', lambda n: n), ('control e=n^2', lambda n: n*n), ('control e=0', lambda n: 0)]:
    c = coeffs(e)
    out = []
    for k, x in enumerate(c):
        # smallest 3^a * 2^b making it integral (a,b <= 40)
        best = None
        for b in range(0, 41):
            for a in range(0, 41):
                y = x*mp.mpf(3)**a*mp.mpf(2)**b
                if abs(y - mp.nint(y)) < mp.mpf(10)**-40: best = (a, b); break
            if best: break
        out.append(best)
    print(lab, '(3-exp, 2-exp) per coefficient:', out)
