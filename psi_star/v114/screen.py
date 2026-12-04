"""Addendum v114, later remark, item 4: a screen for a Hecke-type form of the double sums G'(1), G'(-1) (python-flint, to p^400).

A Hecke-type double sum divided by a product has a numerator with small bounded coefficients. So: multiply G'(+-1) by eta products
(p^d;p^d)^e and look at the largest coefficient.
 1. d = 1, 2, 4, 7, 14, 28 with |e1|, |e2| <= 3, |e4| <= 2, |e7|, |e14|, |e28| <= 1, with and without the factor 1/(1-p)   (6615 products each)
 2. d = 1, 2, 4, 8 with -6 <= e1 <= 3, -2 <= e2 <= 12, -8 <= e4 <= 3, |e8| <= 3                                           (12600 products)
 3. the best multiplier, (p^2;p^2)^3/((p;p)(p^4;p^4)): the growth of the coefficients before and after

python3 screen.py        (about half a minute)
"""
from flint import fmpz_series, ctx
N = 400
ctx.cap = N
p = fmpz_series([0, 1], N); one = fmpz_series([1], N); zero = fmpz_series([0], N)
def P(e, c=1): return c*p**e if 0 <= e < N else zero
def geo(e): return one/(one - p**e) if e < N else one
inv_s = [one]
for s in range(1, 70): inv_s.append(inv_s[-1]*geo(2*s))
w = [P(s*(s + 1)//2)*inv_s[s] for s in range(70)]
def invpoch(sg, base, step, n):
    r = one
    for i in range(n):
        if base + step*i < N: r = r/(one + sg*p**(base + step*i))
    return r
def Ft(eps, s): return -(one - p)*sum((P(s*k + k*(k - 1), eps**k)*invpoch(eps, s + 1, 2, k) for k in range(1, 30)), zero)
Gp = {eps: sum((w[s]*Ft(eps, s) for s in range(0, 34)), zero) for eps in (1, -1)}
def eta(d):
    r = one; k = 1
    while d*k < N: r = r*(one - p**(d*k)); k += 1
    return r
def mx(f): return max(abs(int(f[i])) for i in range(N))
pw = {}
for d in (1, 2, 4, 7, 8, 14, 28):
    e = eta(d); ei = one/e; pw[d] = {0: one}
    for k in range(1, 13): pw[d][k] = pw[d][k - 1]*e; pw[d][-k] = pw[d][-k + 1]*ei
print("1. six eta factors")
for eps in (1, -1):
    for name, extra in (("", one), ("/(1-p)", one/(one - p))):
        best = []
        for e1 in range(-3, 4):
            for e2 in range(-3, 4):
                for e4 in range(-2, 3):
                    c = Gp[eps]*extra*pw[1][e1]*pw[2][e2]*pw[4][e4]
                    for e7 in range(-1, 2):
                        for e14 in range(-1, 2):
                            for e28 in range(-1, 2): best.append((mx(c*pw[7][e7]*pw[14][e14]*pw[28][e28]), e1, e2, e4, e7, e14, e28))
        best.sort()
        print("   G'(%2d)%-7s lowest max|coefficient| to p^%d (max, e1, e2, e4, e7, e14, e28): %s  of %d" % (eps, name, N, best[:3], len(best)))
print("2. four eta factors, wider range")
for eps in (1, -1):
    best = []
    for e1 in range(-6, 4):
        for e2 in range(-2, 13):
            a = Gp[eps]*pw[1][e1]*pw[2][e2]
            for e4 in range(-8, 4):
                for e8 in range(-3, 4): best.append((mx(a*pw[4][e4]*pw[8][e8]), e1, e2, e4, e8))
    best.sort()
    print("   G'(%2d): lowest max|coefficient| to p^%d (max, e1, e2, e4, e8): %s  of %d" % (eps, N, best[:3], len(best)))
print("3. the best multiplier m = (p^2;p^2)^3/((p;p)(p^4;p^4))")
m = pw[2][3]*pw[1][-1]*pw[4][-1]
for eps in (1, -1):
    f = Gp[eps]*m
    blocks = lambda g: [max(abs(int(g[i])) for i in range(a, a + 100)) for a in (0, 100, 200, 300)]
    print("   G'(%2d):   max|c_n| on [0,100), [100,200), [200,300), [300,400): %s;   after multiplication by m: %s" % (eps, blocks(Gp[eps]), blocks(f)))
    print("             first 30 coefficients of m G'(%2d): %s" % (eps, [int(f[i]) for i in range(30)]))
