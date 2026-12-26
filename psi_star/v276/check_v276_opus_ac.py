# Part 5 of the independent check of v276 (Claude Opus 5.5): the kernel saddle action xi_ker(a) = -(V_a(w_1) + pi^2/12),
# with V_a(w) = -w^2/2 + Li_2(-e^w) - 2 pi i a w, w_1 + log(1 + e^{w_1}) + 2 pi i a = 0 continued from w_1(0) = -log phi
# (the exponent of the integrand of I(a/b) is (G(w) - 2 pi i a w)/t). Numerics only: the Remark of v276 section 5.
from mpmath import mp, mpf, findroot, log, exp, sqrt, polylog, pi, re, im, arg, degrees, nstr
mp.dps = 30
def xi(a, w0):
    w = findroot(lambda w: w + log(1 + exp(w)) + 2j*pi*a, w0)
    return -(-w**2/2 + polylog(2, -exp(w)) - 2j*pi*a*w + pi**2/12), w
w = -log((1 + sqrt(5))/2); vals = []; wac = None
for i in range(1, 1000):
    a = mpf(i)/1000; x, w = xi(a, w); vals.append((a, x))
    if i == 107: wac = w
ac = findroot(lambda a: re(xi(a, wac)[0]), mpf('0.107'))
print('a_c = %s, xi_ker(a_c) = %s' % (nstr(ac, 18), nstr(xi(ac, wac)[0], 12)))
print('arg xi_ker at a = 0.001, 0.5, 0.999: %s, %s, %s deg' % tuple(nstr(degrees(arg(x)), 6) for a, x in vals if a in (mpf(1)/1000, mpf(1)/2, mpf(999)/1000)))
print('Im xi_ker < 0 on the grid a = 0.001..0.999: %s; arg increasing: %s' % (all(im(x) < 0 for _, x in vals),
      all(arg(vals[i + 1][1]) > arg(vals[i][1]) for i in range(len(vals) - 1))))
