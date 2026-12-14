"""Independent check of Lemma E' of v35 (added 2 Dec 2026) and of how it gives Proposition M (iii) (Claude Opus, 14 Dec 2026).
Own code: Phi_b by its product formula (Im x > 0; Im x < 0 through Phi_b = Phi_{1/b}) and by Faddeev's integral
  Phi_b(y) = exp( int_{Im sigma = c_F} e^{-i w sigma} / (4 sigma sinh(pi sigma) sinh(pi x sigma)) d sigma ),  w = 2 pi b y,
for x > 0 (normalization fixed by comparing with the product at Im x > 0). Nothing from v35's scripts.
 1. The normalizations: Faddeev against the product; the inversion relation Phi_b(y) Phi_b(-y) = Phi_b(0)^2 e^{pi i y^2};
    the functional equation Phi_b(y - i/b) = Phi_b(y) (1 + p e^{2 pi y/b}), p = e^{-pi i/x}.
 2. The moduli (1) on a line, and Im(y^2) = Im(y0^2) + 2 s Im(y0 e^{-i delta}) - s^2 sin 2 delta.
 3. The far part for Im x > 0: the product bounds for s <= -s1, where |e^{2 pi b y}|, |e^{2 pi y/b}| <= 1/2.
 4. The far part near x0 > 0 (x = 0.7, 0.7 + 0.01i, 0.7 - 0.01i): N, the decomposition Phi_b(y) = Phi_b(y - iN/b) prod_j (1 + p^{2j+1} e^{2 pi y/b})^{-1},
    the bound |p^{2j+1} e^{2 pi y/b}| <= M e^{-kappa |s|} with the M and kappa of the text, the bound
    |e^{-i(w - 2 pi i N) sigma}| <= e^{c_F A1} e^{pi |t|} on the contour.
 5. The two bounds of the lemma on lines through several x (in the cut plane, both half-planes and on x > 0): sup of |1/Phi_b| on s <= 0 and
    of |e^{pi i y^2}/Phi_b| on s >= 0 (|s| <= 40), with the values settling at the ends; the kernel bound |1/(1 + e^{2 pi y/b}/wt)| <= 2
    for |s| >= s2; the Gaussian bound of the integrand of J_k."""
import mpmath as mp
import time
mp.mp.dps = 20
pi = mp.pi; t0 = time.time(); ok = True
def report(name, val, tol):
    global ok
    good = val < tol; ok &= good
    print(f'{name}: {mp.nstr(val, 3)}  {"ok" if good else "FAIL"}', flush=True)
def pinf(a, q):
    s = mp.mpc(1); k = 0
    while True:
        f = a*q**k; s *= 1 + f
        if abs(f) < mp.mpf(10)**(-mp.mp.dps - 4) and k > 2: return s
        k += 1
def Phi_prod(x, y):
    x = mp.mpc(x)
    if mp.im(x) < 0: x = 1/x                                         # Phi_b = Phi_{1/b}
    b = mp.sqrt(x); q = mp.expjpi(2*x); p = mp.expjpi(-1/x)
    return pinf(mp.expjpi(x)*mp.exp(2*pi*b*y), q)/pinf(p*mp.exp(2*pi*y/b), p**2)
def Phi_fad(x, y, cF=None):
    x = mp.mpc(x); b = mp.sqrt(x); w = 2*pi*b*y
    cF = cF or min(mp.mpf(0.5), mp.re(1/x)/2)
    f = lambda t: mp.exp(-1j*w*(t + 1j*cF))/(4*(t + 1j*cF)*mp.sinh(pi*(t + 1j*cF))*mp.sinh(pi*x*(t + 1j*cF)))
    return mp.exp(mp.quad(f, [-mp.inf, -20, -5, -1, 0, 1, 5, 20, mp.inf]))
def Phi_dec(x, y):
    """Phi_b(y) for x near the positive axis: shift by -iN/b into the strip |Im w - 2 pi N| <= pi, Faddeev there, times the product."""
    x = mp.mpc(x); b = mp.sqrt(x); p = mp.expjpi(-1/x); w = 2*pi*b*y
    N = int(mp.nint(mp.im(w)/(2*pi)))
    if N >= 0: fac = mp.fprod(1/(1 + p**(2*j + 1)*mp.exp(2*pi*y/b)) for j in range(N))
    else: fac = mp.fprod(1 + p**(-(2*j + 1))*mp.exp(2*pi*y/b) for j in range(-N))
    return Phi_fad(x, y - 1j*N/b)*fac, N
print('1. normalizations')
for x in (mp.mpc(0.6, 0.4), mp.mpc(1.3, 0.2)):
    for y in (mp.mpc(0.1, 0.05), mp.mpc(-0.3, -0.1)):
        report(f'  Faddeev vs product, x = {mp.nstr(x, 2)}, y = {mp.nstr(y, 2)} (relative)', abs(Phi_fad(x, y)/Phi_prod(x, y) - 1), 1e-15)
    y = mp.mpc(0.37, -0.21); b = mp.sqrt(x); p = mp.expjpi(-1/x)
    report(f'  inversion relation at x = {mp.nstr(x, 2)}', abs(Phi_prod(x, y)*Phi_prod(x, -y)/(Phi_prod(x, 0)**2*mp.expjpi(y*y)) - 1), 1e-17)
    report(f'  functional equation Phi(y - i/b) = Phi(y)(1 + p e^(2 pi y/b))', abs(Phi_prod(x, y - 1j/b)/(Phi_prod(x, y)*(1 + p*mp.exp(2*pi*y/b))) - 1), 1e-17)
x = mp.mpf(0.7); y = mp.mpc(0.4, 0.9)
v, N = Phi_dec(x, y)
report(f'  x = 0.7 (real): the decomposition with N = {N} against Faddeev directly (relative)', abs(v/Phi_fad(x, y) - 1), 1e-14)
xs = mp.mpc(0.7, 0.01)
report(f'  x = 0.7 + 0.01i: decomposition (N = {Phi_dec(xs, y)[1]}) against the product (relative)', abs(Phi_dec(xs, y)[0]/Phi_prod(xs, y) - 1), 1e-14)
print('2. the moduli (1) and Im(y^2) on a line')
worst = 0
for x, d, y0 in ((mp.mpc(0.6, 0.4), 0.3, mp.mpc(0.2, 0.5)), (mp.mpc(0.7, 0), 0.6, mp.mpc(-0.4, 0.3)), (mp.mpc(-0.8, 0.3), 0.1, mp.mpc(0.1, -0.2))):
    b = mp.sqrt(x); be = mp.arg(b); c1, c2 = mp.cos(be - d), mp.cos(be + d)
    for s in (mp.mpf('-7.3'), mp.mpf('0.4'), mp.mpf('5.1')):
        y = y0 + s*mp.expj(-d)
        worst = max(worst, abs(abs(mp.exp(2*pi*b*y)) - mp.exp(2*pi*mp.re(b*y0))*mp.exp(2*pi*abs(b)*c1*s))/abs(mp.exp(2*pi*b*y)),
                    abs(abs(mp.exp(2*pi*y/b)) - mp.exp(2*pi*mp.re(y0/b))*mp.exp(2*pi*c2*s/abs(b)))/abs(mp.exp(2*pi*y/b)),
                    abs(mp.im(y*y) - (mp.im(y0*y0) + 2*s*mp.im(y0*mp.expj(-d)) - s*s*mp.sin(2*d))))
report('  (1) and the formula for Im(y^2) at three lines, three s', worst, 1e-17)
print('3. the far part, Im x > 0: product bounds for s <= -s1')
for x, d, y0 in ((mp.mpc(0.6, 0.4), 0.3, mp.mpc(0.2, 0.5)), (mp.mpc(-0.8, 0.3), 0.1, mp.mpc(0.1, -0.2)), (mp.mpc(2.5, 0.5), 0.4, mp.mpc(-0.3, 0.6))):
    b = mp.sqrt(x); q = mp.expjpi(2*x); p = mp.expjpi(-1/x); aq, ap = abs(q), abs(p)
    lo = mp.fprod(1 - aq**(k + 0.5)/2 for k in range(400))/mp.fprod(1 + ap**(2*k + 1)/2 for k in range(400))
    hi = mp.fprod(1 + aq**(k + 0.5)/2 for k in range(400))/mp.fprod(1 - ap**(2*k + 1)/2 for k in range(400))
    s1 = 0
    while not (abs(mp.exp(2*pi*b*(y0 - s1*mp.expj(-d)))) <= 0.5 and abs(mp.exp(2*pi*(y0 - s1*mp.expj(-d))/b)) <= 0.5): s1 += 0.05
    vals = [abs(Phi_prod(x, y0 + s*mp.expj(-d))) for s in mp.linspace(-s1 - 30, -s1, 121)]
    good = lo <= min(vals) and max(vals) <= hi; ok &= good
    print(f'  x = {mp.nstr(x, 2)}: s1 = {mp.nstr(s1, 3)}; |Phi_b| on [-s1 - 30, -s1] in [{mp.nstr(min(vals), 6)}, {mp.nstr(max(vals), 6)}], bounds [{mp.nstr(lo, 6)}, {mp.nstr(hi, 6)}]  {"ok" if good else "FAIL"}')
print('4. the far part near x0 = 0.7')
d = 0.5; y0 = mp.mpc(0.3, 0.4)
for x in (mp.mpf(0.7), mp.mpc(0.7, 0.01), mp.mpc(0.7, -0.01)):
    xx = mp.mpc(x)                                                      # near x0 the text works with b itself, on both sides
    b = mp.sqrt(xx); p = mp.expjpi(-1/xx); be = mp.arg(b); c2 = mp.cos(be + d)
    M = mp.exp(2*pi*abs(y0)/abs(b) + 2*pi*abs(b)*abs(y0)*abs(mp.im(1/xx)))
    kap = 2*pi*c2/abs(b) - 2*pi*abs(b)*abs(mp.im(1/xx))
    A1 = 2*pi*abs(b*y0); cF = min(mp.mpf(0.5), mp.re(1/xx)/2)
    worst_u = 0; worst_k = 0; worst_N = 0
    for s in mp.linspace(-25, 0, 26):
        y = y0 + s*mp.expj(-d); w = 2*pi*b*y; N = int(mp.nint(mp.im(w)/(2*pi)))
        worst_N = max(worst_N, abs(N) - (abs(b)*(abs(y0) + abs(s)) + 0.5))
        for j in range(abs(N)):
            e = 2*j + 1 if N >= 0 else -(2*j + 1)
            u = abs(p**e*mp.exp(2*pi*y/b)); worst_u = max(worst_u, u/(M*mp.exp(-kap*abs(s))))
        for t in (-30, -3, 0.5, 7, 40):
            sg = t + 1j*cF
            lhs = abs(mp.exp(-1j*(w - 2j*pi*N)*sg)); worst_k = max(worst_k, lhs/(mp.exp(cF*A1)*mp.exp(pi*abs(t))))
    good = worst_N <= 0 and worst_u <= 1 and worst_k <= 1 + 1e-15 and kap > 0; ok &= good
    print(f'  x = {mp.nstr(x, 3)}: kappa = {mp.nstr(kap, 4)} (2 pi cos(delta)/b0 = {mp.nstr(2*pi*mp.cos(d)/mp.sqrt(0.7), 4)}), M = {mp.nstr(M, 4)}; max |N| - (|b|(|y0|+|s|) + 1/2) = {mp.nstr(worst_N, 3)}, max u_j/(M e^(-kappa|s|)) = {mp.nstr(worst_u, 3)}, max of the integrand ratio = {mp.nstr(worst_k, 3)}  {"ok" if good else "FAIL"}')
print('5. the bounds of the lemma along whole lines (|s| <= 40)')
def Phi_any(x, y):
    return Phi_dec(x, y)[0] if mp.im(x) == 0 else Phi_prod(x, y)
def invbound(x, y):          # |e^{pi i y^2}/Phi_b(y)|: directly for Im x != 0; on x > 0 as |Phi_b(-y)|/|Phi_b(0)|^2 (inversion relation, part 1),
    if mp.im(x) != 0: return abs(mp.expjpi(y*y)/Phi_prod(x, y))     # since Faddeev's integral cannot be evaluated where Re w is large
    return abs(Phi_dec(x, -y)[0])/abs(Phi_dec(x, mp.mpc(0))[0])**2
for x, d, y0, wt in ((mp.mpc(0.6, 0.4), 0.3, mp.mpc(0.2, 0.5), mp.mpc(0.4, 0.7)), (mp.mpc(-0.8, 0.3), 0.1, mp.mpc(0.1, -0.2), mp.mpc(-1.2, 0.1)),
                     (mp.mpc(0.6, -0.4), 0.3, mp.mpc(0.2, 0.5), mp.mpc(0.4, 0.7)), (mp.mpf(0.7), 0.5, mp.mpc(0.3, 0.4), mp.mpc(0.9, -0.5))):
    b = mp.sqrt(x)
    neg = [abs(1/Phi_any(x, y0 + s*mp.expj(-d))) for s in range(-40, 1, 2)]
    pos = [invbound(x, y0 + s*mp.expj(-d)) for s in range(0, 41, 2)]
    ker = [abs(1/(1 + mp.exp(2*pi*(y0 + s*mp.expj(-d))/b)/wt)) for s in list(range(-40, -9)) + list(range(10, 41))]
    settle = max(abs(neg[0]/neg[1] - 1), abs(pos[-1]/pos[-2] - 1))
    good = max(ker) <= 2 and settle < 1e-3; ok &= good
    print(f'  x = {mp.nstr(x, 2)}, delta = {d}: sup |1/Phi_b| on s <= 0 = {mp.nstr(max(neg), 4)} (s = -40: {mp.nstr(neg[0], 6)}), sup |e^(pi i y^2)/Phi_b| on s >= 0 = {mp.nstr(max(pos), 4)} (s = 40: {mp.nstr(pos[-1], 6)}); change over the last step {mp.nstr(settle, 2)}; max kernel factor for |s| >= 10: {mp.nstr(max(ker), 4)}  {"ok" if good else "FAIL"}', flush=True)
    # Gaussian bound of the integrand: |e^{-pi i y^2 + 2 pi v y}/(Phi_b (1 + e^{2 pi y/b}/wt))| e^{pi sin(2 delta) s^2} stays bounded, s <= 0
    v = mp.mpc(0.3, -0.2)
    g = [abs(mp.exp(-1j*pi*(y0 + s*mp.expj(-d))**2 + 2*pi*v*(y0 + s*mp.expj(-d)))/(Phi_any(x, y0 + s*mp.expj(-d))*(1 + mp.exp(2*pi*(y0 + s*mp.expj(-d))/b)/wt)))*mp.exp(pi*mp.sin(2*d)*s*s - 2*pi*abs(v)*abs(s)) for s in range(-12, 1, 2)]
    g += [abs(mp.exp(-2j*pi*(y0 + s*mp.expj(-d))**2 + 2*pi*v*(y0 + s*mp.expj(-d)))/(1 + mp.exp(2*pi*(y0 + s*mp.expj(-d))/b)/wt))*invbound(x, y0 + s*mp.expj(-d))*mp.exp(2*pi*mp.sin(2*d)*s*s - 2*pi*abs(v)*abs(s)) for s in range(0, 13, 2)]
    print(f'    integrand times e^(pi sin(2 delta) s^2 - 2 pi |v| |s|) (s <= 0) or e^(2 pi sin(2 delta) s^2 - 2 pi |v||s|) (s >= 0), |s| <= 12: max {mp.nstr(max(g), 4)}, at |s| = 12: {mp.nstr(g[0], 3)}, {mp.nstr(g[-1], 3)}')
print(f'{"ALL OK" if ok else "SOME FAILED"}  ({time.time() - t0:.0f} s)')
