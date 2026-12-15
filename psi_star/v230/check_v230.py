"""Independent check of addendum v230 (Claude Opus, 15 Dec 2026). Own code, nothing from conjugate.py or large_orders.py.
 A. Lemma P299 by my own enclosure: the boundary of G~ cut into segments, f~ enclosed on each whole segment in python-flint balls
    (no Lipschitz constant), |f~| > 2 on every segment; the winding number from the principal arguments of the quotients of the end
    values, each segment's image lying in a disc that misses 0. In the strip 0 < Re uh < 2pi the continuations of Li2(e^{i uh}) and
    log(1 - e^{i uh}) from Im uh > 0 are the principal branches (e^{i uh} never lies on [1, oo) there); I use them directly and compare
    with the formula of the text below the axis. The saddle, f~'' = 1 - 1/(2 phi), pi dist(G~, 2piZ), max |f~'| on a grid (<= 7.2).
 B. Lemma P298 and Theorem 240 (a) by a second implementation of the saddle series: Taylor coefficients of the phase, of A and of the
    eps_i(uh) computed numerically (mpmath), the steepest-descent coordinate and its inverse as power series, T_j = sum_{m+i=j} (2m-1)!!
    h_{i,2m}/h_{0,0}; at the three saddles u0 = i log phi (y = phi), uh^sigma = pi - i log phi of Phi^(-1) (y = -1/phi) and pi/3 (y = e^{2 pi i/3},
    the saddle of g_i at q = -1); against my own recipe_ball (psi_star/v214/check_v214.py) for the alpha_j and beta_j.
 C. Theorem 240 (b), (c) seen on the alpha_j, j <= 60 (my recipe_ball): |alpha_j| 1.95^j/j! <= 1, (|alpha_j|/j!)^(1/j); Gamma(i + 1/2) <= 2 Gamma(j + 1/2).
 D. Corollary 95 (a): the terms of M(n) at n = 50, 400 decay like (A0/1.95)^j; M(n) against OE(n) (the error of (b) is O(e^{0.994 sqrt n}))."""
import os, sys, io, contextlib, time
import mpmath as mp
from flint import arb, acb, ctx
here = os.path.dirname(os.path.abspath(__file__))
t00 = time.time(); ok = True
def report(name, val, tol):
    global ok
    good = val < tol; ok &= good
    print(f'{name}: {mp.nstr(val, 3)}  {"ok" if good else "FAIL"}', flush=True)
print('A. Lemma P299')
ctx.prec = 120
PI = arb.pi(); I = acb(0, 1); PHI = (1 + arb(5).sqrt())/2; LP = PHI.log()
A0 = PI**2/20
def ft(u):        # f~ = -A0 - Phi^(-1), Phi^(-1) = -(uh - pi)^2/2 + Li2(e^{i uh})/2, principal Li2 in the strip
    return -A0 + (u - PI)**2/2 - (I*u).exp().polylog(2)/2
US = acb(PI, -LP)
mp.mp.dps = 40
def ft_m(u, below_formula=False):
    z = mp.exp(1j*u)
    L2 = (-mp.polylog(2, 1/z) - mp.pi**2/6 + (u - mp.pi)**2/2) if below_formula else mp.polylog(2, z)
    return -mp.pi**2/20 + (u - mp.pi)**2/2 - L2/2
w = max(abs(ft_m(mp.mpc(x, y)) - ft_m(mp.mpc(x, y), True)) for x in (0.8, 2.0, 3.1, 4.4, 5.5) for y in (-3.1, -1.0, -0.01))
report('  the principal Li2(e^(i uh)) below the axis equals the continuation formula of the text (15 points)', w, 1e-35)
report(f'  f~(pi - i log phi), f~\'(pi - i log phi), f~\'\' - (1 - 1/(2 phi)) (f~\'\' = {mp.nstr(mp.diff(ft_m, mp.pi - 1j*mp.log(mp.phi), 2), 12)})',
       abs(ft_m(mp.pi - 1j*mp.log(mp.phi))) + abs(mp.diff(ft_m, mp.pi - 1j*mp.log(mp.phi))) + abs(mp.diff(ft_m, mp.pi - 1j*mp.log(mp.phi), 2) - (1 - 1/(2*mp.phi))), 1e-30)
x0, x1, y0, y1 = PI - arb('2.45'), PI + arb('2.45'), arb('-3.2'), arb('2.2')
corners = [acb(x0, y0), acb(x1, y0), acb(x1, y1), acb(x0, y1)]
def seg_ball(a, b):     # the segment [a, b] as one complex ball (union of the end points: the segment is axis-parallel)
    return acb(a.real.union(b.real), a.imag.union(b.imag))
minabs = 10.0; nseg = 0; total = arb(0); okw = True
for k in range(4):
    a, b = corners[k], corners[(k + 1) % 4]
    stack = [(a, b)]; pieces = []
    while stack:
        p, q = stack.pop()
        F = ft(seg_ball(p, q))
        lo = abs(F).lower()
        if lo > 2 and 2*max(F.real.rad(), F.imag.rad()) < abs(F).lower()/2:
            pieces.append((p, q)); minabs = min(minabs, float(lo)); continue
        m = (p + q)/2; stack += [(m, q), (p, m)]
    pieces.sort(key=lambda pq: float(abs(pq[0] - a).mid()))
    for p, q in pieces:
        total += (ft(q)/ft(p)).arg(); nseg += 1
wind = total/(2*PI)
good = minabs > 2 and abs(wind - 2).upper() < 1e-10; ok &= good
print(f'  boundary of G~: {nseg} segments, each enclosed as a whole; smallest lower bound of |f~| on a segment {minabs:.5f} (> 2.0); winding number {wind.mid().str(12)} +- {float(wind.rad()):.1e}  {"ok" if good else "FAIL"}')
report(f'  pi dist(G~, 2piZ) = pi (pi - 2.45) = {(PI*(PI - arb("2.45"))).mid().str(6)} > 2.0 >= 1.95 (margin)', float((2 - PI*(PI - arb('2.45'))).upper()) + 1, 1)
mx = 0
for i in range(0, 61):
    for j in range(0, 61):
        u = mp.mpc(mp.pi - 2.45 + 4.9*i/60, -3.2 + 5.4*j/60)
        mx = max(mx, abs(mp.diff(ft_m, u)))
report(f'  max |f~\'| on a 61 x 61 grid of the closed rectangle = {mp.nstr(mx, 5)} (the text bounds it by 7.2)', mx - 7.2, 0)
crit = [1j*mp.log(mp.phi), 2*mp.pi + 1j*mp.log(mp.phi)]
fd = [mp.diff(ft_m, c) for c in crit]
print(f'  §2 remark: at i log phi and 2 pi + i log phi (z = 1/phi), |f~| = {mp.nstr(abs(ft_m(crit[0])), 6)}, {mp.nstr(abs(ft_m(crit[1])), 6)} (text 4.23), but f~\' = {mp.nstr(fd[0], 6)}, {mp.nstr(fd[1], 6)}: they are critical points of Phi (sheet 0), not of Phi^(-1)')
sols = set()
for x in (0.4, 1.5, 3.1, 4.7, 5.9):
    for y in (-3.0, -1.5, -0.4, 0.4, 2.0):
        try:
            r = mp.findroot(lambda u: mp.diff(ft_m, u), mp.mpc(x, y))
            if 0 < mp.re(r) < 2*mp.pi and abs(mp.diff(ft_m, r)) < 1e-25: sols.add((round(float(mp.re(r)), 8), round(float(mp.im(r)), 8)))
        except Exception: pass
report(f'  critical points of Phi^(-1) found in the strip from 25 starting points: {sorted(sols)} (only pi - i log phi; z^2 + z = 1 and the branch leave no other)', len(sols) - 1, 0.5)
print('B. Lemma P298 and Theorem 240 (a): a second implementation of the saddle series')
mp.mp.dps = 50
J = 6; K = 2*J + 2
def smul(a, b): return [mp.fsum(a[i]*b[k - i] for i in range(k + 1)) for k in range(min(len(a), len(b)))]
def spow(a, n):
    r = [mp.mpc(1)] + [mp.mpc(0)]*(len(a) - 1)
    for _ in range(n): r = smul(r, a)
    return r
def scomp(f, g):            # f(g(s)), g(0) = 0
    r = [mp.mpc(0)]*len(g); gp = [mp.mpc(1)] + [mp.mpc(0)]*(len(g) - 1)
    for k in range(len(f)):
        r = [r[i] + f[k]*gp[i] for i in range(len(g))]; gp = smul(gp, g)
    return r
def ssqrt(a):               # a[0] != 0
    r = [mp.sqrt(a[0])] + [mp.mpc(0)]*(len(a) - 1)
    for k in range(1, len(a)):
        r[k] = (a[k] - mp.fsum(r[i]*r[k - i] for i in range(1, k)))/(2*r[0])
    return r
def sinv(g):                # the inverse series of g, g(0) = 0, g'(0) != 0
    n = len(g); x = [mp.mpc(0), 1/g[1]] + [mp.mpc(0)]*(n - 2)
    for _ in range(n):
        c = scomp(g, x); x = [x[i] - (c[i] - (1 if i == 1 else 0))/g[1] for i in range(n)]
    return x
def eps_list(uh, n):        # eps_0..eps_n of exp(sum_k B_2k (2 tau)^(2k-1) Li_{2-2k}(z)/(2k)!)
    z = mp.exp(1j*uh); L = [mp.mpc(0)]*(n + 1)
    for k in range(1, n + 2):
        if 2*k - 1 <= n: L[2*k - 1] = mp.bernoulli(2*k)*2**(2*k - 1)*mp.polylog(2 - 2*k, z)/mp.factorial(2*k)
    E = [mp.mpc(1)] + [mp.mpc(0)]*n
    for m in range(1, n + 1):
        E[m] = mp.fsum(k*L[k]*E[m - k] for k in range(1, m + 1))/m
    return E
def saddle_T(Phi, us, Afun):
    F = mp.taylor(lambda x: Phi(us) - Phi(us + x), 0, K + 2)        # F = beta x^2/2 + ...
    q = [F[k + 2] for k in range(K + 1)]                             # F/x^2
    s_of_x = [mp.mpc(0)] + ssqrt([2*c for c in q])                   # s = x sqrt(2F/x^2)
    s_of_x = s_of_x[:K + 1]
    x_of_s = sinv(s_of_x)
    dx = [(k + 1)*x_of_s[k + 1] for k in range(K)] + [mp.mpc(0)]
    Aser = mp.taylor(lambda x: Afun(us + x), 0, K)
    epsser = [mp.taylor(lambda x, i=i: eps_list(us + x, J)[i], 0, K) for i in range(J + 1)]
    a = smul(scomp(Aser, x_of_s), dx)
    T = []
    h00 = a[0]
    for j in range(J + 1):
        tot = mp.mpc(0)
        for i in range(j + 1):
            m = j - i; h = smul(a, scomp(epsser[i], x_of_s))
            tot += mp.fac2(2*m - 1)*h[2*m] if m > 0 else h[0]
        T.append(tot/h00)
    return T
def Phi0(uh): return -uh*uh/2 + mp.polylog(2, mp.exp(1j*uh))/2
def Phim1(uh): return -(uh - mp.pi)**2/2 + mp.polylog(2, mp.exp(1j*uh))/2
def Aorig(uh): return mp.exp(1j*uh/2)*(1 - mp.exp(1j*uh))**mp.mpf(-0.5)
def Phiq(uh): return -(uh - mp.pi/2)**2/2 + mp.polylog(2, mp.exp(1j*uh))/2
Tphi = saddle_T(Phi0, 1j*mp.log(mp.phi), Aorig)
Tsig = saddle_T(Phim1, mp.pi - 1j*mp.log(mp.phi), Aorig)
Tq = saddle_T(Phiq, mp.pi/3, Aorig)
def times_exp(T, c):        # coefficients of e^{c tau} sum T_j tau^j
    return [mp.fsum(T[j - k]*c**k/mp.factorial(k) for k in range(j + 1)) for j in range(len(T))]
print('  rho_j(phi), j <= 5: ' + ', '.join(mp.nstr(mp.re(t), 7) for t in Tphi[:6]) + ' (text 1, -0.180902, 0.0363627, -0.0131763, 0.00898916, -0.00869676)')
print('  rho_j(-1/phi), j <= 5: ' + ', '.join(mp.nstr(mp.re(t), 7) for t in Tsig[:6]) + ' (text 1, -0.0690983, 0.0223873, 0.00713464, 0.00652308, 0.00678784)')
src = open(os.path.join(here, '..', 'v214', 'check_v214.py')).read(); cut = src.index("t = time.time(); al = recipe_ball")
ns = {'__name__': 'v214'}; cwd = os.getcwd(); os.chdir(os.path.join(here, '..', 'v214'))
with contextlib.redirect_stdout(io.StringIO()): exec(src[:cut], ns)
os.chdir(cwd); ctx.prec = 600                    # 300 bits are not enough for alpha_60 (my slip: the first run had 0.301 at j = 60)
al = ns['recipe_ball'](acb((arb(5).sqrt() - 1)/2), 60); be = ns['recipe_ball'](acb(arb(-1)/2, -arb(3).sqrt()/2), 60)
alm = [mp.mpc(mp.mpf(x.real.mid().str(55, radius=False)), mp.mpf(x.imag.mid().str(55, radius=False))) for x in al]
bem = [mp.mpc(mp.mpf(x.real.mid().str(55, radius=False)), mp.mpf(x.imag.mid().str(55, radius=False))) for x in be]
lhs = times_exp(Tphi, mp.mpf(1)/8)
report(f'  (b) at y = phi: e^(tau/8) sum rho_j tau^j against my alpha_j, j <= {J} (alpha_1 = {mp.nstr(mp.re(lhs[1]), 10)} = -sqrt5/40, alpha_2 = {mp.nstr(mp.re(lhs[2]), 10)} = 69/3200)', max(abs(lhs[j] - alm[j]) for j in range(J + 1)) + abs(lhs[1] + mp.sqrt(5)/40) + abs(lhs[2] - mp.mpf(69)/3200), 1e-25)
lq = times_exp(Tq, mp.mpf(1)/8)
report(f'  at y = e^(2 pi i/3) (the saddle pi/3): e^(tau/8) sum rho_j tau^j against my beta_j, j <= {J} (beta_1 = {mp.nstr(lq[1], 12)}, -17 sqrt3 i/216 = {mp.nstr(-17*mp.sqrt(3)/216, 12)} i)', max(abs(lq[j] - bem[j]) for j in range(J + 1)), 1e-25)
rhs = times_exp([Tphi[j]*(-1)**j for j in range(J + 1)], -mp.mpf(1)/4)
report(f'  (c) and Theorem 240 (a): sum rho_j(-1/phi) tau^j - e^(-tau/4) sum rho_j(phi) (-tau)^j, j <= {J}', max(abs(Tsig[j] - rhs[j]) for j in range(J + 1)), 1e-25)
report('  without the factor e^(-tau/4) (control): |rho_1(-1/phi) + rho_1(phi)| must not vanish', 1/abs(Tsig[1] + Tphi[1]), 10)
print('C. Theorem 240 (b), (c) on the coefficients; Corollary 95')
rows = [abs(alm[j])*mp.mpf('1.95')**j/mp.factorial(j) for j in range(61)]
report(f'  max_j<=60 |alpha_j| 1.95^j/j! = {mp.nstr(max(rows), 4)} (at j = {rows.index(max(rows))}); at j = 60: {mp.nstr(rows[60], 3)}', max(rows) - 1, 1e-20)
print('  (|alpha_j|/j!)^(1/j) at j = 20, 40, 60: ' + ', '.join(mp.nstr((abs(alm[j])/mp.factorial(j))**(mp.mpf(1)/j), 5) for j in (20, 40, 60)) + f' (text 0.20582, 0.22444, 0.23211; limit 5/(2 pi^2) = {mp.nstr(5/(2*mp.pi**2), 5)})')
report('  Gamma(i + 1/2) <= 2 Gamma(j + 1/2) for 0 <= i <= j <= 60', max(mp.gamma(i + 0.5) - 2*mp.gamma(j + 0.5) for j in range(61) for i in range(j + 1)), 1e-30)
mp.mp.dps = 40
A0m = mp.pi**2/20
def OE(N):
    # O(q) = sum q^{m(m+1)/2}/(q^2; q^2)_m as a power series to q^N
    tot = [0]*(N + 1); m = 0
    while m*(m + 1)//2 <= N:
        ser = [0]*(N + 1); ser[m*(m + 1)//2] = 1
        for k in range(1, m + 1):
            for n in range(2*k, N + 1): ser[n] += ser[n - 2*k]
        for n in range(N + 1): tot[n] += ser[n]
        m += 1
    return tot
oe = OE(400)
for n in (50, 400):
    terms = [mp.sqrt(2/mp.sqrt(5))*alm[j]*(A0m/n)**(mp.mpf(j + 1)/2)*mp.besseli(j + 1, 2*mp.sqrt(A0m*n)) for j in range(60)]
    M = mp.fsum(terms)
    ratio = max(abs(terms[j])/((A0m/mp.mpf('1.95'))**j*mp.exp(2*mp.sqrt(A0m*n))) for j in range(60))
    good = ratio < 10 and abs(terms[59]) < 1e-20*abs(M); ok &= good
    print(f'  (a) n = {n}: |term_j|/((A0/1.95)^j e^(2 sqrt(A0 n))) <= {mp.nstr(ratio, 3)} for j < 60, last term / M = {mp.nstr(abs(terms[59]/M), 2)}; M(n) = {mp.nstr(mp.re(M), 12)}, OE(n) = {oe[n]}, |OE - M|/e^(0.994 sqrt n) = {mp.nstr(abs(oe[n] - mp.re(M))/mp.exp(0.994*mp.sqrt(n)), 3)}  {"ok" if good else "FAIL"}')
print(f'{"ALL OK" if ok else "SOME FAILED"}  ({time.time() - t00:.0f} s)')
