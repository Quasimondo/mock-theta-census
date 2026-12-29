# The number of odd-even partitions, II -- numerical tests of the statements (not part of any proof).
#
# Needs mpmath; imports oe_recipe.py (the file of the first paper, standard library only: the coefficients a_j, b_j
# in exact arithmetic). No arguments. About two minutes.
#   A  Lemma 3.1 (b): the Borel-Laplace form of the product
#   B  Lemma 4.1: the path of steepest descent as a graph
#   C  Proposition 5.1 and Proposition 9.2: the size of g_1 in every direction, and the cut series
#   D  Section 7: the recipe on the side of the sum, its symmetry, and the parity of the a_j
#   E  Lemma 10.2: the constant 0.035
#   F  Corollaries 11.5 (c) and 13.4: the cut series at q = -1
#   G  Theorem 14.3: the fourth roots of unity
#   H  Theorem 16.1 and Corollary 16.3 against the exact numbers OE(n)
import sys, time
import mpmath as mp
from mpmath import mpf, mpc, pi, sqrt, exp, log, polylog, besseli, nstr, re, im, clsin
from fractions import Fraction as Fr
import oe_recipe
T0 = time.time(); ALL = []
def check(name, ok):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name); sys.stdout.flush()
mp.mp.dps = 30
I = mpc(0, 1); phi = (1 + sqrt(5))/2; A0 = pi**2/20; V = clsin(2, pi/3)
def Phi(u): return -u*u/2 + polylog(2, exp(I*u))/2

# ---------------------------------------------------------------- A
mp.mp.dps = 15
def rho_hat(u, s, N=300):
    z = exp(I*u); y = lambda w: w/(1 - w); tot = mpc(0); s2 = mpf(0)
    for n in range(1, N + 1):
        tot += (y(z*exp(I*s/(pi*n))) + y(z*exp(-I*s/(pi*n))))/(2*pi**2*n*n); s2 += mpf(1)/(n*n)
    return tot + 2*y(z)*(pi**2/6 - s2)/(2*pi**2)            # the tail, up to O(N^-3)
u = mpf('0.7') + mpf('0.5')*I; tau = mpf('0.3')*(1 + mpf('0.8')*I); z = exp(I*u); Q = exp(-2*tau)
lhs = -log(mp.qp(z, Q))
rhs = polylog(2, z)/(2*tau) - log(1 - z)/2 + mp.quad(lambda s: exp(-s/tau)*rho_hat(u, s), mp.linspace(0, 12, 13))
check("A  Lemma 3.1 (b) at u = 0.7 + 0.5 i, tau = 0.3 (1 + 0.8 i): the two sides differ by %s; |rho-hat| <= |z|/(6 (1 - |z|)) at s = 0, 1, 5: %s"
      % (nstr(abs(lhs - rhs), 2), all(abs(rho_hat(u, s)) <= abs(z)/(6*(1 - abs(z))) for s in (0, 1, 5))), abs(lhs - rhs) < 1e-6)

# ---------------------------------------------------------------- B
mp.mp.dps = 25
def ycurve(x): return mp.findroot(lambda y: im(Phi(x + I*y)), (mpf('1e-9'), mpf(3)), solver='bisect', tol=mpf(10)**(-20))
xs = [pi*k/40 for k in range(1, 40)]; ys = [ycurve(x) for x in xs]; ph = [re(Phi(x + I*y)) for x, y in zip(xs, ys)]
okg = all(0 < y <= clsin(2, x)/(2*x) for x, y in zip(xs, ys)) and all(ph[k + 1] < ph[k] for k in range(len(ph) - 1)) and ph[0] < A0
y3 = ycurve(mpf('2.8'))
H = lambda u: (abs(Phi(u)) + re(Phi(u)))/2
mxH = max(H(mpf('2.8') + mpf(k)/20 + I*y3) for k in range(0, 801))
check("B  Lemma 4.1: 0 < y(x) <= Cl_2(x)/(2x) and Phi real, decreasing, below A_0 at 39 points; y(0.001) = %s (log phi = %s); y(2.8) = %s < 0.0424; "
      "largest H on the tail, 2.8 <= x <= 42.8: %s < 0.032" % (nstr(ycurve(mpf('0.001')), 8), nstr(log(phi), 8), nstr(y3, 6), nstr(mxH, 3)),
      okg and abs(ycurve(mpf('0.001')) - log(phi)) < 1e-5 and y3 < mpf('0.0424') and mxH < mpf('0.032'))

# ---------------------------------------------------------------- coefficients
NJ = 20
aQ, bQ = oe_recipe.both(NJ - 1)
mp.mp.dps = 90
V = clsin(2, pi/3); A0 = pi**2/20; A1 = mpc(0, V/2); phi = (1 + sqrt(5))/2
fr = lambda q: mpf(q.numerator)/q.denominator
a = [fr(u) + fr(w)*sqrt(5) for u, w in aQ]; b = [fr(u) + fr(w)*sqrt(3)*I for u, w in bQ]
c5 = sqrt(2/sqrt(5)); c3 = sqrt(2/sqrt(3)); kJ = sqrt(V)/8
print("     the coefficients a_j, b_j for j < %d from the recipe of the first paper (exact arithmetic)   [%.0f s]" % (NJ, time.time() - T0))
def gc(c, tau):
    Q = exp(-2*tau); tot = mpc(0); poch = mpc(1); m = 0; tol = mpf(10)**(-mp.mp.dps + 8)
    while True:
        term = c**m*exp(-tau*m*(m + 1)/2)/poch; tot += term
        if m > 10 and abs(term) < tol*max(abs(tot), 1): break
        m += 1; poch *= 1 - Q**m
    return tot

# ---------------------------------------------------------------- C
rows = []; okC = True
for t in ('0.01', '0.005'):
    mp.mp.dps = 60 + int(0.83/float(t)/2.3); tt = mpf(t)
    for sg in (3, 6, 11, mpf('14.9')):
        tau = tt*(1 + I*sg); kap = 1/(tt*(1 + sg*sg)); v = abs(gc(1, tau)); ea = exp(pi**2/20*kap)
        okC = okC and mpf('0.9')*ea < v < ea
        rows.append("t = %s, sigma = %s: %s" % (t, nstr(sg, 3), nstr(v/ea, 4)))
mp.mp.dps = 90
check("C1 Proposition 5.1: |g_1(tau)|/e^{A_0 kappa} beyond |sigma| = 1: " + "; ".join(rows), okC)
rows = []; okC = True
for t in (mpf('0.02'), mpf('0.01')):
    for s in (0, 1, 2, 3):
        tau = t*(1 + I*s); J = int(mp.floor(kJ/t))
        rem = abs(gc(1, tau) - c5*exp(A0/tau)*sum(a[j]*tau**j for j in range(J)))
        okC = okC and rem < 5*t**(-0.5)*exp(mpf('0.032')/t)
        rows.append("t = %s, sigma = %d, J = %d: %s" % (nstr(t, 2), s, J, nstr(rem, 2)))
check("C2 Proposition 9.2: |g_1 - cut series| with J = floor(kappa_J/t) terms, against 5 t^{-1/2} e^{0.032/t} = %s and %s: " % (nstr(5*mpf('0.02')**(-0.5)*exp(mpf('1.6')), 3), nstr(5*mpf('0.01')**(-0.5)*exp(mpf('3.2')), 3)) + "; ".join(rows), okC)

# ---------------------------------------------------------------- D
mp.mp.dps = 40
def s_coeffs(y, N):
    # the coefficients s_0..s_N of the recipe (7.1), for a number y; T = u xi, h = u^2, series in u to the order 2N
    p = [[mpf(0), mpf(1)]]                                   # p_0 = y as a polynomial
    for _ in range(2*N + 4):
        q = p[-1]; dq = [k*q[k] for k in range(1, len(q))]         # p_{n+1} = y (1 + y) p_n'
        p.append([(dq[k - 1] if 1 <= k <= len(dq) else 0) + (dq[k - 2] if 2 <= k <= len(dq) + 1 else 0) for k in range(len(dq) + 2)])
    pv = [sum(ck*y**k for k, ck in enumerate(q)) for q in p]
    M = 2*N; S = {}
    def add(du, dx, cf):
        if du <= M: S[(du, dx)] = S.get((du, dx), 0) + cf
    for m in range(3, M + 3): add(m - 2, m, -pv[m - 2]/mp.factorial(m))
    add(1, 1, mpf(1)/4 + y/2)
    for m in range(2, M + 1): add(m, m, pv[m - 1]/(2*mp.factorial(m)))
    add(2, 0, -mpf(1)/24)
    for k in range(1, N + 1):
        for m in range(0, M - (4*k - 2) + 1): add(4*k - 2 + m, m, -mp.bernoulli(2*k)/mp.factorial(2*k)*pv[2*k + m - 2]/mp.factorial(m))
    def mul(P, Qd):
        R = {}
        for (i, k), c in P.items():
            for (j, l), d in Qd.items():
                if i + j <= M: R[(i + j, k + l)] = R.get((i + j, k + l), 0) + c*d
        return R
    E = {(0, 0): mpf(1)}; term = {(0, 0): mpf(1)}
    for n in range(1, M + 1):
        term = {key: c/n for key, c in mul(term, S).items()}
        for key, c in term.items(): E[key] = E.get(key, 0) + c
    D = mpf(1)/2 + y; out = []
    for j in range(N + 1):
        tot = mpf(0)
        for (i, k), c in E.items():
            if i == 2*j and k % 2 == 0: tot += c*mp.fac2(k - 1)/D**(k//2) if k > 0 else c
        out.append(tot)
    return out
sj = s_coeffs(1/phi, 4)
d1 = max(abs(2**j*sj[j] - (fr(aQ[j][0]) + fr(aQ[j][1])*sqrt(5))) for j in range(5))
d2 = 0
for yv in (mpf('0.3'), mpf('1.7'), mpc('0.4', '0.9')):
    s1 = s_coeffs(yv, 4); s2 = s_coeffs(-1 - yv, 4); d2 = max(d2, max(abs(s2[j] - (-1)**j*s1[j]) for j in range(5)))
par = all((w == 0) if j % 2 == 0 else (u == 0) for j, (u, w) in enumerate(aQ))
check("D  Section 7: |2^j s_j(1/phi) - a_j| <= %s for j <= 4 (Lemma 7.2); |s_j(-1 - y) - (-1)^j s_j(y)| <= %s for j <= 4 at three values of y (Lemma 7.3); "
      "a_j rational for even j and in Q sqrt 5 for odd j, j < %d, in exact arithmetic (Proposition 7.1): %s" % (nstr(d1, 2), nstr(d2, 2), NJ, par), d1 < mpf(10)**(-30) and d2 < mpf(10)**(-30) and par)

# ---------------------------------------------------------------- E
mp.mp.dps = 15
def reli2(th):
    th = th % (2*pi); return pi**2/6 - th*(2*pi - th)/4
worst = mpf(-10)
for k in range(-2800, 2801):
    uu = mpf(k)/200; uh = uu + pi/2; rp = -uu*uu/2 + reli2(uh)/2; ip = clsin(2, uh)/2
    for s10 in range(0, 601, 3):
        s = mpf(s10)/10; worst = max(worst, (rp - s*ip)/(1 + s*s))
check("E  Lemma 10.2: the largest value of (Re Phi_i(u) - s Im Phi_i(u))/(1 + s^2) on |u| <= 14 (step 0.005), 0 <= s <= 60 (step 0.3): %s <= 0.035" % nstr(worst, 4), worst <= mpf('0.035'))

# ---------------------------------------------------------------- F
mp.mp.dps = 90
def gam(s):
    w = mp.atan(s); return max(mpf(0), (V/2)*mp.sin(w) - V/(16*mp.cos(w))) + mpf('0.02')
rows = []; okF = True
for t in (mpf('0.02'), mpf('0.01')):
    J = int(mp.floor(kJ/t))
    for s in (0, mpf('0.4'), 1, 4, 8):
        tau = t*(1 + I*s)
        rem = abs(gc(I, tau) - c3*exp(A1/tau)*sum(b[j]*tau**j for j in range(J)))/abs(exp(A1/tau))
        bound = exp(-mpf('0.157')/(t*(1 + s*s))) if s < mpf('0.4') else exp(-gam(s)/abs(tau))
        okF = okF and rem < 50*bound
        rows.append("t = %s, sigma = %s: %s (%s)" % (nstr(t, 2), nstr(s, 2), nstr(rem, 2), nstr(bound, 2)))
check("F  Corollaries 11.5 (c), 13.4: |g_i - cut series|/|e^{A_1/tau}| with J = floor(kappa_J/t) terms (in brackets e^{-kappa_0 kappa} for sigma < 0.4, e^{-gamma/|tau|} beyond): " + "; ".join(rows), okF)

# ---------------------------------------------------------------- G
def Oc(q):
    tot = mpc(0); m = 0; poch = mpc(1); tol = mpf(10)**(-mp.mp.dps + 8)
    while True:
        term = q**(m*(m + 1)//2)/poch; tot += term
        if m > 10 and abs(term) < tol*max(abs(tot), 1): break
        m += 1; poch *= 1 - q**(2*m)
    return tot
z8 = exp(I*pi/4); wp = exp(I*pi/6)
cp = c3*exp(-I*pi/8)/sqrt(1 - wp); cm = c3*exp(-I*pi/8)/sqrt(1 + wp)
dp = (z8/2)*(cp - cm); dm = mp.conj(cp + cm)/2
ap = (3*(2 + sqrt(3)))**(-mpf(1)/4); am = (3*(2 - sqrt(3)))**(-mpf(1)/4)
rows = []; okG = True
for t in (mpf('0.02'), mpf('0.01'), mpf('0.005')):
    r = abs(Oc(I*exp(-t)) - dp*exp(I*V/(8*t)) - dm*exp(-I*V/(8*t)))/t; okG = okG and r < 2; rows.append("t = %s: %s" % (nstr(t, 1), nstr(r, 3)))
for s in (1, 3):
    t = mpf('0.01'); tau = t*(1 + I*s)
    r = abs(Oc(I*exp(-tau))*exp(-I*V/(8*tau)) - dp)/abs(tau); okG = okG and r < 3; rows.append("sigma = %d, t = 0.01: %s" % (s, nstr(r, 3)))
check("G  Theorem 14.3: |d_0^+ - i a_+| = %s, |d_0^- - a_-| = %s; |O(i e^{-t}) - d_0^+ e^{iV/(8t)} - d_0^- e^{-iV/(8t)}|/t: %s"
      % (nstr(abs(dp - I*ap), 2), nstr(abs(dm - am), 2), "; ".join(rows)), abs(dp - I*ap) < mpf(10)**(-60) and abs(dm - am) < mpf(10)**(-60) and okG)

# ---------------------------------------------------------------- H
NMAX = 1700
def series_O(N):
    tot = [0]*(N + 1); P = [0]*(N + 1); P[0] = 1; m = 0
    while m*(m + 1)//2 <= N:
        if m > 0:
            for i in range(2*m, N + 1): P[i] += P[i - 2*m]
        Tm = m*(m + 1)//2
        for i in range(0, N + 1 - Tm): tot[i + Tm] += P[i]
        m += 1
    return tot
OE = series_O(NMAX)
def B(j, A, n): return (A/n)**(mpf(j + 1)/2)*besseli(j + 1, 2*sqrt(A*n))
def MJ(J, n): return c5*sum(a[j]*B(j, A0, n) for j in range(J))
def WJ(J, n): return re((1 + I)*c3*sum(b[j]*B(j, A1, n) for j in range(J)))
def F4(n): return 2*re(I**(-n)*(I*ap*B(0, I*V/8, n) + am*B(0, -I*V/8, n)))
def F4lead(n):
    w = sqrt(V*n)/2
    return (2*V)**(mpf(1)/4)/(2*sqrt(pi))*mpf(n)**(-mpf(3)/4)*exp(w)*(ap*mp.cos(w + 5*pi/8 - pi*n/2) + am*mp.cos(w + pi/8 + pi*n/2))
print("     n, J, OE(n) (digits), then (OE - M_J - (-1)^n W_J) and F_4, both divided by n^{-3/4} e^{sqrt(Vn)/2}, and their difference times sqrt n:")
mxr = mpf(0); okL = True; mxs = mpf(0)
for n in (400, 401, 402, 403, 900, 901, 902, 903, 1600, 1601, 1602, 1603):
    J = int(mp.floor(sqrt(n)/2)); w = sqrt(V*n)/2
    dd = OE[n] - MJ(J, n) - (-1)**n*WJ(J, n); sc = exp(w)*mpf(n)**(-mpf(3)/4)
    r5 = (dd - F4(n))/sc*sqrt(mpf(n)); mxr = max(mxr, abs(r5)); mxs = max(mxs, abs(dd/sc))
    okL = okL and abs(F4(n) - F4lead(n))/sc*sqrt(mpf(n)) < 1
    print("     %5d %3d  %3d   %s   %s   %s" % (n, J, len(str(OE[n])), nstr(dd/sc, 6), nstr(F4(n)/sc, 6), nstr(r5, 3)))
check("H1 Theorem 16.1: |OE(n) - M_J(n) - (-1)^n W_J(n) - F_4(n)| n^{5/4} e^{-sqrt(Vn)/2} <= 4 at these 12 values of n (largest %s)" % nstr(mxr, 3), mxr < 4)
check("H2 Corollary 16.3: F_4 against its leading form (difference times n^{5/4} e^{-sqrt(Vn)/2} below 1); |OE - M_J - (-1)^n W_J| n^{3/4} e^{-sqrt(Vn)/2} <= %s at these n, limsup V^{1/4}/sqrt(2 pi) = %s"
      % (nstr(mxs, 4), nstr(V**(mpf(1)/4)/sqrt(2*pi), 5)), okL and mxs < mpf('0.6'))
n = 1600; rows = []
for JJ in (8, 12, 16, 20):
    rows.append("J = %d: %s" % (JJ, nstr((OE[n] - MJ(JJ, n) - (-1)**n*WJ(JJ, n) - F4(n))/(exp(sqrt(V*n)/2)*mpf(n)**(-mpf(5)/4)), 4)))
print("     n = 1600, other cuts (the same quantity as in H1): " + ", ".join(rows))
print("%d checks, %s; %.0f seconds" % (len(ALL), "all passed" if all(ALL) else "FAILURES", time.time() - T0))
sys.exit(0 if all(ALL) else 1)
