"""Independent check of docs/addendum-v187.md (second instance, Claude Opus 5.5, 8 Dec 2026).

Own code; nothing from Fable's roots.py or partner.py.  Uses my own psi_star/v184/check_v184.py
(the finite double sums of Theorems 156 and 184 and the terms of v184) as the reference for phi.

Parts
  1. Lemma P183 (a) at q = 0.3 + 0.2i by the recurrences, (b) at roots of odd order, (c) at even order.
  2. Theorem 193: the three forms against the double sum for d437, d457, d477, d497 at all primitive
     roots of order N = 1, 3, 5, 7, 9, 15 and some of order 41, 99; the formula for alpha_n.
  3. Theorem 194: the same at even order N = 2 ... 12, 20, 34, 100; kappa_k; |Delta/phi| for d437.
  4. Observation M72: the table at N = 40 ... 6402; the radial limit of Psi at seven roots of even
     order (Richardson in t); the mean of Delta_e/(2N Psi(zeta)) at N = 192 ... 238.
  5. Observation M73: own fit of the leading series (26 coefficients, odd N = 1001 ... 3501, values by
     Theorem 193 at 130 digits), c0 against the edge term of v184, the cut at the smallest term, and the
     frequency analysis of T in the two windows for the four functions.
  6. Observation M74: X1/tau1, X2/tau2 from c_k, c_{k+1}.
"""
import sys, math, time, collections
sys.path.insert(0, __file__.rsplit('/', 2)[0] + '/v184' if '/' in __file__ else '../v184')
import check_v184 as B
from check_v184 import mp, mpf, mpc, mpm, PI, report, CHECKS, functions, phi_exact, terms
from flint import arb, acb, ctx

T0 = time.time()
F = functions(); byid = {c['id']: c for c in F}
FUN = {-1: byid[437], 1: byid[457], 3: byid[477], 5: byid[497]}
ok = all((c['a'], c['b'], c['c'], c['d'], c['e'], c['s1'], c['s2']) == (1, -1, 3, 1, e, -1, 1) for e, c in FUN.items())
report("d437, d457, d477, d497 = (1, -1, 3; -, +; d = 1), e = -1, 1, 3, 5", ok)

def tomp(z, n=60):
    return mpc(mpf(z.real.mid().str(n, radius=False).replace('e', 'E')), mpf(z.imag.mid().str(n, radius=False).replace('e', 'E')))

class Root:
    """all ingredients at zeta = e(-h/N), ball arithmetic at prec bits"""
    def __init__(self, N, h, prec):
        ctx.prec = prec
        self.N, self.h = N, h
        self.zs = [acb(1)] + [acb(0, -2*arb.pi()*((h*k) % N)/N).exp() for k in range(1, N)]
        self.P = [acb(1)]
        for k in range(1, N + 1): self.P.append(self.P[-1]*(1 + self.z(k)))
    def z(self, E): return self.zs[E % self.N]
    def c(self, n, e): return (-1)**(n % 2)*self.z(n*n + (e + 1)*n//2)/(1 + self.z(n))
    def a_pos(self, m): return (-1)**(m % 2)*self.z(m*(m + 1)//2)/self.P[m]
    def V_pos(self, e, upto):                     # V^(0..upto), upto < N for even, any for odd (c_n with n not = M)
        V = [acb(1)]
        for n in range(1, upto + 1): V.append(V[-1] + 2*self.c(n, e))
        return V

def odd_forms(R, e):
    N = R.N
    a = [R.a_pos(m) for m in range(N)]
    V = R.V_pos(e, N); Vm = R.V_pos(-e, N)
    Vo = 1 + sum((R.c(n, e) for n in range(1, N + 1)), acb(0))
    Psio = sum(a, acb(0))*2/3
    F1 = 2*sum((a[m]*V[m] for m in range(N)), acb(0)) - 2*Psio*Vo
    neg = sum(((-2*(-1)**(i % 2)*R.P[i])*(1 - Vm[i]) for i in range(N)), acb(0))   # m = -1 - i
    F2 = neg + 4*Psio*Vo
    F3 = 2*sum(((-1)**(i % 2)*R.P[i]*(Vm[i] - 1) for i in range(N)), acb(0)) + 4*Psio*Vo
    return F1, F2, F3, Psio, Vo, a, V
def even_form(R, e):
    N = R.N; M = N//2
    Vm = R.V_pos(-e, M - 1)
    neg = sum(((-2*(-1)**(i % 2)*R.P[i])*(1 - Vm[i]) for i in range(M)), acb(0))
    Delta = 4*(-1)**((M + (e - 1)//2) % 2)*R.P[M - 1]*sum((R.P[i] for i in range(M)), acb(0))
    return -neg + Delta, Delta, neg

# ---------------------------------------------------------------- part 1
print("Part 1. Lemma P183")
mp.dps = 50
q = mpc('0.3', '0.2')
def c_q(n, e): return (-1)**(n % 2)*q**(n*n + (e + 1)*n//2)/(1 + q**n) if n else mpf(1)/2
ok = True
for e in range(-5, 6, 2):
    a = {0: mpc(1)}; V = {0: mpc(1)}
    for m in range(0, -10, -1):
        a[m - 1] = -a[m]*(1 + q**m)/q**m
        V[m - 1] = V[m] - 2*c_q(m, e)
    for i in range(0, 9):
        poch = mpm.fprod([1 + q**k for k in range(1, i + 1)])
        Vme = 1 + 2*sum(c_q(n, -e) for n in range(1, i + 1))
        ok &= abs(a[-1 - i] + 2*(-1)**i*poch) < 1e-40 and abs(V[-1 - i] - (1 - Vme)) < 1e-40
report("(a) a_{-1-i} = -2(-1)^i (-q)_i and V_e^(-1-i) = 1 - V_{-e}^(i) at q = 0.3 + 0.2i, i <= 8, e = -5 ... 5 (recurrences)", ok)
ok = True
for N in (5, 7, 9, 15, 41):
    for h in [h for h in range(1, N) if math.gcd(h, N) == 1][:4]:
        R = Root(N, h, 256)
        # continue a and V by the recurrences from m = 0 over -2N <= m <= 2N
        a = {0: acb(1)}; V = {e: {0: acb(1)} for e in (-1, 1, 3)}
        for m in range(1, 2*N + 1):
            a[m] = -a[m - 1]*R.z(m)/(1 + R.z(m))
            for e in V: V[e][m] = V[e][m - 1] + 2*R.c(m, e)
        for m in range(0, -2*N - 1, -1):
            a[m - 1] = -a[m]*(1 + R.z(m))/R.z(m)
            for e in V: V[e][m - 1] = V[e][m] - 2*(acb(1)/2 if m == 0 else (-1)**(m % 2)*R.z(m*m + (e + 1)*m//2)/(1 + R.z(m)))
        Vo = {e: 1 + sum((R.c(n, e) for n in range(1, N + 1)), acb(0)) for e in (-1, 1, 3, -3)}
        for m in range(-2*N, N):
            ok &= abs(tomp(a[m + N] + a[m]/2)) < 1e-60
            for e in V: ok &= abs(tomp(V[e][m + N] - Vo[e] + (V[e][m] - Vo[e]))) < 1e-60
        ok &= abs(tomp(R.P[N - 1]) - 1) < 1e-60 and abs(tomp(Vo[1] + Vo[-1]) - 1) < 1e-60 and abs(tomp(Vo[3] + Vo[-3]) - 1) < 1e-60
report("(b) odd N = 5, 7, 9, 15, 41 (four roots each): a_{m+N} = -a_m/2, V^(m+N) - V° = -(V^(m) - V°) for -2N <= m < N; (-zeta;zeta)_{N-1} = 1, V_e° + V_{-e}° = 1", ok)
ok = True
for N in range(4, 101, 2):
    M = N//2
    for h in [h for h in range(1, N) if math.gcd(h, N) == 1][:3]:
        R = Root(N, h, 200)
        ok &= abs(abs(tomp(R.P[M - 1]))**2 - M) < 1e-45 and abs(tomp(R.P[M])) < 1e-50
    R = Root(N, 1, 200)
    ok &= abs(tomp(R.P[M - 1]) - mpm.sqrt(M)*mpm.expjpi(-2*mpf(M - 1)/8)) < 1e-45
report("(c) N = 4 ... 100 even: (-zeta;zeta)_i = 0 for i >= M (so a_m = 0 below -M), |(-zeta;zeta)_{M-1}|^2 = M, = M^(1/2) e(-(M-1)/8) at e(-1/N)", ok)
print(f"   [{time.time()-T0:.0f} s]")

# ---------------------------------------------------------------- part 2
print("Part 2. Theorem 193")
worst = 0; nroot = 0
for N in (1, 3, 5, 7, 9, 15, 41, 99):
    hs = [h for h in range(1, N + 1) if math.gcd(h, N) == 1] if N <= 15 else [1, 2, 7, N - 1]
    for h in hs:
        nroot += 1
        for e, c in FUN.items():
            ph = phi_exact(c, h % N if N > 1 else 1, N, digits=40) if N > 1 else None
            R = Root(N, h % N if N > 1 else 0, 128 + 3*N)      # after phi_exact, which resets ctx.prec to 53
            F1, F2, F3, *_ = odd_forms(R, e)
            if N == 1:                       # phi at q = 1: the finite sum of Theorem 156 with N = 1 is g * (r = s = 0 term) = 4/3
                ph = mpf(4)/3
            for Fv in (F1, F2, F3): worst = max(worst, abs(tomp(Fv)/ph - 1))
print(f"     {nroot} roots, four functions: largest relative difference of the three forms from the double sum {mpm.nstr(worst, 2)}")
report("Theorem 193: the three forms equal phi (double sum of Theorem 156) to 1e-38", worst < 1e-38)
ok = True
for N, h in ((7, 1), (15, 2), (41, 3)):
    R = Root(N, h, 128 + 3*N)
    a = [R.a_pos(m) for m in range(N)]
    Psio = sum(a, acb(0))*2/3
    for n in range(1, N):
        alpha = sum(((-1)**(r % 2)*R.z(-n*r)*R.z(r*(r + 1)//2)/R.P[r] for r in range(N)), acb(0))
        rho = Psio - sum(a[:n], acb(0))
        rhs = 3*(-1)**(n % 2)*R.z(-(n*(n - 1)//2))*R.P[n - 1]*rho
        ok &= abs(tomp(alpha - rhs)) < 1e-30*(1 + abs(tomp(alpha)))
report("alpha_n = 3 (-1)^n zeta^{-n(n-1)/2} (-zeta;zeta)_{n-1} rho_n, 1 <= n < N, at e(-1/7), e(-2/15), e(-3/41)", ok)
print(f"   [{time.time()-T0:.0f} s]")

# ---------------------------------------------------------------- part 3
print("Part 3. Theorem 194")
worst = 0; nroot = 0
for N in (2, 4, 6, 8, 10, 12, 20, 34, 100):
    hs = [h for h in range(1, N) if math.gcd(h, N) == 1]
    if N > 20: hs = hs[:4] + hs[-2:]
    for h in hs:
        nroot += 1
        for e, c in FUN.items():
            ph = phi_exact(c, h, N, digits=40)
            R = Root(N, h, 128 + 3*N)                            # after phi_exact (ctx.prec)
            Fv, D, _ = even_form(R, e)
            worst = max(worst, abs(tomp(Fv)/ph - 1))
            if e in (-1, 1):
                _, Dm, _ = even_form(R, -e)
                ok_sym = abs(tomp(D + Dm)) < 1e-30*(1 + abs(tomp(D)))
                if not ok_sym: worst = 1
print(f"     {nroot} roots, four functions: largest relative difference {mpm.nstr(worst, 2)}")
report("Theorem 194: -sum_{-M<=m<0} a_m V^(m) + Delta_e = phi (double sum of Theorem 184) to 1e-38; Delta_{-e} = -Delta_e", worst < 1e-38)
ok = True
for N, h in ((8, 1), (20, 3), (34, 5)):
    R = Root(N, h, 300); M = N//2
    for k in range(0, M):
        kap = sum(((-1)**(i % 2)*R.z(-k*i)*R.P[i] for i in range(M)), acb(0))
        Rk = sum(((-1)**(i % 2)*R.P[i] for i in range(k, M)), acb(0))
        ok &= abs(tomp(kap - (-1)**(k % 2)*R.z(k)*Rk/R.P[k])) < 1e-40*(1 + abs(tomp(kap)))
report("kappa_k = (-1)^k zeta^k R_k/P(k) for 0 <= k < M at e(-1/8), e(-3/20), e(-5/34)", ok)
rows = []
for N, want in ((40, 0.108), (100, 3.7e-5), (200, 2.3e-11), (400, 4.3e-24)):
    R = Root(N, 1, 200 + 3*N)
    Fv, D, _ = even_form(R, -1)
    rows.append(abs(tomp(D)/tomp(Fv)))
print("     d437 |Delta/phi| at N = 40, 100, 200, 400:", ", ".join(mpm.nstr(x, 3) for x in rows))
report("|Delta/phi| = 0.108, 3.7e-5, 2.3e-11, 4.3e-24", all(abs(x/w - 1) < 0.02 for x, w in zip(rows, (0.108, 3.7e-5, 2.3e-11, 4.3e-24))))
print(f"   [{time.time()-T0:.0f} s]")

# ---------------------------------------------------------------- part 4
print("Part 4. Observation M72")
w = mpm.expjpi(mpf(1)/4)
tab = {40: (mpc(-1.34225, -1.45004), mpc(-0.47456, -0.51267), mpc(-0.3784, -0.3107)),
       100: (mpc(-1.40159, -1.39129), mpc(-0.49554, -0.49190), mpc(-0.3695, -0.3257)),
       400: (mpc(-1.42008, -1.41320), mpc(-0.50208, -0.49964), mpc(-0.3617, -0.3394)),
       1600: (mpc(-1.41569, -1.41398), mpc(-0.50052, -0.49992), mpc(-0.3577, -0.3464)),
       6400: (mpc(-1.41458, -1.41416), mpc(-0.50013, -0.49998), mpc(-0.3556, -0.3500)),
       6402: (mpc(-1.41460, -1.41427), mpc(-0.50014, -0.50002), mpc(-0.3494, -0.3536))}
ok = True
for N, (w1, w2, w3) in tab.items():
    M = N//2
    prec = 200 + int(0.3*N)
    ctx.prec = prec
    zs = None
    # only P(i), i < M, are needed: (-zeta;zeta)_i at e(-1/N)
    P = [acb(1)]
    for k in range(1, M): P.append(P[-1]*(1 + acb(0, -2*arb.pi()*k/N).exp()))
    S = sum(P, acb(0)); Sa = sum(((-1)**(i % 2)*P[i] for i in range(M)), acb(0))
    D = 4*(-1)**((M - 1) % 2)*P[M - 1]*S        # e = -1: (-1)^{M + (e-1)/2} = (-1)^{M-1}
    ph = mpm.expjpi(-mpf(N)/3)
    v1 = tomp(D)*ph/mpf(N)**1.5
    v2 = (-1)**(M - 1)*mpm.expjpi(-2*mpf(M - 1)/8)*ph*tomp(S)/N
    v3 = tomp(Sa)*ph/mpm.sqrt(N)
    ctx.prec = 53
    print(f"     N = {N}: {mpm.nstr(v1, 6)}, {mpm.nstr(v2, 5)}, {mpm.nstr(v3, 4)}")
    ok &= abs(v1 - w1) < 1e-5 and abs(v2 - w2) < 1e-5 and abs(v3 - w3) < 1e-4
report("the table of section 4 (N = 40, 100, 400, 1600, 6400, 6402)", ok)
report("Delta_{-1} = -2w N^(3/2) e^(i pi N/3)(1 + o(1)): within 0.0004 at N = 6400 and 0.12 from N = 40 on",
       abs(tab[6400][0] + 2*w) < 4e-4 and all(abs(t[0] + 2*w) < 0.12 for t in tab.values()))
# radial limit of Psi at even order
mp.dps = 40
def Psi_series(qq):
    s = mpc(0); n = 0
    while True:
        e1 = n*(3*n + 1)//2
        tm = qq**e1*(1 - qq**(2*n + 1))
        s += tm; n += 1
        if abs(qq)**e1 < mpf(10)**(-45): break
    return s
worst = 0
for num, den in ((1, 2), (1, 4), (3, 4), (1, 6), (3, 8), (3, 10), (5, 12)):
    N = den; M = N//2
    zeta = mpm.expjpi(2*mpf(num)/den)
    Pm = [mpc(1)]
    for k in range(1, M): Pm.append(Pm[-1]*(1 + zeta**k))
    target = 2*sum((-1)**i*Pm[i] for i in range(M))
    ts = [mpf('0.02')/N**2/2**j for j in range(8)]
    vals = [Psi_series(zeta*mpm.exp(-t)) for t in ts]
    # Richardson in t (ratio 2)
    Tt = [vals]
    for k in range(1, 8):
        prev = Tt[-1]; Tt.append([(2**k*prev[i + 1] - prev[i])/(2**k - 1) for i in range(len(prev) - 1)])
    worst = max(worst, abs(Tt[-1][0] - target))
print("     largest difference of the extrapolated radial limit from 2 sum (-1)^i P(i):", mpm.nstr(worst, 2))
report("Psi(zeta) = 2 sum_{i<M} (-1)^i (-zeta;zeta)_i at e(1/2), e(1/4), e(3/4), e(1/6), e(3/8), e(3/10), e(5/12) (below 7e-20)", worst < 7e-20)
means = {}
for e in (-1, 1, 3, 5):
    acc = mpc(0); cnt = 0
    for N in range(192, 239, 2):
        R = Root(N, 1, 200 + N)
        Fv, D, _ = even_form(R, e)
        M = N//2
        Psi = 2*sum(((-1)**(i % 2)*R.P[i] for i in range(M)), acb(0))
        acc += tomp(D)/(2*N*tomp(Psi)); cnt += 1
    means[e] = acc/cnt*(-1)**((e + 1)//2)
print("     mean of (-1)^((e+1)/2) Delta_e/(2N Psi(zeta)), N = 192 ... 238:", ", ".join(mpm.nstr(means[e], 6) for e in means))
report("the mean is 0.99991 - 0.00042i for the four functions (5e-5)", all(abs(means[e] - mpc(0.99991, -0.00042)) < 5e-5 for e in means))
print(f"   [{time.time()-T0:.0f} s]")

# ---------------------------------------------------------------- part 5
print("Part 5. Observation M73")
mp.dps = 170
# the Weeks saddle of the edge, at high precision: s y^3 = 1 + y, l = log y with -2pi < Im l < 0, branch of v184
best = None
for y0 in mpm.polyroots([1, 0, -1, -1], maxsteps=400, extraprec=600):
    if abs(mpm.im(y0)) < 1e-50: continue
    y = mpm.findroot(lambda z: z**3 - z - 1, y0)
    l = mpm.log(y)
    if mpm.im(l) > 0: l -= 2j*PI
    n = (3*l - mpm.log(1 + y))/(2j*PI)
    lam = 1j/(2*PI)*(3*l**2/2 + mpm.polylog(2, -y) + PI**2/12 - 2j*PI*n*l)
    if best is None or lam.real > best[0].real: best = (lam, y, l, n)
lam1 = best[0]
print("     lam1 =", mpm.nstr(lam1, 20))
report("lam1 = 0.1500365 + 4.3928584i (the Weeks rate)", abs(lam1 - mpc('0.1500365367', '4.3928584293')) < 1e-10)

def phi_fast(e, N, digits):
    """phi(e(-1/N)) by Theorem 193 (odd N) or Theorem 194 (even N), both checked in parts 2 and 3."""
    prec = int(digits*3.33) + int(0.03*N) + 80
    while True:
        R = Root(N, 1, prec)
        if N % 2: val = odd_forms(R, e)[1]
        else: val = even_form(R, e)[0]
        if max(val.real.rad(), val.imag.rad()) < arb(10)**(-digits)*abs(val):
            out = tomp(val, digits + 10); return out
        prec = int(prec*1.5)
def phi_parts(e, N):
    """phi, 4 Psi° V° (odd) or Delta (even), V°, at e(-1/N), 40 digits"""
    R = Root(N, 1, 200 + int(0.3*N))
    if N % 2:
        F1, F2, F3, Psio, Vo, a, V = odd_forms(R, e)
        return tomp(F2, 45), tomp(4*Psio*Vo, 45), tomp(Vo, 45), tomp(Psio, 45)
    Fv, D, _ = even_form(R, e)
    return tomp(Fv, 45), tomp(D, 45), None, None

series = {}
Ns = list(range(1001, 3502, 50))
for e in (-1, 1, 3, 5):
    mp.dps = 170
    rows, rhs = [], []
    for N in Ns:
        v = phi_fast(e, N, 130)/(mpm.sqrt(N)*mpm.exp(lam1*N))
        rows.append([(mpf(1000)/N)**k for k in range(26)]); rhs.append(v)     # scaled columns (1000/N)^k
    A = mpm.matrix(rows); Bv = mpm.matrix(rhs)
    sol, _ = mpm.qr_solve(A, Bv)
    res = max(abs(sum(A[i, j]*sol[j] for j in range(26)) - Bv[i]) for i in range(A.rows))
    sol = [sol[k]*mpf(1000)**k for k in range(26)]
    series[e] = sol
    print(f"     e = {e:+d}: 26 coefficients from {len(Ns)} odd N, residual {mpm.nstr(res, 2)}, c1/c0 = {mpm.nstr(sol[1]/sol[0], 8)}")
    if e == -1: res437 = res
mp.dps = 60
c0_v184 = {}
for e in (-1, 1, 3, 5):
    tt = terms(FUN[e], 1001, 1)
    c0_v184[e] = sum(v for r, v, k in tt)/(mpm.sqrt(1001)*mpm.exp(lam1*1001))
    tte = terms(FUN[e], 1000, 1)
    c0e = sum(v for r, v, k in tte)/(mpm.sqrt(1000)*mpm.exp(lam1*1000))
    print(f"     e = {e:+d}: c0 (fit) - c0 (edge term of v184) = {mpm.nstr(abs(series[e][0] - c0_v184[e]), 2)}; even N gives the same c0: {mpm.nstr(abs(c0e - c0_v184[e]), 2)}")
report("residual of the fit below 1e-50 (text: 3e-57)", res437 < 1e-50)
report("c0 = the constant of the edge term of v184 to 30 digits, the same at even and odd N, for the four functions",
       all(abs(series[e][0] - c0_v184[e]) < 1e-30 for e in series) and all(
           abs(sum(v for r, v, k in terms(FUN[e], 1000, 1))/(mpm.sqrt(1000)*mpm.exp(lam1*1000)) - c0_v184[e]) < 1e-40 for e in series))
report("d437: c1/c0 = 1.975553 - 1.845109i", abs(series[-1][1]/series[-1][0] - mpc(1.975553, -1.845109)) < 1e-6)

def G_cut(e, N):
    cs = series[e]
    tm = [abs(cs[k]*mpf(N)**(-k)) for k in range(24)]
    kstar = min(range(24), key=lambda k: tm[k])
    return mpm.sqrt(N)*mpm.exp(lam1*N)*sum(cs[k]*mpf(N)**(-k) for k in range(kstar)), tm[kstar]*mpm.sqrt(N)*abs(mpm.exp(lam1*N)), kstar
mx = max(G_cut(-1, N)[1]/mpm.sqrt(N) for N in range(97, 240))
print("     d437: smallest term / N^(1/2), largest over N = 97 ... 239:", mpm.nstr(mx, 3))
report("the smallest term is below 0.0011 N^(1/2) for N = 97 ... 239 (d437)", mx < 0.0011)

def fourier(vals, Ns):
    A = mpm.matrix([[mpm.expjpi(2*mpf(j*N)/48) for j in range(24)] for N in Ns])
    return mpm.lu_solve(A, mpm.matrix(vals))
odd_tab = {-1: (mpc(1.319, 0.024), mpc(-0.7031, 0.7066), 0.004, 0.94), 1: (mpc(-1.353, 0.023), mpc(-0.7113, -0.7078), 0.005, 0.96),
           3: (mpc(1.307, 0.040), mpc(0.7236, -0.7060), 0.006, 1.38), 5: (mpc(-1.368, 0.041), mpc(0.6895, 0.7502), 0.009, 1.87)}
even_tab = {-1: (mpc(0.7015, -0.7050), mpc(0.020, -0.021), mpc(-0.140, -0.132), 0.003), 1: (mpc(0.7132, 0.7072), mpc(0.025, -0.027), mpc(0.140, 0.133), 0.005),
            3: (mpc(-0.7245, 0.7075), mpc(0.032, -0.037), mpc(-0.140, -0.132), 0.006), 5: (mpc(-0.6879, -0.7501), mpc(0.042, -0.047), mpc(0.142, 0.133), 0.008)}
ok_o = ok_e = True
for e in (-1, 1, 3, 5):
    No = list(range(193, 240, 2)); Ne = list(range(192, 239, 2))
    vo = []; vV = []; qrat = []
    for N in No:
        ph, T4, Vo, Psio = phi_parts(e, N)
        T = ph - G_cut(e, N)[0]
        vo.append((T - T4)/N); vV.append(-(mpf(8)/3)*Vo/N); qrat.append(abs(T/T4))
    Ao = fourier(vo, No)
    Av = fourier(vV, No)
    others = max(abs(Ao[j]) for j in range(24) if j not in (0, 3, 8, 11))
    print(f"     e = {e:+d}, odd: A0 = {mpm.nstr(Ao[0], 4)}, mean of -(8/3)V°/N = {mpm.nstr(Av[0], 4)}, A11 = {mpm.nstr(Ao[11], 4)}, |A3| = {mpm.nstr(abs(Ao[3]), 3)}, "
          f"A8 = {mpm.nstr(Ao[8], 3)}, largest other {mpm.nstr(others, 2)}; |T/(4 Psi° V°)| from {mpm.nstr(min(qrat), 3)} to {mpm.nstr(max(qrat), 3)}")
    wA0, wA11, woth, _ = odd_tab[e]
    ok_o &= abs(Ao[0] - wA0) < 2e-3 and abs(Ao[11] - wA11) < 2e-3 and others < woth + 1.5e-3 and abs(Av[0] - (4 if e in (-1, 3) else -4)/mpf(3)) < 0.05
    ve = []; trat = []
    for N in Ne:
        ph, D, _, _ = phi_parts(e, N)
        T = ph - G_cut(e, N)[0]
        ve.append((T - D)/N); trat.append(abs(T/D))
    Ae = fourier(ve, Ne)
    others = max(abs(Ae[j]) for j in range(24) if j not in (0, 8, 9, 11))
    print(f"     e = {e:+d}, even: A11 = {mpm.nstr(Ae[11], 4)}, A0 = {mpm.nstr(Ae[0], 3)}, A9 = {mpm.nstr(Ae[9], 3)}, largest other {mpm.nstr(others, 2)}; "
          f"|T/Delta| from {mpm.nstr(min(trat), 3)} to {mpm.nstr(max(trat), 3)}")
    wA11, wA0, wA9, woth = even_tab[e]
    ok_e &= abs(Ae[11] - wA11) < 2e-3 and abs(Ae[0] - wA0) < 2e-3 and abs(Ae[9] - wA9) < 2e-3 and others < woth + 1.5e-3 and 0.95 < min(trat) and max(trat) < 1.05
report("odd window N = 193 ... 239: A0, A11 as in the table (2e-3), A11 = -e^{i pi e/4} within 0.06, the other A_j small", ok_o)
report("even window N = 192 ... 238: A11, A0, A9 as in the table (2e-3), A11 = e^{i pi e/4} within 0.03; |T/Delta| between 0.96 and 1.04", ok_e)
print(f"   [{time.time()-T0:.0f} s]")

# ---------------------------------------------------------------- part 6
print("Part 6. Observation M74")
A1 = lam1 - 4j*PI/3; A2 = lam1 - 35j*PI/24
print("     |A1| =", mpm.nstr(abs(A1), 5), " |A2| =", mpm.nstr(abs(A2), 5))
report("|A1| = 0.2533, |A2| = 0.2410", abs(abs(A1) - mpf('0.2533')) < 1e-4 and abs(abs(A2) - mpf('0.2410')) < 1e-4)
tabX = {-1: ([0.9967, 0.9952, 0.9960, 0.9973, 0.9979], [-0.988, -0.989, -0.979, -0.988, -0.996]),
        1: ([0.9956, 0.9951, 0.9964, 0.9972, 0.9975], [-0.993, -1.004, -1.004, -1.000, -0.996]),
        3: ([0.9945, 0.9956, 0.9964, 0.9972, 0.9974], [-1.092, -1.063, -1.061, -1.054, -1.043]),
        5: ([0.9960, 0.9950, 0.9967, 0.9972, 0.9973], [-1.240, -1.204, -1.168, -1.145, -1.138])}
ok = True
for e in (-1, 1, 3, 5):
    tau1 = -(-1)**((e + 1)//2)*2*w; tau2 = mpm.expjpi(mpf(e)/4)
    cs = series[e]
    x1s, x2s = [], []
    for k in (10, 12, 14, 16, 18):
        f1 = lambda kk: mpm.gamma(kk + 1)/A1**(kk + 1)
        f2 = lambda kk: mpm.gamma(kk + mpf(1)/2)/(A2**kk*mpm.sqrt(A2))
        Mx = mpm.matrix([[f1(k), f2(k)], [f1(k + 1), f2(k + 1)]])
        X = mpm.lu_solve(Mx, mpm.matrix([cs[k], cs[k + 1]]))
        x1s.append(2j*PI*X[0]/tau1); x2s.append(2j*PI*X[1]/tau2)
    print(f"     e = {e:+d}: 2 pi i X1/tau1 =", ", ".join(mpm.nstr(x.real, 4) for x in x1s), "; 2 pi i X2/tau2 =", ", ".join(mpm.nstr(x.real, 3) for x in x2s))
    ok &= all(abs(x.real - y) < 1.5e-3 for x, y in zip(x1s, tabX[e][0])) and all(abs(x.real - y) < 0.02 for x, y in zip(x2s, tabX[e][1]))
    ok &= all(abs(x.imag) < 0.006 for x in x1s) and all(abs(x.imag) < 0.11 for x in x2s)
report("the table of section 6 (first two columns; imaginary parts below 0.006 and 0.11)", ok)
print(f"all checks passed: {all(CHECKS)}   ({len(CHECKS)} checks, {time.time()-T0:.0f} s)")
