"""Independent check of docs/addendum-v186.md (second instance, Claude Opus 5.5, 8 Dec 2026).

Own code; nothing from Fable's falsetheta.py or partner.py.  Uses the own module
psi_star/v184/check_v184.py (finite sums, leading terms).

Parts
  1. Lemma P182 (n <= 8) and Theorem 192 (e = -1, 1, 3, 5) as power series to q^159 (exact integers).
  2. Psi = sum a_m = the false theta series (to q^159); the two formulas for V_{-1}; its first
     coefficients and the rule at odd N; the count of sums of consecutive integers.
  3. Observation M70: a_{m+N} = -a_m/2, c_{n+N} = -c_n; the closed form of the sum against the
     series summed over 40 periods and against phi (own finite sum) at N = 7, 15, 41, 99 (two
     numerators); the two formulas for Psi°; the radial limits of Psi and V_{-1} at e(-1/7).
  4. Observation M71: the table of Psi°, V°; T/(4 Psi° V°) for d437 and d457 at N = 41, ..., 113.
"""
import sys, math, cmath, time, collections
sys.path.insert(0, __file__.rsplit('/', 2)[0] + '/v184' if '/' in __file__ else '../v184')
import check_v184 as B
from check_v184 import mp, mpf, mpc, mpm, PI, report, CHECKS, functions, terms, phi_exact
from flint import arb, acb, ctx

T0 = time.time()
F = functions(); byid = {c['id']: c for c in F}
P = 160

def mul(A, Bv, P=P):
    out = [0]*P
    for i, x in enumerate(A):
        if x:
            for j, y in enumerate(Bv[:P - i]): out[i + j] += x*y
    return out
def inv_plus(m):          # 1/(-q;q)_m
    r = [1] + [0]*(P - 1)
    for k in range(1, m + 1):
        g = [0]*P
        for i in range(0, P, k): g[i] = (-1)**(i//k)
        r = mul(r, g)
    return r
def plus(m):              # (-q;q)_m
    r = [1] + [0]*(P - 1)
    for k in range(1, m + 1):
        g = [0]*P; g[0] = 1
        if k < P: g[k] += 1
        r = mul(r, g)
    return r
IP = [inv_plus(m) for m in range(45)]
def a_ser(m):              # a_m = (-1)^m q^{m(m+1)/2}/(-q)_m
    e0 = m*(m + 1)//2; out = [0]*P
    for i in range(P - e0): out[e0 + i] = (-1)**m*IP[m][i]
    return out

print("Part 1. Lemma P182 and Theorem 192")
# Laurent series as dict, truncated at exponent < P
def lau_A_neg(n):       # A(q^{-n}) = sum_m (-1)^m q^{m(m+1)/2 - n m}/(-q)_m
    out = collections.defaultdict(int)
    for m in range(0, 40):
        e0 = m*(m + 1)//2 - n*m
        if e0 >= P: break
        for i in range(min(P, P - e0)):
            if IP[m][i]: out[e0 + i] += (-1)**m*IP[m][i]
    return {k: v for k, v in out.items() if v and k < P - n*n}
ok = True
for n in range(1, 9):
    L = lau_A_neg(n)
    Rn = [0]*P
    for m in range(n, 20):
        for i, v in enumerate(a_ser(m)): Rn[i] += v
    pr = mul(plus(n - 1), Rn)
    sh = -n*(n - 1)//2
    Rs = {i + sh: 2*(-1)**n*v for i, v in enumerate(pr) if v and i + sh < P - n*n}
    ok &= L == Rs
report("Lemma P182: A(q^-n) = 2 (-1)^n q^{-n(n-1)/2} (-q)_{n-1} R_n for n = 1 ... 8 (Laurent series, exact)", ok)
def f_e(e):
    out = [0]*P
    for m in range(0, 25):
        for n in range(0, 15):
            E = (m*m + m)//2 - m*n + (3*n*n + e*n)//2
            if E >= P or E < 0: continue
            pr = mul(IP[m], IP[n])
            for i in range(P - E): out[E + i] += (-1)**m*pr[i]
    return out
def V_part(e, m):
    out = [0]*P; out[0] = 1
    for n in range(1, m + 1):
        for i in range(P):
            ex = n*n + (e + 1)*n//2 + n*i
            if ex >= P: break
            out[ex] += 2*(-1)**n*(-1)**i
    return out
ok = True
for e in (-1, 1, 3, 5):
    rhs = [0]*P
    for m in range(0, 20):
        for i, v in enumerate(mul(a_ser(m), V_part(e, m))): rhs[i] += v
    ok &= f_e(e) == rhs
    # these are the census functions d437, d457, d477, d497
ids = {e: [c['id'] for c in F if (c['a'], c['b'], c['c'], c['d'], c['e'], c['s1'], c['s2']) == (1, -1, 3, 1, e, -1, 1)] for e in (-1, 1, 3, 5)}
print("     census ids of f_e:", ids)
report("f_e for e = -1, 1, 3, 5 are d437, d457, d477, d497", ids == {-1: [437], 1: [457], 3: [477], 5: [497]})
report("Theorem 192: f_e = sum_m a_m V_e^(m) to q^159 (e = -1, 1, 3, 5)", ok)
print(f"   [{time.time()-T0:.0f} s]")

print("Part 2. The two ingredients")
Psi = [0]*P
for m in range(20):
    for i, v in enumerate(a_ser(m)): Psi[i] += v
ft = [0]*P
for n in range(0, 20):
    for ex, sg in ((n*(3*n + 1)//2, 1), (n*(3*n + 1)//2 + 2*n + 1, -1)):
        if ex < P: ft[ex] += sg
ok1 = Psi == ft
chi = lambda k: {1: 1, 5: -1}.get(k % 6, 0)
ft2 = [0]*P
for k in range(1, 70):
    if chi(k) and (k*k - 1) % 24 == 0 and (k*k - 1)//24 < P: ft2[(k*k - 1)//24] += chi(k)
print("     Psi =", " ".join(f"{v:+d}q^{i}" for i, v in enumerate(Psi[:23]) if v))
report("sum a_m = sum q^{n(3n+1)/2}(1 - q^{2n+1}) = q^{-1/24} sum psi(k) q^{k^2/24} (to q^159)", ok1 and Psi == ft2)
V = V_part(-1, 20)
dv = [0]*P; dv[0] = 1
for N in range(1, P):
    dv[N] = 2*sum((-1)**(N//n) for n in range(1, N + 1) if N % n == 0 and n*n <= N)
L = lambda k: [0] + [sum(1 for d in range(1, i//k + 1) if (i//k) % d == 0) if i % k == 0 else 0 for i in range(1, P)]
th4 = [0]*P
for n in range(-13, 14):
    if n*n < P: th4[n*n] += (-1)**n
f2 = [(int(i == 0) + th4[i])/2 for i in range(P)]
L1, L2 = L(1), L(2)
last = [0]*P
for n in range(1, P):
    for k in range(0, P):
        ex = n*(n + 1) + 2*n*k
        if ex >= P: break
        last[ex] += 2*(-1)**(n + 1)
f2 = [f2[i] + 2*L2[i] - L1[i] + last[i] for i in range(P)]
report("V_{-1} = 1 + 2 sum q^N sum_{n | N, n <= sqrt N} (-1)^{N/n} (to q^159)", V == dv)
report("V_{-1} = (1 + theta4)/2 + 2L(q^2) - L(q) + 2 sum (-1)^{n+1} q^{n(n+1)}/(1 - q^{2n}) (to q^159)", V == f2)
first = [1, -2, 2, -2, 4, -2, 0, -2, 4, -4, 0, -2, 6]
report("first coefficients 1 - 2q + 2q^2 - 2q^3 + 4q^4 - 2q^5 - 2q^7 + 4q^8 - 4q^9 - 2q^11 + 6q^12", V[:13] == first)
dfun = lambda N: sum(1 for d in range(1, N + 1) if N % d == 0)
report("odd N: coefficient -(d(N) + 1) for squares, -d(N) otherwise (N < 160)",
       all(V[N] == (-(dfun(N) + 1) if int(math.isqrt(N))**2 == N else -dfun(N)) for N in range(1, P, 2)))
# consecutive integers: coefficient of Q^M in sum (-1)^{n+1} Q^{n(n+1)/2}/(1 - Q^n)
ok = True
for M in range(1, 80):
    coef = sum((-1)**(n + 1) for n in range(1, M + 1) for k in range(0, M) if n*(n + 1)//2 + n*k == M)
    reps = [(s, l) for l in range(1, M + 1) for s in range(1, M + 1) if l*s + l*(l - 1)//2 == M]
    ok &= coef == sum(1 if l % 2 else -1 for s, l in reps)
report("coefficient of Q^M = (number of sums of consecutive positive integers of odd length) - (even length), M < 80", ok)
print(f"   [{time.time()-T0:.0f} s]")

print("Part 3. Observation M70")
def acb_mp(z, n=40):
    return mpc(mpf(z.real.mid().str(n, radius=False).replace('e', 'E')), mpf(z.imag.mid().str(n, radius=False).replace('e', 'E')))
def at_root(N, h, e, prec=None):
    """a_m(zeta), V_e^(m)(zeta) for m < N, V°, at zeta = e(-h/N), N odd (ball arithmetic)."""
    prec = prec or (128 + 3*N)
    ctx.prec = prec
    zs = [acb(1)] + [acb(0, -2*arb.pi()*((h*k) % N)/N).exp() for k in range(1, N)]
    z = lambda E: zs[E % N]
    a = []; Pp = acb(1)
    for m in range(N):
        if m: Pp *= 1 + z(m)
        a.append((-1)**m*z(m*(m + 1)//2)/Pp)
    cs = [None] + [(-1)**n*z(n*n + (e + 1)*n//2)/(1 + z(n)) for n in range(1, N + 1)]
    Vp = [acb(1)]
    for m in range(1, N + 1): Vp.append(Vp[-1] + 2*cs[m])
    Vo = 1 + sum(cs[1:], acb(0))
    return a, cs, Vp, Vo, z
ok_alg = ok_phi = ok_ser = True
worst = 0
for N in (7, 15, 41, 99):
    for h in (1, 2):
        for e, fid in ((-1, 437), (1, 457), (3, 477), (5, 497)):
            a, cs, Vp, Vo, z = at_root(N, h, e)
            Psio = sum(a, acb(0))*2/3
            closed = -2*Psio*Vo + 2*sum((a[m]*Vp[m] for m in range(N)), acb(0))
            # periodicity
            Pfull = acb(1)
            for kk in range(1, N + 4): Pfull *= 1 + z(kk)                     # (-zeta;zeta)_{N+3}
            aN3 = (-1)**(N + 3)*z((N + 3)*(N + 4)//2)/Pfull
            ok_alg &= abs(acb_mp(aN3 + a[3]/2)) < 1e-30
            cN1 = (-1)**(N + 1)*z((N + 1)**2 + (e + 1)*(N + 1)//2)/(1 + z(N + 1))
            ok_alg &= abs(acb_mp(cN1 + cs[1])) < 1e-30
            if N <= 15:
                # the series summed over 40 periods: sum_m a_m V^(m), m = m0 + kN
                tot = acb(0)
                for k in range(40):
                    for m0 in range(N):
                        am = a[m0]*(arb(-1)/2)**k
                        Vm = Vo + (Vp[m0] - Vo)*(-1)**k
                        tot += am*Vm
                ok_ser &= abs(acb_mp(tot - closed)) < 1e-10*(1 + abs(acb_mp(closed)))
            ph = phi_exact(byid[fid], h, N, digits=40)
            d = abs(acb_mp(closed)/ph - 1); worst = max(worst, d)
ctx.prec = 53
print("     largest relative difference closed form / phi:", mpm.nstr(worst, 3))
report("a_{m+N} = -a_m/2 and c_{n+N} = -c_n at zeta (N = 7, 15, 41, 99; h = 1, 2)", ok_alg)
report("the series sum_m a_m V^(m), summed over 40 periods, equals -2 Psi° V° + 2 sum_{m<N} a_m V^(m) (N = 7, 15)", ok_ser)
report("it equals phi(-h/N) of the four functions (N = 7, 15, 41, 99; h = 1, 2) to 1e-38", worst < 1e-38)
# the two formulas for Psi°
ok = True
for N in (7, 15, 41, 99):
    a, cs, Vp, Vo, z = at_root(N, 1, -1)
    lhs = acb_mp(sum(a, acb(0))*2/3)
    ze = lambda E: mpm.expjpi(-2*mpf(E)/N)
    rhs = sum(ze(r*(3*r + 1)//2)*(mpf(1)/2 - (r + mpf(1)/6)/N) for r in range(N)) \
        - sum(ze(r*(3*r - 1)//2)*(mpf(1)/2 - (r - mpf(1)/6)/N) for r in range(1, N + 1))
    ok &= abs(lhs - rhs) < 1e-33
ctx.prec = 53
report("(2/3) sum_{m<N} a_m(zeta) = the Euler-Maclaurin expression for Psi° (N = 7, 15, 41, 99; 1e-33)", ok)
# radial limits at e(-1/7)
N = 7
a, cs, Vp, Vo, z = at_root(N, 1, -1)
Psio = acb_mp(sum(a, acb(0))*2/3); Vom = acb_mp(Vo)
ctx.prec = 53
def Psi_t(t):
    q = cmath.exp(-2j*math.pi/N - t); s = 0
    n = 0
    while True:
        e1 = n*(3*n + 1)/2
        if t*e1 > 50: break
        s += q**e1*(1 - q**(2*n + 1)); n += 1
    return s
def V_t(t):
    q = cmath.exp(-2j*math.pi/N - t); s = 1; n = 1
    while t*n*n < 50:
        s += 2*(-1)**n*q**(n*n)/(1 + q**n); n += 1
    return s
ts = (0.001, 0.00025, 0.0000625)
Pv = [Psi_t(t) for t in ts]; Vv = [V_t(t) for t in ts]
eP = abs(Pv[2] + (Pv[2] - Pv[1])/3 - complex(Psio)); eV = abs(Vv[2] + (Vv[2] - Vv[1])/3 - complex(Vom))
print(f"     e(-1/7): Psi(zeta e^-t) - Psi° = {', '.join(f'{abs(x - complex(Psio)):.2e}' for x in Pv)}; extrapolated {eP:.1e}")
print(f"              V(zeta e^-t) - V°   = {', '.join(f'{abs(x - complex(Vom)):.2e}' for x in Vv)}; extrapolated {eV:.1e}")
report("radial limits at e(-1/7): linear in t, extrapolated to 1e-6 (Psi) and 3e-5 (V)", eP < 2e-6 and eV < 6e-5)
print(f"   [{time.time()-T0:.0f} s]")

print("Part 4. Observation M71")
rows = {41: (mpc(-0.1837, -0.1462), mpc(-0.534, -0.101), mpc(0.558, 0.101), None),
        201: (mpc(-0.2824, -0.2362), mpc(-0.517, -0.046), mpc(0.522, 0.046), None),
        801: (mpc(-0.2592, -0.2358), mpc(-0.490, 0.023), mpc(0.491, -0.023), mpc(-0.0022, 0.0028)),
        803: (mpc(-0.2239, -0.2154), mpc(-0.509, 0.023), mpc(0.510, -0.023), mpc(-0.0008, -0.0024)),
        805: (mpc(-0.2239, -0.2561), mpc(-0.522, 0.010), mpc(0.524, -0.010), mpc(0.0030, 0.0014)),
        1601: (mpc(-0.2273, -0.2213), mpc(-0.493, 0.016), mpc(0.494, -0.016), mpc(-0.0006, -0.0018)),
        1603: (mpc(-0.2273, -0.2502), mpc(-0.506, 0.016), mpc(0.507, -0.016), mpc(0.0021, 0.0009)),
        1605: (mpc(-0.2523, -0.2357), mpc(-0.516, 0.007), mpc(0.517, -0.007), mpc(-0.0015, 0.0018))}
ok = True; worst_last = 0
for N, (w1, w2, w3, w4) in rows.items():
    a, cs, Vp, Vm1, z = at_root(N, 1, -1, prec=64 + 3*N)
    Psio = acb_mp(sum(a, acb(0))*2/3)
    _, _, _, V1, _ = at_root(N, 1, 1, prec=64 + 3*N)
    V1 = acb_mp(V1); Vm1 = acb_mp(Vm1)
    ctx.prec = 53
    wph = mpm.expjpi(-mpf(N)/3)
    c1 = Psio*wph/mpm.sqrt(N); c2 = Vm1/N; c3 = V1/N
    c4 = Psio + mpm.expjpi(0.25)/3*mpm.sqrt(N)*mpm.expjpi(mpf(N)/3) - mpf(2)/3
    print(f"     N = {N}: Psi° w/N^(1/2) = {mpm.nstr(c1, 4)}, V_-1°/N = {mpm.nstr(c2, 3)}, V_1°/N = {mpm.nstr(c3, 3)}, last column {mpm.nstr(c4, 2)}")
    ok &= abs(c1 - w1) < 1e-4 and abs(c2 - w2) < 1.5e-3 and abs(c3 - w3) < 1.5e-3
    if w4 is not None:
        ok &= abs(c4 - w4) < 1.5e-4; worst_last = max(worst_last, abs(c4))
report("the table of M71 (Psi° w/N^(1/2), V_-1°/N, V_1°/N, last column)", ok)
report("Psi° = -(1/3) e^{i pi/4} N^{1/2} e^{i pi N/3} + 2/3 + o(1): within 4e-3 at N = 801 ... 1605", worst_last < 4e-3)

def remainders(fid, Ns, K=6):
    cf = byid[fid]
    lead = lambda N: sum(t[1] for t in terms(cf, N, 1))
    mp.dps = 50
    rows_, rhs = [], []
    for N in range(240, 441):
        rows_.append([mpf(N)**(-k) for k in range(1, K + 1)]); rhs.append(phi_exact(cf, 1, N, digits=30)/lead(N) - 1)
    sol, _ = mpm.qr_solve(mpm.matrix(rows_), mpm.matrix(rhs))
    out = {N: phi_exact(cf, 1, N, digits=30) - lead(N)*(1 + sum(sol[k]*mpf(N)**(-k - 1) for k in range(K))) for N in Ns}
    mp.dps = 60
    return out
Ns = list(range(41, 114, 8))
tab = {437: [mpc(1.56, -0.14), mpc(0.81, -0.02), mpc(0.88, -0.01), mpc(1.19, 0.29), mpc(0.93, -0.34), mpc(0.73, 0.26), mpc(1.27, -0.15), mpc(0.95, -0.09), mpc(1.00, 0.12), mpc(0.74, 0.32)],
       457: [mpc(1.10, 0.10), mpc(1.07, -0.15), mpc(0.66, 0.06), mpc(1.51, 0.26), mpc(0.77, -0.19), mpc(0.92, 0.21), mpc(1.03, -0.03), mpc(1.15, -0.17), mpc(0.79, 0.20), mpc(0.95, 0.19)]}
means = {437: mpc(1.006, 0.026), 457: mpc(0.995, 0.049)}
for fid, e in ((437, -1), (457, 1)):
    for K in (6, 8):
        R = remainders(fid, Ns, K)
        qs = []
        for N in Ns:
            a, cs, Vp, Vo, z = at_root(N, 1, e)
            Psio = acb_mp(sum(a, acb(0))*2/3); Vo = acb_mp(Vo)
            ctx.prec = 53
            qs.append(R[N]/(4*Psio*Vo))
        mean = sum(qs)/len(qs)
        dmax = max(abs(x - y) for x, y in zip(qs, tab[fid]))
        print(f"     d{fid} ({K} coefficients in the smooth fit): T/(4 Psi° V°) = " + ", ".join(mpm.nstr(x, 3) for x in qs)
              + f"; mean {mpm.nstr(mean, 4)}; largest difference from the table {mpm.nstr(dmax, 2)}")
        if K == 6:
            report(f"d{fid}: mean of T/(4 Psi° V°) within 0.035 of {mpm.nstr(means[fid], 4)}, single values between 0.6 and 1.7 in modulus; "
                   "the single values of the table only within 0.45 (they depend on the smooth fit, most at N = 105, 113)",
                   abs(mean - means[fid]) < 0.035 and all(0.6 < abs(x) < 1.7 for x in qs) and dmax < 0.45)
        else:
            report(f"d{fid}: with 8 coefficients the mean stays within 0.06 of 1", abs(mean - 1) < 0.06)
print(f"   [{time.time()-T0:.0f} s]")
print(f"all checks passed: {all(CHECKS)}   ({len(CHECKS)} checks, {time.time()-T0:.0f} s)")
