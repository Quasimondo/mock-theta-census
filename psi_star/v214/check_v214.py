"""Independent check of docs/addendum-v214.md (Claude Opus).
Own code: the recipe (S) of v213 in ball arithmetic (python-flint acb_poly, 600 bits), with t = sqrt(h) x so that the
graded exponential is a recursion of polynomials in x; cross-checked against my exact recipes (R) and (S)
(psi_star/v190/check_v190.py, psi_star/v213/check_v213.py, executed from their source). Nothing from large_orders.py,
state_integral.py or v45/formal.py.
Parts:
  A  alpha_j, beta_j to the order 60 in balls; agreement with the exact values (j <= 26 / 14); parity j <= 60
  B  Observation M86: kappa(j, K) at j = 20, 40, 60
  C  Lemma P255: the saddles on all sheets, -3 <= a <= 3, |b| <= 1, and the nearest distances
  D  section 3: the rate without the Bernoulli terms
The numerical test with the state integrals (section 5) is not repeated.
"""
import sys, time, math, io, contextlib
from fractions import Fraction as Fr
import mpmath as mp
from flint import acb, arb, acb_poly, ctx
T0 = time.time()
ALL = []
def report(name, ok, extra=''):
    ALL.append(bool(ok)); print(('OK   ' if ok else 'FAIL ') + name + ('  ' + extra if extra else '')); sys.stdout.flush()
ctx.prec = 600
src213 = open('../v213/check_v213.py').read()
cut = src213.index('# ---------------------------------------------------------------- A.')
ns = {'__name__': 'v213'}
import os
cwd = os.getcwd(); os.chdir('../v213')
with contextlib.redirect_stdout(io.StringIO()):
    exec(src213[:cut], ns)
os.chdir(cwd)
QD, recipeR, recipeS, PP, BN = ns['QD'], ns['recipeR'], ns['recipeS'], ns['PP'], ns['BN']

def fr2arb(x): return arb(x.numerator)/x.denominator
def recipe_ball(y, J, bern=True, A=Fr(1, 2), B=Fr(1, 4)):
    """2^j a_j(A, B; y), j <= J, y an acb; S as polynomials in x per half-weight n (t = sqrt(h) x)."""
    W = 2*J
    from flint import fmpz_poly
    PPl = PP if len(PP) > W + 4 else None
    pv = {}
    def p(n):
        if n not in pv:
            c = PPl[n]; s = acb(0); yp = acb(1)
            for ci in c: s += yp*ci; yp *= y
            pv[n] = s
        return pv[n]
    S = [dict() for _ in range(W + 1)]
    def add(n, deg, val):
        if 1 <= n <= W: S[n][deg] = S[n].get(deg, acb(0)) + val
    for m in range(3, W + 3):  add(m - 2, m, -p(m - 2)/math.factorial(m))
    add(1, 1, acb(fr2arb(B)) + y/2)
    for m in range(2, W + 1):  add(m, m, p(m - 1)/(2*math.factorial(m)))
    if bern:
        add(2, 0, acb(-1)/24)
        k = 1
        while 2*(2*k - 1) <= W:
            for m in range(0, W - 2*(2*k - 1) + 1):
                add(2*(2*k - 1) + m, m, -p(2*k + m - 2)*fr2arb(BN[2*k])/(math.factorial(2*k)*math.factorial(m)))
            k += 1
    Sp = [acb_poly([S[n].get(d, acb(0)) for d in range(max(S[n]) + 1)]) if S[n] else acb_poly([]) for n in range(W + 1)]
    E = [acb_poly([1])]
    for n in range(1, W + 1):
        acc = acb_poly([])
        for k in range(1, n + 1):
            if Sp[k].degree() >= 0: acc += Sp[k]*E[n - k]*k
        E.append(acc*acb(arb(1)/n))
    D = acb(fr2arb(A)) + y
    out = []
    for j in range(J + 1):
        c = E[2*j].coeffs(); s = acb(0); df = arb(1); Dp = acb(1)
        for m in range(0, len(c), 2):
            if m > 0: df *= (m - 1); Dp *= D
            s += c[m]*df/Dp
        out.append(s*2**j)
    return out
if len(PP) < 130:
    PP = ns['ppolys'](130)
    BN = ns['bernoulli'](140)
JM = 60
y1 = (arb(5).sqrt() - 1)/2
ym = acb(arb(-1)/2, -arb(3).sqrt()/2)
t = time.time(); al = recipe_ball(acb(y1), JM); ta = time.time() - t
t = time.time(); be = recipe_ball(ym, JM); tb = time.time() - t
rad = max(max(float(abs(x).rad())/max(float(abs(x).mid()), 1e-300) for x in al), max(float(abs(x).rad())/max(float(abs(x).mid()), 1e-300) for x in be))
print(f'    alpha_j, beta_j, j <= {JM}: {ta:.1f} s, {tb:.1f} s; largest relative radius {rad:.1e}')
aR = recipeR(QD(Fr(1, 2), Fr(1, 2), 5), 26); bR = recipeR(QD(Fr(-1, 2), Fr(1, 2), -3), 26)
def qd2acb(q):
    r = arb(abs(q.d)).sqrt()
    return acb(fr2arb(q.a) + fr2arb(q.b)*r, 0) if q.d > 0 else acb(fr2arb(q.a), fr2arb(q.b)*r)
ok = all((al[j] - qd2acb(aR[j])).overlaps(acb(0)) and (be[j] - qd2acb(bR[j])).overlaps(acb(0)) for j in range(27)) and rad < 1e-60
report('A: alpha_j, beta_j in balls (j <= 60) contain the exact values of the recipe (R) for j <= 26; radii < 1e-60', ok)
par = all(((be[j].imag.overlaps(arb(0))) if j % 2 == 0 else (be[j].real.overlaps(arb(0)))) for j in range(JM + 1))
# alpha_j real; parity in Q(sqrt5): alpha_j(conjugate y) = (-1)^j alpha_j
alc = recipe_ball(acb(-(arb(5).sqrt() + 1)/2), JM)
par &= all((alc[j] - al[j]*(-1)**j).overlaps(acb(0)) for j in range(JM + 1))
report('A: parity (Cor 76 of v213) for j <= 60: beta_j real for even j and imaginary for odd j; alpha_j at the conjugate y is (-1)^j alpha_j', par)

# ---------------------------------------------------------------- B
print('Part B. Observation M86')
mp.mp.dps = 200
Vm = mp.clsin(2, mp.pi/3)
Varb = arb(mp.nstr(Vm, 190))
def kap(c, S, j, K):
    den = acb(0)
    for k in range(K):
        den += (-1)**k*c[k]*arb(j - k).gamma()/S**(j - k)
    return c[j]/den
Sb = acb(0, Varb); Sa = acb(-2*arb.pi()**2/5)
rows = []
for j in (20, 40, 60):
    kb = kap(be, Sb, j, j//2); ka = kap(al, Sa, j, j//2)
    rows.append((j, kb, ka))
    print(f'    j = {j}: kappa at q = -1: {kb.real.str(22, radius=False)} (imag {float(kb.imag.mid()):.1e}); at q = 1: {ka.real.str(22, radius=False)}')
kb60 = rows[-1][1]; ka60 = rows[-1][2]
db = abs(float(((kb60 - 1/(2*arb.pi()))*2*arb.pi()).real.mid())); da = abs(float(((ka60 - 1/arb.pi())*arb.pi()).real.mid()))
k_tab = [kap(be, Sb, 20, K).real for K in (1, 2, 4, 8)]
tab = ['0.15805555', '0.15921493', '0.15915621', '0.15915497']
okt = all(abs(float(k.mid()) - float(s)) < 6e-9 for k, s in zip(k_tab, tab))
report(f'B (M86): kappa(60, 30) = 1/(2 pi) to {db:.1e} at q = -1 and 1/pi to {da:.1e} at q = 1 (text: 4.5e-20, 9e-20); the row j = 20 of the table', db < 1e-19 and da < 2e-19 and okt)

# ---------------------------------------------------------------- C
print('Part C. Lemma P255')
mp.mp.dps = 30
phi = (1 + mp.sqrt(5))/2
A0 = mp.pi**2/20; A1 = 1j*Vm/2
ok = True
for qpt in (1, -1):
    gam = 0 if qpt == 1 else mp.pi/2
    for a in range(-3, 4):
        for b in (-1, 0, 1):
            if qpt == 1:
                u = -mp.pi*a + (1j*mp.log(phi) if a % 2 == 0 else -1j*mp.log(phi))
                val = (A0 if a % 2 == 0 else -A0) + mp.pi**2*a*a/2 + 2*mp.pi**2*b
            else:
                u = -mp.pi*a + (-mp.pi/6 if a % 2 == 0 else mp.pi/6)
                val = (A1 if a % 2 == 0 else mp.conj(A1)) + mp.pi**2*a*(a - 1)/2 + 2*mp.pi**2*b
            w = mp.expj(u) if qpt == 1 else 1j*mp.expj(u)
            dPhi = -u - 0.5j*mp.log(1 - w) - mp.pi*a
            Phv = -u**2/2 + mp.polylog(2, w)/2 - mp.pi*a*(u + gam) + 2*mp.pi**2*b
            ok &= abs(dPhi) < 1e-25 and abs(Phv - val) < 1e-25 and not (mp.im(w) == 0 and mp.re(w) >= 1)
report('C (P255): saddle equation and value on all sheets for -3 <= a <= 3, |b| <= 1, at q = 1 and q = -1', ok)
d1 = min(abs(9*mp.pi**2/20 + 2*mp.pi**2*k - A0) for k in range(-3, 4)); d1b = min(abs(A0 + 2*mp.pi**2*k - A0) for k in (-1, 1))
dm = min([abs(mp.conj(A1) + mp.pi**2*k - A1) for k in range(-3, 4)] + [abs(A1 + mp.pi**2*k - A1) for k in (-1, 1)])
report(f'C (P255 (c)): nearest other value from A0 at {mp.nstr(min(d1, d1b), 8)} = 2 pi^2/5, from A1 at {mp.nstr(dm, 8)} = V; 9 pi^2/20 = -A0 + pi^2/2',
       abs(min(d1, d1b) - 2*mp.pi**2/5) < 1e-20 and abs(dm - Vm) < 1e-20 and abs(9*mp.pi**2/20 - (-A0 + mp.pi**2/2)) < 1e-25)

# ---------------------------------------------------------------- D
print('Part D. without the Bernoulli terms')
ctx.prec = 300
JD = 40
alN = recipe_ball(acb(y1), JD, bern=False); beN = recipe_ball(ym, JD, bern=False)
out = [(j, float(abs(beN[j - 1]/beN[j]).mid())*(j - 1), float(abs(alN[j - 1]/alN[j]).mid())*(j - 1)) for j in (20, 30, 40)]
for r in out: print(f'    j = {r[0]}: (j-1)|c_(j-1)/c_j| = {r[1]:.6f} (q = -1, V/2 = {float(Vm/2):.6f}), {r[2]:.6f} (q = 1, pi^2/20 = {float(mp.pi**2/20):.6f})')
ok = abs(out[-1][1] - 0.508127) < 2e-6 and abs(out[-1][2] - 0.494119) < 2e-6 and abs(out[0][1] - 0.508725) < 2e-6
report('D (section 3): without the Bernoulli terms the rate tends to |A| (V/2, pi^2/20); the table values at j = 20, 40', ok)

print(f'\n{sum(ALL)}/{len(ALL)} checks passed; {time.time()-T0:.0f} s')
print('ALL OK' if all(ALL) else 'SOME FAILED')
