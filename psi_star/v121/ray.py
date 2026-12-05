"""Addendum v121: the sums S_+ = G(1), S_- = -G(-1) on the ray arg x = arctan(1/2).

  python3 ray.py        (about a minute)

Notation of v118: t = -2 pi i x = |t| e^{i(eps - pi/2)}, eps = arg x, p = -p0, p0 = e^{-t/2}, Q = p0^2,
Qt = e^{-4 pi^2/t};  c_r = p^{r^2+r}/(p^3; p^2)_r,  w_s = p^{s(s+1)/2}/(p^2; p^2)_s,
a_{-r-1} = omega_0(p^{-r}) = sum_s w_s p^{-rs},  G(e) = sum_r e^r c_r a_{-r-1}.

 1. A note by another model: the ratio c_{r+1}/c_r and the bound 1/sqrt 2.
 2. Theorem 124: G(+-1) against A_e exp(-i Cl_2/t) on the ray; the three parts of the sum.
 3. Lemma P102 (ii): the blocks for real c = -r/2 down to -0.2/|t|; the determinant of the system.
 4. The inequality (I): sup of Lambda(a, b) over a >= 0.4, b >= 0 on a grid, with a bound for the derivative.
 5. The radial ray: |t| log|G| against pi^2/6.
 6. Where the bound by absolute values works: sup of Lambda on other rays.
 7. G'(+-1) on the ray, the theta part G - G' (Lemma P95 of v114), and the profiles of its terms.
"""
import mpmath as mp
import numpy as np
from scipy.special import spence

mp.mp.dps = 60
Cl2 = mp.clsin(2, mp.pi/3)
kap = mp.sqrt(2)/mp.mpf(3)**0.25
ok = True


def check(cond):
    global ok
    ok = ok and bool(cond)
    return "" if cond else "   <-- FAILS"


class Pt:
    def __init__(self, eps, rho):
        self.eps, self.rho = eps, rho
        self.t = rho*mp.exp(1j*(eps - mp.pi/2))
        self.p0 = mp.exp(-self.t/2)
        self.p = -self.p0
        self.Q = self.p0**2
        s1 = mp.sin(eps)
        self.N = int(2*mp.sqrt((mp.mp.dps*2.303 + 4/rho)/(rho*s1/2))) + 10
        p = self.p
        self.c = [mp.mpc(1)]
        for r in range(self.N):
            self.c.append(self.c[-1]*p**(2*r + 2)/(1 - p**(2*r + 3)))
        self.w = [mp.mpc(1)]
        for s in range(1, self.N + 1):
            self.w.append(self.w[-1]*p**s/(1 - p**(2*s)))
        self.w0 = [mp.mpc(1)]                     # the terms of W at the nome p0
        for s in range(1, self.N + 1):
            self.w0.append(self.w0[-1]*self.p0**s/(1 - self.Q**s))

    def poly(self, coeff, y):
        s = mp.mpc(0)
        for k in range(len(coeff) - 1, -1, -1):
            s = s*y + coeff[k]
        return s

    def a(self, r):                               # a_{-r-1} = omega_0(p^{-r})
        return self.poly(self.w, self.p**(-r))

    def W(self, Y):
        return self.poly(self.w0, Y)


def amp(e):
    z = mp.mpf(e)/2*mp.exp(-1j*mp.pi/6)
    return kap/2*(1/(1 - z) - 1j/(1 + z))


def omega_parts(Y, q):
    ev = mp.mpc(0); od = mp.mpc(0); s = 0
    while True:
        term = q**(mp.mpf(s*s)/4)*Y**s/mp.qp(q, q, s)
        if s % 2 == 0: ev += term
        else: od += term
        if s > 4 and abs(term) < mp.mpf(10)**(-mp.mp.dps - 5): break
        s += 1
    return ev, od


E_HALF = mp.atan(mp.mpf(1)/2)

print("1. the note: c_{r+1}/c_r = p0^{2r+2}/(1 + p0^{2r+3}); |c_{r+1}/c_r| <= 1/sqrt 2 while (2r+3)|t| cos(eps)/2 <= pi/2")
for (deg, rho) in [(26.565, 0.05), (10, 0.05), (3, 0.02), (1, 0.02)]:
    eps = E_HALF if deg == 26.565 else mp.mpf(deg)*mp.pi/180
    P = Pt(eps, mp.mpf(rho))
    rmax = int((mp.pi/(rho*mp.cos(eps)) - 3)/2)
    d1 = max(abs(P.c[r + 1]/P.c[r] - P.p0**(2*r + 2)/(1 + P.p0**(2*r + 3))) for r in range(min(rmax, P.N - 1)))
    m = max(abs(P.c[r + 1]/P.c[r]) for r in range(min(rmax, P.N - 1)))
    big = max(abs(P.c[r + 1]/P.c[r]) for r in range(min(4*rmax, P.N - 1)))
    print(f"   arg x = {deg:6.3f} deg, |t| = {rho}: identity {mp.nstr(d1, 3)}; largest ratio for r <= {rmax}: {mp.nstr(m, 8)}"
          f" (1/sqrt 2 = 0.70710678); largest ratio for r <= {min(4*rmax, P.N - 1)}: {mp.nstr(big, 6)}" + check(d1 < 1e-50 and m <= mp.sqrt(0.5)))

print("2. Theorem 124 on the ray arg x = arctan(1/2): G(e)/(A_e exp(-i Cl2/t)) - 1; the parts r < 6, 6 <= r <= 0.4/|t|, r > 0.4/|t| over |A_e| exp(Cl2 cos/|t|)")
pts = {}
for rho in ["0.2", "0.1", "0.05", "0.025"]:
    P = Pt(E_HALF, mp.mpf(rho)); pts[rho] = P
    P.ar = [P.a(r) for r in range(P.N)]
    for e in (1, -1):
        terms = [mp.mpf(e)**r*P.c[r]*P.ar[r] for r in range(P.N)]
        G = mp.fsum(terms)
        pred = amp(e)*mp.exp(-1j*Cl2/P.t)
        r1 = int(0.4/P.rho)
        head = mp.fsum(terms[:6]); mid = mp.fsum(terms[6:r1 + 1]) if r1 >= 6 else mp.mpc(0); bulk = mp.fsum(terms[max(6, r1 + 1):])
        dev = abs(G/pred - 1)
        print(f"   |t| = {rho:>5}, e = {e:+d}: |G/pred - 1| = {mp.nstr(dev, 4):>9};  head {mp.nstr(abs(head/pred), 6)}, middle {mp.nstr(abs(mid/pred), 3)}, bulk {mp.nstr(abs(bulk/pred), 3)};"
              f"  |t| log|bulk| = {mp.nstr(P.rho*mp.log(abs(bulk)), 4)}" + check(dev < 2*P.rho))
print(f"   A_+ = {mp.nstr(amp(1), 8)}, A_- = {mp.nstr(amp(-1), 8)}; Cl2 cos(eps) = {mp.nstr(Cl2*mp.cos(E_HALF), 6)}")

print("3. Lemma P102 (ii) on the same ray: for c = -r/2, 0 <= r <= 0.4/|t|")
for (q, Y) in [(mp.mpc('0.3', '0.4'), mp.mpc('0.7', '-0.2')), (mp.mpc('-0.5', '0.1'), mp.mpc('0.2', '1.1'))]:
    E1, O1 = omega_parts(Y, q); E2, O2 = omega_parts(Y*mp.sqrt(q), q)
    d = abs(E1*E2 - O1*O2 - 1)
    print(f"   the determinant E(Y)E(q^(1/2)Y) - O(Y)O(q^(1/2)Y) - 1 at q = {mp.nstr(q, 3)}, Y = {mp.nstr(Y, 3)}: {mp.nstr(d, 3)}" + check(d < 1e-50))
for rho in ["0.1", "0.05", "0.025"]:
    P = pts[rho]; t = P.t
    Qt = mp.exp(-4*mp.pi**2/t); Q4 = mp.exp(-mp.pi**2/t)
    size = mp.exp(Cl2*mp.cos(E_HALF)/P.rho)
    sa = sN = sM = sD = mp.mpf(0)
    for r in range(int(0.4/P.rho) + 1):
        A = P.W(1j*P.p0**(-r)); B = P.W(-1j*P.p0**(-r))
        Y = -1j*(-1)**r*Q4
        E1, O1 = omega_parts(Y, Qt); E2, O2 = omega_parts(Y*mp.exp(-2*mp.pi**2/t), Qt)
        M = A*E1 + B*O1; Nn = B*E2 + A*O2
        sN = max(sN, abs(Nn)/size)
        sM = max(sM, abs(M)*size*mp.exp(-mp.mpf("0.0371")*mp.cos(E_HALF)/P.rho))
        sa = max(sa, abs(P.ar[r])/size)
        chk = abs(A - (E2*M - O1*Nn)) + abs(B - (E1*Nn - O2*M))
        sD = max(sD, chk/abs(B))
    print(f"   |t| = {rho:>5}: sup |N_c| e^(-Cl2 cos/|t|) = {mp.nstr(sN, 6)}; sup |M_c| e^((Cl2 - 0.0371) cos/|t|) = {mp.nstr(sM, 4)};"
          f" sup |a_(-r-1)| e^(-Cl2 cos/|t|) = {mp.nstr(sa, 6)}; the inversion A = E2 M - O1 N, B = E1 N - O2 M: {mp.nstr(sD, 3)}" + check(sN < 2 and sa < 2 and sM < 2 and sD < 1e-40))


def Li2(z):
    return spence(1 - z)


def profile(eps, a, b):
    th = np.sin(eps) - 1j*np.cos(eps)
    g2 = -np.real((Li2(-np.exp(-a*th)) + np.pi**2/12)/th)
    g1 = -np.real((Li2(np.exp(-b*th)) - np.pi**2/6)/th)
    return g1, g2


print("4. the inequality (I) at tan(eps) = 1/2: Lambda(a, b) = -(sin/2)(a^2 - ab + b^2/2) + g2(a) + g1(b)")
eps = float(E_HALF); s1 = np.sin(eps); h = 0.002
a = 0.4 + h*np.arange(int(12.5/h)); b = h*np.arange(int(12.5/h))
g1, g2 = profile(eps, a, b); g1[0] = 0.0
# the same functions by quadrature, as a test of the closed forms
u = np.linspace(1e-9, 3.0, 300001); th = np.sin(eps) - 1j*np.cos(eps)
q1 = -np.trapezoid(np.log(np.abs(1 - np.exp(-u*th))), u); q2 = -np.trapezoid(np.log(np.abs(1 + np.exp(-u*th))), u)
t1, t2 = profile(eps, np.array([3.0]), np.array([3.0]))
print(f"   g1(3), g2(3) by quadrature of -log|1 -+ e^(-u t^)|: {q1:.6f}, {q2:.6f}; closed forms: {t1[0]:.6f}, {t2[0]:.6f}" + check(abs(q1 - t1[0]) < 1e-4 and abs(q2 - t2[0]) < 1e-4))
Da = -np.log(1 - np.exp(-a*s1))            # bound for -log|1 + e^(-a t^)| on the cell
Db = np.empty_like(b); Db[1:] = -np.log(1 - np.exp(-b[1:]*s1)); Db[0] = 0.0
best = -1e9; bestpt = None; bestval = -1e9
first = h*np.log(1/(h*s1)) + h + s1*h*h/4   # bound for g1 on [0, h]
for i0 in range(0, len(a), 250):
    aa = a[i0:i0 + 250][:, None]; bb = b[None, :]
    L = -(s1/2)*(aa*aa - aa*bb + bb*bb/2) + g2[i0:i0 + 250][:, None] + g1[None, :]
    da = np.maximum(-(s1/2)*(2*aa - bb - h) + Da[i0:i0 + 250][:, None], 0)
    db = np.maximum(-(s1/2)*(bb - aa - h) + Db[None, :], 0)
    U = L + h*da + h*db
    U[:, 0] = L[:, 0] + h*da[:, 0] + (s1/2)*(aa[:, 0] + h)*h + first
    k = np.unravel_index(np.argmax(U), U.shape)
    if U[k] > best: best = U[k]
    k2 = np.unravel_index(np.argmax(L), L.shape)
    if L[k2] > bestval: bestval = L[k2]; bestpt = (a[i0 + k2[0]], b[k2[1]])
G1 = np.pi**2/(6*s1); lam = (1.5 - np.sqrt(1.25))/2
far = 2*G1 - (s1/2)*lam*12.5**2
print(f"   grid step {h}, 0.4 <= a <= 12.9, 0 <= b <= 12.5: largest value {bestval:.5f} at (a, b) = ({bestpt[0]:.3f}, {bestpt[1]:.3f});"
      f" upper bound over all cells {best:.5f}; outside the square Lambda <= {far:.3f}; Cl2 cos(eps) = {float(Cl2)*np.cos(eps):.5f}" + check(best < 0.83 and far < 0.83))

print("5. the radial ray arg x = 90 deg: |t| log|G(e)| and |t| log|G'(e)| (the bounds of Lemma P102 (iii) are pi^2/6 = 1.6449 and 11 pi^2/60 = 1.8094)")
hb = lambda b: -b*b/4 + mp.pi**2/6 - mp.polylog(2, mp.exp(-b))
bstar = mp.findroot(lambda b: -b/2 - mp.log(1 - mp.exp(-b)), 1.0)
print(f"   the maximum of -b^2/4 + pi^2/6 - Li2(e^-b): {mp.nstr(hb(bstar), 15)} at b = {mp.nstr(bstar, 8)}; pi^2/10 = {mp.nstr(mp.pi**2/10, 15)}" + check(abs(hb(bstar) - mp.pi**2/10) < 1e-40))
for rho in ["0.2", "0.1", "0.05"]:
    P = Pt(mp.pi/2, mp.mpf(rho)); p = P.p
    row = f"   |t| = {rho:>5}:"
    for e in (1, -1):
        G = mp.fsum(mp.mpf(e)**r*P.c[r]*P.a(r) for r in range(P.N))
        Gp = mp.mpc(0); poch = mp.mpc(1); z = mp.mpc(1)
        for n in range(int(2*(mp.mp.dps*2.303 + 2/P.rho)/P.rho)):
            Gp += z*poch*P.poly(P.w, p**(n + 1))
            poch *= (1 - p**(2*n + 1)); z *= -e*p
        Gp *= -e*(1 - p)
        v = P.rho*mp.log(abs(G)); vp = P.rho*mp.log(abs(Gp))
        row += f"  e = {e:+d}: G {mp.nstr(v, 5)}, G' {mp.nstr(vp, 5)};" + check(v < mp.pi**2/6 and vp < 11*mp.pi**2/60)
    print(row)

print("6. sup of Lambda over a >= 0.4 (bulk) and over a >= 0 on other rays (grid step 0.01); the bound by absolute values needs the first below Cl2 cos(eps)")
for deg in (2, 5, 10, 15, 20, 26.565, 35):
    eps = float(E_HALF) if deg == 26.565 else deg*np.pi/180
    s1 = np.sin(eps); hh = 0.01
    a = hh*np.arange(int(40/hh)); b = hh*np.arange(int(40/hh))
    g1, g2 = profile(eps, a, b); g1[0] = 0.0
    sup0 = -1e9; sup4 = -1e9; at = None
    for i0 in range(0, len(a), 400):
        aa = a[i0:i0 + 400][:, None]; bb = b[None, :]
        L = -(s1/2)*(aa*aa - aa*bb + bb*bb/2) + g2[i0:i0 + 400][:, None] + g1[None, :]
        sup0 = max(sup0, L.max())
        L = np.where(aa >= 0.4, L, -1e9)
        k = np.unravel_index(np.argmax(L), L.shape)
        if L[k] > sup4: sup4 = L[k]; at = (a[i0 + k[0]], b[k[1]])
    main = float(Cl2)*np.cos(eps)
    print(f"   arg x = {deg:6.3f} deg: Cl2 cos = {main:.6f}; sup over a >= 0.4: {sup4:.4f} at ({at[0]:.2f}, {at[1]:.2f}); sup over a >= 0: {sup0:.4f};"
          f" (pi^2/6) sin = {np.pi**2/6*s1:.4f}  ->  {'works' if sup4 < main and np.pi**2/6*s1 < main else 'does not work'}")

print("7. G'(e) = -e(1 - p) sum_n (-e p)^n (p; p^2)_n a_n on the ray arg x = arctan(1/2), and the theta part G - G'")
eps = float(E_HALF); s1 = np.sin(eps); h = 0.001
a = h*np.arange(1, int(15/h)); g1a, g2a = profile(eps, a, a); g1b, _ = profile(eps, a, 2*a)
quad = -(s1/2)*a*a
LA = {1: quad - g1a + g1b, -1: quad - g2a + g1b}          # the terms of alpha_e; those of beta_e are LA[-e]
sup = {e: float(LA[e].max()) for e in (1, -1)}
lip = float(np.max(np.abs(np.diff(LA[1])))) + float(np.max(np.abs(np.diff(LA[-1]))))
x12 = np.pi**2/12*s1
print(f"   sup_a of the profile of the terms of alpha_+ (= beta_-): {sup[1]:.4f}; of alpha_- (= beta_+): {sup[-1]:.4f}; largest step of the grid values {lip:.1e};"
      f" (pi^2/12) sin(eps) = {x12:.6f}; so the theta part has exponent at most {max(sup[1] + x12, sup[-1] - 8*x12, sup[1] + x12):.4f} (e = +1) and {sup[1] + x12:.4f} (e = -1)"
      + check(sup[1] + x12 < 0.83 and sup[-1] - 8*x12 < 0.83))
for rho in ["0.1", "0.05"]:
    P = pts[rho]; p = P.p; q = p*p
    nmax = int(2*(mp.mp.dps*2.303 + 2/P.rho)/(P.rho*mp.sin(E_HALF)))
    def H(y):
        return (1 - p)*mp.qp(q, q)*mp.qp(-q*y, q)*mp.qp(-1/y, q)/(mp.qp(p, q)*mp.qp(-p/y, q))
    for e in (1, -1):
        Gp = mp.mpc(0); poch = mp.mpc(1); z = mp.mpc(1)
        for n in range(nmax):
            an = P.poly(P.w, p**(n + 1)) if n < 600 else P.poly(P.w[:40], p**(n + 1))
            Gp += z*poch*an
            poch *= (1 - p**(2*n + 1)); z *= -e*p
        Gp *= -e*(1 - p)
        G = mp.fsum(mp.mpf(e)**r*P.c[r]*P.ar[r] for r in range(P.N))
        al = mp.mpc(0); be = mp.mpc(0)
        for l in range(P.N//2):
            al += mp.mpf(e)**l*p**(l*l + 2*l)*mp.qp(-e*p, q, l)/mp.qp(q, q, 2*l)
            be += mp.mpf(e)**l*p**(l*l + 3*l + 1)*mp.qp(-e*q, q, l)/mp.qp(q, q, 2*l + 1)
        th = al*(H(mp.mpf(e)) if e == 1 else 0) + be*H(e/p)
        pred = amp(e)*mp.exp(-1j*Cl2/P.t)
        d = abs((G - Gp - th)/th)
        dev = abs(Gp/pred - 1)
        print(f"   |t| = {rho:>4}, e = {e:+d}: |G'/pred - 1| = {mp.nstr(dev, 4)};  G - G' against alpha H(e) + beta H(e/p): {mp.nstr(d, 3)};  |t| log|G - G'| = {mp.nstr(P.rho*mp.log(abs(G - Gp)), 4)}"
              + check(d < 1e-25 and dev < 2*P.rho))

print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
