"""Addendum v118: Theorem 122 and Lemma P99 (mpmath, 120 digits; python-flint for the exact identity).

   x in the upper half-plane, t = -2 pi i x, Q = e(x) = exp(-t), Q~ = e(-1/x) = exp(-4 pi^2/t), b = sqrt(x), w = 2 pi b y.
   omega(Y; q) = sum q^(s^2/4) Y^s/(q;q)_s;  A_c = omega(i Q^(c+1/4); Q) = W(i Q^c),  B_c = omega(-i Q^(c+1/4); Q) = W(-i Q^c);
   E~, O~ the even and odd part of omega(.; Q~) at Y~ = -i e(c) Q~^(1/4);   M_c = A_c E~ + B_c O~;   kappa = 2^(1/2) 3^(-1/4).
 1. Lemma P99 (i): omega_0(Y) omega_0(-pY) + omega_0(-Y) omega_0(pY) = 2, as exact power series in p to p^150
 2. the prefactor of Theorem 120 at u = c t/(2 pi b):  -i b exp(-pi i c_b^2/2 + 2 pi i u c_b) (Q)_inf/(Q~)_inf = exp(pi^2/(12 t) + i pi c - t (1/48 + c/2))
 3. Theorem 120 on the contour of the proof: the integral of Phi_b(y) exp(-pi i y^2/2 + 2 pi i u y) over the line Im w = 2 pi/3 up to
    Re w = 1/tau and then vertically upwards, by quadrature, against prefactor times M_c
 4. the descent condition (L1) on that contour, on a grid: H - H(w*) + 0.0875 min(|w - w*|^2, |w - w*|) <= 0 for tau = 0.01, 0.1, 0.3, 0.5
 5. Theorem 122: M_c / (kappa exp(-i pi c/3) exp(i Cl_2/t)) - 1 for arg x = 3, 5, 10, 20, 26 degrees and |t| = 0.08, 0.04, 0.02;
    next to it the same quotient for A_c alone, and |B_c O~| / |A_c E~|
 6. Lemma P99 (iii) and the lower bound: m_n B_(n+1) + m_(n+1) B_n = 2 E~_0, and max(|B_n|, |B_(n+1)|) kappa exp(-Cl_2 cos(eps)/|t|)

python3 theorem.py        (about four minutes)
"""
import math
import mpmath as mp
from fractions import Fraction as Fr
from flint import fmpq_series, fmpq, ctx
ok = True
print("1. Lemma P99 (i)")
N = 150; ctx.cap = N
p = fmpq_series([0, 1]); one = fmpq_series([1]); zero = fmpq_series([0])
invq = [one]
for s in range(1, N + 2): invq.append(invq[-1]/(one - p**(2*s)) if 2*s < N else invq[-1])
def omega0(y0, m):
    tot = zero; s = 0
    while s*(s + 1)//2 + s*m < N:
        c = Fr(y0)**s; tot += fmpq(c.numerator, c.denominator)*p**(s*(s + 1)//2 + s*m)*invq[s]; s += 1
    return tot
good = True
for y0, m in ((Fr(1), 0), (Fr(1), 1), (Fr(-5, 7), 0), (Fr(4, 3), 2)):
    lhs = omega0(y0, m)*omega0(-y0, m + 1) + omega0(-y0, m)*omega0(y0, m + 1)
    good = good and all(lhs[i] == (2 if i == 0 else 0) for i in range(N))
print("   at Y = 1, p, -5/7, 4p^2/3:", "holds" if good else "FAILS"); ok = ok and good
mp.mp.dps = 120
Cl = mp.clsin(2, mp.pi/3); kap = mp.sqrt(2)/mp.mpf(3)**mp.mpf('0.25')
def omL(lY, lq):                      # omega(Y; q) from log Y and log q
    tot = mp.mpc(0); inv = mp.mpc(1); s = 0
    while True:
        if s > 0: inv = inv/(1 - mp.exp(lq*s))
        e = lq*s*s/4 + lY*s
        tot += mp.exp(e)*inv
        if s > 30 and mp.re(e) < -330: break
        s += 1
    return tot
def setup(eps_deg, absT):
    eps = mp.radians(eps_deg); x = absT/(2*mp.pi)*mp.exp(1j*eps); t = -2j*mp.pi*x
    return x, t, -t, -4*mp.pi**2/t       # x, t, log Q, log Q~
def blocks(lQ, lQt, c):
    lY = 1j*mp.pi/2 + lQ*(c + mp.mpf(1)/4); lYt = -1j*mp.pi/2 + 2j*mp.pi*c + lQt/4
    A = omL(lY, lQ); B = omL(lY + 1j*mp.pi, lQ)
    wp = omL(lYt, lQt); wm = omL(lYt + 1j*mp.pi, lQt)
    return A, B, (wp + wm)/2, (wp - wm)/2
def qpoch(lq):
    r = mp.mpc(1); k = 1
    while True:
        f = mp.exp(lq*k); r *= (1 - f)
        if abs(f) < mp.mpf(10)**(-130): break
        k += 1
    return r
print("2. the prefactor")
for eps_deg, absT, c in ((20, 0.3, mp.mpf(1)/2), (7, 0.2, mp.mpf(0)), (40, 0.5, mp.mpf('0.3'))):
    x, t, lQ, lQt = setup(eps_deg, absT); b = mp.sqrt(x); cb = 1j*(b + 1/b)/2; u = c*t/(2*mp.pi*b)
    lhs = -1j*b*mp.exp(-1j*mp.pi*cb*cb/2 + 2j*mp.pi*u*cb)*qpoch(lQ)/qpoch(lQt)
    rhs = mp.exp(mp.pi**2/(12*t) + 1j*mp.pi*c - t*(mp.mpf(1)/48 + c/2))
    d = abs(lhs/rhs - 1); ok = ok and d < mp.mpf(10)**(-100)
    print("   arg x = %d deg, |t| = %.1f, c = %.1f: relative difference %s" % (eps_deg, absT, float(c), mp.nstr(d, 3)))
print("3. the integral over the contour of the proof")
mp.mp.dps = 30
def Phi(w, lQ, lQt, x):               # N/D
    n = mp.mpc(1); k = 0
    while True:
        f = mp.exp(lQ*(k + mp.mpf(1)/2) + w); n *= (1 + f)
        if abs(f) < mp.mpf(10)**(-34): break
        k += 1
    d = mp.mpc(1); k = 0
    while True:
        f = mp.exp(lQt*(k + mp.mpf(1)/2) + w/x); d *= (1 + f)
        if abs(f) < mp.mpf(10)**(-34): break
        k += 1
    return n/d
for eps_deg, absT, c in ((20, 0.5, mp.mpf(1)/2), (25, 0.6, mp.mpf(0))):
    x, t, lQ, lQt = setup(eps_deg, absT); b = mp.sqrt(x); tau = mp.tan(mp.radians(eps_deg)); R1 = 1/tau; eta = 2*mp.pi/3
    Ew = lambda w: Phi(w, lQ, lQt, x)*mp.exp(-w*w/(4*t) + c*w)
    I1 = mp.quad(lambda r: Ew(r + 1j*eta), mp.linspace(-14, R1, 12))
    I2 = mp.quad(lambda h: 1j*Ew(R1 + 1j*h), mp.linspace(eta, eta + 14, 10))
    A, B, Et, Ot = blocks(lQ, lQt, c)
    rhs = mp.exp(mp.pi**2/(12*t) + 1j*mp.pi*c - t*(mp.mpf(1)/48 + c/2))*(A*Et + B*Ot)
    d = abs((I1 + I2)/(2*mp.pi*b)/rhs - 1); ok = ok and d < mp.mpf(10)**(-12)
    print("   arg x = %d deg, |t| = %.1f, c = %.1f: |integral/(prefactor M_c) - 1| = %s" % (eps_deg, absT, float(c), mp.nstr(d, 3)))
print("4. (L1) on the contour: the largest value of H - H(w*) + 0.0875 min(|w - w*|^2, |w - w*|)")
mp.mp.dps = 20
ws = 2j*mp.pi/3
def Vh(w): return -w*w/4 - mp.polylog(2, -mp.exp(w))                     # in the strip
def Vv(w): return w*w/4 + mp.pi**2/6 + mp.polylog(2, -mp.exp(-w))         # Re w > 0
for tau in (0.01, 0.1, 0.3, 0.5):
    H = lambda V: -mp.im(V) + tau*mp.re(V)
    Hs = H(Vh(ws)); worst = -mp.inf; R1 = 1/tau
    for i in range(0, 2001):
        r = -40 + (R1 + 40)*i/2000; w = r + ws
        d = abs(w - ws); worst = max(worst, H(Vh(w) if r <= 1 else Vv(w)) - Hs + 0.0875*min(d*d, d) if d > 0 else -mp.inf)
    for i in range(1, 801):
        w = R1 + 1j*(2*mp.pi/3 + 0.05*i); d = abs(w - ws)
        worst = max(worst, H(Vv(w)) - Hs + 0.0875*min(d*d, d))
    ok = ok and worst <= 0
    print("   tau = %.2f: %s" % (tau, mp.nstr(worst, 4)))
print("5. Theorem 122: M_c/prediction - 1 | A_c/prediction - 1 | |B_c O~|/|A_c E~|")
mp.mp.dps = 120
last = {}
for eps_deg in (3, 5, 10, 20, 26):
    for absT in (0.08, 0.04, 0.02):
        for c in (mp.mpf(0), mp.mpf(1)/2):
            x, t, lQ, lQt = setup(eps_deg, absT); A, B, Et, Ot = blocks(lQ, lQt, c)
            pred = kap*mp.exp(-1j*mp.pi*c/3)*mp.exp(1j*Cl/t)
            dM = abs((A*Et + B*Ot)/pred - 1); last[(eps_deg, absT, float(c))] = dM
            print("   arg x = %2d deg  |t| = %.2f  c = %.1f | %.3e | %.3e | %.3e" % (eps_deg, absT, float(c), float(dM), float(abs(A/pred - 1)), float(abs(B*Ot/(A*Et)))), flush=True)
for eps_deg in (3, 5, 10, 20, 26):
    for c in (0.0, 0.5):
        ok = ok and last[(eps_deg, 0.02, c)] < 0.004 and last[(eps_deg, 0.02, c)] < 0.6*last[(eps_deg, 0.04, c)] < 0.36*last[(eps_deg, 0.08, c)]
print("6. Lemma P99 (iii) and the lower bound")
for eps_deg, absT in ((3, 0.04), (10, 0.04), (26, 0.02)):
    x, t, lQ, lQt = setup(eps_deg, absT)
    for n in (-1, 0):
        res = [blocks(lQ, lQt, mp.mpf(n + 1 + j)/2) for j in (0, 1)]
        m = [r[0]*r[2] + r[1]*r[3] for r in res]; Bn = [r[1] for r in res]; E0 = res[0][2]
        d = abs((m[0]*Bn[1] + m[1]*Bn[0])/(2*E0) - 1); ok = ok and d < mp.mpf(10)**(-60)
        low = max(abs(Bn[0]), abs(Bn[1]))*kap*mp.exp(-Cl*mp.cos(mp.radians(eps_deg))/absT)
        ok = ok and low > 0.99
        print("   arg x = %2d deg, |t| = %.2f, n = %2d: |(m_n B_(n+1) + m_(n+1) B_n)/(2 E~_0) - 1| = %s;  max(|B_n|, |B_(n+1)|) kappa exp(-Cl_2 cos(eps)/|t|) = %s" % (eps_deg, absT, n, mp.nstr(d, 3), mp.nstr(low, 8)))
print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
