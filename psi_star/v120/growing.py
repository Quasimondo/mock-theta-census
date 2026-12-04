"""Addendum v120: Theorem 123, the growing block (mpmath).

   x in the upper half-plane, eps = arg x, tau = tan eps, t = -2 pi i x, Q = exp(-t), Q~ = exp(-4 pi^2/t), b = sqrt(x).
   A_c = omega(i Q^(c+1/4); Q), B_c = omega(-i Q^(c+1/4); Q);  E~, O~ even and odd part of omega(.; Q~).
   M_c = A_c E~(Y0) + B_c O~(Y0), Y0 = -i e(c) Q~^(1/4)   (Theorem 122);   N_c = B_c E~(Y1) + A_c O~(Y1), Y1 = -i e(c) Q~^(3/4)   (Theorem 123).
   E_0(v) = Phi_b(v) exp(-v^2/(4t)) exp(c v);  xi(v)^2 = exp(-2 pi i (v + i pi)/t);  chi = 1/(1 + xi^2);  V(v) = -v^2/4 - Li_2(-e^v).
 1., 2. Theorem 120 at k = -1 in the form of the proof: (2 pi b)^(-1) e(c) exp(-pi^2/t) (T1 + T2 + T3) = prefactor_(-1) N_c,
    prefactor_(-1) = -i exp(i pi c - 11 pi^2/(12 t) - t (1/48 + c/2)), with the three pieces, by quadrature:
    T1 = integral of E_0 over Im v = 2 pi/3 from the left to 2 pi i/3 and then down the imaginary axis to -i pi;
    T2 = - integral of E_0 xi^2/(1 + xi^2) over the left half of the line Im v = -pi;
    T3 = integral of E_0/(1 + xi^2) over the right half of that line up to Re v = 1/tau and then vertically upwards.
    Printed also: |T2/T1|, |T3/T1|, and T1 against its saddle-point value -2 pi i kappa b exp(-2 pi i c/3) exp((pi^2/12 - i Cl_2)/t)
 3. the inequalities of the proof on grids: on the axis Cl_2(pi + eta) - Cl_2(pi/3) + 0.0414 (eta + 2 pi/3)^2 <= 0;
    on the lower edge the exponents of T2 and T3 against cos(eps) (tau pi^2/12 - 4.46 |s|)
 4. Theorem 123: N_c/(kappa exp(i pi c/3) exp(-i Cl_2/t)) - 1, and the same for B_c alone, at five angles and three radii
 5. Corollary 13: A_c against kappa e^(-i pi c/3) e^(i Cl_2/t) + i kappa e^(7 pi i c/3) Q~^(1/2) e^(-i Cl_2/t), at 3, 5, 10 degrees

python3 growing.py        (about eight minutes)
"""
import math
import mpmath as mp
ok = True
def setup(eps_deg, absT):
    eps = mp.radians(eps_deg); x = absT/(2*mp.pi)*mp.exp(1j*eps); t = -2j*mp.pi*x
    return x, t, -t, -4*mp.pi**2/t
def omL(lY, lq):
    tot = mp.mpc(0); inv = mp.mpc(1); s = 0
    while True:
        if s > 0: inv = inv/(1 - mp.exp(lq*s))
        e = lq*s*s/4 + lY*s
        tot += mp.exp(e)*inv
        if s > 30 and mp.re(e) < -330: break
        s += 1
    return tot
def AB(lQ, c):
    lY = 1j*mp.pi/2 + lQ*(c + mp.mpf(1)/4)
    return omL(lY, lQ), omL(lY + 1j*mp.pi, lQ)
def dual(lQt, c, pw):               # E~, O~ at -i e(c) Q~^pw
    lYt = -1j*mp.pi/2 + 2j*mp.pi*c + lQt*pw
    wp = omL(lYt, lQt); wm = omL(lYt + 1j*mp.pi, lQt)
    return (wp + wm)/2, (wp - wm)/2
def MN(lQ, lQt, c):
    A, B = AB(lQ, c); E0, O0 = dual(lQt, c, mp.mpf(1)/4); E1, O1 = dual(lQt, c, mp.mpf(3)/4)
    return A, B, A*E0 + B*O0, B*E1 + A*O1, O0
def Phi(v, lQ, lQt, x):
    n = mp.mpc(1); k = 0
    while True:
        f = mp.exp(lQ*(k + mp.mpf(1)/2) + v); n *= (1 + f)
        if abs(f) < mp.mpf(10)**(-34): break
        k += 1
    d = mp.mpc(1); k = 0
    while True:
        f = mp.exp(lQt*(k + mp.mpf(1)/2) + v/x); d *= (1 + f)
        if abs(f) < mp.mpf(10)**(-34): break
        k += 1
    return n/d
Cl = None
print("1., 2. the integral and its three pieces")
mp.mp.dps = 30
Cl = mp.clsin(2, mp.pi/3); kap = mp.sqrt(2)/mp.mpf(3)**mp.mpf('0.25')
for eps_deg, absT, c in ((20, 0.5, mp.mpf(1)/2), (25, 0.6, mp.mpf(0)), (15, 0.3, mp.mpf(1)/2)):
    x, t, lQ, lQt = setup(eps_deg, absT); b = mp.sqrt(x); tau = mp.tan(mp.radians(eps_deg)); R1 = 1/tau
    E0 = lambda v: Phi(v, lQ, lQt, x)*mp.exp(-v*v/(4*t) + c*v)
    xi2 = lambda v: mp.exp(-2j*mp.pi*(v + 1j*mp.pi)/t)
    chi = lambda v: 1/(1 + xi2(v))
    low = lambda s: s - 1j*mp.pi
    T2 = -mp.quad(lambda s: E0(low(s))*xi2(low(s))/(1 + xi2(low(s))), mp.linspace(-12, 0, 40))
    T3 = mp.quad(lambda s: E0(low(s))*chi(low(s)), mp.linspace(0, R1, 30)) + mp.quad(lambda h: 1j*E0(R1 + 1j*h)*chi(R1 + 1j*h), mp.linspace(-mp.pi, 12, 20))
    T1 = mp.quad(lambda r: E0(r + 2j*mp.pi/3), mp.linspace(-14, 0, 12)) + mp.quad(lambda h: 1j*E0(1j*h), [2*mp.pi/3, 0, -2*mp.pi/3, -mp.pi])
    total = T1 + T2 + T3
    A, B, M, Nn, O0 = MN(lQ, lQt, c)
    lhs = total/(2*mp.pi*b)*mp.exp(2j*mp.pi*c - mp.pi**2/t)
    rhs = -1j*mp.exp(1j*mp.pi*c - 11*mp.pi**2/(12*t) - t*(mp.mpf(1)/48 + c/2))*Nn
    d1 = abs(lhs/rhs - 1)
    sad = -2j*mp.pi*kap*b*mp.exp(-2j*mp.pi*c/3)*mp.exp((mp.pi**2/12 - 1j*Cl)/t)
    ok = ok and d1 < mp.mpf(10)**(-10)
    print("   arg x = %d deg, |t| = %.1f, c = %.1f: |(T1+T2+T3)/(2 pi b) e(c) exp(-pi^2/t) / (prefactor N_c) - 1| = %s; |T2/T1| = %s, |T3/T1| = %s; |T1/saddle - 1| = %s" % (
        eps_deg, absT, float(c), mp.nstr(d1, 3), mp.nstr(abs(T2/T1), 3), mp.nstr(abs(T3/T1), 3), mp.nstr(abs(T1/sad - 1), 3)), flush=True)
print("3. the inequalities on grids")
mp.mp.dps = 20
worst = max(mp.clsin(2, mp.pi + eta) - Cl + 0.0414*(eta + 2*mp.pi/3)**2 for eta in [(-mp.pi + (5*mp.pi/3)*i/4000) for i in range(4001)])
print("   axis: largest value of Cl_2(pi + eta) - Cl_2(pi/3) + 0.0414 (eta + 2 pi/3)^2 on [-pi, 2 pi/3]: %s" % mp.nstr(worst, 4)); ok = ok and worst <= mp.mpf(10)**(-15)
for tau in (0.01, 0.1, 0.3, 0.5):
    w2 = -mp.inf; w3 = -mp.inf
    for i in range(0, 3001):
        s = mp.mpf(i)/100                                   # left: v = -i pi - s
        hl = mp.pi*s/2 + tau*(mp.pi**2/4 - s*s/4 - mp.polylog(2, mp.exp(-s))) - 2*mp.pi*s
        w2 = max(w2, hl - (1.81*tau - 1.5*mp.pi*s))
    R1 = 1/tau
    for i in range(0, 2001):
        s = R1*i/2000                                       # right: v = -i pi + s
        hr = mp.pi*s/2 + tau*(s*s/4 - mp.pi**2/12 + mp.polylog(2, mp.exp(-s))) - 2*mp.pi*s
        w3 = max(w3, hr - (tau*mp.pi**2/12 - 4.46*s))
    ok = ok and w2 <= 0 and w3 <= mp.mpf(10)**(-15)
    print("   tau = %.2f: left edge, exponent - (1.81 tau - (3 pi/2) s): %s;  right edge, exponent - (tau pi^2/12 - 4.46 s): %s" % (tau, mp.nstr(w2, 4), mp.nstr(w3, 4)))
print("4. Theorem 123: N_c/prediction - 1 | B_c/prediction - 1")
mp.mp.dps = 120
last = {}
for eps_deg in (3, 5, 10, 20, 26):
    for absT in (0.08, 0.04, 0.02):
        for c in (mp.mpf(0), mp.mpf(1)/2):
            x, t, lQ, lQt = setup(eps_deg, absT); A, B, M, Nn, O0 = MN(lQ, lQt, c)
            pred = kap*mp.exp(1j*mp.pi*c/3)*mp.exp(-1j*Cl/t)
            last[(eps_deg, absT, float(c))] = abs(Nn/pred - 1)
            print("   arg x = %2d deg  |t| = %.2f  c = %.1f | %.3e | %.3e" % (eps_deg, absT, float(c), float(abs(Nn/pred - 1)), float(abs(B/pred - 1))), flush=True)
for eps_deg in (3, 5, 10, 20, 26):
    for c in (0.0, 0.5):
        ok = ok and last[(eps_deg, 0.02, c)] < 0.004 and last[(eps_deg, 0.02, c)] < 0.6*last[(eps_deg, 0.04, c)] < 0.36*last[(eps_deg, 0.08, c)]
print("5. Corollary 13: A_c against the two-term formula")
for eps_deg in (3, 5, 10):
    for absT in (0.04, 0.02):
        c = mp.mpf(1)/2
        x, t, lQ, lQt = setup(eps_deg, absT); A, B, M, Nn, O0 = MN(lQ, lQt, c)
        two = kap*mp.exp(-1j*mp.pi*c/3)*mp.exp(1j*Cl/t) + 1j*kap*mp.exp(7j*mp.pi*c/3)*mp.exp(lQt/2)*mp.exp(-1j*Cl/t)
        d = abs(A/two - 1); ok = ok and d < 0.01
        print("   arg x = %2d deg  |t| = %.2f  c = 0.5: |A_c/(two terms) - 1| = %.3e" % (eps_deg, absT, float(d)))
print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
