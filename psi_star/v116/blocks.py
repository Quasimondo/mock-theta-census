"""Addendum v116: the blocks of the double sums at p = -exp(-t), and where the tetrahedron comes from (mpmath, 400 digits).

   p0 = exp(-t), Q = p0^2 = exp(-T), T = 2t.   W(Y) = sum_s p0^(s(s+1)/2) Y^s/(Q;Q)_s   (omega_0 of v115 at the nome p0).
 1. Lemma P97 (i): at p = -p0,  a_n(p) = (1/2) sum_{sigma=+-1} (1 - sigma i (-1)^n) W(sigma i p0^(n+1)),  n = -3 .. 3, at two complex t
 2. the saddle point: Phi_sigma(l) = -l^2/4 - sigma (i pi/2) l + pi^2/6 - Li_2(e^l) is stationary at l = -sigma i pi/3 with the value sigma i Cl_2(pi/3),
    and Phi'' = -(1 + x)/(2(1 - x)) there
 3. Observation M23 (a):  W(sigma i Q^c) / [2^(1/2) 3^(-1/4) exp(-sigma i pi c/3) exp(sigma i Cl_2/T)]  for t = r exp(-i alpha):
    the quotient tends to 1, with a correction of the order of r

python3 blocks.py        (about three minutes)
"""
import mpmath as mp
mp.mp.dps = 400
Cl = mp.clsin(2, mp.pi/3)
def W(Y0, t):
    lp = -t; tot = mp.mpc(0); inv = mp.mpc(1); lY = mp.log(Y0); s = 0
    while True:
        if s > 0: inv = inv/(1 - mp.exp(2*lp*s))
        e = lp*s*(s + 1)/2 + lY*s
        term = mp.exp(e)*inv; tot += term
        if s > 50 and mp.re(e) < -300 and abs(term) < mp.mpf(10)**(-80)*abs(tot): break
        s += 1
    return tot
def a_direct(n, p):
    tot = mp.mpc(0); inv = mp.mpc(1); s = 0; lp = mp.log(p)
    while True:
        if s > 0: inv = inv/(1 - mp.exp(2*lp*s))
        e = lp*(s*(s + 1)//2 + s*(n + 1))
        term = mp.exp(e)*inv; tot += term
        if s > 50 and mp.re(e) < -300: break
        s += 1
    return tot
ok = True
print("1. Lemma P97 (i): max relative difference over n = -3 .. 3")
for t in (mp.mpc('0.11', '0.05'), mp.mpc('0.03', '-0.07')):
    p0 = mp.exp(-t); d = 0
    for n in range(-3, 4):
        lhs = a_direct(n, -p0)
        rhs = sum((1 - sg*1j*(-1)**n)*W(sg*1j*p0**(n + 1), t) for sg in (1, -1))/2
        d = max(d, abs(lhs - rhs)/abs(lhs))
    print("   t = %s: %s" % (mp.nstr(t, 4), mp.nstr(d, 3))); ok = ok and d < mp.mpf(10)**(-100)
print("2. the saddle point")
for sg in (1, -1):
    l = -sg*1j*mp.pi/3; x = mp.exp(l)
    Phi = -l*l/4 - sg*1j*mp.pi/2*l + mp.pi**2/6 - mp.polylog(2, x)
    d1 = -l/2 - sg*1j*mp.pi/2 + mp.log(1 - x)
    good = abs(d1) < mp.mpf(10)**(-100) and abs(Phi - sg*1j*Cl) < mp.mpf(10)**(-100); ok = ok and good
    print("   sigma = %+d: |Phi'| = %s, Phi - sigma i Cl_2 = %s, amplitude sqrt(2/(1+x)) x^(1/4) = %s, 2^(1/2) 3^(-1/4) = %s" % (
        sg, mp.nstr(abs(d1), 3), mp.nstr(abs(Phi - sg*1j*Cl), 3), mp.nstr(mp.sqrt(2/(1 + x))*x**mp.mpf('0.25'), 12), mp.nstr(mp.sqrt(2)/mp.mpf(3)**mp.mpf('0.25'), 12)))
print("3. Observation M23 (a): the quotient minus 1, for sigma = +1 and -1")
worst = {}
for al in (0.0, 0.6, 1.2, 1.4, -1.2):
    for c in (mp.mpf(-1), mp.mpf(-1)/2, mp.mpf(0), mp.mpf(1)/2, mp.mpf(1)):
        row = []
        for r in ('0.02', '0.01', '0.005'):
            t = mp.mpf(r)*mp.exp(-1j*al); T = 2*t; p0 = mp.exp(-t)
            for sg in (1, -1):
                w = W(sg*1j*mp.exp(-T*c), t)
                pr = mp.sqrt(2)/mp.mpf(3)**mp.mpf('0.25')*mp.exp(-sg*1j*mp.pi*c/3)*mp.exp(sg*1j*Cl/T)
                row.append(abs(w/pr - 1)); worst[r] = max(worst.get(r, 0), row[-1])
        print("   alpha %5.2f  c %5.2f |  r = 0.02: %.2e %.2e   r = 0.01: %.2e %.2e   r = 0.005: %.2e %.2e" % ((al, float(c)) + tuple(float(v) for v in row)), flush=True)
print("   largest |quotient - 1|:", {r: "%.2e" % float(v) for r, v in worst.items()})
ok = ok and worst['0.005'] < 0.02 and worst['0.005'] < 0.6*worst['0.01'] < 0.36*worst['0.02']*1.2
print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
