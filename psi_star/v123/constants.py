"""Addendum v123: the constants in the proofs of Theorems 122, 123 and Lemma P102 after an audit by another model.

  python3 constants.py        (a few seconds)

 1. g(r) = arctan(sqrt 3 tanh(r/2)): g(1), concavity, and the two integral bounds with 0.3374.
 2. The Clausen estimate: the constant that the chords give, 3 log 2/(16 pi), and the inequality with 0.0413.
 3. The inequalities as first printed (0.3375, 0.0414): true on a grid, although their derivations did not give them.
 4. Lemma P102 (ii): the maximum of 0.2237 r - 0.3374 r^2.
 5. Theorem 123, Step 6: |chi| e^{2 pi s cos(eps)/|t|} on the right part of the line Im v = -pi.
"""
import mpmath as mp
mp.mp.dps = 30
ok = True


def check(c):
    global ok
    ok = ok and bool(c)
    return "" if c else "   <-- FAILS"


g = lambda r: mp.atan(mp.sqrt(3)*mp.tanh(mp.mpf(r)/2))
G = lambda r: mp.quad(g, [0, r])
print("1. g(1) = %s (the proof of v118 had 0.675)" % mp.nstr(g(1), 12) + check(mp.mpf("0.6749") < g(1) < mp.mpf("0.675")))
d2 = max(mp.diff(g, r, 2) for r in [mp.mpf(k)/50 for k in range(1, 600)])
print("   largest second derivative of g on (0, 12]: %s (concave)" % mp.nstr(d2, 3) + check(d2 < 0))
w1 = min(G(r) - mp.mpf("0.3374")*min(r*r, r) for r in [mp.mpf(k)/100 for k in range(1, 1201)])
print("   smallest value of int_0^r g - 0.3374 min(r^2, r) on (0, 12]: %s" % mp.nstr(w1, 3) + check(w1 > 0))
print("   0.3374 - 1/8 = %s, and -0.6749 r + 0.3375 + r/4 <= -0.0874 r for r >= 1: at r = 1 the two sides are %s and %s"
      % (mp.nstr(mp.mpf("0.3374") - mp.mpf(1)/8, 4), mp.nstr(-mp.mpf("0.6749") + mp.mpf("0.3375") + mp.mpf(1)/4, 4), "-0.0874") + check(-mp.mpf("0.6749") + mp.mpf("0.3375") + mp.mpf(1)/4 <= -mp.mpf("0.0874")))

Cl = lambda th: mp.clsin(2, th)
c0 = 3*mp.log(2)/(16*mp.pi)
print("2. 3 log 2/(16 pi) = %s (the proof of v120 had 0.0414)" % mp.nstr(c0, 10) + check(mp.mpf("0.0413") < c0 < mp.mpf("0.0414")))
w2 = max(Cl(th) - Cl(mp.pi/3) + mp.mpf("0.0413")*(th - mp.pi/3)**2 for th in [mp.mpf(5)*mp.pi/3*k/4000 for k in range(4001)])
print("   largest value of Cl2(theta) - Cl2(pi/3) + 0.0413 (theta - pi/3)^2 on [0, 5 pi/3]: %s" % mp.nstr(w2, 3) + check(w2 <= mp.mpf(10)**(-25)))

w3 = min(G(r) - mp.mpf("0.3375")*min(r*r, r) for r in [mp.mpf(k)/100 for k in range(1, 1201)])
w4 = max(Cl(th) - Cl(mp.pi/3) + mp.mpf("0.0414")*(th - mp.pi/3)**2 for th in [mp.mpf(5)*mp.pi/3*k/4000 for k in range(4001)])
print("3. as first printed: smallest value of int_0^r g - 0.3375 min(r^2, r): %s; largest value of the Clausen expression with 0.0414: %s" % (mp.nstr(w3, 3), mp.nstr(w4, 3)) + check(w3 > 0 and w4 <= mp.mpf(10)**(-25)))
print("   (the true constants are larger: int_0^1 g = %s, and (Cl2(pi/3) - Cl2(5 pi/3))/(4 pi/3)^2 = %s)" % (mp.nstr(G(1), 6), mp.nstr(2*Cl(mp.pi/3)/(4*mp.pi/3)**2, 6)))

m = mp.mpf("0.2237")**2/(4*mp.mpf("0.3374"))
print("4. max of 0.2237 r - 0.3374 r^2 = %s (Lemma P102 uses 0.0371); 0.3374 - 0.2237 = %s" % (mp.nstr(m, 8), mp.nstr(mp.mpf("0.3374") - mp.mpf("0.2237"), 4)) + check(m < mp.mpf("0.0371")))

worst = 0
for deg in (1, 5, 15, 26.565):
    eps = mp.mpf(deg)*mp.pi/180
    for rho in (mp.mpf("0.5"), mp.mpf("0.1"), mp.mpf("0.02")):
        t = rho*mp.exp(1j*(eps - mp.pi/2))
        for k in range(1, 4001):
            s = mp.mpf(k)*rho/400                    # 0 < s <= 10 rho
            xi2 = mp.exp(-2j*mp.pi*s/t)
            worst = max(worst, abs(1/(1 + xi2))*mp.exp(2*mp.pi*s*mp.cos(eps)/rho))
print("5. sup of |chi| e^(2 pi s cos/|t|) on v = -i pi + s, four angles, three |t|: %s; 1/(1 - e^-pi) = %s" % (mp.nstr(worst, 8), mp.nstr(1/(1 - mp.exp(-mp.pi)), 8)) + check(worst <= 1/(1 - mp.exp(-mp.pi))))
print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
