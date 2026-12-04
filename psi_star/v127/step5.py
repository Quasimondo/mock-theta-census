"""Addendum v127: the tail of Step 5 in the proof of Theorem 124 (v121), after a fourth note by another model.

s = sin(eps_1) = 1/sqrt 5, z = s - 2i/sqrt 5 (|z| = 1).  g_1(b) = (pi^2/6) s - Re[Li_2(e^(-bz))/z],  g_2(a) = -(pi^2/12) s - Re[Li_2(-e^(-az))/z],
J_1(a) = -(s/2) a^2 - g_1(a) + g_1(2a),  J_2(a) = -(s/2) a^2 - g_2(a) + g_1(2a).

 1. The two bounds for |g_i(a) - g_i(infinity)|, a >= 6:  T = e^(-6s)/(s (1 - e^(-6s)))  (the certificate of v122)  and
    T* = e^(-6s)/(1 - e^(-6s))  (from Li_2(x) <= x/(1 - x));  Li_2(e^(-6s)) itself.
 2. The tail exponents -18 s + 2T, -18 s + (pi^2/4) s + 2T and the same with T*; the note's point: the second one with T,
    rounded down to two decimals, is not an upper bound.
 3. Directly: on 6 <= a <= 40 (step 1/100), J_1(a) + (s/2) a^2 <= 2T* and J_2(a) + (s/2) a^2 <= (pi^2/4) s + 2T*,
    and the largest values of J_1, J_2 there.

python3 step5.py      (a few seconds)
"""
from mpmath import mp, mpf, mpc, sqrt, pi, exp, polylog, floor
mp.dps = 30
ok = True
def check(c):
    global ok
    ok = ok and bool(c)
    return "   ok" if c else "   FAILED"
s = 1/sqrt(5); z = mpc(s, -2/sqrt(5))
x = exp(-6*s); T = x/(s*(1 - x)); Ts = x/(1 - x); L2 = polylog(2, x).real
print("1. e^(-6s) = %s;  Li_2(e^(-6s)) = %s <= T* = %s <= T = %s" % (mp.nstr(x, 10), mp.nstr(L2, 10), mp.nstr(Ts, 10), mp.nstr(T, 10)) + check(L2 <= Ts <= T))
t1, t2 = -18*s + 2*T, -18*s + pi**2*s/4 + 2*T
u1, u2 = -18*s + 2*Ts, -18*s + pi**2*s/4 + 2*Ts
print("2. with T:  %s and %s;  with T*: %s and %s" % (mp.nstr(t1, 12), mp.nstr(t2, 12), mp.nstr(u1, 12), mp.nstr(u2, 12)))
print("   upper bounds to two decimals: -7.72, -6.61 (with T) and -7.90, -6.79 (with T*)" + check(t1 < mpf("-7.72") and t2 < mpf("-6.61") and u1 < mpf("-7.90") and u2 < mpf("-6.79")))
down = floor(t2*100)/100
print("   the second exponent with T, rounded down to two decimals, lies below it by %s: not an upper bound" % mp.nstr(t2 - down, 3) + check(down < t2))
def g1(b): return pi**2*s/6 - (polylog(2, exp(-b*z))/z).real
def g2(a): return -pi**2*s/12 - (polylog(2, -exp(-a*z))/z).real
w1 = w2 = m1 = m2 = mpf(-10)
for k in range(600, 4001):
    a = mpf(k)/100
    d1 = -g1(a) + g1(2*a); d2 = -g2(a) + g1(2*a)
    w1 = max(w1, d1); w2 = max(w2, d2)
    m1 = max(m1, -(s/2)*a*a + d1); m2 = max(m2, -(s/2)*a*a + d2)
print("3. on 6 <= a <= 40: max of -g_1(a) + g_1(2a) = %s <= 2T* = %s;  max of -g_2(a) + g_1(2a) = %s <= (pi^2/4) s + 2T* = %s"
      % (mp.nstr(w1, 8), mp.nstr(2*Ts, 8), mp.nstr(w2, 8), mp.nstr(pi**2*s/4 + 2*Ts, 8)) + check(w1 <= 2*Ts and w2 <= pi**2*s/4 + 2*Ts))
print("   max of J_1 = %s, max of J_2 = %s" % (mp.nstr(m1, 8), mp.nstr(m2, 8)) + check(m1 <= u1 and m2 <= u2))
print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
