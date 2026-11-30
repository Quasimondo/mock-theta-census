"""Independent spot check of v49 §2, §4 (Claude Opus, 30 Nov 2026): the term beyond all orders at q = 1.
Own direct summation of O(e^{-w}) = sum q^{m(m+1)/2}/(q^2;q^2)_m at high precision; nothing from roots.py.
The primary series S(w) is taken from v45's formal.py (exact over Q(sqrt5); confirmed independently in round 4, F3),
S^sigma by sqrt5 -> -sqrt5. Test: [O - c0 e^{E/w} S(w) A(P)] / [c0 e^{-31pi^2/(20w)} S^sigma(w)] = -i (arg w > 0), +i (arg w < 0),
E = pi^2/20, c0 = sqrt(2/sqrt5), P = e^{-2pi^2/w}, A(P) = 1 - P - P^2 (v49 §4)."""
import sys, os
from fractions import Fraction as Fr
import mpmath as mp
K = int(sys.argv[1]) if len(sys.argv) > 1 else 22
here = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(here, '..', 'v45', 'formal.py')).read().split('if __name__')[0]
ns = {}; exec(src, ns)
QF = ns['QF']; QF.d = 5
a = ns['coeffs'](Fr(1, 2), Fr(1, 4), QF(Fr(-1, 2), Fr(1, 2)), K)[0]
coef = [(Fr(1), Fr(0))] + [(v.a*2**(k+1), v.b*2**(k+1)) for k, v in enumerate(a)]   # coefficient of w^k: u + v sqrt5
mp.mp.dps = 260
s5 = mp.sqrt(5)
S  = lambda w: mp.fsum((mp.mpf(u.numerator)/u.denominator + mp.mpf(v.numerator)/v.denominator*s5)*w**k for k, (u, v) in enumerate(coef))
Ss = lambda w: mp.fsum((mp.mpf(u.numerator)/u.denominator - mp.mpf(v.numerator)/v.denominator*s5)*w**k for k, (u, v) in enumerate(coef))
def O(q):
    s = mp.mpc(0); t = mp.mpc(1); m = 0; q2 = q*q; big = mp.mpf(0)
    while True:
        s += t; big = max(big, abs(t)); m += 1
        t = t*q**m/(1 - q2**m)
        if m > 50 and abs(t) < mp.mpf(10)**(-250)*big: return s
print(f'S to w^{K} (v45); first coefficients:', [f'{u}+{v}sqrt5' for u, v in coef[:3]])
c0 = mp.sqrt(2/s5); E = mp.pi**2/20
for th in (1.5, -1.5):
    for aw in (mp.mpf(1)/40, mp.mpf(1)/60):
        w = aw*mp.exp(1j*th); P = mp.exp(-2*mp.pi**2/w)
        D = O(mp.exp(-w)) - c0*mp.exp(E/w)*S(w)*(1 - P - P*P)
        k = D/(c0*mp.exp(-31*mp.pi**2/(20*w))*Ss(w))
        rel = abs(mp.exp(-31*mp.pi**2/(20*w) - E/w))
        print(f'arg w = {th:+.2f}, |w| = 1/{int(1/aw)}: k = {mp.nstr(k.real, 12)} {mp.nstr(k.imag, 12):>16}i   (size of the term relative to the primary: {mp.nstr(rel, 3)})')
