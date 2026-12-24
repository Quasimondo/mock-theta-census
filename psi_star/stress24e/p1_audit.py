"""Round 24e, Priority 1: the constants changed by the audits v123, v124, v126, v127 (in the proofs of Theorems 122-124 of
v118, v120, v121), recomputed; the uncorrected values tested in the direction in which they were used; and Theorem 124 on
its ray, from the double sum. Own code (mpmath)."""
import mpmath as mp

mp.mp.dps = 40
pr = lambda s: print(s, flush=True)
pr("== 24e.1 the audited constants ==")
# --- v123
g = lambda r: mp.atan(mp.sqrt(3) * mp.tanh(r / 2))
g1 = g(1)
pr("-- v123 (Theorem 122 Step 5; Theorem 123 Steps 5, 6; Lemma P102 (ii)) --")
pr("  g(1) = arctan(sqrt3 tanh 1/2) = %s: lower bound 0.6749 holds: %s; the first version's 0.6750 is above it: %s" % (mp.nstr(g1, 10), g1 > mp.mpf("0.6749"), g1 < mp.mpf("0.6750")))
I1 = mp.quad(g, [0, 1])
best = min(mp.quad(g, [0, r]) / min(r * r, r) for r in [mp.mpf(k) / 100 for k in range(1, 1201)])
pr("  inf over 0 < r <= 12 of int_0^r g / min(r^2, r) = %s (the statement needs 0.3374; the first version's 0.3375 is also true: the slip was in the derivation)" % mp.nstr(best, 8))
pr("  int_0^1 g = %s (text 0.3789)" % mp.nstr(I1, 6))
c5 = 3 * mp.log(2) / (16 * mp.pi)
pr("  3 ln2/(16 pi) = %s: 0.0413 is a lower bound: %s; 0.0414 (first version) is not: %s" % (mp.nstr(c5, 8), c5 > mp.mpf("0.0413"), c5 < mp.mpf("0.0414")))
cl = lambda th: mp.clsin(2, th)
worst = max(cl(th) - cl(mp.pi / 3) + mp.mpf("0.0414") * (th - mp.pi / 3) ** 2 for th in [mp.mpf(k) * 5 * mp.pi / 3 / 2000 for k in range(2001)])
pr("  max over [0, 5pi/3] of Cl2(th) - Cl2(pi/3) + 0.0414 (th - pi/3)^2 = %s (<= 0: the inequality is true with 0.0414 as well)" % mp.nstr(worst, 6))
pr("  0.2237^2/(4*0.3374) = %s <= 0.0371: %s;  (1 - e^-pi)^-1 = %s" % (mp.nstr(mp.mpf("0.2237") ** 2 / (4 * mp.mpf("0.3374")), 8), mp.mpf("0.2237") ** 2 / (4 * mp.mpf("0.3374")) <= mp.mpf("0.0371"), mp.nstr(1 / (1 - mp.exp(-mp.pi)), 8)))
pr("  derived constants: 0.3374 - 1/8 = %s >= 0.2124; 0.6749 - 0.3375 ... the linear constant 0.6749 - 1/4 - 0.3375 = %s (text 0.0874 from -0.6749 r + 0.3375 + r/4 <= -0.0874 r for r >= 1)" % (
    mp.nstr(mp.mpf("0.3374") - mp.mpf(1) / 8, 6), mp.nstr(mp.mpf("0.6749") - mp.mpf("0.25") - mp.mpf("0.3375"), 6)))
# --- v124
pr("-- v124 (Lemma P90 (ii) of v110; Lemma Phi; Theorem 6 of v19; Proposition 1 (iv) of v15) --")
A = lambda be, t: (1 - mp.cos(2 * be) * mp.cos(2 * t)) / (2 * mp.sin(2 * be))
be = mp.pi / 3
pr("  A(pi/3, pi/3) = %s against (1/2) tan(pi/3) = %s: the old bound fails; (1/2) min(tan, sin 2beta) = %s holds" % (mp.nstr(A(be, be), 6), mp.nstr(mp.tan(be) / 2, 6), mp.nstr(min(mp.tan(be), mp.sin(2 * be)) / 2, 6)))
mn = min(A(b_, t_) - min(mp.tan(b_), mp.sin(2 * b_)) / 2 for b_ in [mp.mpf(k) / 100 * mp.pi / 2 for k in range(1, 100)] for t_ in [b_ * (2 * j / 40 - 1) for j in range(41)])
pr("  min over 0 < beta < pi/2, |t| <= beta of A - (1/2) min(tan beta, sin 2beta) = %s (>= 0)" % mp.nstr(mn, 6))
lam70 = -mp.log(1 - mp.exp(-(mp.pi / 2) / mp.tan(mp.radians(70))))
pr("  -lambda_70 = %s < 0.832 (first version 0.831, not an upper bound: %s); (pi/2) cos50 - 0.832 sin50 = %s > 0.372; (pi/2) cos60 - ln2 sin60 = %s >= 0.185" % (
    mp.nstr(lam70, 9), lam70 > mp.mpf("0.831"), mp.nstr(mp.pi / 2 * mp.cos(mp.radians(50)) - mp.mpf("0.832") * mp.sin(mp.radians(50)), 6),
    mp.nstr(mp.pi / 2 * mp.cos(mp.radians(60)) - mp.log(2) * mp.sin(mp.radians(60)), 6)))
fr = sum(mp.mpf(1) / (6 * k + 1) ** 2 + mp.mpf(1) / (6 * k + 2) ** 2 - mp.mpf(1) / (6 * k + 4) ** 2 - mp.mpf(1) / (6 * k + 5) ** 2 for k in range(4))
from fractions import Fraction
frx = sum(Fraction(1, (6 * k + 1) ** 2) + Fraction(1, (6 * k + 2) ** 2) - Fraction(1, (6 * k + 4) ** 2) - Fraction(1, (6 * k + 5) ** 2) for k in range(4))
pr("  four brackets of Cl2(pi/3)/(sqrt3/2): exactly %s/%s = %s > 1.1702: %s; 0.866*1.1702 - 0.8225 = %s > 0.19" % (
    frx.numerator, frx.denominator, mp.nstr(fr, 10), frx > Fraction(11702, 10000), mp.nstr(mp.mpf("0.866") * mp.mpf("1.1702") - mp.mpf("0.8225"), 6)))
pr("  text's fraction 414173156523019011/353923048141062400: equal to mine: %s" % (frx == Fraction(414173156523019011, 353923048141062400)))
# --- v126, v127, v121
pr("-- v126, v127, v121 (Theorem 124, Steps 3 and 5; Corollary 14) --")
s = 1 / mp.sqrt(5)
lam0 = (3 - mp.sqrt(5)) / 4
form = lambda th, l: mp.cos(th) ** 2 - mp.cos(th) * mp.sin(th) + mp.sin(th) ** 2 / 2 - l
m_ex = min(form(mp.mpf(k) * 2 * mp.pi / 20000, lam0) for k in range(20000))
m_191 = min(form(mp.mpf(k) * 2 * mp.pi / 20000, mp.mpf("0.191")) for k in range(20000))
pr("  lambda0 = (3 - sqrt5)/4 = %s; min of the form minus lambda0 on the circle %s (>= 0); with 0.191 (rounded up): %s (< 0: not a lower bound)" % (
    mp.nstr(lam0, 10), mp.nstr(m_ex, 3), mp.nstr(m_191, 3)))
gam = lam0 * s / 2
E = mp.pi ** 2 / (3 * s) - gam * mp.mpf("12.5") ** 2
pr("  gamma = lambda0 s/2 = %s; E = pi^2/(3s) - gamma 12.5^2 = %s < 0.684: %s" % (mp.nstr(gam, 8), mp.nstr(E, 9), E < mp.mpf("0.684")))
Ts = mp.exp(-6 * s) / (1 - mp.exp(-6 * s)); T = Ts / s
e1 = -18 * s + 2 * Ts; e2 = -18 * s + mp.pi ** 2 / 4 * s + 2 * Ts
e1o = -18 * s + 2 * T; e2o = -18 * s + mp.pi ** 2 / 4 * s + 2 * T
pr("  T* = %s, T = %s, Li2(e^{-6s}) = %s; exponents with T*: %s, %s (< -7.90, -6.79); with T: %s, %s (v122 printed -6.62 as a bound: %s; -6.61 holds)" % (
    mp.nstr(Ts, 7), mp.nstr(T, 7), mp.nstr(mp.polylog(2, mp.exp(-6 * s)), 7), mp.nstr(e1, 7), mp.nstr(e2, 7), mp.nstr(e1o, 7), mp.nstr(e2o, 7), e2o < mp.mpf("-6.62")))
Cl2 = mp.clsin(2, mp.pi / 3)
pr("  Cl2 cos(eps1) = %s > 0.9077; (pi^2/6) s = %s < 0.7357; (11 pi^2/60) s = %s < 0.8093; (pi^2/12) s = %s < 0.3679; (2 pi^2/3) s = %s > 2.942" % (
    mp.nstr(Cl2 * 2 * s, 8), mp.nstr(mp.pi ** 2 / 6 * s, 8), mp.nstr(11 * mp.pi ** 2 / 60 * s, 8), mp.nstr(mp.pi ** 2 / 12 * s, 8), mp.nstr(2 * mp.pi ** 2 / 3 * s, 8)))
pr("  Step 5 of Theorem 124: 0.27 + (pi^2/12) s = %s < 0.64 (alpha+ H(1), beta- H(-1/p)); 1.6 - (2 pi^2/3) s = %s < 0 (beta+ H(1/p)); 0.64 < 0.9077" % (
    mp.nstr(mp.mpf("0.27") + mp.pi ** 2 / 12 * s, 6), mp.nstr(mp.mpf("1.6") - 2 * mp.pi ** 2 / 3 * s, 6)))

# --- Theorem 124 numerically, from the double sum
pr("-- Theorem 124 on the ray arg x = arctan(1/2): G(eps) = sum_{r,s} eps^r c_r w_s p^{-rs} at p = -p0 against A_eps exp(-i Cl2/t) --")
kap = mp.sqrt(2) * mp.mpf(3) ** (-0.25)
e6 = mp.expjpi(-mp.mpf(1) / 6)
Aeps = {1: kap / 2 * (1 / (1 - e6 / 2) - 1j / (1 + e6 / 2)), -1: kap / 2 * (1 / (1 + e6 / 2) - 1j / (1 - e6 / 2))}
pr("  A+ = %s (text 0.85685 - 0.71368i), A- = %s (text 0.01404 - 0.72989i)" % (mp.nstr(Aeps[1], 6), mp.nstr(Aeps[-1], 6)))
eps1 = mp.atan(mp.mpf(1) / 2)
for at in ("0.2", "0.1", "0.05"):
    mp.mp.dps = 60
    rho = mp.mpf(at)
    t = rho * (mp.sin(eps1) - 1j * mp.cos(eps1))         # t = |t| (sin eps - i cos eps)
    p = -mp.exp(-t / 2)
    R = int(14 / float(rho)) + 20
    c = [mp.mpc(1)]
    for r in range(1, R):
        c.append(c[-1] * p ** (2 * r) / (1 - p ** (2 * r + 1)))      # c_r = p^{r^2+r}/(p^3; p^2)_r
    w = [mp.mpc(1)]
    for s_ in range(1, 3 * R):
        w.append(w[-1] * p ** s_ / (1 - p ** (2 * s_)))               # w_s = p^{s(s+1)/2}/(p^2; p^2)_s
    out = []
    for ep in (1, -1):
        tot = mp.mpc(0)
        for r in range(R):
            pr_ = p ** (-r)
            ps = mp.mpc(1); sub = mp.mpc(0)
            for s_ in range(3 * R):
                term = w[s_] * ps
                sub += term
                ps *= pr_
                if s_ > 5 and abs(term) < mp.mpf(10) ** (-45) * (1 + abs(sub)):
                    break
            tot += ep ** r * c[r] * sub
        main = Aeps[ep] * mp.exp(-1j * Cl2 / t)
        out.append(abs(tot / main - 1))
    pr("  |t| = %s: |G(+1)/main - 1| = %.4f, |G(-1)/main - 1| = %.4f (text 0.0894/0.0442/0.0217 and 0.1388/0.0678/0.0330 at |t| = 0.2/0.1/0.05)" % (at, float(out[0]), float(out[1])))
