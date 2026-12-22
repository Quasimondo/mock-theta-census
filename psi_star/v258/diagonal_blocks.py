"""The diagonal a = x of v18 Theorem Z and Observation M104 of v258 (Claude Fable 5.2, 22 Dec 2026).

For Im x > 0 the state integrals are products of q-series and p-series (v18 Theorem Z, last line):
  I(a/b) = c e^{-pi i a^2/(2x)} D(a/b),   D(a/b) = H_e(zeta; q) H(-zeta~ p; p^2) + H_o(zeta; q) H(zeta~ p; p^2),
  H(y; Q) = sum_m y^m Q^{m^2/4}/(Q;Q)_m,  zeta = e^{pi i a},  zeta~ = e^{pi i a/x};  a -> a + 1: (zeta, zeta~) -> (-zeta, zeta~/p).
On the diagonal a = x (z = q, a/b = b): zeta = q^{1/2}, zeta~ = -1, so
  D(b)       = H_e(q^{1/2}; q) H(p; p^2) + H_o(q^{1/2}; q) H(-p; p^2),
  D(b + 1/b) = H_e(q^{1/2}; q) H(1; p^2) - H_o(q^{1/2}; q) H(-1; p^2),
  I(b + 1/b)/I(b) = e^{-pi i (2x + 1)/(2x)} D(b + 1/b)/D(b).
This script evaluates the right side at x = 1/X + i eps/X^2 and compares it with phi/omega_X = phi e^{-3 pi i (X-5)/5},
the value that Observation M104 gives at x = 1/X.  No Faddeev function and no quadrature.  The terms of the q-series
are larger than the sums by a factor of about e^{X/(2 pi eps)}; the working precision is raised accordingly.
Result: the relative distance is 0.0187, 0.00938, 0.0047 at eps = 1/100, 1/200, 1/400, the same for X = 3, 5, 7, 9, 11:
it halves with eps.  Run: python3 diagonal_blocks.py   (a few minutes)
"""
import mpmath as mp
mp.mp.dps = 40
PHI = (1 + mp.sqrt(5))/2
def Hser(y, Q, sq):          # sum y^m sq^{m^2} / (Q;Q)_m, sq = Q^{1/4}
    s = mp.mpc(0); poch = mp.mpc(1); Qm = mp.mpc(1); m = 0
    while True:
        t = y**m*sq**(m*m)/poch; s += t
        if m > 20 and abs(sq)**(m*m) < mp.mpf(10)**(-mp.mp.dps - 5) and abs(t) < mp.mpf(10)**(-36): break
        m += 1; Qm *= Q; poch *= 1 - Qm
    return s
def ratio(x):
    q = mp.expjpi(2*x); q4 = mp.expjpi(x/2); z = mp.expjpi(x)
    r = mp.expjpi(-1/(2*x)); p = r*r
    He = (Hser(z, q, q4) + Hser(-z, q, q4))/2; Ho = (Hser(z, q, q4) - Hser(-z, q, q4))/2
    hp = lambda y: Hser(y, p*p, r)
    Db = He*hp(p) + Ho*hp(-p); Dbp = He*hp(1) - Ho*hp(-1)
    return mp.expjpi(-(2*x + 1)/(2*x))*Dbp/Db, Ho/He
for X in (3, 5, 7, 9, 11):
    pred = PHI*mp.expjpi(-mp.mpf(3)*(X - 5)/5)
    out = []
    for eps in (mp.mpf(1)/100, mp.mpf(1)/200, mp.mpf(1)/400):
        mp.mp.dps = int(60 + 1.3*float(X/(2*mp.pi*eps))/2.3)
        R, t = ratio(mp.mpf(1)/X + 1j*eps/X**2)
        out.append("%s (H_o/H_e: %s)" % (mp.nstr(abs(R/pred - 1), 3), mp.nstr(abs(t), 4)))
    print("X = %2d: |ratio/(phi/omega_X) - 1| at eps X^2 = 1/100, 1/200, 1/400: %s" % (X, "; ".join(out)), flush=True)
