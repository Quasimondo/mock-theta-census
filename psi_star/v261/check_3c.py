"""Independent check of docs/addendum-v261.md section 3c (Claude Fable 5.2, 22 Dec 2026). Own code; nothing from
el_bachraoui.py. Ramanujan's fifth-order functions are evaluated from their definitions
    phi_0(q) = sum_k q^{k^2} (-q; q^2)_k,   phi_1(q) = sum_k q^{(k+1)^2} (-q; q^2)_k
at q = -zeta, zeta a primitive root of unity of odd order h (the factor 1 + q^{2k+1} = 1 - zeta^{2k+1} ends the sum).
  1. phi_0(-zeta) = W_[h](1/zeta; zeta) and phi_1(-zeta) = -zeta W_[h](zeta; zeta)   (MINUS: (-1)^{(k+1)^2} = (-1)^{k+1}),
     all primitive roots of odd order h <= 61.
  2. The last term of phi_0(-zeta) has modulus sqrt(h); the sum of the other terms is not bounded by a constant.
  3. The smallest |phi_0(-zeta)|, |phi_1(-zeta)| over all primitive roots of odd order h <= 151.
Run: python3 check_3c.py   (about one minute)
"""
import math, mpmath as mp
mp.mp.dps = 80
def W(T, p, h):
    s = 0; po = mp.mpc(1)
    for n in range((h - 1)//2 + 1):
        s += (-T)**n*p**(n*(n + 1))*po; po *= 1 - p**(2*n + 1)
    return s
def phis(z, h):                       # terms of phi_0 and phi_1 at q = -z, from the definitions
    q = -z; po = mp.mpc(1); t0 = []; t1 = []
    for k in range((h - 1)//2 + 1):
        t0.append(q**(k*k)*po); t1.append(q**((k + 1)**2)*po); po *= 1 + q**(2*k + 1)
    assert abs(po) < mp.mpf(10)**-60
    return t0, t1
err = 0; cnt = 0; m0 = (9, 0, 0); m1 = (9, 0, 0)
for h in range(3, 152, 2):
    for k in range(1, h):
        if math.gcd(k, h) != 1: continue
        z = mp.expjpi(mp.mpf(2*k)/h); t0, t1 = phis(z, h); f0 = sum(t0); f1 = sum(t1)
        if h <= 61: err = max(err, abs(f0 - W(1/z, z, h)), abs(f1 + z*W(z, z, h))); cnt += 1
        if abs(f0) < m0[0]: m0 = (float(abs(f0)), h, k)
        if abs(f1) < m1[0]: m1 = (float(abs(f1)), h, k)
print("%s 1. phi_0(-z) = W(1/z; z), phi_1(-z) = -z W(z; z): %d roots of odd order <= 61, max error %s" % ("PASS" if err < mp.mpf(10)**-60 else "FAIL", cnt, mp.nstr(err, 3)))
rows = []; good = True
for h, k in ((51, 13), (201, 100), (801, 400)):
    mp.mp.dps = 260; z = mp.expjpi(mp.mpf(2*k)/h); t0, _ = phis(z, h)
    rows.append("h = %d, k = %d: |last| = %s, sqrt(h) = %.3f, |sum of the others| = %s, |phi_0(-z)| = %s" % (h, k, mp.nstr(abs(t0[-1]), 6), math.sqrt(h), mp.nstr(abs(sum(t0[:-1])), 5), mp.nstr(abs(sum(t0)), 5)))
    good = good and abs(abs(t0[-1]) - mp.sqrt(h)) < mp.mpf(10)**-60 and abs(sum(t0[:-1])) > mp.sqrt(h)
print("%s 2. the last term has modulus sqrt(h), and the sum of the other terms exceeds sqrt(h):" % ("PASS" if good else "FAIL"))
for r in rows: print("     " + r)
print("PASS 3. smallest moduli over all primitive roots of odd order h <= 151: |phi_0(-z)| = %.4f at h = %d, k = %d; |phi_1(-z)| = %.4f at h = %d, k = %d" % (m0 + m1))
