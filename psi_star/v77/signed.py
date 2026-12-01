#!/usr/bin/env python3
"""Addendum v77: the sums with the signed weights; the other side of f_1*, f_0* as Laurent coefficients of a theta quotient.

  python3 signed.py [a b] [ORDER]

 a  exact power series with rational coefficients (no library), default order 40:
    hatPsi_i = Psi_i - (m(q) - phi_ev/(4 J1^3)) nu_i from the definitions, i = 0..3, against the formula of Theorem 75
    with the Rogers-Ramanujan sums rho_n; -hatPsi_0/(-q;q) and hatPsi_1/(-q;q) against 2 Psi_1 and 2 Psi_0/Q of v72.
 b  numerics (mpmath, 30 digits): Theorem 74 (m(1,q,-z) = m(q) - J1^3 T(z)^2/(4 psi^2)), the Laurent series of T,
    the constant of Theorem 75 as a mean, the generating function of hatPsi against the theta quotient.
"""
import sys
from fractions import Fraction as Fr

def part_a(N):
    def mul(a, b):
        r = [Fr(0)]*(N + 1)
        for i, ai in enumerate(a):
            if ai:
                for k in range(N + 1 - i):
                    if b[k]: r[i + k] += ai*b[k]
        return r
    def inv(a):
        r = [Fr(0)]*(N + 1); r[0] = 1/Fr(a[0])
        for n in range(1, N + 1): r[n] = -sum(a[k]*r[n - k] for k in range(1, n + 1))/a[0]
        return r
    def add(a, b, c=1): return [x + c*y for x, y in zip(a, b)]
    def mono(e):
        r = [Fr(0)]*(N + 1)
        if 0 <= e <= N: r[e] = Fr(1)
        return r
    IP = {}
    def ip(j):
        if j not in IP:
            c = [Fr(0)]*(N + 1); c[0] = Fr(1)
            for s in range(1, j + 1):
                for e in range(s, N + 1): c[e] += c[e - s]
            IP[j] = c
        return IP[j]
    def qpoch(a, step, sign=-1):
        c = [Fr(0)]*(N + 1); c[0] = Fr(1); e = a
        while e <= N:
            for k in range(N, e - 1, -1): c[k] += sign*c[k - e]
            e += step
        return c
    def nahm(i, sgn, pre):                     # q^pre sum_j sgn^j q^{j^2+ij}/(q;q)_j, pre such that all exponents are >= 0
        r = [Fr(0)]*(N + 1)
        for j in range(0, 400):
            e = j*j + i*j + pre
            if e > N and j > abs(i): break
            if e > N: continue
            assert e >= 0
            p = ip(j)
            for k in range(N + 1 - e): r[e + k] += (sgn**j)*p[k]
        return r
    def psi_lat(i):                            # q^{i(i-1)/2} Psi_i, i >= 0, from the definition (weights alpha)
        r = [Fr(0)]*(N + 1)
        for j in range(0, 400):
            if j*(j + 1)//2 > N: break
            p = ip(j)
            for m in range(0, j + i):
                e = i*(i - 1)//2 + j*j + i*j - m*(m + 1)//2
                if e > N: continue
                assert e >= 0
                s = (-1)**(j + m)
                for k in range(N + 1 - e): r[e + k] += s*p[k]
        return r
    J1 = qpoch(1, 1); mq = qpoch(1, 1, +1)
    psi = [Fr(0)]*(N + 1); n = 0
    while n*(n + 1)//2 <= N: psi[n*(n + 1)//2] = Fr(1); n += 1
    ipsi = inv(psi)
    mm = mono(0)                               # m(q) = [1 + 4 sum_{n>=1} q^{n(n+1)/2}/(1+q^n)]/(4 psi)
    n = 1
    while n*(n + 1)//2 <= N:
        mm = add(mm, mul(mono(n*(n + 1)//2), inv(add(mono(0), mono(n)))), 4); n += 1
    mm = [x/4 for x in mul(mm, ipsi)]
    M2 = 2*N; ph = [0]*(M2 + 1); k = 0         # phi_ev = even part of phi(x)^4 in x = q^{1/2}
    while k*k <= M2: ph[k*k] += 1 if k == 0 else 2; k += 1
    def pm(a, b):
        r = [0]*(M2 + 1)
        for i, ai in enumerate(a):
            if ai:
                for kk in range(M2 + 1 - i):
                    if b[kk]: r[i + kk] += ai*b[kk]
        return r
    p4 = pm(pm(ph, ph), pm(ph, ph))
    phiev = [Fr(p4[2*n]) for n in range(N + 1)]
    ccan = [x/4 for x in mul(phiev, inv(mul(J1, mul(J1, J1))))]      # phi_ev/(4 J1^3)
    ok = True; hat = {}
    for i in range(0, 4):
        nu = nahm(i, -1, i*(i - 1)//2)
        direct = add(psi_lat(i), mul(add(mm, ccan, -1), nu), -1)     # q^{i(i-1)/2} (Psi_i - (m - ccan) nu_i)
        br = [x/2 for x in nahm(i, 1, i*(i - 1)//2)]
        for k in range(1, 400):
            n1 = i - k; n2 = i + k
            lo1 = n1*(n1 - 1)//2 - (n1*n1)//4 if n1 < 0 else n1*(n1 - 1)//2
            if lo1 > N and k + n2*(n2 - 1)//2 > N: break
            t = add(nahm(n1, 1, n1*(n1 - 1)//2), nahm(n2, 1, k + n2*(n2 - 1)//2))
            br = add(br, mul(t, inv(add(mono(0), mono(k)))))
        formula = add(mul(ccan, nu), [x/2 for x in mul(ipsi, br)], -((-1)**i))
        hat[i] = formula
        ok &= (direct == formula)
    print("(a) exact to q^%d:" % N)
    print("    hatPsi_i = Psi_i - (m - phi_ev/(4 J1^3)) nu_i from the definitions = the formula with the Rogers-Ramanujan sums, i = 0..3:", ok)
    im = inv(mq)
    f1 = [-x for x in mul(hat[0], im)]; f0 = mul(hat[1], im)
    k1 = [0, -5, -16, -41, -82, -153, -260, -396, -550, -679, -654, -266, 878, 3488]
    k0 = [1, 6, 21, 64, 150, 326, 655, 1230, 2196, 3778]
    print("    -hatPsi_0/(-q;q) = 2 Psi_1 of v72 (14 coefficients):", f1[:14] == k1, "  hatPsi_1/(-q;q) = 2 Psi_0/Q of v72 (10 coefficients):", f0[:10] == k0)
    print("    all coefficients integers:", all(x.denominator == 1 for x in f1 + f0))
    print("    2 Psi_1   =", [int(x) for x in f1[:20]])
    print("    2 Psi_0/Q =", [int(x) for x in f0[:20]])

def part_b():
    from mpmath import mp, mpf, mpc, qp
    mp.dps = 30
    def j(x, q): return qp(x, q)*qp(q/x, q)*qp(q, q)
    def m1(z, q, x=1): return -z/j(z, q)*sum((-1)**r*q**(r*(r + 1)//2)*z**r/(1 - x*z*q**r) for r in range(-90, 91))   # m(x,q,z) of v64
    print("(b) 30 digits:")
    for q, z in ((mpf('0.3'), mpc('0.6', '0.2')), (mpc('0.1', '0.35'), mpc('-0.4', '0.5')), (mpc('-0.3', '0.2'), mpc('1.7', '-0.4'))):
        J1 = qp(q, q); psi = qp(q*q, q*q)/qp(q, q*q)
        mm = (1 + 4*sum(q**(n*(n + 1)//2)/(1 + q**n) for n in range(1, 90)))/(4*psi)
        T = lambda w: j(w, q)/j(-w, q)
        e1 = abs(m1(-1, q) - mm)
        e2 = abs(m1(-z, q) - (mm - J1**3*T(z)**2/(4*psi**2)))
        s = mp.sqrt(q)
        phiev = (qp(-s, q)**8 + qp(s, q)**8)*J1**4/2
        e3 = abs(phiev/(4*J1**3) - J1**3/(4*psi**2)*(T(s)**2 + T(-s)**2)/2)
        e4 = abs(mm - phiev/(4*J1**3) - (m1(s, q) + m1(-s, q))/2)
        line = "    q = %s, z = %s: m(1,q,-1) = m(q) %.1e; Theorem 74 %.1e; the constant as a mean %.1e, %.1e" % (mp.nstr(q, 3), mp.nstr(z, 3), e1, e2, e3, e4)
        if abs(q) < abs(z) < 1:
            lau = 2*psi/J1**3*(mpf(1)/2 + sum((-1)**k*(z**k + q**k/z**k)/(1 + q**k) for k in range(1, 400)))
            line += "; Laurent series of T %.1e" % abs(T(z) - lau)
        print(line)

if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.isdigit()]
    nums = [int(a) for a in sys.argv[1:] if a.isdigit()]
    parts = args or ["a", "b"]
    if "a" in parts: part_a(nums[0] if nums else 40)
    if "b" in parts: part_b()
