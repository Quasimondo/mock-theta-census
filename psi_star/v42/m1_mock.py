"""Addendum v42: Theorem 32 at the classical points, as exact integer power series in t.
   P0(t) = sum t^(m^2)/(t^4;t^4)_m,  P1(t) = sum t^(m^2+2m)/(t^4;t^4)_m          (the homogeneous solutions at the mock points)
   T_n  = sum_(m <= n) (-t^2)^m/(t^4;t^4)_m,   T'_n = sum_(m <= n) (-1)^m/(t^4;t^4)_m
   (1) Rogers:  P0 = (t^2;t^4)_inf/((t;t^5)(t^4;t^5))_inf,  P1 = (t^2;t^4)_inf/((t^2;t^5)(t^3;t^5))_inf
   (2) the Casoratian  P0(t) P1(-t) + P0(-t) P1(t) = 2   (with (1): G(t) H(-t) + G(-t) H(t) = 2/(t^2;t^4)_inf^2)
   (3) phi0(t^2) = Ev[P0 sum t^(n^2) T_n],          phi1(t^2) = t^2 Ev[P1 sum t^(n^2+2n) T_n]
   (4) psi1(t^4) = Ev[P0 sum t^(n^2+2n) T'_n],      psi0(t^4) = t^4 Ev[P1 sum t^(n^2+4n) T'_n]
   (5) the half identities:  P1(t) phi0(t^2) - P0(t) phi1(t^2)/t = sum (-1)^n t^(n^2) T_n,
                             P1(t) psi1(t^4) - P0(t) psi0(t^4)/t = sum (-1)^n t^(n^2+2n) T'_n
   also: phi1(t^2) = t Odd[P1 sum t^(n^2) T_n];  F(1, -1; q) = 1 + 2 psi0(q).
   Ev = even part in t.  phi0(q) = sum q^(n^2) (-q;q^2)_n, phi1(q) = sum q^((n+1)^2) (-q;q^2)_n,
   psi0(q) = sum q^((n+1)(n+2)/2) (-q;q)_n, psi1(q) = sum q^(n(n+1)/2) (-q;q)_n  (Ramanujan's fifth-order functions).
Usage: python3 m1_mock.py [order]"""
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 240

def mul(a, b):
    c = [0]*(N + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(N + 1 - i):
                y = b[j]
                if y: c[i + j] += x*y
    return c
def inv(a):
    b = [0]*(N + 1); b[0] = 1
    for n in range(1, N + 1): b[n] = -sum(a[k]*b[n - k] for k in range(1, n + 1))
    return b
def mono(e, c=1):
    a = [0]*(N + 1)
    if 0 <= e <= N: a[e] = c
    return a
def add(a, b, s=1): return [x + s*y for x, y in zip(a, b)]
def sub_t(a, k):                             # a(t) -> a(t^k)
    c = [0]*(N + 1)
    for i, x in enumerate(a):
        if i*k <= N: c[i*k] = x
    return c
def flip(a): return [x if i % 2 == 0 else -x for i, x in enumerate(a)]      # a(-t)
def ev(a): return [x if i % 2 == 0 else 0 for i, x in enumerate(a)]
def shift(a, k):                             # t^k a(t), k may be negative (then the low coefficients must vanish)
    if k >= 0: return ([0]*k + a)[:N + 1]
    assert not any(a[:-k]); return a[-k:] + [0]*(-k)
def prod(base, step, sign):
    a = mono(0); e = base
    while e <= N: a = mul(a, add(mono(0), mono(e), sign)); e += step
    return a
one = mono(0)
IDEN = [one]                                 # 1/(t^4;t^4)_m
while len(IDEN) <= N: IDEN.append(mul(IDEN[-1], inv(add(one, mono(4*len(IDEN)), -1))))

def P(shiftm):                               # sum t^(m^2 + shiftm m)/(t^4;t^4)_m
    s = [0]*(N + 1); m = 0
    while m*m + shiftm*m <= N: s = add(s, mul(mono(m*m + shiftm*m), IDEN[m])); m += 1
    return s
def single(lin, x, sgn=1):                   # sum_n sgn^n t^(n^2 + lin n) sum_(m <= n) x^m/(t^4;t^4)_m,  x a monomial series
    s = [0]*(N + 1); T = [0]*(N + 1); xm = one; n = 0
    while n*n + lin*n <= N:
        T = add(T, mul(xm, IDEN[n])); s = add(s, mul(mono(n*n + lin*n), T), sgn**n); xm = mul(xm, x); n += 1
    return s
def phi(k):                                  # phi0 (k = 0), phi1 (k = 1) as series in their own nome
    s = [0]*(N + 1); po = one; n = 0
    while (n + k)**2 <= N: s = add(s, mul(mono((n + k)**2), po)); po = mul(po, add(one, mono(2*n + 1))); n += 1
    return s
def psi(k):                                  # psi1 (k = 0), psi0 (k = 1)
    s = [0]*(N + 1); po = one; n = 0
    while (n + k)*(n + k + 1)//2 <= N: s = add(s, mul(mono((n + k)*(n + k + 1)//2), po)); n += 1; po = mul(po, add(one, mono(n)))
    return s

if __name__ == "__main__":
    P0, P1 = P(0), P(2)
    print(f"exact integer power series in t up to t^{N}")
    r0 = mul(prod(2, 4, -1), inv(mul(prod(1, 5, -1), prod(4, 5, -1)))); r1 = mul(prod(2, 4, -1), inv(mul(prod(2, 5, -1), prod(3, 5, -1))))
    print("(1) P0 and P1 are Rogers' products:", P0 == r0, P1 == r1)
    print("(2) P0(t) P1(-t) + P0(-t) P1(t) = 2:", add(mul(P0, flip(P1)), mul(flip(P0), P1)) == mono(0, 2))
    S0 = single(0, mono(2, -1)); S2 = single(2, mono(2, -1)); S2p = single(2, mono(0, -1)); S4p = single(4, mono(0, -1))
    f0, f1 = sub_t(phi(0), 2), sub_t(phi(1), 2); g1, g0 = sub_t(psi(0), 4), sub_t(psi(1), 4)
    print("(3) phi0(t^2) = Ev[P0 S]:", f0 == ev(mul(P0, S0)), ";  phi1(t^2) = t^2 Ev[P1 sum t^(n^2+2n) T_n]:", f1 == shift(ev(mul(P1, S2)), 2))
    od = lambda a: [0 if i % 2 == 0 else x for i, x in enumerate(a)]
    Fm1 = one[:]; po = one; n = 1                                    # F(1, -1; q) = 1 + sum_(n >= 1) q^(n(n+1)/2) 2 (-q;q)_(n-1)
    while n*(n + 1)//2 <= N: Fm1 = add(Fm1, mul(mono(n*(n + 1)//2), po), 2); po = mul(po, add(one, mono(n))); n += 1
    print("    phi1(t^2) = t Odd[P1 S]:", f1 == shift(od(mul(P1, S0)), 1), ";  F(1, -1; q) = 1 + 2 psi0(q):", Fm1 == add(one, psi(1), 2))
    print("(4) psi1(t^4) = Ev[P0 sum t^(n^2+2n) T'_n]:", g1 == ev(mul(P0, S2p)), ";  psi0(t^4) = t^4 Ev[P1 sum t^(n^2+4n) T'_n]:", g0 == shift(ev(mul(P1, S4p)), 4))
    print("(5) P1 phi0(t^2) - P0 phi1(t^2)/t = sum (-1)^n t^(n^2) T_n:", add(mul(P1, f0), mul(P0, shift(f1, -1)), -1) == single(0, mono(2, -1), -1),
          ";  P1 psi1(t^4) - P0 psi0(t^4)/t = sum (-1)^n t^(n^2+2n) T'_n:", add(mul(P1, g1), mul(P0, shift(g0, -1)), -1) == single(2, mono(0, -1), -1))
    print("    phi0:", phi(0)[:30]); print("    phi1:", phi(1)[:30]); print("    psi0:", psi(1)[:30]); print("    psi1:", psi(0)[:30])
    print("    S(t) = sum t^(n^2) T_n:", S0[:50]); print("    S'(t) = sum t^(n^2+2n) T'_n:", S2p[:50])
    print("    odd part of P0 S (not zero):", [x for i, x in enumerate(mul(P0, S0)[:40]) if i % 2])
