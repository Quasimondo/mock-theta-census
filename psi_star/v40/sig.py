"""Addendum v40: the integer power series behind the scalar f of the sign twist (v39).  Exact arithmetic, no external modules.
   u = sum (-1)^n r^(n^2+n) (-r;r^2)_n,   v = sum (-1)^n r^(n^2+3n) (-r;r^2)_n,
   A1 = sum e_m r^(m(m+1)/2)/(r^2;r^2)_m,  A3 = sum e_m r^(m(m+3)/2)/(r^2;r^2)_m,            e  = (+,+,-,-) in m mod 4,
   B1 = sum e'_m r^(m(m+1)/2)/(r^2;r^2)_m, A2 = sum e'_m r^(m(m+3)/2)/(r^2;r^2)_m,           e' = (+,-,-,+) in m mod 4,
   mu(r) = A3 u - r B1 v,   sigma(r) = mu(r)/(r^2;r^2)_inf.
   (1) the pairing identity  A1 A3 + A2 B1 = 2;
   (2) the coefficients of sigma and of mu;
   (3) the single-sum formula  mu = sum_n e'_n r^(n(n+1)/2) sum_(m <= n) (-r)^m/(r^2;r^2)_m;
   (4) the Euler-product exponents of sigma and of mu;
   (5) products of mu with simple infinite products (search for a sparse or bounded series).
Usage: python3 sig.py [order]"""
import sys
from fractions import Fraction
N = int(sys.argv[1]) if len(sys.argv) > 1 else 200

def mul(a, b):
    c = [0]*(N + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j > N: break
                if y: c[i + j] += x*y
    return c
def inv(a):                                  # a[0] = 1
    b = [0]*(N + 1); b[0] = 1
    for n in range(1, N + 1): b[n] = -sum(a[k]*b[n - k] for k in range(1, n + 1))
    return b
def mono(e, c=1):
    a = [0]*(N + 1)
    if e <= N: a[e] = c
    return a
def add(a, b, s=1): return [x + s*y for x, y in zip(a, b)]
one = mono(0)
PP = (1, 1, -1, -1); PM = (1, -1, -1, 1)

def uv():
    u = [0]*(N + 1); v = [0]*(N + 1); po = one[:]; n = 0
    while n*n + n <= N:
        u = add(u, mul(mono(n*n + n), po), (-1)**n); v = add(v, mul(mono(n*n + 3*n), po), (-1)**n)
        po = mul(po, add(one, mono(2*n + 1))); n += 1
    return u, v
def nahm(eps, shift):
    s = [0]*(N + 1); iden = one[:]; m = 0     # iden = 1/(r^2;r^2)_m
    while m*(m + shift)//2 <= N:
        s = add(s, mul(mono(m*(m + shift)//2), iden), eps[m % 4])
        m += 1; iden = mul(iden, inv(add(one, mono(2*m), -1)))
    return s
def prod(base, step, sign):                  # prod_{k >= 0} (1 + sign r^(base + k step))
    a = one[:]; e = base
    while e <= N: a = mul(a, add(one, mono(e), sign)); e += step
    return a
def euler_exponents(a, nmax):
    """a = prod_{n >= 1} (1 - r^n)^(-c_n); returns c_1 .. c_nmax (a[0] = 1)"""
    b = [0]*(nmax + 1)
    for n in range(1, nmax + 1): b[n] = n*a[n] - sum(b[k]*a[n - k] for k in range(1, n))
    c = [0]*(nmax + 1)
    for n in range(1, nmax + 1): c[n] = Fraction(b[n] - sum(d*c[d] for d in range(1, n) if n % d == 0), n)
    return c[1:]

if __name__ == "__main__":
    u, v = uv()
    A1 = nahm(PP, 1); A3 = nahm(PP, 3); B1 = nahm(PM, 1); A2 = nahm(PM, 3)
    eta2 = prod(2, 2, -1)
    mu = add(mul(A3, u), mul(mono(1), mul(B1, v)), -1); sigma = mul(mu, inv(eta2))
    print(f"exact power series up to r^{N}")
    print("(1) A1 A3 + A2 B1 = 2:", add(mul(A1, A3), mul(A2, B1)) == mono(0, 2))
    print("(2) sigma:", sigma[:41])
    print("    sigma, even exponents:", sigma[0:52:2]); print("    sigma, odd exponents :", sigma[1:52:2])
    print("    mu = A3 u - r B1 v:", mu[:61])
    cas = [0]*(N + 1); T = [0]*(N + 1); iden = one[:]; n = 0
    while n*(n + 1)//2 <= N:
        T = add(T, mul(mono(n), iden), (-1)**n)                 # T_n = sum_{m <= n} (-r)^m/(r^2;r^2)_m
        cas = add(cas, mul(mono(n*(n + 1)//2), T), PM[n % 4])
        n += 1; iden = mul(iden, inv(add(one, mono(2*n), -1)))
    print(f"(3) single-sum formula for mu agrees up to r^{N}:", cas == mu)
    th = [0]*(N + 1); n = 0
    while n*(n + 1)//2 <= N: th[n*(n + 1)//2] += PM[n % 4]; n += 1
    lead = mul(th, inv(prod(1, 2, 1))); tail = add(lead, mu, -1)
    print("    mu = theta/(-r;r^2)_inf - tail,  theta = sum e'_n r^(n(n+1)/2);  tail:", tail[:41])
    ce = euler_exponents(sigma, 40); cn = euler_exponents(mu, 40)
    print("(4) Euler exponents of sigma:", [str(x) for x in ce[:30]]); print("    Euler exponents of mu   :", [str(x) for x in cn[:30]])
    print("    largest |exponent| among the first 40:", str(max(abs(x) for x in ce)), "(sigma),", str(max(abs(x) for x in cn)), "(mu)")
    print("(5) mu times simple products: number of zero coefficients and largest |coefficient| among the first 121")
    P = {"(r;r)": prod(1, 1, -1), "(r;r^2)": prod(1, 2, -1), "(-r;r^2)": prod(1, 2, 1), "(r^2;r^2)": eta2, "(-r^2;r^2)": prod(2, 2, 1),
         "(r^4;r^4)": prod(4, 4, -1), "(-r;r)": prod(1, 1, 1)}
    rows = [("1", mu)]
    for k, p in P.items(): rows += [("* " + k, mul(mu, p)), ("/ " + k, mul(mu, inv(p)))]
    for name, s in rows:
        print(f"    mu {name:14s} zeros {sum(1 for x in s[:121] if x == 0):3d}   max {max(abs(x) for x in s[:121])}")
