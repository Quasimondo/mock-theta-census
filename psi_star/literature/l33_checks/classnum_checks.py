"""L33 item 3: numerical checks of (a) H(D0 f^2) product formula, (b) Redei h(-pq) mod 4, (c) 2^{omega-1} | h."""
from fractions import Fraction
from math import gcd, isqrt
from sympy import primerange, factorint, jacobi_symbol, isprime

def forms(N):
    """reduced primitive? -> all reduced forms (a,b,c), b^2-4ac=-N, with weights 1/2 (a=b=c), 1/3 (a=b=c... ) Hurwitz"""
    H = Fraction(0); hprim = 0
    a = 1
    while 3*a*a <= N:
        for b in range(-a+1, a+1):
            if (b*b + N) % (4*a): continue
            c = (b*b + N)//(4*a)
            if c < a: continue
            if c == a and b < 0: continue
            w = Fraction(1)
            if a == b == c: w = Fraction(1, 3)
            elif a == c and b == 0: w = Fraction(1, 2)
            H += w
            if gcd(gcd(a, abs(b)), c) == 1: hprim += 1
        a += 1
    return H, hprim

def kron(D, p):  # Kronecker symbol (D/p) for odd prime p or p=2, D = disc
    if p == 2:
        if D % 2 == 0: return 0
        return 1 if D % 8 in (1, 7) else -1
    return jacobi_symbol(D % p, p)

def h_class(D):  # class number of disc D<0 (primitive reduced forms)
    return forms(-D)[1]

ok_a = 0; bad_a = []
for D0 in [7, 11, 15, 19, 23, 31, 35, 39, 43, 47, 51, 55, 59, 67, 71, 79, 83, 87, 91, 95, 103, 119, 143, 155, 195, 231]:
    assert D0 % 4 == 3
    if any(e > 1 for e in factorint(D0).values()): continue
    h = h_class(-D0)
    for f in range(1, 31):
        H, _ = forms(D0*f*f)
        prod = Fraction(h)
        for q, a in factorint(f).items():
            chi = kron(-D0, q)
            prod *= 1 + sum(q**(k-1)*(q - chi) for k in range(1, a+1))
        if H == prod: ok_a += 1
        else: bad_a.append((D0, f, H, prod))
print("(a) H(D0 f^2) = h(-D0) prod_{q^a||f}(1+sum q^{k-1}(q-(-D0/q))): %d cases agree, %d disagree %s" % (ok_a, len(bad_a), bad_a[:5]))

ok_b = 0; bad_b = []
for p in primerange(5, 200):
    if p % 4 != 1: continue
    for q in primerange(3, 200):
        if q % 4 != 3: continue
        h = h_class(-p*q)
        leg = jacobi_symbol(p, q)
        pred = 0 if leg == 1 else 2
        if h % 4 == pred: ok_b += 1
        else: bad_b.append((p, q, h, leg))
print("(b) p=1,q=3 mod 4 (<200): h(-pq) mod 4 = 0 if (p/q)=1 else 2: %d agree, %d disagree %s" % (ok_b, len(bad_b), bad_b[:5]))

ok_c = 0; bad_c = []
for D0 in range(7, 3000, 4):  # D0 = 3 mod 4
    fa = factorint(D0)
    if any(e > 1 for e in fa.values()): continue
    h = h_class(-D0)
    if h % 2**(len(fa)-1) == 0: ok_c += 1
    else: bad_c.append((D0, h))
print("(c) squarefree D0=3 mod 4 < 3000: 2^(omega-1) | h(-D0): %d agree, %d disagree %s" % (ok_c, len(bad_c), bad_c[:5]))
