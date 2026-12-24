# 25b, Priority 2: v113 Observation M21, the four formulas, exactly as power series to p^N (N = 600;
# text p^240, check of v113 p^280). Own code: integer power series in p as Python lists.
import sys, time
N = int(sys.argv[1]) if len(sys.argv) > 1 else 1200

def zero(): return [0] * (N + 1)
def mul(a, b):
    r = zero()
    for i, x in enumerate(a):
        if x:
            for j in range(N + 1 - i):
                if b[j]: r[i + j] += x * b[j]
    return r
def mul1(a, k, c=-1):        # a * (1 + c p^k)
    r = a[:]
    for n in range(N, k - 1, -1): r[n] += c * a[n - k]
    return r
def div1(a, k, c=-1):        # a / (1 + c p^k)
    r = a[:]
    for n in range(k, N + 1): r[n] -= c * r[n - k]
    return r
def mono(e, c=1):
    r = zero()
    if 0 <= e <= N: r[e] = c
    return r
def add(a, b): return [x + y for x, y in zip(a, b)]

t0 = time.time()
# alpha_eps, beta_eps
def alpha(eps):
    s = zero(); l = 0
    while l * l + 2 * l <= N:
        t = mono(l * l + 2 * l, eps**l)
        for i in range(l): t = mul1(t, 2 * i + 1, eps)            # (-eps p; p^2)_l = prod (1 + eps p^{2i+1})
        for i in range(1, 2 * l + 1): t = div1(t, 2 * i)          # / (p^2; p^2)_{2l}
        s = add(s, t); l += 1
    return s
def beta(eps):
    s = zero(); l = 0
    while l * l + 3 * l + 1 <= N:
        t = mono(l * l + 3 * l + 1, eps**l)
        for i in range(l): t = mul1(t, 2 * i + 2, eps)            # (-eps p^2; p^2)_l
        for i in range(1, 2 * l + 2): t = div1(t, 2 * i)          # / (p^2; p^2)_{2l+1}
        s = add(s, t); l += 1
    return s
ap, bp, bm = alpha(1), beta(1), beta(-1)
# F(-1) = sum (-1)^r p^{r^2+r}/(p^3; p^2)_r
Fm = zero(); r = 0
while r * r + r <= N:
    t = mono(r * r + r, (-1)**r)
    for i in range(r): t = div1(t, 2 * i + 3)
    Fm = add(Fm, t); r += 1
print("series computed [%.0f s]" % (time.time() - t0), flush=True)

# right sides
A = mono(0)
for n in range(1, N + 1):
    if n % 28 in (3, 25, 4, 24, 5, 23, 7, 21, 8, 20, 9, 19, 11, 17): A = div1(A, n)
for n in range(14, N + 1, 28): A = mul1(A, n)                     # (p^14; p^28)_inf
B = mono(1)
for m in range(1, N // 2 + 1):
    if m % 14 not in (0, 4, 10): B = div1(B, 2 * m)
    if m % 14 in (5, 9): B = div1(B, 2 * m)
Bm = zero(); j = 0
while 21 * j * j + 11 * j + 1 <= N:
    for e in (21 * j * j + 11 * j + 1, 21 * j * j + 17 * j + 3, 21 * j * j + 25 * j + 7, 21 * j * j + 31 * j + 11):
        if e <= N: Bm[e] += (-1)**j
    j += 1
Fr = zero(); j = 0
while j * (3 * j + 2) <= N:
    Fr = add(Fr, mono(j * (3 * j + 2), (-1)**j)); Fr = add(Fr, mono(j * (3 * j + 2) + 2 * j + 1, (-1)**j)); j += 1
Fr = mul1(Fr, 1)                                                  # (1 - p) * ...
for name, lhs, rhs in (("alpha_+", ap, A), ("beta_+", bp, B), ("beta_-", bm, Bm), ("F(-1)", Fm, Fr)):
    print("M21: %-8s = the stated form to p^%d: %s (largest |coefficient| %d)" % (name, N, lhs == rhs, max(abs(x) for x in lhs)))
print("[%.0f s]" % (time.time() - t0))
