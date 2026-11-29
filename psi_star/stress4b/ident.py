"""Priority 3: Ramanujan's identity theta4 O = v1(-q) - 2P and Andrews' four identities (1.8)-(1.11) (v46 §1), exactly as
integer power series to q^(N-1); the misprint of (1.9) (with (-q^2;q^2)_m on the left, the identity fails)."""
import sys
import time
from core4b import *

N = int(sys.argv[1]) if len(sys.argv) > 1 else 8000
T0 = time.time()
Os, v1s, Ps, th4 = O_ser(N), v1_ser(N), P_ser(N), theta4_ser(N)
print("series to q^%d built [%.0f s]" % (N - 1, time.time() - T0))
lhs = mul(th4, Os, N)
rhs = [a - 2 * b for a, b in zip(neg(v1s), Ps)]
print("theta4 O = v1(-q) - 2P: %s" % (lhs == rhs))
# S(q) = sum (-1)^n q^{n(n+1)/2}/(-q;q)_n^2
S = nahm(N, lambda m: m * (m + 1) // 2, lambda m: [(m, 1), (m, 1)], sign=lambda m: (-1) ** m)
print("(1.10) theta4 O + S = 2 v1(-q): %s" % ([a + b for a, b in zip(lhs, S)] == [2 * x for x in neg(v1s)]))
print("(1.11) theta4 O - S = -4P: %s" % ([a - b for a, b in zip(lhs, S)] == [-4 * x for x in Ps]))
# (1.8) (-q;-q)_inf O = sum q^{2n^2+n}/(-q^2;q^2)_n + 2 sum_{n>=1} q^{n^2} (-q^2;q^2)_{n-1}
pr = one(N)
for k in range(1, N):
    pr = times_fac(pr, k, -(-1) ** k, N)
l8 = mul(pr, Os, N)
r8 = nahm(N, lambda n: 2 * n * n + n, lambda n: [(2 * n, 1)])
w = one(N)
n = 1
while n * n < N:
    shift_add(r8, w, n * n, 2)
    w = times_fac(w, 2 * n, 1, N)
    n += 1
print("(1.8) (-q;-q)_inf O = ...: %s" % (l8 == r8))
# (1.9) (q^4;q^4)_inf O = sum_{n>=1} q^{2n^2-n}/(-q;q^2)_n + sum_{n>=0} q^{n^2+n} (-q;q^2)_n
p4 = one(N)
for k in range(1, N // 4 + 1):
    p4 = times_fac(p4, 4 * k, -1, N)
r9 = [0] * N
v = one(N)
n = 0
while True:
    if n >= 1:
        if 2 * n * n - n >= N:
            break
        shift_add(r9, v, 2 * n * n - n)
    v = div_fac(v, 2 * n + 1, 1, N)
    n += 1
w = one(N)
n = 0
while n * n + n < N:
    shift_add(r9, w, n * n + n)
    w = times_fac(w, 2 * n + 1, 1, N)
    n += 1
l9 = mul(p4, Os, N)
print("(1.9) (q^4;q^4)_inf O = ...: %s" % (l9 == r9))
l9b = mul(p4, v1s, N)
bad = [i for i in range(N) if l9b[i] != r9[i]]
print("(1.9) with (-q^2;q^2)_m on the left (the printed statement): first mismatch at q^%s" % (bad[0] if bad else None))
print("first coefficients: c(n) = %s; V1(n) = %s; p(n) = %s" % (lhs[:12], v1s[:12], Ps[:12]))
print("V1(n) = 0 for n < %d at n = %s" % (N, [i for i in range(N) if v1s[i] == 0]))
print("run time %.0f s" % (time.time() - T0))
