"""The Stokes generating series of psi1* (from Theorem I/IV of docs/psi-star-theorems-v1.md) against the q-series of T_min
(Claude Opus, 1 Dec 2026; own code). W(p) = sum (-1)^j p^{j^2+j}(p;p^2)_j, W3(p) = sum (-1)^j p^{j^2+3j}(p;p^2)_j,
F_a = sum_{n>=1} p^{2n^2-n}/(p;p^2)_n, F_b = sum_{n>=1} p^{2n^2-3n+1}/(p;p^2)_n. Exact integer series."""
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 60
def mul(a, b):
    c = [0]*(N + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(N + 1 - i):
                if b[j]: c[i + j] += x*b[j]
    return c
def poch_odd(n, sgn):                                                   # (p;p^2)_n (sgn=-1) as series, or its inverse (sgn=+1 -> divide)
    a = [1] + [0]*N
    for i in range(n):
        e = 2*i + 1
        if e > N: break
        if sgn == -1:
            a = [a[k] - (a[k - e] if k >= e else 0) for k in range(N + 1)]
        else:
            b = a[:]
            for k in range(e, N + 1): b[k] += b[k - e]
            a = b
    return a
def shift(a, e, s=1):
    return [0]*e + [s*x for x in a[:N + 1 - e]] if e <= N else [0]*(N + 1)
def W(lin):
    s = [0]*(N + 1); j = 0
    while j*j + lin*j <= N:
        s = [x + y for x, y in zip(s, shift(poch_odd(j, -1), j*j + lin*j, (-1)**j))]; j += 1
    return s
def F(quad, lin, const):
    s = [0]*(N + 1); n = 1
    while quad*n*n + lin*n + const <= N:
        s = [x + y for x, y in zip(s, shift(poch_odd(n, +1), quad*n*n + lin*n + const))]; n += 1
    return s
Wp, W3 = W(1), W(3)
pW3 = shift(W3, 1)
Fa, Fb = F(2, -1, 0), F(2, -3, 1)
if __name__ == '__main__':
    for nm, s in (('W(p)', Wp), ('p W3(p)', pW3), ('F_a(p)', Fa), ('F_b(p)', Fb)):
        print(f'{nm:8s}', s[:30])
