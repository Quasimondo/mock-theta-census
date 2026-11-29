# Spot check of addenda v46, v47 (Claude Opus, own code). (1) Ramanujan's identities (1.10), (1.11), as quoted in v46, and
# theta4 O = v1(-q) - 2P, exactly to q^1500, with v1(q) = sum q^{m(m+1)/2}/(-q^2;q^2)_m. (2) The conjecture of v47 §3:
# -2 p(n) = C(n) + (smaller), with my own exact p(n) and C(n) from the exact coefficients beta_k of v45 to order 8.
import mpmath as mp
N = 1610
def mul(A, B):
    out = [0]*(N + 1)
    for i, a in enumerate(A):
        if a:
            for j in range(N + 1 - i): out[i + j] += a*B[j]
    return out
def inv_factor(j, sgn):            # 1/(1 - sgn q^j) as a series
    g = [0]*(N + 1)
    for k in range(0, N + 1, j): g[k] = sgn**(k//j)
    return g
# O(q) = sum q^{m(m+1)/2}/(q^2;q^2)_m and v1(q) = sum q^{m(m+1)/2}/(-q^2;q^2)_m
def nahm(sgn):
    f = [1] + [0]*N; tot = [0]*(N + 1); m = 0
    while m*(m+1)//2 <= N:
        if m:
            for n in range(N, 2*m - 1, -1) if sgn < 0 else range(2*m, N + 1):
                pass
            if sgn > 0:
                for n in range(2*m, N + 1): f[n] += f[n - 2*m]          # /(1 - q^{2m})
            else:
                for n in range(2*m, N + 1): f[n] -= f[n - 2*m]          # /(1 + q^{2m})
        e = m*(m+1)//2
        for n in range(N + 1 - e): tot[n + e] += f[n]
        m += 1
    return tot
O, v1 = nahm(1), nahm(-1)
th4 = [0]*(N + 1)
for j in range(-50, 51):
    if j*j <= N: th4[j*j] += (-1)**abs(j)
lhs = mul(th4, O)
v1m = [c*(-1)**n for n, c in enumerate(v1)]                   # v1(-q)
# P(q) = sum_{n>=1} (-1)^{n-1} q^{2n^2}/(-q;q^2)_{2n}
P = [0]*(N + 1); n = 1
while 2*n*n <= N:
    t = [0]*(N + 1); t[2*n*n] = (-1)**(n - 1)
    for j in range(2*n): t = mul(t, inv_factor(2*j + 1, -1))
    P = [a + b for a, b in zip(P, t)]; n += 1
# R(q) = sum (-1)^n q^{n(n+1)/2}/(-q;q)_n^2
R = [0]*(N + 1); n = 0; den = [1] + [0]*N
while n*(n+1)//2 <= N:
    if n: den = mul(den, mul(inv_factor(n, -1), inv_factor(n, -1)))
    e = n*(n+1)//2
    for k in range(N + 1 - e): R[k + e] += (-1)**n*den[k]
    n += 1
print('(1) exact to q^%d:' % N)
print('   (1.10) theta4 O + R = 2 v1(-q):', [a + b for a, b in zip(lhs, R)] == [2*c for c in v1m])
print('   (1.11) theta4 O - R = -4 P:', [a - b for a, b in zip(lhs, R)] == [-4*c for c in P])
print('   theta4 O = v1(-q) - 2P:', lhs == [a - 2*b for a, b in zip(v1m, P)])
print('   c(0..12) =', lhs[:13], ';  V1(0..12) = v1 coefficients', v1[:13])
mp.mp.dps = 50
Cl2 = mp.clsin(2, mp.pi/3); A1 = 1j*Cl2/2; i3 = 1j*mp.sqrt(3)
be = [1, -17*i3/216, -mp.mpf(4321)/31104, 16874869*i3/100776960, mp.mpf(25218124997)/29023764480, -87375818709047*i3/43883931893760,
      -mp.mpf(1618073659810121219)/94789292890521600, 1196923209050283433141*i3/20474487264352665600, mp.mpf(1179506969830500283442963)/1684757809181019340800]
C = lambda n: (-1)**n*mp.sqrt(mp.pi)*mp.re((1 + 1j)*mp.sqrt(2/mp.sqrt(3))*sum(b*(A1/n)**((2*k + 1)/mp.mpf(4))*mp.besseli(k + mp.mpf(1)/2, 2*mp.sqrt(A1*n)) for k, b in enumerate(be)))
print('(2) v47 conjecture: p(n)/(-C(n)/2) - 1 and c(n)/C(n) - 1, coefficients to order 8')
for n in (400, 800, 1600):
    print(f'   n = {n}: p = {mp.nstr(P[n], 8)};  p/(-C/2) - 1 = {mp.nstr(P[n]/(-C(n)/2) - 1, 3)};  c/C - 1 = {mp.nstr(lhs[n]/C(n) - 1, 3)}')
