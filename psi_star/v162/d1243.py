"""d1243 by diagonals (addendum v162, Theorem 153).  python3 d1243.py [M]   default 200; exact integer power series; 1 minute

  X = d1243 = sum_{m,n>=0} q^{m^2 - mn + n^2 + m + n}/((-q)_m (-q)_n),
  T_d(j) = sum_n q^{n^2 + (d + j) n}/((-q)_n (-q)_{n+d}),  S_d = T_d(0),  f = S_0 (third-order),  g = T_0(1),  h = T_0(2).
"""
import sys, time
M = int(sys.argv[1]) if len(sys.argv) > 1 else 200
L = M + 1; t0 = time.time(); ok = True
def mul(a, b):
    c = [0]*L
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j >= L: break
                if y: c[i + j] += x*y
    return c
def add(*ps): return [sum(t) for t in zip(*ps)]
def sc(k, a): return [k*x for x in a]
def sh(a, e): return ([0]*e + a)[:L]
ONE = [1] + [0]*M
def inv1p(a, k):
    b = a[:]
    for i in range(k, L): b[i] -= b[i - k]
    return b
K = 80
IP = [ONE]
for k in range(1, K): IP.append(inv1p(IP[-1], k))
def T(d, j):
    tot = [0]*L
    for n in range(K - d):
        E = n*n + (d + j)*n
        if E > M: break
        tot = add(tot, sh(mul(IP[n], IP[n + d]), E))
    return tot
def check(name, r):
    global ok; ok &= r; print('   %-95s %s' % (name, r))
f = T(0, 0); g = T(0, 1); h = T(0, 2)
X = [0]*L
for m in range(K):
    for n in range(K):
        E = m*m - m*n + n*n + m + n
        if E <= M: X = add(X, sh(mul(IP[m], IP[n]), E))
print('1. the relations of the diagonal sums, to q^%d' % M)
check('(A) T_d(j+1) + T_d(j) = 2/(-q)_d + q^{1+d+j} T_{d+1}(j+1), d <= 4, j = 0, 1', all(add(T(d, j + 1), T(d, j)) == add(sc(2, IP[d]), sh(T(d + 1, j + 1), 1 + d + j)) for d in range(5) for j in (0, 1)))
check('(B) q^d T_d(j+1) + T_d(j) = T_{d-1}(j+1), 1 <= d <= 5, j = 0, 1', all(add(sh(T(d, j + 1), d), T(d, j)) == T(d - 1, j + 1) for d in range(1, 6) for j in (0, 1)))
check('f + 2 g + (1 - q) h = 4', add(f, sc(2, g), h, sc(-1, sh(h, 1))) == sc(4, ONE))
P = [[0]*L]                                             # P[i] = sum_{k<i} (-1)^k/(-q)_k
for k in range(K - 1): P.append(add(P[-1], sc((-1)**k, IP[k])))
check('S_d = (-1)^d (f - 2 P_d), d <= 8 (docs/d1151-identity.md)', all(T(d, 0) == sc((-1)**d, add(f, sc(-2, P[d]))) for d in range(9)))
# two relations from a note of ChatGPT (7 Dec): (7) as stated; (8) with the boundary term corrected (the note has -1)
check('(7) T_r(s) + T_{r+1}(s) = 2/(-q)_r - (1 - q^s) q^{r+1} T_{r+1}(s+1), r <= 4, s <= 3',
      all(add(T(r, s), T(r + 1, s)) == add(sc(2, IP[r]), sc(-1, sh(T(r + 1, s + 1), r + 1)), sh(T(r + 1, s + 1), r + 1 + s)) for r in range(5) for s in range(4)))
check('(8) (q^{r+s-1} - q^r) T_r(s) = T_r(s-2) + (1 + q^r) T_r(s-1) - 2/(-q)_{r-1}, 1 <= r <= 4, s = 2, 3, 4',
      all(add(sh(T(r, s), r + s - 1), sc(-1, sh(T(r, s), r))) == add(T(r, s - 2), T(r, s - 1), sh(T(r, s - 1), r), sc(-2, IP[r - 1])) for r in range(1, 5) for s in (2, 3, 4)))
check('    the same with -1 in place of -2/(-q)_{r-1} (as in the note) is false for r = 1, 2, s = 2',
      all(add(sh(T(r, 2), r + 1), sc(-1, sh(T(r, 2), r))) != add(T(r, 0), T(r, 1), sh(T(r, 1), r), sc(-1, ONE)) for r in (1, 2)))
print('2. Theorem 153')
Xd = T(0, 2)
for d in range(1, K):
    if d*d + d > M: break
    Xd = add(Xd, sc(2, sh(T(d, 2), d*d + d)))
check('(a) X = T_0(2) + 2 sum_{d>=1} q^{d^2+d} T_d(2)', X == Xd)
def star(d):
    s = [0]*L
    for i in range(d + 1, K):
        e = (i - d - 1)*(i + d)//2
        if e > M: break
        s = add(s, sh(T(i, 0), e))
    return s
check('(b) T_d(1) = sum_{i>d} q^{(i-d-1)(i+d)/2} S_i, d <= 6', all(star(d) == T(d, 1) for d in range(7)))
thp = [0]*L
for j in range(K):
    if j*(j + 1)//2 <= M: thp[j*(j + 1)//2] += (-1)**j
s = sc(-1, mul(thp, f))
for i in range(1, K):
    if i*(i - 1)//2 > M: break
    s = add(s, sc(-2*(-1)**i, sh(P[i], i*(i - 1)//2)))
check('    g = -theta_p f - 2 sum_{i>=1} (-1)^i q^{i(i-1)/2} P_i,  theta_p = sum_{j>=0} (-1)^j q^{j(j+1)/2}', s == g)
rhs = add(sc(4, ONE), sc(-1, f), sc(-2, g))
for d in range(1, K):
    if d*d > M: break
    rhs = add(rhs, sc(4, sh(IP[d - 1], d*d)), sc(-2, sh(add(T(d - 1, 1), T(d, 1)), d*d)))
lhs = add(X, sc(-1, sh(X, 1)))
check('(c) (1-q) X = 4 - f - 2 g + 4 sum_{d>=1} q^{d^2}/(-q)_{d-1} - 2 sum_{d>=1} q^{d^2} (T_{d-1}(1) + T_d(1))', lhs == rhs)
tri = lambda j: j*(j + 1)//2
Th = [0]*L; Th[0] = -1
for d in range(K):
    for j in range(K):
        e = tri(j) + tri(d)
        if e <= M: Th[e] += 2*((1 if j > d else 0) + (1 if j >= d - 1 else 0))*(-1)**j
def b(d):                                               # b_d = sum_{i>d} (-1)^i q^{(i-d-1)(i+d)/2} P_i
    s = [0]*L
    for i in range(d + 1, K):
        e = (i - d - 1)*(i + d)//2
        if e > M: break
        s = add(s, sc((-1)**i, sh(P[i], e)))
    return s
RX = add(ONE, b(0))
for d in range(1, K):
    if d*d > M: break
    RX = add(RX, sh(IP[d - 1], d*d), sh(add(b(d - 1), b(d)), d*d))
check('(d) (1-q) X = Theta f + 4 R,  Theta = -1 + 2 sum_{j,d>=0} ([j>d] + [j>=d-1]) (-1)^j q^{t_j+t_d}', lhs == add(mul(Th, f), sc(4, RX)))
print('   Theta =', Th[:45])
print('   largest |coefficient| of Theta below q^%d: %d' % (M, max(abs(x) for x in Th)))
psi = [0]*L
for j in range(K):
    if tri(j) <= M: psi[tri(j)] += 1
Thf = add(Th, sc(-4, mul(psi, thp)))
print('   Theta - 4 psi(q) theta_p (the coefficient of f when g is kept, with coefficient -4 psi(q)):', Thf[:25], ' largest |coefficient|: %d' % max(abs(x) for x in Thf))
print('   R =', RX[:25])
print('all checks passed:', ok, ' [%.0f s]' % (time.time() - t0))
