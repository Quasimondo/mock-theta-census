"""The two classes without saddle points (addendum v163, Lemma P158, Theorems 154, 155).
python3 classes_ab.py [M]     default 200; exact integer power series; a few seconds

  class B: F_B(d, e) = sum q^{(m^2 + 2mn + 2n^2 + d m + e n)/2}/((-q)_m (-q)_n)            (d odd, e even)
  class A: F_A(d, e) = sum (-1)^m q^{(m^2 - 2mn + 2n^2 + d m + e n)/2}/((-q)_m (-q)_n)
  sigma = sum q^{m(m+1)/2}/(-q)_m,   pi = sum (-1)^m q^{m(m+1)/2}/(-q)_m,   Q_j = sum_{k<j} (-1)^k (q)_k.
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
def div1(a, k, s):                       # a/(1 + s q^k)
    b = a[:]
    for i in range(k, L): b[i] -= s*b[i - k]
    return b
def mul1(a, k, s):                       # a (1 + s q^k)
    return add(a, sc(s, sh(a, k)))
K = 70
IP = [ONE]; PQ = [ONE]; IQ = [ONE]       # 1/(-q)_k, (q)_k, 1/(q)_k
for k in range(1, K):
    IP.append(div1(IP[-1], k, 1)); PQ.append(mul1(PQ[-1], k, -1)); IQ.append(div1(IQ[-1], k, -1))
def F(a, b, c, d, e, s1=1):
    tot = [0]*L
    for m in range(K):
        for n in range(K):
            E = (a*m*m + 2*b*m*n + c*n*n + d*m + e*n)//2
            if 0 <= E <= M: tot = [x + (s1**m)*y for x, y in zip(tot, sh(mul(IP[m], IP[n]), E))]
    return tot
def Phi1(d, s):                          # sum s^m q^{(m^2 + d m)/2}/(-q)_m, d odd, d >= -1... (non-negative exponents only)
    tot = [0]*L
    for m in range(K):
        E = (m*m + d*m)//2
        if 0 <= E <= M: tot = [x + (s**m)*y for x, y in zip(tot, sh(IP[m], E))]
    return tot
def check(name, r):
    global ok; ok &= r; print('   %-110s %s' % (name, r))
sigma = Phi1(1, 1); pi = Phi1(1, -1)
Q = [[0]*L]
for k in range(K - 1): Q.append(add(Q[-1], sc((-1)**k, PQ[k])))        # Q[j] = sum_{k<j} (-1)^k (q)_k
print('1. Lemma P158, to q^%d' % M)
check('sigma_r = Phi_{1,+}(2r-1) = (-1)^{r-1} (sigma - 2 Q_{r-1})/(q)_{r-1}, r <= 8',
      all(Phi1(2*r - 1, 1) == sc((-1)**(r - 1), mul(add(sigma, sc(-2, Q[r - 1])), IQ[r - 1])) for r in range(1, 9)))
pent = [0]*L
for k in range(K):
    for e_, s_ in ((k*(3*k + 1)//2, 1), ((k + 1)*(3*k + 2)//2, -1)):
        if e_ <= M: pent[e_] += s_
check('pi = sum_{k>=0} q^{k(3k+1)/2} (1 - q^{2k+1})  (Rogers; a false theta function)', pi == pent)
adh = ONE[:]; qn = ONE[:]                                   # qn = (q)_n; the term n starts at q^{n+1}, so n runs to M
for n in range(M):
    if n >= 1: qn = mul1(qn, n, -1)
    adh = add(adh, sc((-1)**n, sh(qn, n + 1)))
check('sigma = 1 + sum_{n>=0} (-1)^n q^{n+1} (q)_n  (Andrews, Dyson, Hickerson; here a consequence of the line above)', sigma == adh)
print('   sigma =', sigma[:14], '  pi =', pi[:16])
print('2. Theorem 154 (class B)')
def euler(start):                        # (q^start; q^2)_inf
    a = ONE; e_ = start
    while e_ <= M: a = mul1(a, e_, -1); e_ += 2
    return a
for r, e in ((1, 0), (1, 2), (1, 4), (2, 0), (2, 2), (2, 4)):
    s = [0]*L
    for n in range(K - r):
        E = n*n + e*n//2
        if E > M: break
        t = mul(add(sigma, sc(-2, Q[r + n - 1])), mul(IP[n], IQ[r + n - 1]))
        s = add(s, sc((-1)**(r + n - 1), sh(t, E)))
    check('F_B(%d, %d) = sum_n (-1)^{r+n-1} q^{n^2+en/2} (sigma - 2 Q_{r+n-1})/((-q)_n (q)_{r+n-1}), r = %d' % (2*r - 1, e, r), F(1, 1, 2, 2*r - 1, e) == s)
for e in (0, 2, 4):
    rem = [0]*L
    for n in range(1, K - 1):
        E = n*n + e*n//2
        if E > M: break
        rem = add(rem, sc((-1)**n, sh(mul(Q[n], mul(IP[n], IQ[n])), E)))
    check('F_B(1, %d) = (q^%d; q^2)_inf sigma - 2 sum_{n>=1} (-1)^n q^{n^2+%dn} Q_n/(q^2; q^2)_n' % (e, 1 + e//2, e//2), F(1, 1, 2, 1, e) == add(mul(euler(1 + e//2), sigma), sc(-2, rem)))
print('3. Theorem 155 (class A)')
th4 = [0]*L
for n in range(-K, K):
    if n*n <= M: th4[n*n] += (-1)**n
for e in (0, 2, 4):
    C = ONE[:]; rem = [0]*L; rt = [0]*L                               # rt = q^{n(n-1)/2} rho_n
    for n in range(1, K - 1):
        rt = add(sc(2, sh(ONE, (n - 1)*n//2)), sc(-1, mul1(rt, n - 1, 1)))      # rho~_n = 2 q^{(n-1)n/2} - (1 + q^{n-1}) rho~_{n-1}
        E = n*(n + 1 + e)//2
        if E > M: break
        C = add(C, sc(2*(-1)**n, sh(div1(ONE, n, 1), E)))
        rem = add(rem, sh(mul(rt, IP[n]), E))
    check('F_A(1, %d) = C_e pi + sum_{n>=1} q^{n(n+1+e)/2} rho~_n/(-q)_n,  C_e = 1 + 2 sum_{n>=1} (-1)^n q^{n(n+1+e)/2}/(1 + q^n)' % e, F(1, -1, 2, 1, e, -1) == add(mul(C, pi), rem))
    if e == 0:
        check('C_0 = (1 + theta_4^2)/2', sc(2, C) == add(ONE, mul(th4, th4)))
        print('   the remainder of F_A(1, 0):', rem[:20])
print('all checks passed:', ok, ' [%.0f s]' % (time.time() - t0))
