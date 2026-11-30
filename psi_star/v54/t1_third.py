"""Addendum v54: the principle of v53 (Proposition P7) at order 3, where the outside of the disc is known from a q-series.
   F(tau) = (q^(-1/24) f(q), 2 q^(1/3) omega(q^(1/2)), 2 q^(1/3) omega(-q^(1/2))),  q = e^(2 pi i tau),
   f(q) = sum q^(n^2)/(-q;q)_n^2,  omega(q) = sum q^(2n(n+1))/(q;q^2)_(n+1)^2   (Ramanujan's third-order functions);
   rho3 = [[0,1,0],[1,0,0],[0,0,-1]];  h3 = (g_1, g_0, -g_2) with
   g_0 = sum (-1)^n (n+1/3) e^(3 pi i (n+1/3)^2 z),  g_1 = -sum (n+1/6) e^(3 pi i (n+1/6)^2 z),  g_2 = sum (n+1/3) e^(3 pi i (n+1/3)^2 z)   (n in Z);
   k3 = -2 sqrt 3 e^(-pi i/4).
   (a) h3(-1/z) = -(-i z)^(3/2) rho3 h3(z)                      (both sides by their series)
   (b) (W3): F(tau) - (-i tau)^(-1/2) rho3 F(-1/tau) = k3 int_0^(i inf) h3(z) (z + tau)^(-1/2) dz,  left side from the q-series
   (c) below the axis: the unique solution (1/2)[N + c rho3 N(-1/tau)] of the continued law, N from the period integral, against
         ( 2 Q^(1/24) psi(Q),  -2 sum (-1)^n sgn(3n+1) Q^((3n+1)^2/6),  2 sum sgn(3n+1) Q^((3n+1)^2/6) ),   Q = e^(-2 pi i tau),
       psi(Q) = sum_{n>=0} Q^(n(3n+1)/2) (1 - Q^(2n+1))  (Rogers' false theta function)
   (d) exact power series: f*(q) := 1 + sum_{n>=1} (-1)^(n+1) q^n/(-q;q)_n equals f(q) to q^N;  f*(1/q), summed termwise, equals 2 psi(q) to q^N
   (e) order 5, exact power series: the series of chi_0, chi_1 at 1/q, termwise:
         chi_0(1/q) = sum (-1)^n q^(n(3n-1)/2)/(q^(n+1);q)_n = 2 - A(q),    chi_1(1/q) = -q sum (-1)^n q^(3n(n+1)/2)/(q^(n+1);q)_(n+1) = -q B(q)
       (A, B the false theta functions of v38; the continued law gives 2 - (3/2) A and -(3/2) q B instead, v53)
Usage: python3 t1_third.py [a b c d e]"""
import sys
from mpmath import mp, mpf, mpc, exp, pi, sqrt, quad, nstr, matrix, arg
mp.dps = 22
parts = sys.argv[1:] or ["a", "b", "c", "d", "e"]
I = mpc(0, 1); rho = matrix([[0, 1, 0], [1, 0, 0], [0, 0, -1]]); k3 = -2*sqrt(3)*exp(-I*pi/4)
c = lambda tau: exp(I*pi/4)/sqrt(tau)
def f3(q):
    s = mpc(0); po = mpc(1); n = 0
    while abs(q)**(n*n) > mpf(10)**(-mp.dps - 8):
        s += q**(n*n)/po**2; n += 1; po *= 1 + q**n
    return s
def om(q):
    s = mpc(0); po = 1 - q; n = 0
    while abs(q)**(2*n*(n + 1)) > mpf(10)**(-mp.dps - 8):
        s += q**(2*n*(n + 1))/po**2; n += 1; po *= 1 - q**(2*n + 1)
    return s
def F(tau):
    q = exp(2*pi*I*tau); h = exp(pi*I*tau)
    return matrix([exp(-2*pi*I*tau/24)*f3(q), 2*exp(2*pi*I*tau/3)*om(h), 2*exp(2*pi*I*tau/3)*om(-h)])
def graw(z):
    g0 = g1 = g2 = mpc(0)
    for n in range(0, 4000):
        done = True
        for m in ((n, -n - 1) if True else ()):
            a = m + mpf(1)/3; t = exp(3*pi*I*a*a*z)
            if abs(t) > mpf(10)**(-mp.dps - 15): done = False
            g0 += (-1)**m*a*t; g2 += a*t
            a = m + mpf(1)/6; t = exp(3*pi*I*a*a*z)
            if abs(t) > mpf(10)**(-mp.dps - 15): done = False
            g1 -= a*t
        if done: break
    return matrix([g1, g0, -g2])
def h3(z): return graw(z) if abs(z) >= 1 else -(-I*z)**mpf("-1.5")*(rho*graw(-1/z))
def vquad(f, pts): return matrix([quad(lambda s: f(s)[j], pts) for j in range(3)])
PTS = [0, mpf(1)/20, mpf(1)/4, 1, 3, 10, 40, 150, 600]
def per(tp):
    theta = pi/2 if tp.imag >= 0 else 3*arg(-tp)/4
    ray = exp(I*theta)
    return vquad(lambda s: h3(ray*s)/(sqrt(ray)*sqrt(s + tp/ray))*ray, PTS)
mx = lambda v: nstr(max(abs(x) for x in v), 3)
print(f"{mp.dps} digits")
if "a" in parts:
    print("(a) |h3(-1/z) + (-i z)^(3/2) rho3 h3(z)|:", ", ".join(mx(graw(-1/z) + (-I*z)**mpf("1.5")*(rho*graw(z))) for z in (mpc("0.3", "0.9"), mpc("-0.6", "1.1"), mpc("0.1", "1.4"))))
if "b" in parts:
    print("(b) (W3): the remainder of the third-order law from the q-series against k3 int_0^(i inf) h3(z)(z + tau)^(-1/2) dz:")
    for tau in (mpc("0.3", "0.9"), mpc("-0.2", "1.1"), mpc(0, 1), mpc("0.45", "0.7")):
        N = F(tau) - (rho*F(-1/tau))/sqrt(-I*tau)
        print(f"   tau = {nstr(tau, 3)}: N = ({', '.join(nstr(x, 10) for x in N)}), difference {mx(N - k3*per(tau))}", flush=True)
def psi_false(Q): return sum(Q**(n*(3*n + 1)//2)*(1 - Q**(2*n + 1)) for n in range(0, 200))
if "c" in parts:
    print("(c) below the axis: (1/2)[N + c rho3 N(-1/tau)] against the false theta vector:")
    for tau in (mpc("0.4", "-0.7"), mpc("-0.3", "-0.9"), mpc("0.8", "-1.0")):
        G = (k3*per(tau) + c(tau)*(rho*(k3*per(-1/tau))))/2
        Q = exp(-2*pi*I*tau); w = lambda e: exp(-2*pi*I*tau*e)
        s1 = sum((-1)**n*(1 if 3*n + 1 > 0 else -1)*w(mpf((3*n + 1)**2)/6) for n in range(-150, 151))
        s2 = sum((1 if 3*n + 1 > 0 else -1)*w(mpf((3*n + 1)**2)/6) for n in range(-150, 151))
        T = matrix([2*w(mpf(1)/24)*psi_false(Q), -2*s1, 2*s2])
        print(f"   tau = {nstr(tau, 3)}: G = ({', '.join(nstr(x, 10) for x in G)}), difference {mx(G - T)}", flush=True)
N = 150
def mul(a, b):
    r = [0]*(N + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[:N + 1 - i]): r[i + j] += x*y
    return r
def inv(a):                        # 1/a for a[0] = 1
    r = [0]*(N + 1); r[0] = 1
    for n in range(1, N + 1): r[n] = -sum(a[k]*r[n - k] for k in range(1, n + 1))
    return r
one = [1] + [0]*N
def om1(j): return [1] + [0]*(j - 1) + [-1] + [0]*(N - j) if j <= N else one[:]      # 1 - q^j
if "d" in parts:
    # f(q) and f*(q)
    fq = [0]*(N + 1); fs = one[:]; ip = one[:]            # ip = 1/(-q;q)_n
    n = 0
    while n*n <= N or n <= N:
        if n*n <= N:
            sq = mul(ip, ip)
            for i in range(N + 1 - n*n): fq[n*n + i] += sq[i]
        if n >= 1:
            for i in range(N + 1 - n): fs[n + i] += (-1)**(n + 1)*ip[i]
        n += 1
        if n > N: break
        ip = mul(ip, inv([1] + [0]*(n - 1) + [1] + [0]*(N - n)))
    # f*(1/q) termwise: (-1)^(n+1) q^(n(n-1)/2)/(-q;q)_n
    fo = one[:]; ip = one[:]; n = 0
    while True:
        n += 1
        if n*(n - 1)//2 > N: break
        ip = mul(ip, inv([1] + [0]*(n - 1) + [1] + [0]*(N - n)))
        e = n*(n - 1)//2
        for i in range(N + 1 - e): fo[e + i] += (-1)**(n + 1)*ip[i]
    ps = [0]*(N + 1)
    for n in range(0, N):
        e = n*(3*n + 1)//2
        if e <= N: ps[e] += 1
        if e + 2*n + 1 <= N: ps[e + 2*n + 1] -= 1
    print(f"(d) to q^{N}:  f* = f: {fs == fq};   f*(1/q) = 2 psi(q): {fo == [2*x for x in ps]};   f = {fq[:8]}...,  2 psi = {[2*x for x in ps[:8]]}...")
if "e" in parts:
    c0 = [0]*(N + 1); c1 = [0]*(N + 1); n = 0
    while n*(3*n - 1)//2 <= N:
        den = one[:]
        for j in range(n + 1, 2*n + 1): den = mul(den, om1(j))
        iv = inv(den); e = n*(3*n - 1)//2
        for i in range(N + 1 - e): c0[e + i] += (-1)**n*iv[i]
        e = 3*n*(n + 1)//2 + 1
        if e <= N:
            iv = inv(mul(den, om1(2*n + 1)))
            for i in range(N + 1 - e): c1[e + i] -= (-1)**n*iv[i]
        n += 1
    A = [0]*(N + 1); B = [0]*(N + 1)
    for m in range(1, 200):
        r = m % 60
        if r in (1, 11, 19, 29, 31, 41, 49, 59) and (m*m - 1)//120 <= N: A[(m*m - 1)//120] += 1 if r < 30 else -1
        if r in (7, 13, 17, 23, 37, 43, 47, 53) and (m*m - 49)//120 <= N: B[(m*m - 49)//120] += 1 if r < 30 else -1
    t0 = [-x for x in A]; t0[0] += 2; t1 = [0] + [-x for x in B[:N]]
    print(f"(e) to q^{N}:  chi_0(1/q) = 2 - A(q): {c0 == t0};   chi_1(1/q) = -q B(q): {c1 == t1};   chi_0(1/q) = {c0[:9]}...,  chi_1(1/q) = {c1[:9]}...")
