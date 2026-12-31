"""Watson, The mock theta functions (2), Proc. London Math. Soc. (2) 42 (1937) 274-304, pp. 276-279,
read from the page images: every relation (R5)-(R7), (A0), (B0)-(D0), (B1)-(D1), (1_0)-(3_1),
and the double series for chi_1, as printed, as power series to q^N.
Notation (p. 275): Pi_m(x, q) = prod_{r=0}^{m-1} (1 + x q^r); theta_3, theta_4(0, q) = sum (+-1)^n q^{n^2};
psi(q) = sum q^{n(n+1)/2}."""
N = 160
def mul(a, b):
    c = [0]*N
    for i, x in enumerate(a):
        if x:
            for j in range(N - i):
                c[i+j] += x*b[j]
    return c
def inv(a):
    assert a[0] in (1, -1); b = [0]*N; b[0] = a[0]
    for n in range(1, N):
        b[n] = -a[0]*sum(a[k]*b[n-k] for k in range(1, n+1))
    return b
def add(*xs): return [sum(t) for t in zip(*xs)]
def sc(c, a): return [c*x for x in a]
def mono(k, c=1):
    a = [0]*N
    if 0 <= k < N: a[k] = c
    return a
ONE = mono(0)
def Pi(m, xc, xe, step):   # Pi_m(xc q^xe, q^step) = prod_{r<m} (1 + xc q^{xe + r step})
    a = ONE
    for r in range(m):
        e = xe + r*step
        if e >= N: break
        a = mul(a, add(ONE, mono(e, xc)))
    return a
def Pinf(xc, xe, step): return Pi(N, xc, xe, step)
def sub_q(a, k, sign=1):   # a(sign * q^k)
    b = [0]*N
    for i, x in enumerate(a):
        if i*k < N: b[i*k] += x*(sign**i)
    return b
def shift(a, k):           # q^k a (k may be negative if the low terms vanish)
    b = [0]*N
    for i, x in enumerate(a):
        if x:
            assert 0 <= i + k, "negative power"
            if i + k < N: b[i+k] = x
    return b
th3 = add(*[mono(n*n, 2 if n else 1) for n in range(13)])
th4 = add(*[mono(n*n, (2 if n else 1)*(-1)**n) for n in range(13)])
psi = add(*[mono(n*(n+1)//2) for n in range(18)])
G = add(*[mul(mono(n*n), inv(Pi(n, -1, 1, 1))) for n in range(13)])            # (R1)
H = add(*[mul(mono(n*(n+1)), inv(Pi(n, -1, 1, 1))) for n in range(13)])        # (R2)
f0 = add(*[mul(mono(n*n), inv(Pi(n, 1, 1, 1))) for n in range(13)])
phi0 = add(*[mul(mono(n*n), Pi(n, 1, 1, 2)) for n in range(13)])
psi0 = add(*[mul(mono((n+1)*(n+2)//2), Pi(n, 1, 1, 1)) for n in range(18)])
F0 = add(*[mul(mono(2*n*n), inv(Pi(n, -1, 1, 2))) for n in range(10)])
chi0a = add(*[mul(mono(n), inv(Pi(n, -1, n+1, 1))) for n in range(N)])
chi0b = add(ONE, *[mul(mono(2*m+1), inv(Pi(m+1, -1, m+1, 1))) for m in range(N//2)])
f1 = add(*[mul(mono(n*(n+1)), inv(Pi(n, 1, 1, 1))) for n in range(13)])
phi1 = add(*[mul(mono((n+1)**2), Pi(n, 1, 1, 2)) for n in range(13)])
psi1 = add(*[mul(mono(n*(n+1)//2), Pi(n, 1, 1, 1)) for n in range(18)])
F1 = add(*[mul(mono(2*n*(n+1)), inv(Pi(n+1, -1, 1, 2))) for n in range(10)])
chi1 = add(*[mul(mono(n), inv(Pi(n+1, -1, n+1, 1))) for n in range(N)])
# Pi_k(-q, q) = (1 - q)...(1 - q^k); the coefficient (q;q)_{m+n}/((q;q)_m (q;q)_n) is a polynomial
QP = [ONE]
for k in range(1, N): QP.append(mul(QP[-1], add(ONE, mono(k, -1))))
IQP = [ONE]
for k in range(1, N): IQP.append(mul(IQP[-1], [1 if i % k == 0 else 0 for i in range(N)]))   # 1/(1 - q^k)
chi1dbl = [0]*N
for n in range(N):
    for m in range(N):
        e = m*n + m + n
        if e >= N: break
        chi1dbl = add(chi1dbl, shift(mul(QP[m+n], mul(IQP[m], IQP[n])), e))
den5 = lambda a, b, s: inv(mul(Pinf(-1, a, s), Pinf(-1, b, s)))   # 1/((q^a; q^s)(q^b; q^s))
# Watson's Pi_inf(-q^2, q^2) = prod_r (1 - q^{2+2r}) = (q^2; q^2)_inf
P2 = Pinf(-1, 2, 2)
checks = {
 "(R3) G product": (G, den5(1, 4, 5)),
 "(R4) H product": (H, den5(2, 3, 5)),
 "(R5)": (sc(2, mul(G, sub_q(G, 4))), mul(add(th3, sub_q(th3, 5)), inv(P2))),
 "(R6)": (sc(2, shift(mul(H, sub_q(H, 4)), 1)), mul(add(th3, sc(-1, sub_q(th3, 5))), inv(P2))),
 "(R7)": (mul(G, sub_q(H, 1, -1)), mul(add(sub_q(psi, 2), shift(sub_q(psi, 10), 1)), inv(P2))),
 "(J1)": (th4, mul(Pinf(-1, 1, 1), inv(Pinf(1, 1, 1)))),
 "(A0) two series": (chi0a, chi0b),
 "(B0)": (add(sub_q(phi0, 1, -1), chi0a), sc(2, F0)),
 "(C0) first =": (add(sub_q(f0, 1, -1), sc(2, sub_q(F0, 2)), mono(0, -2)), add(sub_q(phi0, 2, -1), sub_q(psi0, 1, -1))),
 "(C0) second =": (add(sub_q(phi0, 2, -1), sub_q(psi0, 1, -1)), add(sc(2, sub_q(phi0, 2, -1)), sc(-1, f0))),
 "(C0) = th4 G": (add(sc(2, sub_q(phi0, 2, -1)), sc(-1, f0)), mul(th4, G)),
 "(C0) printed fraction": (mul(th4, G), mul(th4, den5(1, 4, 5))),
 "(D0) = q psi(q^2) H(q^4)": (add(psi0, sc(-1, sub_q(F0, 2)), ONE), shift(mul(sub_q(psi, 2), sub_q(H, 4)), 1)),
 "(D0) printed fraction": (shift(mul(sub_q(psi, 2), sub_q(H, 4)), 1), shift(mul(sub_q(psi, 2), den5(8, 12, 20)), 1)),
 "(B1)": (add(chi1, sc(-1, shift(sub_q(phi1, 1, -1), -1))), sc(2, F1)),
 "(C1) first =": (add(sub_q(f1, 1, -1), sc(-2, shift(sub_q(F1, 2), 1))), add(shift(sub_q(phi1, 2, -1), -1), sub_q(psi1, 1, -1))),
 "(C1) second =": (add(shift(sub_q(phi1, 2, -1), -1), sub_q(psi1, 1, -1)), add(sc(2, shift(sub_q(phi1, 2, -1), -1)), f1)),
 "(C1) = th4 H": (add(sc(2, shift(sub_q(phi1, 2, -1), -1)), f1), mul(th4, H)),
 "(D1)": (add(psi1, sc(-1, shift(sub_q(F1, 2), 1))), mul(sub_q(psi, 2), sub_q(G, 4))),
 "chi1 double series": (chi1, chi1dbl),
 "(1_0)": (psi0, add(shift(mul(sub_q(psi, 2), sub_q(H, 4)), 1), sub_q(F0, 2), mono(0, -1))),
 "(1_1)": (psi1, add(mul(sub_q(psi, 2), sub_q(G, 4)), shift(sub_q(F1, 2), 1))),
 "(2_0)": (add(f0, mul(th4, G)), sc(2, sub_q(phi0, 2, -1))),
 "(3_0)": (add(f0, sc(-1, mul(th4, G))), add(sc(2, shift(mul(sub_q(psi, 2), sub_q(H, 4)), 1)), sc(-2, add(sub_q(F0, 2), mono(0, -1))))),
 "(2_1)": (add(f1, sc(-1, mul(th4, H))), sc(-2, shift(sub_q(phi1, 2, -1), -1))),
 "(3_1)": (add(f1, mul(th4, H)), add(sc(2, mul(sub_q(psi, 2), sub_q(G, 4))), sc(-2, shift(sub_q(F1, 2), 1)))),
}
checks = {
 "(R4) psi0 - f0 + 2 = chi0(q^2)": (add(psi0, sc(-1, f0), mono(0, 2)), sub_q(chi0a, 2)),
 "(R3) psi1 - f1 = q chi1(q^2)": (add(psi1, sc(-1, f1)), shift(sub_q(chi1, 2), 1)),
 "(D0) psi0 - F0(q^2) + 1 = q psi(q^2) H(q^4)": (add(psi0, sc(-1, sub_q(F0, 2)), ONE), shift(mul(sub_q(psi, 2), sub_q(H, 4)), 1)),
 "(D1) psi1 - q F1(q^2) = psi(q^2) G(q^4)": (add(psi1, sc(-1, shift(sub_q(F1, 2), 1))), mul(sub_q(psi, 2), sub_q(G, 4))),
 "(B0)": (add(sub_q(phi0, 1, -1), chi0a), sc(2, F0)),
 "(B1)": (add(chi1, sc(-1, shift(sub_q(phi1, 1, -1), -1))), sc(2, F1)),
}
M = N - 30
for k, (a, b) in checks.items():
    d = [i for i in range(M) if a[i] != b[i]]
    print(f"{k:46s} {'holds' if not d else 'FAILS from q^%d' % d[0]} (to q^{M-1})")
