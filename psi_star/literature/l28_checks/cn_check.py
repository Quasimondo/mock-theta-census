# Ciolan-Neiss (arXiv:1504.06482v2), (10) p. 9: P_n(a,x) = D(ax,...,ax^n), Q_n(a,x) = D(a,ax,...,ax^n), D the tridiagonal
# determinant (8) p. 8 (D(x1..xn) = D(..x_{n-1}) + x_n D(..x_{n-2}), Lemma 6). Claimed dictionary to Part IV, Lemma 9.3:
#   P_n(a,x) = S_{n+1}(a; x) = (x/a) T_{n+2}(a/x; x),  Q_n(a,x) = S_{n+2}(a/x; x)   (xi = a/x, q = x),
# so their trace a x^{m-1}P_{m-3} + Q_{m-2} = 1 (p. 10-11) and det = -a^m (p. 10) are Lemma 9.3 (c) for x^m = 1.
import mpmath as mp, random
mp.mp.dps = 40
def D(vs):
    d2, d1 = mp.mpf(1), mp.mpf(1)        # D() = 1, and D(x1) = 1 + x1 via D_{-1} = 1
    for v in vs: d2, d1 = d1, d1 + v * d2
    return d1
def SxT(xi, q, N):
    S = {-1: 0, 0: 1}; T = {-1: 1, 0: 0}
    for k in range(1, N + 1): S[k] = S[k-1] + xi * q**(k-1) * S[k-2]; T[k] = T[k-1] + xi * q**(k-1) * T[k-2]
    return S, T
random.seed(1); worst = 0
for trial in range(20):
    a = mp.mpc(random.uniform(-2, 2), random.uniform(-2, 2)); x = mp.mpc(random.uniform(-.9, .9), random.uniform(-.9, .9))
    for n in range(1, 15):
        P = D([a * x**j for j in range(1, n + 1)]); Q = D([a * x**j for j in range(0, n + 1)])
        S1, _ = SxT(a, x, n + 3); S2, T2 = SxT(a / x, x, n + 3)
        worst = max(worst, abs(P - S1[n+1]), abs(P - x / a * T2[n+2]), abs(Q - S2[n+2]))
print("dictionary, generic a, x, n <= 14: worst %.1e" % worst)
w2 = 0
for m in range(3, 25):
    for h in range(1, m):
        if mp.gcd(h, m) != 1 if hasattr(mp, 'gcd') else __import__('math').gcd(h, m) != 1: continue
        x = mp.exp(2j * mp.pi * h / m); a = mp.mpc(0.7, -1.3)
        Pm3 = D([a * x**j for j in range(1, m - 2)]); Qm2 = D([a * x**j for j in range(0, m - 1)])
        w2 = max(w2, abs(a * x**(m-1) * Pm3 + Qm2 - 1))
print("trace = 1 at all primitive m-th roots, 3 <= m <= 24 (even m included): worst %.1e" % w2)
