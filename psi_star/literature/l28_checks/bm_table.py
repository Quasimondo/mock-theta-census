# Bowman-Mc Laughlin, Trans. AMS 356 (2004), Table 1 p. 8 (arXiv math/0107043v1 p. 8), read on the image.
# K_n(x) = 1 + K_{j=1}^n x^j/1 = P_n/Q_n, Q_{n+1} = Q_n + x^{n+1}Q_{n-1} (p. 5). Dictionary: P_n = S_{n+1}, Q_n = T_{n+1}.
import math
import mpmath as mpm; mpm.mp.dps = 50
class cmath: exp = staticmethod(lambda z: mpm.exp(z))
def ST(x, N):
    S = [1, 1]; T = [0, 1]
    for k in range(2, N + 1):
        S.append(S[-1] + x**(k-1) * S[-2]); T.append(T[-1] + x**(k-1) * T[-2])
    return S, T
worst = 0; cnt = 0
for m in range(3, 61):
    for h in range(1, m):
        if math.gcd(h, m) != 1: continue
        x = cmath.exp(2j * mpm.pi * h / m); S, T = ST(x, m + 1)
        P = lambda n: S[n + 1]; Q = lambda n: T[n + 1]
        X = lambda e: x**e   # e is an integer in each row
        r = m % 5
        if r == 0: exp = [0, -X(2*m//5) - X(-2*m//5), -X(2*m//5) - X(-2*m//5), 0]
        elif r == 1: exp = [X((1-m)//5), 1, 0, X((m-1)//5)]
        elif r == 4: exp = [X((1+m)//5), 1, 0, X((-1-m)//5)]
        elif r == 2: exp = [-X((1+2*m)//5), 0, 1, -X((-1-2*m)//5)]
        else:        exp = [-X((1-2*m)//5), 0, 1, -X((-1+2*m)//5)]
        got = [P(m-2), P(m-1), Q(m-2), Q(m-1)]
        worst = max(worst, max(abs(a - b) for a, b in zip(got, exp))); cnt += 1
print("Table 1 vs recursion: %d pairs (m, h), 3 <= m <= 60, worst |difference| = %.2e" % (cnt, worst))
# per entry
fails = {}
for m in range(3, 61):
    for h in range(1, m):
        if math.gcd(h, m) != 1: continue
        x = cmath.exp(2j * mpm.pi * h / m); S, T = ST(x, m + 1)
        X = lambda e: x**e; r = m % 5
        if r == 0: exp = [0, -X(2*m//5) - X(-2*m//5), -X(2*m//5) - X(-2*m//5), 0]
        elif r == 1: exp = [X((1-m)//5), 1, 0, X((m-1)//5)]
        elif r == 4: exp = [X((1+m)//5), 1, 0, X((-1-m)//5)]
        elif r == 2: exp = [-X((1+2*m)//5), 0, 1, -X((-1-2*m)//5)]
        else:        exp = [-X((1-2*m)//5), 0, 1, -X((-1+2*m)//5)]
        got = [S[m-1], S[m], T[m-1], T[m]]
        for i, (a, b) in enumerate(zip(got, exp)):
            if abs(a - b) > mpm.mpf(10)**-30: fails.setdefault((r, ["P_{m-2}", "P_{m-1}", "Q_{m-2}", "Q_{m-1}"][i]), []).append(m)
        if r == 0:  # candidate correction for Q_{m-2}
            if abs(T[m-1] - (-X(m//5) - X(-m//5))) > mpm.mpf(10)**-30: fails.setdefault((0, "Q_{m-2} = -x^{m/5}-x^{-m/5}"), []).append(m)
for k, v in fails.items(): print("fails:", k, "m in", sorted(set(v))[:12])
if not fails: print("all entries agree")
