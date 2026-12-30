import cmath, math
exec(open('bm_table.py').read().split('worst = 0')[0])
bad = {}
for m in range(3, 31):
    for h in range(1, m):
        if math.gcd(h, m) != 1: continue
        x = cmath.exp(2j * math.pi * h / m); S, T = ST(x, m + 1)
        got = [S[m-1], S[m], T[m-1], T[m]]
        def rep(z):
            if abs(z) < 1e-9: return "0"
            for e in range(m):
                for s in (1, -1):
                    if abs(z - s * x**e) < 1e-9: return ("" if s > 0 else "-") + "x^%d" % e
            return "%.3f%+.3fi" % (z.real, z.imag)
        bad.setdefault(m % 5, []).append((m, h, [rep(z) for z in got]))
for r in range(5):
    for t in bad[r][:3]: print(r, t)
