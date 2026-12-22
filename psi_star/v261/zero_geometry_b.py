import mpmath as mp, sys
mp.mp.dps = 60
def roots(h, j):
    Q = mp.expjpi(mp.mpf(2*j)/h); d = (h-1)//2; a = []; qq = mp.mpc(1)
    for m in range(d+1):
        a.append(Q**(m*m)/qq); qq *= 1 - Q**(m+1)
    return mp.polyroots(a[::-1], maxsteps=2000, extraprec=400)
bad = []
for h in list(range(35, 72, 2)) + [81, 91, 101, 111]:
    out = []
    for j in (1, 2):
        r = roots(h, j); nin = sum(1 for x in r if abs(x) < 1)
        gap = min(abs(x*mp.conj(y) - 1) for x in r for y in r)
        near = sorted(r, key=lambda x: abs(abs(x) - 1))[:2]
        out.append("j=%d: inside %d, gap*h %.2f, nearest |x|-1, arg/2pi: %s" % (j, nin, float(gap)*h, ", ".join("%+.3f@%.3f" % (float(abs(x) - 1), float(mp.arg(x)/(2*mp.pi)) % 1) for x in near)))
        if j == 1 and nin != h//5: bad.append(h)
    print("h=%3d floor(h/5)=%2d | %s" % (h, h//5, " | ".join(out)), flush=True)
print("j=1: inside count differs from floor(h/5) at h =", bad)
