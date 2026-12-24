"""Round 24c, Priority 1: the special points.
- A = 0 at z = 1 (5 | m, h = +-2 mod 5): what F does there (Corollary 96 excludes it).
- v237 Theorem 249: F(zeta; zeta e^{-t}) at 5 | m, h = +-1 mod 5, against
  (2 pi m^2 t/beta)^{1/2} e^{pi^2/(60 m^2 t)} (g(y)/m^2) (z dA/dz)(zeta), y = phi^{-1/m}; m = 5: |.| constant 0.4588292975.
- v241 Theorem 259: psi0(zeta e^{-t}) = q F(q; q): (a) odd m, the leading term with V1 = y zeta A(h/m; zeta), and the table of
  the four classes mod 5; (b) even m, the finite sum."""
import time
import mpmath as mp
from zfam import *

T0 = time.time()
pr = lambda s: print(s, flush=True)
mp.mp.dps = 40
phi = (1 + mp.sqrt(5)) / 2
pr("== 24c.1 the special points ==")
pr("-- A = 0 at z = 1, 5 | m, h = +-2 mod 5: |A|, and t log|F| against pi^2/60 / m^2 (the growth rate if A != 0) --")
for m, h in ((5, 2), (5, 3), (15, 2), (15, 7), (25, 2), (25, 3)):
    info = lead(h, m, "0", mp.mpf("0.001"))
    out = []
    for Tv in ("0.04", "0.02", "0.01", "0.005"):
        T = mp.mpf(Tv); t = T / m ** 2
        mp.mp.dps = int(30 + (mp.pi ** 2 / 60 / T) / 2.3 * 1.3)
        F, _ = Fser(mp.mpc(1), e(mp.mpf(h) / m) * mp.exp(-t), mp.mp.dps - 10)
        scale = abs((2 * mp.pi / (m ** 2 * t * info["beta"])) ** 0.5 * mp.exp(info["Vs"] / T))
        out.append((Tv, float(abs(F)), float(abs(F) / (t * scale))))
        mp.mp.dps = 40
    pr("  m = %2d h = %d: |A(h/m; 1)| = %.1e; " % (m, h, float(abs(info["A"]))) + "  ".join("T=%s: |F| = %.4g, |F|/(t |pref e^{V/T}|) = %.4f" % o for o in out))
pr("   (|F|/(t |prefactor e^{V/T}|) bounded: with A = 0 the next Laplace term, of relative size t, is what is left)")

pr("-- v237 Theorem 249: F(zeta; zeta e^{-t}) / [ (2 pi m^2 t/beta)^{1/2} e^{pi^2/(60 m^2 t)} (g(y)/m^2) (z dA/dz)(zeta) ] - 1, and |F|/(t^{1/2} e^{pi^2/(60 m^2 t)}) --")
pr("   z dA/dz is the derivative along the saddle branch y = y(z), (z/y) dy/dz = -1/beta (my first version took y fixed and missed the target by a factor 0.6-1.6)")
for m, h in ((5, 1), (5, 4), (15, 1), (15, 4), (25, 1), (25, 6), (35, 4)):
    zeta = e(mp.mpf(h) / m); y = phi ** (-mp.mpf(1) / m); w = 1 / phi; beta = (1 + 2 * w) / (1 + w)
    g = gfac(h, m, y); zA = amp_dz_total(h, m, zeta, y, beta)
    A0 = amp(h, m, zeta, y)
    out = []
    for Tv in ("0.04", "0.02", "0.01", "0.005"):
        T = mp.mpf(Tv); t = T / m ** 2
        mp.mp.dps = int(30 + (mp.pi ** 2 / 60 / T) / 2.3 * 1.3)
        F, _ = Fser(zeta, zeta * mp.exp(-t), mp.mp.dps - 10)
        pred = (2 * mp.pi * m ** 2 * t / beta) ** 0.5 * mp.exp(mp.pi ** 2 / (60 * m ** 2 * t)) * g / m ** 2 * zA
        out.append((Tv, float(abs(F / pred - 1)), float(abs(F) / (t ** 0.5 * mp.exp(mp.pi ** 2 / (60 * m ** 2 * t))))))
        mp.mp.dps = 40
    extra = ""
    if m == 5:
        extra = " (text: (pi/25)^{1/2} phi^{1/5} 2 sin(pi/5) = %s)" % mp.nstr((mp.pi / 25) ** 0.5 * phi ** (mp.mpf(1) / 5) * 2 * mp.sin(mp.pi / 5), 10)
    pr("  m = %2d h = %d: |A(h/m; zeta)| = %.1e, |pred coefficient| = %.6f%s; " % (m, h, float(abs(A0)), float(abs((2 * mp.pi * m ** 2 / beta) ** 0.5 * g / m ** 2 * zA)), extra) +
       "  ".join("T=%s: |F/pred-1| %.1e, |F|/(t^1/2 e^..) %.6f" % o for o in out))

pr("-- v241 Theorem 259 (a): psi0(zeta e^{-t}) = q F(q; q) against (2 pi/(m^2 t beta))^{1/2} e^{pi^2/(60 m^2 t)} g(y) V1, V1 = y zeta A(h/m; zeta) --")
for m, h in ((1, 0), (3, 1), (7, 2), (9, 2), (11, 3), (13, 5), (5, 2), (15, 2), (25, 7), (5, 1), (15, 4)):
    zeta = e(mp.mpf(h) / m); y = phi ** (-mp.mpf(1) / m); w = 1 / phi; beta = (1 + 2 * w) / (1 + w)
    g = gfac(h, m, y); V1 = y * zeta * amp(h, m, zeta, y)
    cls = "m = +-1" if m % 5 in (1, 4) else ("m = +-2" if m % 5 in (2, 3) else ("5|m, h = +-2" if h % 5 in (2, 3) else "5|m, h = +-1"))
    out = []
    for Tv in ("0.02", "0.01", "0.005"):
        T = mp.mpf(Tv); t = T / m ** 2
        mp.mp.dps = int(30 + (mp.pi ** 2 / 60 / T) / 2.3 * 1.3)
        q = zeta * mp.exp(-t)
        F, _ = Fser(q, q, mp.mp.dps - 10)
        psi0 = q * F
        pred = (2 * mp.pi / (m ** 2 * t * beta)) ** 0.5 * mp.exp(mp.pi ** 2 / (60 * m ** 2 * t)) * g * V1
        if abs(V1) > 1e-20:
            out.append("T=%s: |psi0/pred - 1| = %.1e" % (Tv, float(abs(psi0 / pred - 1))))
        else:
            # fourth row: psi0 -> -(psi0)_[m](zeta) = -sum_{n<m} zeta^{(n+1)(n+2)/2}(-zeta;zeta)_n
            mp.mp.dps = 40
            s = mp.mpc(0); p = mp.mpc(1); qn = mp.mpc(1)
            for n in range(m):
                s += zeta ** ((n + 1) * (n + 2) // 2) * p
                qn *= zeta; p *= (1 + qn)
            out.append("T=%s: |psi0 + (psi0)_[m](zeta)|/t = %.4f" % (Tv, float(abs(psi0 + s) / t)))
        mp.mp.dps = 40
    pr("  m = %2d h = %d [%s]: |g V1|/(m/2)^{1/2} = %.6f;  " % (m, h, cls, float(abs(g * V1) / mp.sqrt(mp.mpf(m) / 2))) + "  ".join(out))
pr("   table of the text: 1/phi = 0.618034 (m = +-1 mod 5), 1 (m = +-2), (sqrt5/phi)^{1/2} = %s (5 | m, h = +-2), 0 (5 | m, h = +-1)" % mp.nstr(mp.sqrt(mp.sqrt(5) / phi), 6))
pr("-- v241 Theorem 259 (b): even m: |psi0(zeta e^{-t}) - sum_{n < m/2} zeta^{(n+1)(n+2)/2}(-zeta; zeta)_n| / t --")
for m, h in ((2, 1), (4, 1), (4, 3), (6, 5), (8, 3), (10, 1)):
    zeta = e(mp.mpf(h) / m)
    s = mp.mpc(0); p = mp.mpc(1); qn = mp.mpc(1)
    for n in range(m // 2):
        s += zeta ** ((n + 1) * (n + 2) // 2) * p
        qn *= zeta; p *= (1 + qn)
    out = []
    for Tv in ("0.04", "0.02", "0.01", "0.005"):
        t = mp.mpf(Tv) / m ** 2
        q = zeta * mp.exp(-t)
        F, _ = Fser(q, q, 30)
        out.append(float(abs(q * F - s) / t))
    pr("  m = %2d h = %d: " % (m, h) + "  ".join("%.4f" % x for x in out))
pr("  [%.0f s]" % (time.time() - T0))
