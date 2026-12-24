# 25a, Priority 2: v221 Corollaries 87, 88 and Observation M88, against exact p(n), V1(n), c(n).
#  Cor 88 (i) (proved in v225, Corollary 91): -2p(n) = C_J(n) + S6(n) + O(n^-1 e^{x}),  x = sqrt(Vn)/3,
#     S6(n) = 3^{-7/12} n^{-1/2} e^x cos(x + pi n/3 + pi/4);  also with C6_2 (the series of the sixth roots, two terms).
#  Cor 87 (a): |2P + theta4 O| = |v1(-q)| <= C t^-C e^{0.0023/t} at q = zeta e^{-tau}, |sigma| <= sqrt 15;
#         (b): -2P = (pi/tau)^{1/2} (-i/sqrt3) e^{-+ iV/(18 tau)} (sum d^-+_j tau^j + O(|tau|^J)) + O(t^-C e^{V/(72t)}).
#  M88: (a) the needed gain V (sigma/(2m) - m/36); (b) min |f| on the sides of larger rectangles; (c) the margin
#       pi|uh| - (R - |f(u)|) over |f(u)| <= R.
import pickle, math, time
import mpmath as mp
from large_n import CJ, J_of, EX, V, Bh
mp.mp.dps = 220
zeta = mp.exp(1j * mp.pi / 3)
dm = [mp.exp(1j * mp.pi / 4) * mp.mpf(3)**(-mp.mpf(1) / 12), mp.mpf("0.0776109559696") * (1 - 1j)]   # d^-_0, d^-_1 (v221, round 24b)
dp = [mp.mpf(0), mp.exp(1j * mp.pi / 4) * mp.mpf(3)**(mp.mpf(1) / 12)]                                # d^+_0 = 0, d^+_1

def S6(n):
    x = mp.sqrt(V * n) / 3
    return mp.mpf(3)**(-mp.mpf(7) / 12) / mp.sqrt(n) * mp.exp(x) * mp.cos(x + mp.pi * n / 3 + mp.pi / 4)

def C6(n, J):
    s = mp.fsum(dm[j] * Bh(-1j * V / 18, n, j) + dp[j] * Bh(1j * V / 18, n, j) for j in range(J))
    return 2 * mp.sqrt(mp.pi / 3) * mp.re(-1j * zeta**(-n) * s)

if __name__ == "__main__":
    t0 = time.time()
    print("== Corollary 88 (i): -2p(n) - C_J(n) - S6(n) in units n^-1 e^{sqrt(Vn)/3} ==")
    NS = sorted(set(int(round(30000 * (100000 / 30000)**(k / 19))) for k in range(20)))   # J <= 158 < 162 coefficients
    mx1 = mx2 = 0
    for n in NS:
        J = J_of(n); x = mp.sqrt(V * n) / 3
        base = -2 * mp.mpf(EX["p"][n]) - CJ(n, J)
        r1 = (base - S6(n)) * n * mp.exp(-x)
        r2 = (base - C6(n, 2)) * n * mp.exp(-x)
        q = C6(n, 1) / S6(n)
        mx1 = max(mx1, abs(r1)); mx2 = max(mx2, abs(r2))
        print("  n = %6d: (-2p - C_J - S6) n e^{-x} = %+.4f;  with C6_2 (d_0, d_1): %+.5f;  C6_1/S6 = %.6f" % (n, float(r1), float(r2), float(q)))
    print("  largest: %.4f with S6, %.5f with two terms of the sixth roots [%.0f s]" % (mx1, mx2, time.time() - t0))

    print("== Corollary 87 at q = zeta e^{-tau}, tau = t(1 + i sigma), from the exact coefficients to n = 160000 ==")
    mp.mp.dps = 60
    N = len(EX["p"]) - 1
    def ser(key, q):
        a = EX[key]; s = mp.mpc(0); qn = mp.mpc(1)
        for k in range(N + 1):
            if a[k]: s += a[k] * qn
            qn *= q
        return s
    for t in (mp.mpf("0.005"), mp.mpf("0.0025")):
        for sg in (-3.873, -3, -1, 0, 1, 3, 3.873):
            tau = t * (1 + 1j * mp.mpf(sg))
            q = zeta * mp.exp(-tau)
            v1m = ser("V1", -q)
            P = ser("p", q)
            lhs_a = t * mp.log(abs(v1m))
            if sg < 0:
                main = mp.sqrt(mp.pi / tau) * (-1j / mp.sqrt(3)) * mp.exp(-1j * V / (18 * tau)); d = dm
            elif sg > 0:
                main = mp.sqrt(mp.pi / tau) * (-1j / mp.sqrt(3)) * mp.exp(1j * V / (18 * tau)); d = dp
            else:
                main = None
            if main is not None:
                rel1 = abs(-2 * P / (main * d[0]) - 1) if d[0] != 0 else None
                rel2 = abs(-2 * P - main * (d[0] + d[1] * tau)) / abs(main * (d[0] + d[1] * tau))
                add = mp.exp(V / (72 * t)) / abs(main * (d[0] + d[1] * tau))
                print("  t = %s, sigma = %+.3f: t log|v1(-q)| = %+.5f (bound 0.0023 + t log(C t^-C));  -2P against two terms: relative error %.2e, |tau|^2 = %.1e, e^{V/(72t)}/main = %.1e"
                      % (mp.nstr(t, 3), sg, float(lhs_a), float(rel2), float(abs(tau))**2, float(add)))
            else:
                print("  t = %s, sigma = %+.3f: t log|v1(-q)| = %+.5f (bound 0.0023 + t log(C t^-C));  (b) gives no information at sigma = 0 (main term below e^{V/(72t)})"
                      % (mp.nstr(t, 3), sg, float(lhs_a)))
    print("  [%.0f s]" % (time.time() - t0))

    print("== Observation M88 ==")
    mp.mp.dps = 30
    g = lambda s: V * (s / (2 * mp.sqrt(1 + s * s)) - mp.sqrt(1 + s * s) / 36)
    smax = mp.findroot(lambda s: mp.diff(g, s), 2.5)
    print("  (a) max of V(sigma/(2m) - m/36) = %s at sigma = %s (text 0.3953 at 2.494); zero at sigma = %s (text 17.94)"
          % (mp.nstr(g(smax), 6), mp.nstr(smax, 6), mp.nstr(mp.findroot(g, 18), 6)))
    from cert_P269 import fm
    def side_min(L, B, R, T):
        out = []
        for (P0, P1) in ((complex(L, B), complex(L, T)), (complex(L, B), complex(R, B)), (complex(R, B), complex(R, T)), (complex(L, T), complex(R, T))):
            best = 9
            for k in range(1501):
                best = min(best, float(abs(fm(mp.mpc(P0 + (P1 - P0) * k / 1500)))))
            out.append(best)
        # winding number on the boundary
        pts = [complex(L, B) + (complex(R, B) - complex(L, B)) * k / 1500 for k in range(1500)] + \
              [complex(R, B) + (complex(R, T) - complex(R, B)) * k / 1500 for k in range(1500)] + \
              [complex(R, T) + (complex(L, T) - complex(R, T)) * k / 1500 for k in range(1500)] + \
              [complex(L, T) + (complex(L, B) - complex(L, T)) * k / 1500 for k in range(1501)]
        vals = [complex(fm(mp.mpc(p))) for p in pts]
        w = sum(math.atan2((vals[k + 1] / vals[k]).imag, (vals[k + 1] / vals[k]).real) for k in range(len(vals) - 1)) / (2 * math.pi)
        return out, w
    text = {(-1.42, -1.1): (0.3866, 0.4286, 0.4655, 0.4807, 0.4737), (-1.43, -1.1): (0.3948, 0.4286, 0.4655, 0.4807, 0.4423),
            (-1.44, -1.1): (0.4029, 0.4286, 0.4655, 0.4807, 0.4109), (-1.45, -1.1): (0.4111, 0.4286, 0.4655, 0.4807, 0.3795),
            (-1.48, -1.1): (0.4354, 0.4286, 0.4655, 0.4807, 0.2852), (-1.48, -1.2): (0.4354, 0.5017, 0.4655, 0.4807, 0.2852),
            (-1.52, -1.4): (0.4675, 0.6621, 0.4655, 0.4807, 0.1596)}
    print("  (b) rectangle [L, 0.55] x [B, 1.0]: min |f| on left, bottom, right, top; pi * dist(G, uh = 0); winding")
    worst = 0
    for (L, B), tx in text.items():
        mins, w = side_min(L, B, 0.55, 1.0)
        dist = math.pi * (L + math.pi / 2)
        worst = max(worst, max(abs(a - b) for a, b in zip(mins + [dist], tx)))
        print("      [%.2f, 0.55] x [%.1f, 1.0]: %.4f %.4f %.4f %.4f | %.4f | winding %.3f   (text %s)" % (L, B, *mins, dist, w, tx))
    print("      largest difference from the table: %.5f" % worst)
    # (c) the margin pi|uh| - (R - |f(u)|) over the points with |f(u)| <= R
    for (L, B, R) in ((-1.44, -1.1, 0.40), (-1.48, -1.2, 0.43), (-1.52, -1.4, 0.46)):
        best = 9
        for i in range(241):
            for j in range(241):
                u = complex(L + (0.55 - L) * i / 240, B + (1.0 - B) * j / 240)
                F = abs(complex(fm(mp.mpc(u))))
                if F <= R:
                    best = min(best, math.pi * abs(u + math.pi / 2) - (R - F))
        print("  (c) R = %.2f, left side %.2f, bottom %.1f: smallest pi|uh| - (R - |f|) on a 241 x 241 grid = %.3f (text 0.519, 0.436, 0.358 in this order)" % (R, L, B, best))
    print("[%.0f s]" % (time.time() - t0))
