"""Round 24a, Priority 3: Observation M89 (v223), the arithmetic of the cut. Own code (mpmath)."""
import mpmath as mp
mp.mp.dps = 30
V = mp.clsin(2, mp.pi / 3); R = mp.mpf("0.48")
m = lambda s: mp.sqrt(1 + s * s)
need = lambda s: V * s / (2 * m(s) ** 2) - V / 36
G = lambda k, s: k * (1 - mp.log(k * m(s) / R))
print("== 24a.3 Observation M89 ==")
r1 = mp.findroot(need, 0.05); r2 = mp.findroot(need, 18)
print("  need > 0 on (%.4f, %.3f) (text (0.056, 17.94)); need(1) = %.4f (text 0.2255)" % (r1, r2, need(1)))
k = mp.e * R / m(r2)
print("  one cut: kappa <= eR/m(17.94) = %.4f (text 0.0726); G_kappa(1) = %.4f (text 0.1846), short by %.4f (text 0.0409)" % (k, G(k, 1), need(1) - G(k, 1)))
# smallest R for which one kappa works: G_{eR/m(r2)}(1) = need(1)
Rs = mp.findroot(lambda Rv: (mp.e * Rv / m(r2)) * (1 - mp.log(mp.e * Rv / m(r2) * m(1) / Rv)) - need(1), 0.6)
print("  one J would need R >= %.4f (text 0.586)" % Rs)
def minmargin(k, a, b, n=4000):
    best = (9, 0)
    for i in range(n + 1):
        s = a + (b - a) * mp.mpf(i) / n
        v = G(k, s) - need(s)
        if v < best[0]: best = (v, s)
    return best
print("  two cuts: kappa2 = 0.15 on [0.37, 5]: min G - need = %.4f at sigma = %.2f (text 0.0107); kappa1 = 0.07 on [5, 17.94]: %.4f at %.2f (text 0.0013)" % (
    minmargin(mp.mpf("0.15"), mp.mpf("0.37"), 5) + minmargin(mp.mpf("0.07"), 5, r2)))
print("  between the cuts at sigma = 5: min over kappa in [0.07, 0.15] of G - need = %.4f (text 0.0107)" % min(G(mp.mpf("0.07") + mp.mpf("0.08") * i / 400, 5) - need(5) for i in range(401)))
s = mp.findroot(lambda x: x * (1 + x * x) - 18, 2.5)
print("  max need*m = %.4f at sigma = %.4f (text 0.3953); 0.9(1 + log(R/(0.9*0.40))) = %.4f (text 1.158)" % (need(s) * m(s), s, 0.9 * (1 + mp.log(R / (mp.mpf("0.9") * mp.mpf("0.40"))))))
