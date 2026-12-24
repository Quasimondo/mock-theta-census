"""Round 24b, Priority 2: v217 Theorem 230 (a) and Corollary 81 on the whole circle |q| = e^{-t}.
O(q) and theta4(q) summed in python-flint balls (precision from the size of the terms); theta in [0, pi] (the values at
-theta are the conjugates), step t/2. Outside the sectors (distance >= Lambda t from 0 and pi, Lambda = sqrt(224), and
>= lambda t from pi/2, lambda = sqrt(15)) Theorem 230 (a) says t log|O| <= pi^2/180 + C t^{1/2} log(1/t); Corollary 81 the
same for theta4 O outside the sectors at pi and pi/2 only."""
import math, time
from flint import acb, arb, ctx

T0 = time.time()
LAM = math.sqrt(224); lam = math.sqrt(15)
B = math.pi ** 2 / 180
print("== 24b.2 Theorem 230 (a), Corollary 81: the circle |q| = e^{-t} ==")
print("  pi^2/180 = %.5f; V/16 = %.5f (the size at q = +-i)" % (B, 1.0149416064096536 / 16))


def O_and_th4(q, prec_bits, t):
    ctx.prec = prec_bits
    tot = acb(0); poch = acb(1); q2 = q * q; q2m = acb(1); qm = acb(1); m = 0
    cutoff = math.sqrt(2 * (prec_bits * 0.7 + 40) / t) + 10
    while m < cutoff:
        tot += qm / poch
        m += 1
        qm *= q ** m
        q2m *= q2
        poch *= (1 - q2m)
    th = acb(1); k = 1
    while k * k * t < prec_bits * 0.7 + 40:
        th += 2 * (-1) ** k * q ** (k * k)
        k += 1
    return tot, th


for t in (0.05, 0.02, 0.01, 0.005):
    prec = int(64 + (math.pi ** 2 / 6 / t) / math.log(2) * 1.2)
    best_out = (-9, 0); best_sec = {}; best_c81 = (-9, 0)
    n = int(math.pi / (t / 2)) + 1
    for k in range(n + 1):
        th = math.pi * k / n
        ctx.prec = prec
        q = acb(arb(-t).exp() * arb(th).cos(), arb(-t).exp() * arb(th).sin())
        Ov, T4 = O_and_th4(q, prec, t)
        lo = float(abs(Ov).mid())
        if lo <= 0:
            continue
        val = t * math.log(lo)
        prod = abs(Ov * T4)
        vprod = t * math.log(float(prod.mid())) if float(prod.mid()) > 0 else -9
        d0 = th; dpi = math.pi - th; dh = abs(th - math.pi / 2)
        if d0 >= LAM * t and dpi >= LAM * t and dh >= lam * t:
            if val > best_out[0]:
                best_out = (val, th)
        else:
            key = "1" if d0 < LAM * t else ("-1" if dpi < LAM * t else "i")
            if val > best_sec.get(key, (-9, 0))[0]:
                best_sec[key] = (val, th)
        if dpi >= LAM * t and dh >= lam * t:
            if vprod > best_c81[0]:
                best_c81 = (vprod, th)
    slack = math.sqrt(t) * math.log(1 / t)
    print("  t = %.3f (%d points, %d bits): outside the sectors max t log|O| = %.5f at theta = %.4f (pi^2/180 = %.5f; t^{1/2} log(1/t) = %.3f);" % (
        t, n + 1, prec, best_out[0], best_out[1], B, slack))
    print("      Cor 81: max t log|theta4 O| outside the sectors at pi, pi/2: %.5f at theta = %.4f;  in the sectors: %s   [%.0f s]" % (
        best_c81[0], best_c81[1], ", ".join("%s: %.4f (theta %.3f)" % (k_, v[0], v[1]) for k_, v in sorted(best_sec.items())), time.time() - T0))
print("  (the largest values outside the sectors sit next to q = omega, where O ~ e^{pi^2/(180 tau)}: theta = 2pi/3 = %.4f)" % (2 * math.pi / 3))
