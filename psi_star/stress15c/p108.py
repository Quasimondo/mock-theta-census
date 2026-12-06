"""Round 15c, block 3: Lemma P108 (v135), the six sums (q-Gauss and two three-term relations), exactly as series in
r = Q^{1/2}, for a = -6 .. 6, to r^400. Pi_r = (-r;Q)_inf/(Q)_inf, Pi_Q = (-Q;Q)_inf/(Q)_inf (read off from the table
of the proof). Own code (round 15c t125 helpers)."""
import time
from t125 import L, ONE, ZERO, trunc, mul, invpoch_r, poch_r, P

T0 = time.time()
N = 400


def inv_inf():
    return invpoch_r(N // 2 + 2, N + 20)


def poch_inf(a_e, sign):
    return trunc(poch_r(a_e, sign, (N + 20) // 2 + 2), N + 20)


def ip(n):
    return invpoch_r(n, N + 60) if n >= 0 else ZERO


PIr = mul(poch_inf(1, -1), inv_inf(), N + 20)
PIQ = mul(poch_inf(2, -1), inv_inf(), N + 20)


def S(kind, a):
    tot = ZERO
    for i in range(-30, 60):
        if kind == "D":
            if i - a < 0 or i + a < 0: continue
            t = poch_r(1, -1, i).shift(i * i); d1, d2 = i - a, i + a
        elif kind == "V":
            if i - a < 0 or i + a + 1 < 0: continue
            t = poch_r(1, -1, i + 1).shift(i * i); d1, d2 = i - a, i + a + 1
        elif kind == "H":
            if i - a < 0 or i + a + 1 < 0 or i < 0: continue
            t = (poch_r(1, -1, i) * (1 - L.mono(4 * i + 2))).shift(i * i - 2 * i); d1, d2 = i - a, i + a + 1
        elif kind == "S":
            if i - a < 0 or i + a + 1 < 0: continue
            t = poch_r(2, -1, i).shift(i * (i + 1)); d1, d2 = i - a, i + a + 1
        elif kind == "E":
            if i - a < 0 or i + a < 0: continue
            t = poch_r(2, -1, i).shift(i * (i - 1)); d1, d2 = i - a, i + a
        else:  # K
            if i - a < 0 or i + a < 0: continue
            t = (poch_r(2, -1, i) * (1 - L.mono(2 * i))).shift(i * (i - 3)); d1, d2 = i - a, i + a
        if t.iszero() or t.e > N + 40:
            continue
        tot = tot + mul(mul(t, ip(d1), N + 60), ip(d2), N + 60)
    return trunc(tot, N)


def rhs(kind, a):
    m = lambda e: L.mono(e)
    if kind == "D": f, Pi = m(a * a), PIr
    elif kind == "V": f, Pi = m(a * a) + m((a + 1) ** 2), PIr
    elif kind == "H": f, Pi = m((a - 1) ** 2 - 1) + m(a * a - 1) + m((a + 1) ** 2 - 1) + m((a + 2) ** 2 - 1), PIr
    elif kind == "S": f, Pi = m(a * (a + 1)), PIQ
    elif kind == "E": f, Pi = m(a * (a - 1)) + m(a * (a + 1)), PIQ
    else: f, Pi = m((a - 1) * (a - 2) - 2) + m(a * (a - 1) - 2) + m(a * (a + 1) - 2) + m((a + 1) * (a + 2) - 2), PIQ
    return trunc(mul(f, Pi, N + 10), N)


ok = True
print(f"== 15c.3 Lemma P108, a = -6..6, to r^{N} (Q^{N // 2}) ==")
for kind in "DVHSEK":
    bad = [a for a in range(-6, 7) if not (S(kind, a) == rhs(kind, a))]
    ok &= not bad
    print(f"  ({kind}): failures at a = {bad}")
# control: (H) with one of its four powers dropped
ctl = S("H", 2) == trunc(mul(L.mono(3) + L.mono(8) + L.mono(15), PIr, N + 10), N)
print("  control ((H) with a power dropped) wrongly agrees:", ctl)
print("15c.3 results:", ok and not ctl, f"({time.time() - T0:.0f}s)")
