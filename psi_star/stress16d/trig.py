"""Round 16d, block 3 (Priority 2): the rigid half t on the radius (v74 §0 item 5).
t(-e^{-eps}) = (p;p^2) sum_k p^{2k^2+3k+1}/((p^2;p^2)_k (1 - p^{2k+1})), p = e^{-eps} (Theorem 42 of v60 as quoted in v74 §2 item 3);
W(-e^{-eps}) from its definition (my round 15e w74.W: s0 + (-R;R^2) m(-R)). Claims: t ~ (sqrt2/(5^{1/4} phi)) e^{-pi^2/(20 eps)}
and W t -> 2/sqrt5, phi = (sqrt5 - 1)/2. Rate: (ratio - 1)/eps and its Richardson limit."""
import os, sys, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "stress15e"))
import mpmath as mp
mp.mp.dps = 60
# my round 15e W, without its test block (the file runs its test at import): the definitions only
_src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "stress15e", "w74.py")).read()
w74 = type(sys)("w74")
exec(_src.split('print("== 15e.2')[0], w74.__dict__)
mp.mp.dps = 60
s5 = mp.sqrt(5); phi = (s5 - 1) / 2
A = mp.sqrt(2) / (mp.mpf(5) ** (mp.mpf(1) / 4) * phi)


def t(eps):
    p = mp.exp(-eps)
    s = mp.mpf(0); den = mp.mpf(1); k = 0
    while True:
        if k:
            den *= 1 - p ** (2 * k)
        term = p ** (2 * k * k + 3 * k + 1) / (den * (1 - p ** (2 * k + 1)))
        s += term
        if k > 10 and term < s * mp.mpf(10) ** -55:
            break
        k += 1
    return w74.qpi(p, p * p) * s


def main():
    T0 = time.time()
    print("== 16d.3 t on the radius (v74 §0 item 5) ==")
    rows = []
    for e in ("0.1", "0.05", "0.025", "0.0125", "0.00625", "0.003125"):
        eps = mp.mpf(e)
        tv = t(eps)
        r = tv * mp.exp(mp.pi ** 2 / (20 * eps)) / A
        Wv = w74.W(eps)
        rows.append((eps, r, Wv * tv))
        print("  eps = %-9s t/(A e^{-pi^2/(20 eps)}) = %s   W t = %s (2/sqrt5 = %s)   [%.0f s]" % (
            e, mp.nstr(r, 10), mp.nstr(Wv * tv, 10), mp.nstr(2 / s5, 10), time.time() - T0), flush=True)
    print("  rate: (ratio - 1)/eps =", ", ".join(mp.nstr((r - 1) / e, 6) for e, r, _ in rows))
    print("        (W t - 2/sqrt5)/eps =", ", ".join(mp.nstr((w - 2 / s5) / e, 6) for e, _, w in rows))
    # Richardson on the halving sequence for the limit of (ratio-1)/eps
    c = [(r - 1) / e for e, r, _ in rows]
    print("  Richardson (one step) of (ratio - 1)/eps:", ", ".join(mp.nstr(2 * c[i + 1] - c[i], 6) for i in range(len(c) - 1)))
    print("  control: the exponent pi^2/(24 eps) in place of pi^2/(20 eps): ratio at the last eps =",
          mp.nstr(rows[-1][1] * mp.exp(mp.pi ** 2 / (24 * rows[-1][0]) - mp.pi ** 2 / (20 * rows[-1][0])), 4))


if __name__ == "__main__":
    main()
