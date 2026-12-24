# 26b, Priority 1: v103 Observation M14 (k = 2): (Q)_inf A*, (Q)_inf B* are the theta series of the table, to Q^N (text: 300).
# The split (v103 section 1): u_{-kappa} = a_kappa u_0 + b_kappa u_{-1} + c_kappa, a_0 = 1, a_1 = 0, b_0 = 0, b_1 = 1,
# x_{kappa+2} = Q^{kappa+2} x_kappa + Q x_{kappa+1}; A*, B* = the rule of v101 with u_{-kappa} replaced by a_kappa, b_kappa.
# f(a) = sum_s (-1)^s Q^{(35 s^2 + a s)/2}. Modulo two primes near 2^62 (with the working precision as in p1_M11.py).
import sys, time
from p1_M11 import S, mono, poch, ipoch, qbin, tuples_needed, _poch, _ipoch, _qb

def f(a, N):
    out = S.zero(); s = -200
    for s in range(-200, 201):
        e2 = 35 * s * s + a * s
        if e2 % 2: raise ValueError
        e = e2 // 2
        if -5 <= e <= N + 5: out = out + mono(e, 1 if s % 2 == 0 else -1)
    return out

TABLE = {  # (fam, l): ((Q)_inf A*, (Q)_inf B*) as lists of (coefficient, Q-shift, a)
    ("F1", 1): ([(1, 0, 1), (1, 3, 29)], [(-1, 0, 15)]),
    ("F1", 2): ([(-1, 1, 15)], [(1, 0, 13), (-1, 2, 27)]),
    ("F3", 1): ([(-1, 0, 11), (1, 3, 31)], [(1, 1, 25)]),
    ("F3", 2): ([(1, 2, 25)], [(-1, -1, 3), (1, 0, 17)]),
}

if __name__ == "__main__":
    t0 = time.time(); N = int(sys.argv[1]) if len(sys.argv) > 1 else 600
    from sympy import prevprime
    primes = [prevprime(2**62), prevprime(prevprime(2**62))]
    tups = {}; dm = 0
    for l in (1, 2):
        for b in (0, 1):
            tups[(l, b)] = tuples_needed(2, l, b, N + 5); dm = max(dm, tups[(l, b)][1])
    allok = {}
    for p in primes:
        S.p = p; S.N = N + dm + 10; _poch.clear(); _ipoch.clear(); _qb.clear()
        cmax = max(c for t in tups.values() for (_, _, _, c, _) in t[0]) + 3
        a = [mono(0), S.zero()]; bb = [S.zero(), mono(0)]
        for k in range(cmax): a.append(mono(k + 2) * a[k] + mono(1) * a[k + 1]); bb.append(mono(k + 2) * bb[k] + mono(1) * bb[k + 1])
        inf = poch(S.N)
        for (fam, l), (ta, tb) in TABLE.items():
            b = 0 if fam == "F1" else 1
            out = []
            for X in (a, bb):
                tot = S.zero()
                for ns, cs, m, c, e0 in tups[(l, b)][0]:
                    inner = S.zero()
                    for j in range(c + 1):
                        if b == 0: inner = inner + qbin(c, j) * mono(j * (j - 1) // 2 + (1 - m) * j, (-1)**j) * X[c - j]
                        else: inner = inner + qbin(c, j) * mono(j * (j - 1) // 2 + (1 - m) * j + j - c - 1, (-1)**j) * X[c - j + 1]
                    tot = tot + mono(e0) * ipoch(c) * inner
                if b == 1: tot = -tot
                out.append(inf * tot)
            if (fam, l) == ("F1", 1):
                ctrl = out[0] - f(1, N + 5)
                allok.setdefault(("control", 1, "A* against f(1) alone (must be False)"), []).append(all(x % p == 0 for x in ctrl.coeff_list(-10, N - 5)))
            for X, tab, name in ((out[0], ta, "A*"), (out[1], tb, "B*")):
                pred = S.zero()
                for (cf, sh, aa) in tab: pred = pred + mono(sh, cf) * f(aa, N + 5)
                d = (X - pred)
                ok = all(x % p == 0 for x in d.coeff_list(-10, N - 5))
                allok.setdefault((fam, l, name), []).append(ok)
        # control: the first entry without its second theta series must fail
        X = None
    for key, v in allok.items():
        print("M14 %s l = %d: (Q)_inf %s = the theta series of the table, to Q^%d, both primes: %s" % (key[0], key[1], key[2], N - 5, all(v)))
    print("[%.0f s]" % (time.time() - t0))
