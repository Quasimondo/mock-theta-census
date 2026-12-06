"""Round 15d, block 2: Lemma 3.1 of Bringmann-Lovejoy-Rolen as quoted in v105 §1: the two Bailey pairs, exactly.
a = 1: beta_n = H_n(k,l;1;q) (n >= 1), beta_0 = 0, alpha_n = -q^{(k+1)n^2-n}(1-q^{2n}) sum_{nu=-n}^{n-1} (-1)^nu q^{-(p'nu^2+beta nu)/2};
a = q: beta_n = H_n(k,l;0;q), alpha_n = (1-q^{2n+1})/(1-q) q^{(k+1)n^2+kn} sum_{|nu|<=n} (-1)^nu q^{-(p'nu^2+beta nu)/2}.
Bailey pair relative to a: beta_n = sum_{r<=n} alpha_r/((q)_{n-r}(aq)_{n+r}); checked after multiplication by (q)_{2n} (a = 1)
resp. (q)_{2n+1}/(1-q) (a = q), as identities of Laurent polynomials, n <= 12, k = 2, 3, 4, all l. Own code."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "stress13d"))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "stress14b"))
from lp import L, gb, poch, ONE, ZERO
from cor6 import H

ok = True; cnt = 0
for k in (2, 3, 4):
    pp = 2 * k + 1
    for l in range(1, k + 1):
        be = 2 * k - 2 * l + 1
        def S(n, lo, hi):
            s = ZERO
            for nu in range(lo, hi + 1):
                t = L.mono(-(pp * nu * nu + be * nu) // 2)
                s = s + (t if nu % 2 == 0 else -t)
            return s
        for n in range(0, 13):
            # a = 1
            lhs = (H(k, l, 1, n) if n >= 1 else ZERO) * poch(2 * n)
            rhs = ZERO
            for r in range(0, n + 1):
                if r == 0:
                    continue  # alpha_0 = 0 (factor 1 - q^0)
                al = -(S(r, -r, r - 1) * (1 - L.mono(2 * r))).shift((k + 1) * r * r - r)
                rhs = rhs + al * gb(2 * n, n - r)
            ok1 = lhs == rhs
            # a = q
            lhs = H(k, l, 0, n) * poch(2 * n + 1)   # times (1 - q) on both sides
            rhs = ZERO
            for r in range(0, n + 1):
                al = (S(r, -r, r) * poch(2 * r + 1).divexact(poch(2 * r))).shift((k + 1) * r * r + k * r)   # (1-q^{2r+1}) * ...
                rhs = rhs + al * gb(2 * n + 1, n - r)
            ok2 = lhs == rhs
            if not (ok1 and ok2): print('  fail', k, l, n, ok1, ok2)
            ok &= ok1 and ok2
            cnt += 2
print(f"== 15d.2 Lemma 3.1 (the two Bailey pairs), {cnt} identities (k = 2, 3, 4, all l, n <= 12): {ok}")
print("15d.2 results:", ok)
