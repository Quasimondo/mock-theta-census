"""Round 16c, block 1: Observation M15 (v105) for k = 3 to Q^600 and k = 4 to Q^200.

Own code. Route: the rule of v101 term by term, as in my round 15d (m15.py: the chains, phi_alpha and psi_m from their
definitions, 2u_j, the negative cone sums), regrouped for speed:
  1. every term of the rule is (-1)^j [bin] [c; j] Q^{base} u_{j-c-a} Q^{-b} (times Q^{j-c-a} for A_alpha), with the
     monomial c q^b x^a of phi_alpha (A) or psi_m (B);
  2. the factor that does not depend on the monomial, (-1)^j [bin] [c; j] Q^{base}, is summed over the chains and j into
     S_kappa = sum (...)/(Q)_c, kappa = c - j, once per (k, l, family), as series truncated to the order needed;
  3. the Gaussian binomials [c; j] are built row by row by Pascal's rule, truncated;
  4. then rule = sum over the monomials and kappa of coef Q^{-b} (Q^{-a} for A; the Q^{-kappa} is in S_kappa) S_kappa u_{-kappa-a}.
This is mathematically the same sum as round 15d; only the order of summation and the truncation differ. Checked against
round 15d's rule_series at Q^60 first (all components of k = 2, 3, 4).
"""
import sys, os, time, functools
print = functools.partial(print, flush=True)
HERE = os.path.dirname(os.path.abspath(__file__))
for d in ("stress15d", "stress13d", "stress14b", "stress13c"):
    sys.path.insert(0, os.path.join(HERE, "..", d))
import flint
from lp import L, ONE, ZERO
import m15
from m15 import trunc, mul, invpoch, rule_coeffs, phi, psi, monomials, two_u_all, cone_minus, rule_series

P = flint.fmpz_poly
T0 = time.time()
_gbt = {}


def gbt(c, j, W):
    """[c; j] as a series mod Q^W"""
    key = (c, j, W)
    if key in _gbt:
        return _gbt[key]
    if j < 0 or j > c:
        return ZERO
    if W <= 0:
        return ZERO
    # (Q^{c-j+1};Q)_j / (Q)_j truncated
    a = [0] * W; a[0] = 1
    for i in range(1, j + 1):
        k = c - j + i
        if k < W:
            for t in range(W - 1, k - 1, -1):
                a[t] -= a[t - k]
    for i in range(1, j + 1):
        if i < W:
            for t in range(i, W):
                a[t] += a[t - i]
    r = L(0, P(a))
    if len(_gbt) < 200000:
        _gbt[key] = r
    return r


def S_kappa(k, l, bfam, W, vmin):
    """{kappa: S_kappa} with S_kappa = sum over chains, j = c - kappa of sign [bin] [c;j] Q^{base'}/(Q)_c, mod Q^W.
    The chains are taken in order of c, and the row ([c; j])_j mod Q^W is built by Pascal's rule
    [c; j] = [c-1; j-1] + Q^j [c-1; j] as the loop goes."""
    chains = rule_coeffs(k, l, bfam, W + 50, 80)
    byc = {}
    for c, m, e0, bin_ in chains:
        byc.setdefault(c, []).append((m, e0, bin_))
    acc = {}
    row = [ONE]
    cmax = max(byc) if byc else 0
    for c in range(0, cmax + 1):
        if c:
            new = [ONE]
            for j in range(1, c):
                new.append(trunc(row[j - 1] + row[j].shift(j), W))
            new.append(ONE)
            row = new
        for m, e0, bin_ in byc.get(c, []):
            for j in range(0, c + 1):
                base = e0 + j * (j - 1) // 2 + (1 - m) * j + (j - c if bfam else 0)
                win = W - base - bin_.e
                if win <= 0:
                    continue
                t = mul(trunc(bin_.shift(-bin_.e), win), trunc(row[j], win), win).shift(base + bin_.e)
                if t.iszero():
                    continue
                if (j % 2) ^ bfam:
                    t = -t
                key = (c - j, c)
                acc[key] = acc[key] + t if key in acc else t
    S = {}
    for (ka, c), poly in acc.items():
        if poly.iszero():
            continue
        v = mul(trunc(poly, W + 5), invpoch(c, max(W, 1) + 5), W)
        S[ka] = S[ka] + v if ka in S else v
    return S, len(chains)


def rule_fast(k, l, fam, mono, two_u, N, Scache):
    bfam = 1 if fam == "A" else 0
    extra = max(b + (a if bfam else 0) for (a, b) in mono) if mono else 0
    assert extra <= 20, extra
    vmin = min(u.e for u in two_u.values() if not u.iszero())
    W = N + 20 + max(0, -vmin) + 5          # one window for all monomials, so S_kappa is shared by all alpha
    key = (k, l, bfam, W)
    if key not in Scache:
        Scache[key] = S_kappa(k, l, bfam, W, vmin)
    S, nch = Scache[key]
    tot = ZERO
    for (a, b), coef in mono.items():
        for ka, s in S.items():
            idx = -ka - a
            sh = -b - (a if bfam else 0)
            if idx not in two_u:
                assert s.iszero() or s.e + sh >= N, (idx, s.e)
                continue
            uu = two_u[idx]
            if uu.iszero() or s.e + sh + uu.e >= N:
                continue
            tot = tot + mul(s.shift(sh), uu, N) * coef
    return trunc(tot, N), nch


def identities(k, N, phis, psis, Scache, check_old=False, log=print, ls=None):
    p = 2 * k + 3
    two_u = two_u_all(N + 10, -(N + 2 * k + 30), 8)
    good = total = 0
    for l in (ls or range(1, k + 1)):
        be = 2 * k - 2 * l + 1
        for al in range(1, 2 * k + 2, 2):
            t1 = time.time()
            cm = cone_minus(k, al, be, N)
            res = []
            for fam in ("A", "B"):
                if fam == "A":
                    mono = phis[al]
                    dd = (al - be) // 2
                    lp = ZERO
                    for i in range(1, dd):
                        lp = lp + L.mono(i * (dd - i))
                    rhs = trunc(cm - lp * 2, N)
                else:
                    mono = psis[(p - al) // 2]
                    ee = (be - al) // 2
                    lp = ZERO
                    for i in range(0, ee + 1):
                        lp = lp + L.mono(i * (ee - i))
                    rhs = trunc(-cm + lp * 2, N)
                lhs, nch = rule_fast(k, l, fam, mono, two_u, N, Scache)
                g = (lhs == rhs)
                if check_old:
                    old = rule_series(k, l, fam, mono, two_u, N)
                    res.append("%s %s (= round 15d: %s)" % (fam, g, old == lhs))
                else:
                    res.append("%s %s" % (fam, g))
                total += 1; good += g
            log("  k=%d l=%d alpha=%d (beta=%d): %s  [%.0f s for the component, %.0f s total]" % (
                k, l, al, be, ", ".join(res), time.time() - t1, time.time() - T0))
    return good, total


def main(which):
    phis = {al: monomials(phi(al)) for al in (1, 3, 5, 7, 9, 11)}
    psis = {m: monomials(psi(m)) for m in range(1, 7)}
    Scache = {}
    if which == "check":
        print("== 16c.1 check against round 15d's rule at Q^60 (k = 2, 3 all components; k = 4, l = 1) ==")
        for k in (2, 3, 4):
            g, t = identities(k, 60, phis, psis, Scache, check_old=True, ls=(1,) if k == 4 else None)
            print("  k=%d: %d/%d identities hold" % (k, g, t))
    elif which == "k3":
        print("== 16c.1 Observation M15, k = 3 to Q^600 ==")
        g, t = identities(3, 600, phis, psis, Scache)
        print("  k=3: %d/%d identities hold  [%.0f s]" % (g, t, time.time() - T0))
    elif which == "k4":
        print("== 16c.1 Observation M15, k = 4 to Q^200 ==")
        g, t = identities(4, 200, phis, psis, Scache)
        print("  k=4: %d/%d identities hold  [%.0f s]" % (g, t, time.time() - T0))
    elif which == "k4big":
        print("== 16c.1 Observation M15, k = 4 to Q^400 (beyond the brief) ==")
        g, t = identities(4, 400, phis, psis, Scache)
        print("  k=4: %d/%d identities hold  [%.0f s]" % (g, t, time.time() - T0))
    elif which == "k5":
        print("== 16c.1 Observation M15, k = 5 to Q^150 (beyond the brief; v105 states M15 for all k) ==")
        g, t = identities(5, 150, phis, psis, Scache)
        print("  k=5: %d/%d identities hold  [%.0f s]" % (g, t, time.time() - T0))
    elif which == "ctrl":
        print("== 16c.1 control: k = 3, l = 1, alpha = 5, B with the cone of beta - 2, to Q^200 ==")
        k, l, al = 3, 1, 5
        be = 2 * k - 2 * l + 1
        two_u = two_u_all(210, -240, 8)
        lhs, _ = rule_fast(k, l, "B", psis[(2 * k + 3 - al) // 2], two_u, 200, Scache)
        ee = (be - al) // 2
        lp = ZERO
        for i in range(0, ee + 1):
            lp = lp + L.mono(i * (ee - i))
        print("  wrong cone agrees: %s; right cone agrees: %s" % (lhs == trunc(-cone_minus(k, al, be - 2, 200) + lp * 2, 200),
                                                              lhs == trunc(-cone_minus(k, al, be, 200) + lp * 2, 200)))


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "check")
