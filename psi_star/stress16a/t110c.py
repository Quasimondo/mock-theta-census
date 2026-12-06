"""Round 16a, block 6: Theorem 110 (b), (c) (v102), the kernel form of the rule of v101 for k = 2, 3, numerically.

Own code. u_j from the double sums of Theorem 94 (b) (t107.lattice). The chains (n_1 <= ... <= n_{k-1}), c, m, e0 and the
Gaussian binomials of v101 §1 from my round 15d (m15.rule_coeffs), evaluated at the numerical Q.
  L[g] = -(Q)^2 (1/2 pi i) oint_{|t|=r} theta(t^2)/theta(t)^2 g(t) dt,  theta(x) = (x;Q)(Q/x;Q),  r = |Q|^{1/2},
  trapezoid rule with 256 nodes (the integrand is holomorphic on |Q| < |t| < 1).
 b1  F_1 type: (1/(Q)_c) sum_j (-1)^j [c;j] Q^{j(j-1)/2 + (1-m)j} u_{j-c} = 1/2 (Q) Q^c/(Q)_c L[t^{-c} (tQ^{-m};Q)_m/(tQ^{c-m};Q)]
     for all (c, m) with c >= m >= 0, c <= 12
 b2  F_3 type: (1/(Q)_c) sum_j (-1)^j [c;j] Q^{j(j-1)/2 + (1-m)j + j-c-1} u_{j-c-1} = 1/2 (Q)/(Q)_c L[t^{-c-1}(tQ^{1-m};Q)_c/(t;Q)]
     for c >= m - 1 >= -1, c <= 12
 c   the full sums R_{k,l} (rule of v101) against the kernel form (c) for k = 2 (l = 1, 2), k = 3 (l = 1, 2, 3), and
     R^(3)_{k,l} likewise; for k = 2 also the single kernel K_{2,l} of v102 §0 item 5
 ctrl  b1 with (tQ^{-m};Q)_m replaced by (tQ^{1-m};Q)_m
At three Q.
"""
import sys, os, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress15d"))
sys.path.insert(0, os.path.join(HERE, "..", "stress13d"))
sys.path.insert(0, os.path.join(HERE, "..", "stress14b"))
import mpmath as mp
from mpmath import mpf, mpc
from t107 import lattice
from m15 import rule_coeffs
from lp import gb

mp.mp.dps = 30
T0 = time.time()
QS = [mpc("0.3", "0.1"), mpc("-0.25", "0.2"), mpc("0.45", "0")]
MN = 256


def qp(a, Q, n=None):
    if n is None:
        return mp.qp(a, Q)
    r = mpc(1)
    for i in range(n):
        r *= 1 - a * Q ** i
    return r


class Ctx:
    def __init__(self, Q):
        self.Q = Q = mpc(Q)
        self.Qinf = mp.qp(Q, Q)
        self.r = mp.sqrt(abs(Q))
        self.ts = [self.r * mp.exp(2j * mp.pi * (i + mpf(1) / 2) / MN) for i in range(MN)]
        self.w = [self.theta(t * t) / self.theta(t) ** 2 * t / MN for t in self.ts]   # dt/(2 pi i) = t dphi/(2pi)
        self.u = {}

    def theta(self, x):
        return mp.qp(x, self.Q) * mp.qp(self.Q / x, self.Q)

    def L(self, g):
        return -self.Qinf ** 2 * sum(w * g(t) for w, t in zip(self.w, self.ts))

    def uj(self, j, dps=40):
        if (j, dps) not in self.u:
            self.u[(j, dps)] = lattice(self.Q, j, dps)[0]
        return self.u[(j, dps)]

    def _sum(self, c, m, typ):
        """the alternating sum of the rule; it cancels strongly for large c, so it is computed at a working precision
        chosen from the size of its largest term (first pass at 20 digits)"""
        def terms(dps):
            with mp.workdps(dps):
                Q = mpc(self.Q)
                out = []
                for j in range(c + 1):
                    if typ == 1:
                        out.append((-1) ** j * gb(c, j).ev(Q) * Q ** (j * (j - 1) // 2 + (1 - m) * j) * self.uj(j - c, dps))
                    else:
                        out.append((-1) ** j * gb(c, j).ev(Q) * Q ** (j * (j - 1) // 2 + (1 - m) * j + j - c - 1)
                                   * self.uj(j - c - 1, dps))
                return out
        dps = 40
        prev = None
        while True:
            with mp.workdps(dps):
                v = sum(terms(dps)) / qp(mpc(self.Q), mpc(self.Q), c)
            if prev is not None and abs(v - prev) <= mpf(10) ** -36 * max(abs(v), mpf(10) ** -30):
                return +v
            prev = v
            dps += 40
            if dps > 1000:
                raise RuntimeError("no convergence")

    def lhs1(self, c, m):
        return self._sum(c, m, 1)

    def rhs1(self, c, m, shift=0):
        Q = self.Q
        g = lambda t: t ** (-c) * qp(t * Q ** (-m + shift), Q, m) / mp.qp(t * Q ** (c - m), Q)
        return self.Qinf / 2 * Q ** c / qp(Q, Q, c) * self.L(g)

    def lhs3(self, c, m):
        return self._sum(c, m, 3)

    def rhs3(self, c, m):
        Q = self.Q
        g = lambda t: t ** (-c - 1) * qp(t * Q ** (1 - m), Q, c) / mp.qp(t, Q)
        return self.Qinf / 2 / qp(Q, Q, c) * self.L(g)


def main():
    print("== 16a.6 Theorem 110 (b), (c) (v102) ==")
    for Q in QS:
        C = Ctx(Q)
        w1 = w3 = a1 = a3 = mpf(0); ctrl = []
        for c in range(0, 13):
            for m in range(0, c + 1):
                l, r = C.lhs1(c, m), C.rhs1(c, m)
                w1 = max(w1, abs(l - r) / max(abs(l), mpf(10) ** -25)); a1 = max(a1, abs(l - r))
                if m >= 1:
                    ctrl.append(abs(C.rhs1(c, m, 1) - l) / abs(l))
            for m in range(0, c + 2):
                l, r = C.lhs3(c, m), C.rhs3(c, m)
                w3 = max(w3, abs(l - r) / max(abs(l), mpf(10) ** -25)); a3 = max(a3, abs(l - r))
        print("Q = %s: (b) F1 type max rel %.1e, F3 type max rel %.1e (c <= 12, all m; relative to the left side, which"
              " cancels for large c);  max abs %.1e, %.1e;  control min rel %.2e   [%.0f s]" % (
            mp.nstr(Q, 3), w1, w3, a1, a3, min(ctrl), time.time() - T0))
        # (c) full sums
        for k, ls in ((2, (1, 2)), (3, (1, 2, 3))):
            for l in ls:
                for bfam in (0, 1):
                    chains = rule_coeffs(k, l, bfam, 40, 40)
                    rule = kern = mpc(0)
                    skipped = mpf(0); used = 0
                    for c, m, e0, bin_ in chains:
                        pre = Q ** e0 * bin_.ev(Q)
                        rk = C.rhs1(c, m) if bfam == 0 else C.rhs3(c, m)
                        if abs(pre * rk) < mpf(10) ** -40:
                            skipped = max(skipped, abs(pre * rk)); continue
                        used += 1
                        if bfam == 0:
                            rule += pre * C.lhs1(c, m)
                            kern += pre * C.rhs1(c, m)
                        else:
                            rule += -pre * C.lhs3(c, m)
                            kern += -pre * C.rhs3(c, m)
                    extra = ""
                    if k == 2 and bfam == 0:
                        chi = l - 1

                        def K2(t):
                            s = mpc(0)
                            for mm in range(0, 30):
                                s += (-1) ** mm * Q ** (mm * (mm + 1) // 2 + chi * (mm + 1)) * t ** (-mm - chi) * qp(Q / t, Q, mm) / (
                                    qp(Q, Q, 2 * mm + chi) * mp.qp(t * Q ** (mm + chi), Q))
                            return s
                        single = C.Qinf / 2 * C.L(K2)
                        extra = ";  single kernel K_(2,l): rel %.1e" % (abs(single - rule) / abs(rule))
                    print("   %s_(%d,%d) = %s: rule vs kernel form rel %.1e (%d of %d chains; largest skipped term %.0e)%s" % (
                        "R" if bfam == 0 else "R3", k, l, mp.nstr(rule, 12), abs(rule - kern) / abs(rule), used, len(chains), skipped, extra))
        sys.stdout.flush()


if __name__ == "__main__":
    main()
