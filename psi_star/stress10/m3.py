"""Priority 2 (v85): Theorem 86 and the rule Theta_r(+-1) = -+ 1/2 Q^{1/4} on the lattice z = -Q^k, |k| <= 6; Observation M3.
Own code from the text of v85 §4. Q = e^{L}, L = log Q fixed (Q^a = e^{a L}); zeta = +-Q^{j/2} on the lattice."""
import sys
import mpmath as mp

I = mp.mpc(0, 1)
PI = mp.pi


class Side:
    def __init__(self, L):
        self.L = mp.mpc(L)
        self.Q = mp.exp(self.L)
        Q = self.Q
        self.eps = mp.mpf(10) ** (-mp.mp.dps - 5)
        # 1/(Q;Q)_n and the tails t_n
        inv = [mp.mpc(1)]
        n = 0
        while True:
            n += 1
            inv.append(inv[-1] / (1 - Q ** n))
            if n > 20 and abs(Q) ** (mp.mpf(n * n) / 4 - 8 * n) * abs(inv[-1]) < self.eps * 1e-10:   # room for |zeta| up to |Q|^-5
                break
        self.inv = inv
        terms = [(-1) ** j * Q ** (j * (j + 1) // 2) * inv[j] for j in range(len(inv))]
        self.QQ = sum(terms)                        # (Q;Q)_inf by Euler
        tails = [mp.mpc(0)] * (len(terms) + 1)
        for j in range(len(terms) - 1, -1, -1):
            tails[j] = tails[j + 1] + terms[j]
        self.t = [tails[j + 1] for j in range(len(terms))]     # t_n = sum_{j > n}

    def Qp(self, a):
        return mp.exp(a * self.L)

    def Hi(self, zeta):
        s = mp.mpc(0)
        for n in range(len(self.inv)):
            s += (-zeta) ** n * self.Qp(mp.mpf(n * n + 2 * n) / 4) * self.inv[n]
        return s

    def Tt(self, zeta):
        s = mp.mpc(0)
        for n in range(len(self.t)):
            s += zeta ** n * self.Qp(-mp.mpf(n * (n + 2)) / 4) * self.t[n]
        return s

    def theta_r(self, sign, j):
        """Theta_r at zeta = sign Q^{j/2} from Theta_r(+-1) = -+ 1/2 Q^{1/4} and Theta_r(z) - z Q^{-3/4} Theta_r(z Q^{-1/2}) = 1"""
        v = -sign * self.Qp(mp.mpf(1) / 4) / 2
        if j == 0:
            return v
        if j < 0:
            # step down: Theta_r(z') = (Theta_r(z) - 1)/c, z' = z Q^{-1/2}, c = z Q^{-3/4}
            jj = 0
            while jj > j:
                z = sign * self.Qp(mp.mpf(jj) / 2)
                v = (v - 1) / (z * self.Qp(-mp.mpf(3) / 4))
                jj -= 1
            return v
        jj = 0
        while jj < j:
            # Theta_r(z) = 1 + c Theta_r(z Q^{-1/2}) with z = sign Q^{(jj+1)/2}
            z = sign * self.Qp(mp.mpf(jj + 1) / 2)
            v = 1 + z * self.Qp(-mp.mpf(3) / 4) * v
            jj += 1
        return v

    def Ghat(self, k):
        """Ghat(-Q^k), zeta = Q^{k/2}"""
        zeta = self.Qp(mp.mpf(k) / 2)
        Tp = self.QQ * self.theta_r(1, k) - self.Tt(zeta)
        Tm = self.QQ * self.theta_r(-1, k) - self.Tt(-zeta)
        return (self.Hi(-zeta) * Tp + self.Hi(zeta) * Tm) / 2


def member_at_root(z, q):
    """G(z; q) = sum z^n q^{n(n+1)/2} (q;q)_n, q a root of unity (finite)"""
    s, pz, n = mp.mpc(0), mp.mpc(1), 0
    while True:
        s += z ** n * q ** (n * (n + 1) // 2) * pz
        n += 1
        pz *= 1 - q ** n
        if abs(pz) < mp.mpf(10) ** -30:
            return s


def part_a(dps=30):
    mp.mp.dps = dps
    print("(a) Theorem 86 (b), (c) and the rule on the lattice z = -Q^k, |k| <= 6, at Q = 0.3 e^{0.7i} and Q = -0.42 + 0.1i (%d digits)" % dps)
    for Qv in (0.3 * mp.exp(0.7j), mp.mpc(-0.42, 0.1)):
        S = Side(mp.log(Qv))
        Q = S.Q
        # (b): Hi(zeta)Hi(-zeta') + Hi(zeta')Hi(-zeta) = 2; Tt(zeta) - c Tt(zeta') = (Q;Q) - Hi(zeta'), at a generic zeta
        zeta = mp.mpc(0.37, -0.52)
        zp = zeta * S.Qp(-mp.mpf(1) / 2)
        c = zeta * S.Qp(-mp.mpf(3) / 4)
        b1 = abs(S.Hi(zeta) * S.Hi(-zp) + S.Hi(zp) * S.Hi(-zeta) - 2)
        b2 = abs(S.Tt(zeta) - c * S.Tt(zp) - S.QQ + S.Hi(zp))
        G = {k: S.Ghat(k) for k in range(-8, 9)}
        eq = max(abs(G[k] - 1 - (-Q ** k / Q) * G[k - 1] + (-Q ** k / Q ** 2) * G[k - 2]) / max(1, abs(G[k])) for k in range(-6, 7))
        # the rule: Theta_r(zeta) for the formal bilateral series; check Theta_r(1) + Theta_r(-1) = 0 and the relation along the lattice
        rel = max(abs(S.theta_r(s_, j) - s_ * S.Qp(mp.mpf(j) / 2) * S.Qp(-mp.mpf(3) / 4) * S.theta_r(s_, j - 1) - 1) for s_ in (1, -1) for j in range(-5, 7))
        print("   Q = %s: (b) %s, %s; Theta_r relation along the lattice %s; (c) the equation of G at 1/Q for k = -6 .. 6: %s" %
              (mp.nstr(Q, 4), mp.nstr(b1, 2), mp.nstr(b2, 2), mp.nstr(rel, 2), mp.nstr(eq, 2)))
        print("      Ghat(-Q^k), k = -2 .. 2: %s" % ", ".join(mp.nstr(G[k], 8) for k in range(-2, 3)))


def part_b():
    print("\n(b) Observation M3: the radial limits of Ghat(-Q^k) at Q -> zeta against G(-q^{-k}; q) at q = 1/zeta (finite sums), |k| <= 6.")
    print("    eps = 1/(N^2 m), Q = zeta e^{-eps}; limit by least squares (degree 4, 5, 6) in eps; precision raised with 1/eps")
    for h, N, ms in ((0, 1, list(range(30, 131, 10))), (1, 2, list(range(30, 131, 10))), (1, 3, list(range(30, 111, 8)))):
        zeta = mp.exp(2 * PI * I * h / N)
        vals = {k: [] for k in range(-6, 7)}
        epss = []
        for m in ms:
            eps = mp.mpf(1) / (N * N * m)
            mp.mp.dps = int(40 + 0.45 / float(eps) / (N * N) * 1.3 + 0.5 * N * N * m / 3)
            S = Side(2 * PI * I * h / N - eps)
            for k in range(-6, 7):
                vals[k].append(S.Ghat(k))
            epss.append(eps)
        mp.mp.dps = 40
        out = []
        for k in range(-6, 7):
            q = 1 / zeta
            tgt = member_at_root(-q ** (-k), q)
            lims = []
            for D in (4, 5, 6):
                M = mp.matrix([[(e / epss[0]) ** j for j in range(D + 1)] for e in epss])
                sol, res = mp.qr_solve(M, mp.matrix(vals[k]))
                lims.append(sol[0])
            out.append("k=%d: %s (target %s, spread %.0e)" % (k, mp.nstr(abs(lims[1] - tgt), 2), mp.nstr(tgt, 5), float(max(abs(x - lims[1]) for x in lims))))
        print("   zeta = e(%d/%d):\n      %s" % (h, N, "\n      ".join(out)))
        sys.stdout.flush()


if __name__ == "__main__":
    {"a": part_a, "a2": lambda: part_a(60), "b": part_b}[sys.argv[1]]()
