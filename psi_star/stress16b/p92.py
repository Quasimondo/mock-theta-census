"""Round 16b, block 5: Lemma P92 (iii), (iv), Lemma P93, the formulas (C1), (C3), and the equivalence of (★) (v111).

Own code. u_{-m}: u_0, u_1 from the double sums (lat.py), the others by the three-term relation. omega, E, O: my round 14a
omega_EO. Rule sums: Er(Y) = sum_{m even} Q^{m^2/4} Y^m u_{-m}/(Q)_m, Or likewise over odd m.
 iii  at u_{j,N} = i(1 - 4N)/(4b) + i(2j + 1)b/4: Y = i Q^{1/4} e^{-2 pi u b} = Q^{-j/2}, Yt = -i Qt^{1/4} e^{-2 pi u/b} = (-1)^{j+1} Qt^{1/2-N}
 iv   Er, Or at Y = Q^{-j/2} recovered from r_N = R(u_{j,N})/pref(u_{j,N}) (N = 0, 1) by the formula of (iv); and the
      identifications Er(Q^{-1/2}) = u+, Or(Q^{-1/2}) = Q^{-1/4} u-, Er(Q^{-1}) = w+, Or(Q^{-1}) = Q^{-3/4} w-,
      Q^{1/4} v+ = Q^{9/4}[Er(Q^{-3/2}) - Er(Q^{-1/2})], v- = Q^{9/4}[Or(Q^{-3/2}) - Or(Q^{-1/2})] (sums of v104)
 P93  D_e, D_o of the k = 2 series for N = 0, 1 against X1, chi, X, chi1 at Qt; Phi_+(+-p^{1/2}), Phi_+(+-p^{-3/2})
      against psi, psi^b, phi, phi^b at p = Qt^{1/2}; Phi_-(+-i p^{1/2}) against (psi(-p) +- i psi^b(-p))/(1 +- i)
 C13  C_3(u), C_1(u) by (C3), (C1) with the residues rho_m by circles, against the direct sums 2 pi i sum F(p) Res G_k
 star (★) and its integral form at two x: u+ against -z10 N-(5,3) - z01 N-(5,1), u- against -Q z11 N-(5,3) - z00 N-(5,1),
      and R(u_{1,N})/pref = -N-(5,3) Z(u_{-1,N})/pref - Q^{-1/4} N-(5,1) Z(u_{0,N})/pref with Z from the closed form of
      Theorem 120 and from the quadrature of t120s.py; N-(a, b) = Q^{Q(a)} N_a^- from my round 14b lattice_np
At three x: 0.6 e^{53i}, 0.5 e^{30i}, 0.45 e^{70i} (P93 also at 1.7 deg).
"""
import sys, os, time
HERE = os.path.dirname(os.path.abspath(__file__))
for d in ("stress14a", "stress14b", "stress13c", "stress13d"):
    sys.path.insert(0, os.path.join(HERE, "..", d))
import mpmath as mp
from mpmath import mpf, mpc
from core14a import Setup, omega_EO, omega, e as ee
from lat import lattice
from sol import Sol

mp.mp.dps = 32
I = mpc(0, 1); PI = mp.pi
T0 = time.time()
XS = [0.6 * mp.exp(I * mp.radians(53)), 0.5 * mp.exp(I * mp.radians(30)), 0.45 * mp.exp(I * mp.radians(70))]


def rel(a, b):
    return abs(a - b) / abs(b)


class Pt:
    def __init__(self, x, M=None):
        self.x = x = mpc(x)
        self.S = S = Setup(x)
        self.b, self.cb = S.b, S.cb
        self.Q = Q = ee(x); self.Qt = ee(-1 / x)
        lq = -mp.log(abs(Q))
        self.M = M or int(2 * mp.sqrt(200 / lq) + 20 / lq) + 30
        u0 = lattice(Q, 0, 60)[0]; u1 = lattice(Q, 1, 60)[0]
        with mp.workdps(60 + self.M):
            Qh = mpc(Q); us = {0: mpc(u0), 1: mpc(u1)}
            for j in range(-1, -self.M - 1, -1):
                us[j] = Qh ** (-j) * (us[j + 2] - 1 + Qh ** (j + 1) * us[j + 1])
        self.us = {k: +v for k, v in us.items()}
        self.poch = [mpc(1)]
        for m in range(1, self.M + 1):
            self.poch.append(self.poch[-1] * (1 - Q ** m))

    def EO(self, Y):
        Er = Or = mpc(0)
        for m in range(0, self.M):
            t = ee(self.x * m * m / 4) * Y ** m * self.us[-m] / self.poch[m]
            if m % 2 == 0:
                Er += t
            else:
                Or += t
        return Er, Or

    def u_jN(self, j, N):
        b = self.b
        return I * (1 - 4 * N) / (4 * b) + I * (2 * j + 1) * b / 4

    def pref(self, u):
        S = self.S
        return -I * self.b * mp.exp(-PI * I * self.cb ** 2 / 2 + 2 * PI * I * u * self.cb) * S.eta_ratio

    def YY(self, u):
        return I * ee(self.x / 4) * mp.exp(-2 * PI * u * self.b), -I * ee(-1 / (4 * self.x)) * mp.exp(-2 * PI * u / self.b)

    def Rr(self, u):
        Y, Yt = self.YY(u)
        Er, Or = self.EO(Y)
        Et, Ot = omega_EO(Yt, -1 / self.x)
        return self.pref(u) * (Er * (Et + Ot) + Or * (Et - Ot))


def tenth(q):
    """phi, psi, X, chi and the companions phi^b, psi^b, X1, chi1 at q (series of v111)"""
    def s(f):
        tot = mpc(0); n = 0
        while True:
            t = f(n); tot += t
            if n > 8 and abs(t) < mpf(10) ** -40:
                return tot
            n += 1
    def qp(a, base, n):
        r = mpc(1)
        for i in range(n):
            r *= 1 - a * base ** i
        return r
    phi = s(lambda n: q ** (n * (n + 1) // 2) / qp(q, q * q, n + 1))
    psi = s(lambda n: q ** ((n + 1) * (n + 2) // 2) / qp(q, q * q, n + 1))
    phib = s(lambda n: (-1) ** (n + 1) * q ** (n * (n + 1) // 2) / qp(q, q * q, n + 1))
    psib = s(lambda n: (-1) ** (n + 1) * q ** ((n + 1) * (n + 2) // 2) / qp(q, q * q, n + 1))
    X = s(lambda n: (-1) ** n * q ** (n * n) / qp(-q, q, 2 * n))
    chi = s(lambda n: (-1) ** n * q ** ((n + 1) ** 2) / qp(-q, q, 2 * n + 1))
    X1 = s(lambda n: (-1) ** n * q ** (n * n + n) / qp(-q, q, 2 * n))
    chi1 = s(lambda n: (-1) ** n * q ** (n * n + n) / qp(-q, q, 2 * n + 1))
    return dict(phi=phi, psi=psi, phib=phib, psib=psib, X=X, chi=chi, X1=X1, chi1=chi1)


def block_iii_iv():
    print("-- Lemma P92 (iii), (iv) --")
    for x in XS:
        P = Pt(x)
        Q, Qt = P.Q, P.Qt
        w3 = mpf(0)
        for j in range(-1, 4):
            for N in (0, 1):
                Y, Yt = P.YY(P.u_jN(j, N))
                w3 = max(w3, rel(Y, ee(-x * mpf(j) / 2)), rel(Yt, (-1) ** (j + 1) * ee(-(mpf(1) / 2 - N) / x)))
        w4 = mpf(0)
        for j in (1, 2, 3):
            eps = (-1) ** (j + 1)
            a0 = eps * ee(-1 / (2 * x)); a1 = eps * ee(1 / (2 * x))
            r = [P.Rr(P.u_jN(j, N)) / P.pref(P.u_jN(j, N)) for N in (0, 1)]
            wt = lambda y: omega(y, -1 / x)
            Ef = -eps * (ee(-1 / (4 * x)) / 2) * (wt(-a1) * r[0] - wt(-a0) * r[1])
            Of = -eps * (ee(-1 / (4 * x)) / 2) * (-wt(a1) * r[0] + wt(a0) * r[1])
            Er, Or = P.EO(ee(-x * mpf(j) / 2))
            w4 = max(w4, rel(Ef, Er), rel(Of, Or))
        us = P.us; po = P.poch
        up = sum(ee(x * (i * i - i)) * us[-2 * i] / po[2 * i] for i in range(0, P.M // 2 - 1))
        um = sum(ee(x * i * i) * us[-2 * i - 1] / po[2 * i + 1] for i in range(0, P.M // 2 - 1))
        wp = sum(ee(x * (i * i - 2 * i)) * us[-2 * i] / po[2 * i] for i in range(0, P.M // 2 - 1))     # v104 w+ (exponent (k^2-4k)/4)
        wm = sum(ee(x * (i * i - i)) * us[-2 * i - 1] / po[2 * i + 1] for i in range(0, P.M // 2 - 1))
        vp = sum(ee(x * (i - 1) * (i - 2)) * us[-2 * i] / po[2 * i - 1] for i in range(1, P.M // 2 - 1))
        vm = sum(ee(x * (i - 1) ** 2) * us[-2 * i - 1] / po[2 * i] for i in range(0, P.M // 2 - 1))
        E1, O1 = P.EO(ee(-x / 2)); E2, O2 = P.EO(ee(-x)); E3, O3 = P.EO(ee(-3 * x / 2))
        ids = [rel(E1, up), rel(O1, ee(-x / 4) * um), rel(E2, wp), rel(O2, ee(-3 * x / 4) * wm),
               rel(ee(x / 4) * vp, ee(9 * x / 4) * (E3 - E1)), rel(vm, ee(9 * x / 4) * (O3 - O1))]
        print("x = %s: (iii) Y, Yt at u_{j,N} (j = -1..3, N = 0, 1): max rel %.1e;  (iv) Er, Or recovered, j = 1, 2, 3: max rel %.1e;"
              "  identifications u+-, w+-, v+-: %s   [%.0f s]" % (mp.nstr(x, 4), w3, w4, " ".join("%.0e" % float(v) for v in ids), time.time() - T0))
        sys.stdout.flush()


def block_p93():
    print("-- Lemma P93 --")
    for x in XS + [0.6 * mp.exp(I * mp.radians(mpf("1.7")))]:
        x = mpc(x); Qt = ee(-1 / x); p = ee(-1 / (2 * x))
        T2 = tenth(Qt); Tp = tenth(p); Tm = tenth(-p)
        out = []
        for N in (0, 1):
            De = mp.nsum(lambda l: (-1) ** int(l) * Qt ** (l * l + l - 2 * N * l) / mp.qp(-Qt, Qt, int(2 * l)), [0, mp.inf])
            Do = ee(-(mpf(3) / 4 - N) / x) * mp.nsum(lambda l: (-1) ** int(l) * Qt ** (l * l + 2 * l - 2 * N * l) / mp.qp(-Qt, Qt, int(2 * l + 1)), [0, mp.inf])
            if N == 0:
                out += [rel(De, T2['X1']), rel(Do, ee(1 / (4 * x)) * T2['chi'])]
            else:
                out += [rel(De, 2 - T2['chi1'] - T2['X1']), rel(Do, ee(1 / (4 * x)) * (T2['X'] - T2['chi']))]
        # D_+- = D_e -+ i(-1)^j D_o against the defining series of D_+- at u_{j,0}
        def Phi(W, sg):
            s = mpc(0); poch = mpc(1); nu = 1
            while True:
                poch *= 1 - sg * p * Qt ** (nu - 1)
                t = ee(-nu * nu / (4 * x)) * W ** nu / poch
                s += t
                if nu > 6 and abs(t) < mpf(10) ** -40:
                    return s
                nu += 1
        ph = mp.sqrt(p)  # p^{1/2} = e(-1/(4x))
        ph = ee(-1 / (4 * x))
        out += [rel(Phi(ph, 1), Tp['psi']), rel(Phi(-ph, 1), Tp['psib']),
                rel(Phi(ph ** -3, 1), (1 + Tp['phi'] + Tp['psi']) / p), rel(Phi(-ph ** -3, 1), (Tp['psib'] - 1 - Tp['phib']) / p)]
        out += [rel(Phi(I * ph, -1), (Tm['psi'] + I * Tm['psib']) / (1 + I)), rel(Phi(-I * ph, -1), (Tm['psi'] - I * Tm['psib']) / (1 - I))]
        print("x = %s: D_e, D_o (N = 0, 1): %s;  k = 3: %s;  k = 1: %s   [%.0f s]" % (
            mp.nstr(x, 4), " ".join("%.0e" % float(v) for v in out[:4]), " ".join("%.0e" % float(v) for v in out[4:8]),
            " ".join("%.0e" % float(v) for v in out[8:]), time.time() - T0))
        sys.stdout.flush()


def block_c13():
    print("-- (C3), (C1) with circle residues against the direct sums --")
    for x, u in ((XS[0], mpc("0.3", "-0.1")), (XS[1], mpc("-0.2", "0.15"))):
        x = mpc(x)
        P = Pt(x, M=10)
        S = P.S; b, cb = P.b, P.cb; Q, Qt = P.Q, P.Qt
        Y0 = mp.exp(-2 * PI * u * b); Yt0 = mp.exp(-2 * PI * u / b)
        dmin = min(abs(I * (dm * b + dn / b)) for dm in range(-12, 13) for dn in range(-12, 13) if (dm, dn) != (0, 0))
        rho = min(mpf("0.3") * dmin, mpf("0.05"))
        def Phi(W, sg):
            s = mpc(0); poch = mpc(1); nu = 1
            while True:
                poch *= 1 - sg * ee(-1 / (2 * x)) * Qt ** (nu - 1)
                t = ee(-nu * nu / (4 * x)) * W ** nu / poch
                s += t
                if nu > 6 and abs(t) < mpf(10) ** -40:
                    return s
                nu += 1
        for k in (3, 1):
            G = Sol(x, k, zmax=10)
            om = {1: (mpf(1) / 2, mpf(1) / 2), 3: (0, mpf(1) / 2)}[k]
            zf = lambda y: -mp.exp(-2 * PI * b * (y - cb))
            def rhom(m):
                p = cb + I * ((m + om[0]) * b + om[1] / b)
                return sum(G(zf(p + rho * mp.exp(2 * PI * I * (j + mpf(1) / 2) / 40))) * rho * mp.exp(2 * PI * I * (j + mpf(1) / 2) / 40)
                           for j in range(40)) / 40
            direct = mpc(0); formula = mpc(0)
            for m in range(0, 25):
                rm = rhom(m)
                if k == 3:
                    term = rm * ee(x * (m + mpf(1) / 2) ** 2 / 4) * Y0 ** (m + mpf(1) / 2) / mp.qp(-Q, Q, m) * Phi((-1) ** (m + 1) * I * Yt0, 1)
                else:
                    t = m + 1
                    term = rm * ee(x * t * t / 4) * Y0 ** t / mp.qp(-ee(3 * x / 2), Q, t - 1) * Phi((-1) ** t * Yt0, -1)
                formula += term
                for n in range(0, 40):
                    p = cb + I * ((m + om[0]) * b + (n + om[1]) / b)
                    direct += 2 * PI * I * S.F(p, u) * rm
                if abs(term) < mpf(10) ** -34:
                    break
            if k == 3:
                formula *= 2 * PI * I * mp.qp(-Q, Q) / mp.qp(ee(-1 / (2 * x)), Qt)
            else:
                formula *= 2 * PI * I * mp.qp(-ee(3 * x / 2), Q) / mp.qp(-ee(-1 / (2 * x)), Qt)
            print("x = %s, u = %s, k = %d: C_k by (C%d) %s, by the lattice sum %s; rel %.1e   [%.0f s]" % (
                mp.nstr(x, 4), mp.nstr(u, 3), k, k, mp.nstr(formula, 12), mp.nstr(direct, 12), rel(formula, direct), time.time() - T0))
            sys.stdout.flush()


def block_star():
    print("-- (★) and its form with the integral --")
    from cor6 import lattice_np
    from t120s import run as quad120
    import t120s
    for x in XS[:2]:
        x = mpc(x)
        P = Pt(x)
        Q = P.Q
        qmax = int(80 / -mp.log10(abs(Q))) + 10
        def Nminus(al, be):
            ex, co = lattice_np(2, al, be, qmax, -1)
            return sum(c * ee(x * mpf(int(e))) for e, c in zip(ex.tolist(), co.tolist()))
        N53, N51 = Nminus(5, 3), Nminus(5, 1)
        E0, O0 = omega_EO(mpc(1), x); Eh, Oh = omega_EO(ee(x / 2), x)
        z00, z01, z10, z11 = E0, O0 * ee(-x / 4), Eh, Oh * ee(-3 * x / 4)
        us = P.us; po = P.poch
        up = sum(ee(x * (i * i - i)) * us[-2 * i] / po[2 * i] for i in range(0, P.M // 2 - 1))
        um = sum(ee(x * i * i) * us[-2 * i - 1] / po[2 * i + 1] for i in range(0, P.M // 2 - 1))
        s1 = rel(-z10 * N53 - z01 * N51, up); s2 = rel(-Q * z11 * N53 - z00 * N51, um)
        rows = []
        for N in (0, 1):
            ua, ub, uc = P.u_jN(1, N), P.u_jN(-1, N), P.u_jN(0, N)
            lhs = P.Rr(ua) / P.pref(ua)
            Zb, Zc = P.S.closed(ub), P.S.closed(uc)
            rhs = -N53 * Zb / P.pref(ub) - ee(-x / 4) * N51 * Zc / P.pref(uc)
            # the same with Z by quadrature on Gamma(1/4, 1/4)
            Zbq = t120s.quad_value(x, ub); Zcq = t120s.quad_value(x, uc)
            rhsq = -N53 * Zbq / P.pref(ub) - ee(-x / 4) * N51 * Zcq / P.pref(uc)
            rows.append((rel(rhs, lhs), rel(rhsq, lhs), rel(Zbq, Zb), rel(Zcq, Zc)))
        print("x = %s: (★) u+ %.1e, u- %.1e;  integral form N = 0, 1 (closed Z): %.1e, %.1e;  (quadrature Z): %.1e, %.1e"
              " (quadrature vs closed form %.0e, %.0e, %.0e, %.0e)   [%.0f s]" % (
                  mp.nstr(x, 4), s1, s2, rows[0][0], rows[1][0], rows[0][1], rows[1][1], rows[0][2], rows[0][3], rows[1][2], rows[1][3],
                  time.time() - T0))
        sys.stdout.flush()


if __name__ == "__main__":
    sel = sys.argv[1:] or ["iv", "p93", "c13", "star"]
    print("== 16b.5 Lemma P92 (iii), (iv), Lemma P93, (C1), (C3), (★) (v111) ==")
    for s in sel:
        dict(iv=block_iii_iv, p93=block_p93, c13=block_c13, star=block_star)[s]()
