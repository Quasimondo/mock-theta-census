# 26d, Priority 1: reading of v73 Theorem 64, with a numerical check (mpmath, 40 digits) of every step that does not need
# the state integrals: Lemma W in the two forms used, the matrices of Step 2, the termwise identities of Step 3, the two
# vectors of Step 3 and Step 4, and the exponent bookkeeping of Steps 1, 2, 5. Notation of v72/v73: Im x < 0,
# Q = e^{-2 pi i x}, P = e^{pi i/x}, Q^a = e^{-2 pi i x a}, P^a = e^{pi i a/x}; H_Q(y) = sum y^m Q^{m^2/4}/(Q;Q)_m;
# h_e +- i h_o = H_Q(+-i Q^{1/2}), h'_e +- i h'_o = H_Q(+-i); U+ = (h_e, -Q^{3/4} h'_o), U- = (Q^{1/4} h_o, Q h'_e);
# g_+- = H(+-zeta; P^2) = sum (-+1)^m P^{m(m-1)/2}/(P^2;P^2)_m, h_+- = sum (-+1)^m P^{m(m+1)/2}/(P^2;P^2)_m;
# A1(t) = sum eps_m t^{m(m+1)/2}/(t^2;t^2)_m (eps = ++--), B1 with eps' = +--+, A0 = sum eps'_m t^{m(m-1)/2}/..., B0 with eps;
# V+(R) = (A1, R A0), V-(R) = (B1, -R B0).
import mpmath as mp
mp.mp.dps = 40
EPS = [1, 1, -1, -1]; EPSP = [1, -1, -1, 1]

def setup(x):
    Qp = lambda a: mp.exp(-2j * mp.pi * x * a); Pp = lambda a: mp.exp(1j * mp.pi * a / x)
    return Qp, Pp

def HQ(y, x, M=120):
    Qp, _ = setup(x); Q = Qp(1); s = mp.mpc(0); pc = mp.mpc(1)
    for m in range(M):
        s += y**m * Qp(mp.mpf(m * m) / 4) / pc; pc *= (1 - Q**(m + 1))
    return s

def nahm(t, sgn, kind, M=80):
    """sum sgn[m mod 4] t^{e(m)}/(t^2;t^2)_m, e = m(m+1)/2 (kind 1) or m(m-1)/2 (kind 0)"""
    s = mp.mpc(0); pc = mp.mpc(1)
    for m in range(M):
        e = m * (m + 1) // 2 if kind == 1 else m * (m - 1) // 2
        s += sgn[m % 4] * t**e / pc; pc *= (1 - t**(2 * m + 2))
    return s

def run(x):
    Qp, Pp = setup(x); Q, P = Qp(1), Pp(1)
    b = mp.sqrt(x)
    Hp, Hm = HQ(1j * Qp(0.5), x), HQ(-1j * Qp(0.5), x)
    he, ho = (Hp + Hm) / 2, (Hp - Hm) / 2j
    Hp1, Hm1 = HQ(1j, x), HQ(-1j, x)
    hep, hop = (Hp1 + Hm1) / 2, (Hp1 - Hm1) / 2j
    gp = mp.fsum((-1)**m * P**(m * (m - 1) // 2) / mp.qp(P**2, P**2, m) for m in range(80))
    gm = mp.fsum(P**(m * (m - 1) // 2) / mp.qp(P**2, P**2, m) for m in range(80))
    hp = mp.fsum((-1)**m * P**(m * (m + 1) // 2) / mp.qp(P**2, P**2, m) for m in range(80))
    hm = mp.fsum(P**(m * (m + 1) // 2) / mp.qp(P**2, P**2, m) for m in range(80))
    out = []
    out.append(("Lemma W: h_e h'_e + h_o h'_o = 1", abs(he * hep + ho * hop - 1)))
    out.append(("Lemma W: g+ h- + g- h+ = 2", abs(gp * hm + gm * hp - 2)))
    Mt = mp.matrix([[hep, 1j * hop], [Qp(-0.25) * ho, -1j * Qp(-0.25) * he]])
    Mti = mp.matrix([[he, Qp(0.25) * hop], [-1j * ho, 1j * Qp(0.25) * hep]])
    out.append(("Step 2: M~ M~^{-1} = I", mp.mnorm(Mt * Mti - mp.eye(2), 1)))
    out.append(("Step 2: det M~^{-1} = i Q^{1/4}", abs(mp.det(Mti) - 1j * Qp(0.25))))
    R = -P
    A1, B1, A0, B0 = nahm(R, EPS, 1), nahm(R, EPSP, 1), nahm(R, EPSP, 0), nahm(R, EPS, 0)
    out.append(("Step 3: A1(-P) = h+, B1(-P) = h-, A0(-P) = g+, B0(-P) = g-", max(abs(A1 - hp), abs(B1 - hm), abs(A0 - gp), abs(B0 - gm))))
    hs = mp.matrix([[gp, hp / P], [gm, -hm / P]])
    Vp = mp.matrix([A1, R * A0]); Vm = mp.matrix([B1, -R * B0])
    out.append(("Step 3: h sigma V+(-P) = (0, 2)", mp.mnorm(hs * Vp - mp.matrix([0, 2]), 1)))
    out.append(("Step 3: h sigma V-(-P) = (2, 0)", mp.mnorm(hs * Vm - mp.matrix([2, 0]), 1)))
    D = mp.matrix([[1, 0], [0, Qp(0.5)]]); Pi = mp.matrix([[0, 1], [1, 0]])
    Up = mp.matrix([he, -Qp(0.75) * hop]); Um = mp.matrix([Qp(0.25) * ho, Q * hep])
    c2 = mp.matrix([Mt[0, 1], Mt[1, 1]]); c1 = mp.matrix([Mt[0, 0], Mt[1, 0]])
    out.append(("Step 4: diag(1,Q^{1/2}) Pi' (2nd column of M~) = -i Q^{-1/4} U+", mp.mnorm(D * Pi * c2 + 1j * Qp(-0.25) * Up, 1)))
    out.append(("Step 4: diag(1,Q^{1/2}) Pi' (1st column of M~) = Q^{-1/2} U-", mp.mnorm(D * Pi * c1 - Qp(-0.5) * Um, 1)))
    # exponent bookkeeping, alpha = -x*/2, x* = 1/x
    a = 1 - 1 / (2 * x)
    out.append(("Step 2: zeta = e^{pi i a} = -P^{-1/2}", abs(mp.exp(1j * mp.pi * a) + Pp(-0.5))))
    out.append(("Step 2: mu = (P^2)^{-3/4}/zeta = -P^{-1}", abs(Pp(-1.5) / mp.exp(1j * mp.pi * a) + Pp(-1))))
    out.append(("Step 2: zeta~ = e^{pi i a x} = -i Q^{-1/2}", abs(mp.exp(1j * mp.pi * a * x) + 1j * Qp(-0.5))))
    out.append(("Step 1: e^{-pi i (alpha+1)} = -P^{1/2}, e^{-pi i (alpha+1+x*)} = -P^{-1/2}",
                max(abs(mp.exp(-1j * mp.pi * a) + Pp(0.5)), abs(mp.exp(-1j * mp.pi * (a + 1 / x)) + Pp(-0.5)))))
    out.append(("Step 5: e^{-pi i (alpha+1)^2 x/2} = i Q^{1/4} P^{-1/8}", abs(mp.exp(-1j * mp.pi * a * a * x / 2) - 1j * Qp(0.25) * Pp(-0.125))))
    cst = mp.exp(-1j * mp.pi / 4) / mp.sqrt(2) * Pp(-1 / mp.mpf(12)) * Qp(1 / mp.mpf(24))
    K = Pp(-0.5) * cst * mp.exp(-1j * mp.pi * a - 1j * mp.pi * a * a * x / 2)
    out.append(("Step 5: K = -i c* Q^{1/4} P^{-1/8} = -i 2^{-1/2} e^{-pi i/4} Q^{7/24} P^{-5/24}",
                max(abs(K + 1j * cst * Qp(0.25) * Pp(-0.125)), abs(K + 1j * mp.exp(-1j * mp.pi / 4) / mp.sqrt(2) * Qp(7 / mp.mpf(24)) * Pp(-5 / mp.mpf(24))))))
    P0 = Qp(1 / mp.mpf(6)) * Pp(1 / mp.mpf(24)) / (mp.sqrt(2) * b)
    kp = -mp.sqrt(1j * x)**-1 * Qp(5 / mp.mpf(24)) * Pp(-1 / mp.mpf(6))
    out.append(("Step 5: -2i Q^{-1/4} P0 K = kappa+ = -(ix)^{-1/2} Q^{5/24} P^{-1/6}", abs(-2j * Qp(-0.25) * P0 * K - kp)))
    out.append(("Step 5: 2 Q^{-1/2} P0 K = kappa- = i Q^{-1/4} kappa+", abs(2 * Qp(-0.5) * P0 * K - 1j * Qp(-0.25) * kp)))
    out.append(("(ix)^{1/2} = e^{pi i/4} b", abs(mp.sqrt(1j * x) - mp.exp(1j * mp.pi / 4) * b)))
    out.append(("c_{1/2+x} = i P0 e^{-pi i (1/2 + x)} = P0 Q^{1/2}", abs(1j * P0 * mp.exp(-1j * mp.pi * (0.5 + x)) - P0 * Qp(0.5))))
    return out

if __name__ == "__main__":
    for x in (mp.mpc(0.3, -0.8), mp.mpc(-0.45, -0.6), mp.mpc(0.1, -0.35)):
        print("x = %s:" % mp.nstr(x, 3))
        for name, v in run(x): print("  %-95s %.1e" % (name, float(v)))
