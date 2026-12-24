"""Round 24a, Priority 2: Theorems 237 (v227), 238 with Corollary 93 (v228), 239 (v229) against direct computation.
G(s; q) = sum_m s^m q^{m(m+1)/2} / (q^2; q^2)_m summed directly at q = e^{-tau} (mpmath, 140 digits, until the terms are
below 10^-150 of the largest); p = e^{-pi^2/tau}; e1, o1 (even/odd n of G(i; p)), e2, o2 (even/odd n of G(ip; p) =
sum i^n p^{n(n+3)/2}/(p^2; p^2)_n); K- = o1 G(i) + e1 G(-i), K+ = e2 G(i) + o2 G(-i); O(-q) = (1+i)/2 G(i) + (1-i)/2 G(-i).
Own beta_j (round 4b / 23c loader). Grid |tau| = 0.3 ... 0.02, arg tau = 0 ... 89 deg."""
import sys, os, time, math
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "stress23c"))
import mpmath as mp
from p1 import load_beta

T0 = time.time()
beta = load_beta()
mp.mp.dps = 140
I = mp.mpc(0, 1)
V = mp.clsin(2, mp.pi / 3)
C0 = mp.sqrt(2 / mp.sqrt(3))
PSI0 = mp.atan(mp.mpf(5) / 2)
G0 = mp.mpf("0.39")


from p2_K_lib import Gser, evenodd


def series(tau, J):
    return mp.fsum(beta[j] * tau ** j for j in range(J))


rows = []
pr = lambda s: print(s, flush=True)
pr("== 24a.2 Theorems 237, 238 (Corollary 93), 239 against direct computation ==")
pr("  identity check e1 e2 - o1 o2 = 1 at each point; K- = (2/sqrt3)^{1/2} e^{-iV/(2tau)} (1 + theta-); K+ = (2/sqrt3)^{1/2} e^{iV/(2tau)} (sum_{j<J} beta_j tau^j + r_J)")
pr("  %6s %5s | %9s %9s | %10s %10s | %9s %9s %9s | %10s %10s" % ("|tau|", "arg", "|p|", "id-1", "|th-|/|t|", "|K-|/|G|", "r1/|t|", "r2/|t|^2", "r4/|t|^4", "Jopt", "|r_Jopt|"))
for mt in (mp.mpf("0.3"), mp.mpf("0.2"), mp.mpf("0.1"), mp.mpf("0.05"), mp.mpf("0.03"), mp.mpf("0.02")):
    for deg in (0, 15, 30, 45, 60, 70, 75, 80, 85, 89):
        tau = mt * mp.expjpi(mp.mpf(deg) / 180)
        q = mp.exp(-tau)
        p = mp.exp(-mp.pi ** 2 / tau)
        Gi, n1 = Gser(I, q)
        Gm, n2 = Gser(-I, q)
        e1, o1 = evenodd(I, p, 1)
        e2, o2 = evenodd(I, p, 3)
        idn = e1 * e2 - o1 * o2 - 1
        Km = o1 * Gi + e1 * Gm
        Kp = e2 * Gi + o2 * Gm
        Om = (1 + I) / 2 * Gi + (1 - I) / 2 * Gm
        thm = Km / (C0 * mp.exp(-I * V / (2 * tau))) - 1
        sp = Kp / (C0 * mp.exp(I * V / (2 * tau)))
        rJ = [abs(sp - series(tau, J)) for J in range(0, 91)]
        Jopt = min(range(1, 91), key=lambda J: rJ[J])
        rows.append(dict(mt=mt, deg=deg, tau=tau, p=p, Km=Km, Kp=Kp, Om=Om, Gi=Gi, Gm=Gm, e1=e1, o1=o1, sp=sp, rJ=rJ, thm=thm))
        pr("  %6.3f %5d | %9.2e %9.1e | %10.4f %10.2e | %9.4f %9.4f %9.4f | %10d %10.2e" % (
            mt, deg, abs(p), abs(idn), abs(thm) / mt, abs(Km) / max(abs(Gi), abs(Gm)), rJ[1] / mt, rJ[2] / mt ** 2, rJ[4] / mt ** 4, Jopt, rJ[Jopt]))
pr("  [%.0f s]" % (time.time() - T0))
pr("  (theta- and r_J are bounded by C|tau| and C_J|tau|^J in Theorems 237, 238 on pi/12 <= arg tau < pi/2; the columns show the constants; at arg 0 the point is outside U)")

# ---- Corollary 93 (b): the dual factor law for O(-q), J = 4 and 8
pr("-- Corollary 93 (b): |O(-q) e^{-iV/(2tau)} - (1+i)/2 (2/sqrt3)^{1/2} O(-p) sum_{j<J} beta_j tau^j| / |tau|^J, J = 4, 8; and the same with the term (1-i)/2 A3(p) K- added back (exact by (a)) --")
pr("  %6s %5s | %9s | %11s %11s | %11s" % ("|tau|", "arg", "|p|", "J=4", "J=8", "(a) exact"))
for r in rows:
    tau, p = r["tau"], r["p"]
    if r["deg"] < 15:
        continue
    e1, o1 = r["e1"], r["o1"]
    e2, o2 = evenodd(I, p, 3)
    Op = e1 + I * o1
    A3 = e2 - I * o2
    lhs = r["Om"] * mp.exp(-I * V / (2 * tau))
    out = []
    for J in (4, 8):
        rhs = (1 + I) / 2 * C0 * Op * series(tau, J)
        out.append(abs(lhs - rhs) / r["mt"] ** J)
    exact = abs(r["Om"] - ((1 + I) / 2 * Op * r["Kp"] + (1 - I) / 2 * A3 * r["Km"])) / abs(r["Om"])
    if r["deg"] in (15, 45, 75, 89):
        pr("  %6.3f %5d | %9.2e | %11.4f %11.4f | %11.1e" % (r["mt"], r["deg"], abs(p), out[0], out[1], exact))

# ---- Theorem 239: on U0 (arg >= psi0 = 68.2 deg)
pr("-- Theorem 239 (b), (c): C_J needed = |r_J| / (J^2 Gamma(J + 1/2) (|tau|/0.3621)^J); J0 = floor(0.9 gamma0 k), k = cos(phi - psi0)/|tau| --")
pr("  %6s %5s | %4s %11s %11s | %24s" % ("|tau|", "arg", "J0", "|r_J0|", "|r_J0| e^{g0 k}", "max over J<=min(90,3J0) of C_J"))
for r in rows:
    if r["deg"] < 70:
        continue
    tau, mt = r["tau"], r["mt"]
    phi = mp.mpf(r["deg"]) * mp.pi / 180
    k = mp.cos(phi - PSI0) / mt
    J0 = int(mp.floor(mp.mpf("0.9") * G0 * k))
    cmax = (0, 0)
    for J in range(1, min(90, 3 * max(J0, 3)) + 1):
        bnd = J ** 2 * mp.gamma(J + mp.mpf(1) / 2) * (mt / mp.mpf("0.3621")) ** J
        cj = r["rJ"][J] / bnd
        if cj > cmax[0]:
            cmax = (cj, J)
    if J0 >= 1:
        pr("  %6.3f %5d | %4d %11.3e %11.4f | %14.4f (at J = %d)" % (mt, r["deg"], J0, r["rJ"][J0], r["rJ"][J0] * mp.exp(G0 * k), cmax[0], cmax[1]))
    else:
        pr("  %6.3f %5d | J0 = 0 (|tau| too large) | %14.4f (at J = %d)" % (mt, r["deg"], cmax[0], cmax[1]))
pr("  e^{-0.3621/|tau|} for reference: " + ", ".join("%.3f: %.2e" % (x, math.exp(-0.3621 / x)) for x in (0.3, 0.2, 0.1, 0.05, 0.03, 0.02)))
pr("  [%.0f s]" % (time.time() - T0))

# ---- Corollary 94 (c) on U0: with the cut at J0
pr("-- Corollary 94 (c): |O(-q) e^{-iV/(2tau)} - (1+i)/2 (2/sqrt3)^{1/2} O(-p) sum_{j<J0} beta_j tau^j| / e^{-0.3621/|tau|} (needs to be bounded) --")
for r in rows:
    if r["deg"] < 70:
        continue
    tau, mt, p = r["tau"], r["mt"], r["p"]
    phi = mp.mpf(r["deg"]) * mp.pi / 180
    k = mp.cos(phi - PSI0) / mt
    J0 = int(mp.floor(mp.mpf("0.9") * G0 * k))
    if J0 < 1:
        continue
    Op = r["e1"] + I * r["o1"]
    lhs = r["Om"] * mp.exp(-I * V / (2 * tau))
    d = abs(lhs - (1 + I) / 2 * C0 * Op * series(tau, J0))
    if r["deg"] in (70, 80, 89):
        pr("  |tau| = %.3f arg %2d: J0 = %2d, |p| = %.2e: %.4e" % (mt, r["deg"], J0, abs(p), d / mp.exp(-mp.mpf("0.3621") / mt)))

# ---- Corollary 92 (a) exact, (b), (c)/(d)
pr("-- Corollary 92 (a): the exact relations; (b): |G(-i) + (o1/e1) G(i)| / e^{-V sin(phi)/(2|tau|)} --")
mx = 0
for r in rows:
    e1, o1 = r["e1"], r["o1"]
    e2, o2 = evenodd(I, r["p"], 3)
    Op = e1 + I * o1
    t1 = abs(r["Gm"] - (-(o1 / e1) * r["Gi"] + r["Km"] / e1)) / abs(r["Gm"])
    t2 = abs(r["Om"] - ((1 + I) / 2 * Op / e1 * r["Gi"] + (1 - I) / 2 * r["Km"] / e1)) / abs(r["Om"])
    t3 = abs(r["Kp"] - (r["Gi"] / e1 + o2 / e1 * r["Km"])) / abs(r["Kp"])
    mx = max(mx, t1, t2, t3)
pr("  the three relations of (a) at all %d points: largest relative defect %.1e" % (len(rows), mx))
for r in rows:
    if r["deg"] not in (15, 45, 85, 89) or abs(r["p"]) > 0.5:
        continue
    phi = mp.mpf(r["deg"]) * mp.pi / 180
    b = abs(r["Gm"] + r["o1"] / r["e1"] * r["Gi"]) / mp.exp(-V * mp.sin(phi) / (2 * r["mt"]))
    if r["mt"] in (mp.mpf("0.3"), mp.mpf("0.05"), mp.mpf("0.02")):
        pr("  |tau| = %.3f arg %2d: %.4f" % (r["mt"], r["deg"], b))
# the bounds for |p| <= 1/2, on the circle |p| = 1/2 (maximum principle)
m1 = m2 = m3 = 0
for k in range(720):
    pp = mp.mpf(1) / 2 * mp.expjpi(mp.mpf(k) / 360)
    e1, o1 = evenodd(I, pp, 1); e2, o2 = evenodd(I, pp, 3)
    m1 = max(m1, abs(e1 - 1)); m2 = max(m2, abs(o1)); m3 = max(m3, abs(o2))
pr("  on |p| = 1/2 (720 points): max |e1 - 1| = %.4f (<= 0.18), max |o1| = %.4f (<= 0.69), max |o2| = %.4f (<= 0.39)" % (m1, m2, m3))
pr("-- Corollary 92 (c), (d): G(-i; e^{-tau}) at fixed sigma: (2/sqrt3)^{1/2} e^{-iV/(2tau)} for sigma < pi^2/V = %.3f, -i p (2/sqrt3)^{1/2} e^{iV/(2tau)} beyond --" % (mp.pi ** 2 / V))
for sg in (5, 9, 10.5, 15):
    for t in (mp.mpf("0.01"), mp.mpf("0.005"), mp.mpf("0.0025")):
        tau = t * (1 + I * sg)
        q = mp.exp(-tau); p = mp.exp(-mp.pi ** 2 / tau)
        Gm, _ = Gser(-I, q)
        l1 = C0 * mp.exp(-I * V / (2 * tau)); l2 = -I * p * C0 * mp.exp(I * V / (2 * tau))
        pr("  sigma = %5.1f t = %.4f |tau| = %.4f: |G(-i)/lead1 - 1| = %.2e, |G(-i)/lead2 - 1| = %.2e" % (sg, t, abs(tau), abs(Gm / l1 - 1), abs(Gm / l2 - 1)))
pr("  [%.0f s]" % (time.time() - T0))
