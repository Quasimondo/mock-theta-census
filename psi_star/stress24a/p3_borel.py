"""Round 24a, Priority 3: Observations M94 (v226) and M95 (v228): K+ and K- as (lateral) Borel sums of sum beta_j tau^j.
S^{B,psi}(tau) = tau^{-1/2} int_0^{infty e^{i psi}} e^{-zeta/tau} zeta^{-1/2} B(zeta) d zeta, B = sum beta_j zeta^j / Gamma(j + 1/2),
B replaced by its Pade approximants [L/L] (L = 30, 34: the spread is the error estimate). The singularity of B nearest 0 is at
zeta = iV (p2_borel.py), so the ray psi = 90 deg is the Stokes line; psi = 45 deg is to its right, 135 deg to its left.
Compared with K+ / ((2/sqrt3)^{1/2} e^{iV/(2tau)}) from direct sums (p2_K_lib.py); K- enters through M95 (the jump across the Stokes line)."""
import sys, os, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "stress23c"))
import mpmath as mp
from p1 import load_beta


T0 = time.time()
beta = load_beta()
mp.mp.dps = 40
I = mp.mpc(0, 1)
V = mp.clsin(2, mp.pi / 3)
C0 = mp.sqrt(2 / mp.sqrt(3))
c = [beta[j] / mp.gamma(j + mp.mpf(1) / 2) for j in range(80)]
PADE = {}
for L in (30, 34):
    p, q = mp.pade(c[:2 * L + 1], L, L)
    PADE[L] = (p[::-1], q[::-1])


def Bp(z, L):
    p, q = PADE[L]
    return mp.polyval(p, z) / mp.polyval(q, z)


def borel(tau, psi_deg, L):
    e = mp.expjpi(mp.mpf(psi_deg) / 180)
    f = lambda r: mp.exp(-r * e / tau) * (r * e) ** (-mp.mpf(1) / 2) * Bp(r * e, L) * e
    # substitution r = s^2 removes the r^{-1/2}
    g = lambda s: 2 * s * f(s * s)
    top = mp.sqrt(80 * abs(tau) / mp.cos(mp.mpf(psi_deg) * mp.pi / 180 - mp.arg(tau)))
    return tau ** (-mp.mpf(1) / 2) * mp.quad(g, [0, top / 4, top / 2, top])


def direct(tau):
    # K+ and K- from the series, as in p2_K.py (imported functions)
    sys.argv = ["x"]
    mp.mp.dps = 120
    q = mp.exp(-tau); p = mp.exp(-mp.pi ** 2 / tau)
    Gi, _ = PK.Gser(I, q); Gm, _ = PK.Gser(-I, q)
    e1, o1 = PK.evenodd(I, p, 1); e2, o2 = PK.evenodd(I, p, 3)
    Km = o1 * Gi + e1 * Gm; Kp = e2 * Gi + o2 * Gm
    mp.mp.dps = 40
    return Kp, Km


import p2_K_lib as PK

print("== 24a.3 Observations M94, M95: Pade-Borel sums along psi = 45 and 135 deg ==")
print("  %6s %4s | %11s %11s | %14s | %22s" % ("|tau|", "arg", "|S45/k+ - 1|", "spread", "|K-|/|K+|", "(S135 - k+) e^{iV/2tau} C0 / K-"))
for mt, deg in ((0.1, 60), (0.15, 80), (0.2, 85), (0.2, 89), (0.3, 87)):
    tau = mp.mpf(mt) * mp.expjpi(mp.mpf(deg) / 180)
    Kp, Km = direct(tau)
    kp = Kp / (C0 * mp.exp(I * V / (2 * tau)))
    s45 = [borel(tau, 45, L) for L in (30, 34)]
    s135 = [borel(tau, 135, L) for L in (30, 34)]
    d135 = (s135[0] - kp) * C0 * mp.exp(I * V / (2 * tau)) / Km
    print("  %6.2f %4d | %11.2e %11.2e | %14.2e | |. - i| = %.1e (spread %.1e)   [%.0f s]" % (
        mt, deg, abs(s45[0] / kp - 1), abs(s45[0] - s45[1]) / abs(kp), abs(Km) / abs(Kp),
        abs(d135 - I), abs(s135[0] - s135[1]) * abs(C0 * mp.exp(I * V / (2 * tau)) / Km), time.time() - T0), flush=True)
print("  M94/M95: K+ is the Borel sum along the ray to the right of the Stokes line (45 deg); the sum to its left differs by i K- (text: i to 1.3e-8 at |tau| = 0.2, 85 deg)")
