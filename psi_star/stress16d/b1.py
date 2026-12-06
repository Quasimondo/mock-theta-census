"""Round 16d, block 4 (Priority 3): (B1) of v12 at a new point above the axis, own code (Phi_b from my round 14a core14a).
I(u) = int_L e^{-pi i y^2 + 2 pi u y}/Phi_b(y) dy on the line through 0 at angle -delta, delta = (pi/2 - |arg b|)/2;
(B1) I(u) = p^{-1} e^{2 pi i u/b} [I(u + 1/b) + p^{-1} I(u + 2/b)],  I(u) = q^{1/2} e^{2 pi i u b} [I(u + b) + q^{1/2} I(u + 2b)],
p = e^{-pi i/x}, q = e(x); and the functional equation behind it, Phi_b(y + i/b) = Phi_b(y)/(1 + p^{-1} e^{2 pi y/b}).
Control: p in place of p^{-1} in the first relation."""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "stress14a"))
import mpmath as mp
from mpmath import mpc, mpf
from core14a import Setup
mp.mp.dps = 30
I = mpc(0, 1); PI = mp.pi
for x, u in ((mpc("0.6", "0.35"), mpc("0.2", "-0.1")), (mpc("-0.7", "0.5"), mpc("-0.15", "0.3"))):
    S = Setup(x); b = S.b
    d = mp.exp(-I * (PI / 2 - abs(mp.arg(b))) / 2)
    dec = abs(mp.re(PI * I * d * d))
    R = mp.sqrt(80 / dec) + 10 * abs(u) + 10

    def Iu(v):
        return mp.quad(lambda t: mp.exp(-PI * I * (t * d) ** 2 + 2 * PI * v * t * d) / S.phib(t * d) * d, mp.linspace(-R, R, 41))
    p = mp.exp(-PI * I / x); q = mp.exp(2 * PI * I * x)
    y = mpc("0.13", "-0.21")
    fe = abs(S.phib(y + I / b) - S.phib(y) / (1 + mp.exp(2 * PI * y / b) / p)) / abs(S.phib(y))
    I0 = Iu(u)
    r1 = p ** -1 * mp.exp(2 * PI * I * u / b) * (Iu(u + 1 / b) + p ** -1 * Iu(u + 2 / b))
    qh = mp.exp(PI * I * x)      # q^{1/2} = e^{pi i x} (fractional powers as in v12; the principal sqrt is the other sign here)
    r2 = qh * mp.exp(2 * PI * I * u * b) * (Iu(u + b) + qh * Iu(u + 2 * b))
    ctl = p * mp.exp(2 * PI * I * u / b) * (Iu(u + 1 / b) + p * Iu(u + 2 / b))
    print("x = %s, u = %s: functional equation %.1e; (B1) first %.1e, second %.1e; control (p for 1/p) %.2e" % (
        mp.nstr(x, 3), mp.nstr(u, 3), fe, abs(r1 - I0) / abs(I0), abs(r2 - I0) / abs(I0), abs(ctl - I0) / abs(I0)), flush=True)
