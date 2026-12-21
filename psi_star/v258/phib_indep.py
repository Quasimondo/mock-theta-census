"""Faddeev's Phi_b from its integral representation, independent of psi_star/v254/faddeev.py (Claude Opus 5.5).

log Phi_b(z) = int_{R + i delta} e^{-2izw} / (4 sinh(bw) sinh(w/b)) dw/w   (|Im z| < (b + 1/b)/2),
extended by the functional equations Phi_b(z - i b^{+-1}/2) = (1 + e^{2 pi b^{+-1} z}) Phi_b(z + i b^{+-1}/2).
"""
import mpmath as mp

class Phib:
    def __init__(self, b, dps=30):
        self.b = mp.mpf(b); self.dps = dps
        mp.mp.dps = dps
        self.delta = mp.pi*self.b/2          # contour R + i delta, below the first poles i pi b, i pi/b
    def _log_strip(self, z):
        b = self.b; d = self.delta
        rate = (b + 1/b) - 2*abs(mp.im(z))
        U = (2.3*self.dps + 10)/rate + 2
        def f(u):
            w = mp.mpc(u, d)
            return mp.exp(-2j*z*w)/(4*mp.sinh(b*w)*mp.sinh(w/b)*w)
        n = int(max(40, 2*U*(abs(mp.re(z)) + 1)))
        pts = mp.linspace(-U, U, n)
        return mp.quad(f, pts)
    def log(self, z):
        """log Phi_b(z) (up to 2 pi i Z, which does not matter for exp)"""
        b = self.b; z = mp.mpc(z); acc = mp.mpc(0)
        # big steps by i/b:  Phi(y) = Phi(y - i/b) / (1 + e^{2 pi (y - i/(2b))/b})
        while mp.im(z) > 1/(2*b):
            acc -= mp.log(1 + mp.exp(2*mp.pi*(z - 1j/(2*b))/b)); z -= 1j/b
        while mp.im(z) < -1/(2*b):
            acc += mp.log(1 + mp.exp(2*mp.pi*(z + 1j/(2*b))/b)); z += 1j/b
        # small steps by i b into |Im z| <= b/2
        while mp.im(z) > b/2:
            acc -= mp.log(1 + mp.exp(2*mp.pi*b*(z - 1j*b/2))); z -= 1j*b
        while mp.im(z) < -b/2:
            acc += mp.log(1 + mp.exp(2*mp.pi*b*(z + 1j*b/2))); z += 1j*b
        return acc + self._log_strip(z)

if __name__ == "__main__":
    import time
    for X in (5, 15):
        P = Phib(X**-0.5, 25); b = P.b; t0 = time.time()
        for z in (mp.mpc(0.3, 0.1), mp.mpc(-1.2, 0.4), mp.mpc(2.0, -0.7)):
            e1 = abs(mp.exp(P.log(z - 1j*b/2) - P.log(z + 1j*b/2)) - (1 + mp.exp(2*mp.pi*b*z)))
            e2 = abs(mp.exp(P.log(z - 1j/(2*b)) - P.log(z + 1j/(2*b))) - (1 + mp.exp(2*mp.pi*z/b)))
            # inversion: Phi(z)Phi(-z) = Phi(0)^2 e^{pi i z^2}, Phi(0)^2 = e^{pi i (b^2 + b^-2)/12}
            e3 = abs(mp.exp(P.log(z) + P.log(-z)) - mp.exp(mp.pi*1j*z*z + mp.pi*1j*(b*b + 1/(b*b))/12))
            print(X, z, "FE_b %.1e  FE_1/b %.1e  inversion %.1e" % (e1, e2, e3))
        print("  %.1f s" % (time.time() - t0))

import numpy as np
class PhibFast:
    """The same representation, trapezoid rule in double precision on R + i delta (exponentially convergent for
    this analytic, exponentially decaying integrand), vectorised over z; shifts as in Phib."""
    def __init__(self, b, h=None):
        self.b = float(b); self.d = np.pi*self.b/2
        self.h = h if h is not None else min(0.02, self.b/8)
    def log(self, z):
        b = self.b; z = np.asarray(z, dtype=complex).copy(); acc = np.zeros_like(z)
        for _ in range(4000):
            m = z.imag > 1/(2*b)
            if not m.any(): break
            acc[m] -= np.log1p(np.exp(2*np.pi*(z[m] - 1j/(2*b))/b)); z[m] -= 1j/b
        for _ in range(4000):
            m = z.imag < -1/(2*b)
            if not m.any(): break
            acc[m] += np.log1p(np.exp(2*np.pi*(z[m] + 1j/(2*b))/b)); z[m] += 1j/b
        for _ in range(4000):
            m = z.imag > b/2
            if not m.any(): break
            acc[m] -= np.log1p(np.exp(2*np.pi*b*(z[m] - 1j*b/2))); z[m] -= 1j*b
        for _ in range(4000):
            m = z.imag < -b/2
            if not m.any(): break
            acc[m] += np.log1p(np.exp(2*np.pi*b*(z[m] + 1j*b/2))); z[m] += 1j*b
        U = 40.0/(1/b) + 4.0                    # decay e^{-(b + 1/b - 2|Im z|)|u|} >= e^{-|u|/b}
        u = np.arange(-U, U + self.h/2, self.h); w = u + 1j*self.d
        ker = 1/(4*np.sinh(b*w)*np.sinh(w/b)*w)*self.h
        out = np.empty(z.shape, dtype=complex)
        for i0 in range(0, z.size, 64):
            zz = z.ravel()[i0:i0 + 64]
            out.ravel()[i0:i0 + 64] = np.exp(-2j*np.outer(zz, w)) @ ker
        return acc + out
