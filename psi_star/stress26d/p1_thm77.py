# 26d, Priority 1: reading of v79 Theorem 77 (a), with a numerical check of each step (mpmath, 40 digits), and part (b) at
# new points. Definitions of v79: q = Q, j(x) = j(x; Q) = (x, Q/x, Q; Q)_inf, theta1(x) = sum Q^{n(n-1)/2} x^n = j(-x),
# h_n = -(1/2) Q^{-n(n+1)/2}/(-Q;Q)_n, phi_inf(xi) = sum_n h_n Q^{n(n-1)/2} xi^n (|xi| < |Q|),
# H_mu(x) = sum_n phi_inf(mu Q^{-n}) / theta1(mu Q^{-n}/x),  f_mu(z) = z^{-1} H_mu(1/z).
import mpmath as mp
mp.mp.dps = 40
Q = mp.mpc(0.28, 0.21)

def qp(a, n=None): return mp.qp(a, Q, n) if n is not None else mp.qp(a, Q)
def j(x): return qp(x) * qp(Q / x) * qp(Q)
def theta1(x):
    s = mp.mpc(0)
    for n in range(-45, 46): s += Q**(n * (n - 1) // 2) * x**n
    return s
def h(n): return -mp.mpf(1) / 2 * Q**(-n * (n + 1) // 2) / qp(-Q, n)
def phi_series(xi, N=200): return mp.fsum(h(n) * Q**(n * (n - 1) // 2) * xi**n for n in range(N))
def phi_closed(xi):
    return -1 / (2 * qp(-Q)) * mp.fsum(Q**(k * (k + 1) // 2) / (qp(Q, k) * (1 - xi * Q**(k - 1))) for k in range(90))
def Lop(phi, x, mu, N=40):
    return mp.fsum(phi(mu * Q**(-n)) / theta1(mu * Q**(-n) / x) for n in range(-N, N + 1))
def f(z, mu): return Lop(phi_closed, 1 / z, mu) / z

import sys
if __name__ == "__main__":
  if "b" not in sys.argv[1:]:
      print("theta1(x) = j(-x) at x = 0.6+0.3i: %.1e" % float(abs(theta1(mp.mpc(0.6, 0.3)) - j(-mp.mpc(0.6, 0.3)))))
      x0 = mp.mpc(0.6, 0.3)
      print("theta1(y/Q) = (y/Q) theta1(y): %.1e;  theta1(Q^{-n} y) = Q^{-n(n+1)/2} y^n theta1(y), n = 3: %.1e"
            % (float(abs(theta1(x0 / Q) - x0 / Q * theta1(x0))), float(abs(theta1(Q**-3 * x0) - Q**(-6) * x0**3 * theta1(x0)))))
      print("formal equation of h: h_0 = -1/2 and h_n = h_{n+1}(Q^{n+1} + Q^{2n+2}), n < 6: %s"
            % all(abs(h(n) / (h(n + 1) * (Q**(n + 1) + Q**(2 * n + 2))) - 1) < 1e-35 for n in range(6)))
      xi = 0.1 * Q
      print("Borel transform: closed form against the series at |xi| < |Q|: %.1e" % float(abs(phi_closed(xi) - phi_series(xi))))
      for xi in (mp.mpc(0.7, -0.4), mp.mpc(-2.1, 0.5)):
          print("  xi phi(Q xi) = 1 + phi(Q xi) + phi(Q^2 xi) at xi = %s: %.1e"
                % (mp.nstr(xi, 3), float(abs(xi * phi_closed(Q * xi) - 1 - phi_closed(Q * xi) - phi_closed(Q**2 * xi)))))
      print("  poles of phi at Q^{1-j}: (1 - xi Q^{j-1}) phi(xi) finite near xi = Q^{-1} (j = 2): %s"
            % mp.nstr((1 - (Q**-1 + 1e-12) * Q) * phi_closed(Q**-1 + mp.mpf(1e-12)), 8))
      mu = mp.mpc(0.53, 0.31)
      x = mp.mpc(0.8, -0.35)
      phiQ = lambda t: phi_closed(Q * t)
      print("L[phi(Q.)](x) = L[phi](Qx): %.1e" % float(abs(Lop(phiQ, x, mu) - Lop(phi_closed, Q * x, mu))))
      print("L[xi phi(Q xi)](x) = x L[phi](x): %.1e" % float(abs(Lop(lambda t: t * phi_closed(Q * t), x, mu) - x * Lop(phi_closed, x, mu))))
      print("L[1] = 1: %.1e" % float(abs(Lop(lambda t: 1, x, mu) - 1)))
      for z in (mp.mpc(0.4, 0.9), mp.mpc(-1.3, 0.2), mp.mpc(2.2, -1.7)):
          print("Theorem 77 (a): f(z) = 1 + (z/Q) f(z/Q) + (z/Q^2) f(z/Q^2) at z = %s, mu = %s: %.1e"
                % (mp.nstr(z, 3), mp.nstr(mu, 3), float(abs(f(z, mu) - 1 - z / Q * f(z / Q, mu) - z / Q**2 * f(z / Q**2, mu)))))
      # poles: simple poles exactly on -mu^{-1} Q^Z: residue finite, and (z - z_k)^2 f -> 0
      for k in (0, 1, -1):
          zk = -Q**k / mu
          e1, e2 = mp.mpf(1e-10), mp.mpf(1e-14)
          r1 = e1 * f(zk + e1, mu); r2 = e2 * f(zk + e2, mu)
          print("  pole at z = -Q^%d/mu: eps f(z_k + eps) at eps = 1e-10, 1e-14: %s, %s (simple pole: equal)" % (k, mp.nstr(r1, 10), mp.nstr(r2, 10)))
      # no pole elsewhere: f bounded near a generic point and near -Q^k mu (the other spiral)
      print("  near z = -mu Q (not a pole set unless mu^2 in Q^Z): |eps f| at eps = 1e-12: %.1e" % float(abs(1e-12 * f(-mu * Q + 1e-12, mu))))
      # Theorem 77 (b) at a new direction and z: sum z^n Q^{n(n-1)/2} Psi*_n = product form; via the definition y_n = 2(-Q;Q)_inf (-1)^n H_mu(-Q^n)
  if True:
    def Hre(n, mu2):
          """(-1)^n H_mu(-Q^n) by the re-indexing of the proof of (b): (1/j(mu)) (-1)^n sum_m (-1)^m mu^{-m} Q^{m(m+1)/2} phi(mu Q^{n-m})"""
          return (-1)**n / j(mu2) * mp.fsum((-1)**m * mu2**(-m) * Q**(m * (m + 1) // 2) * phi_closed(mu2 * Q**(n - m)) for m in range(-30, 31))
    for mu2 in (mp.mpc(-0.37, 0.62), mp.mpc(1.9, 0.4)):
          d = max(abs(Hre(n, mu2) - (-1)**n * Lop(phi_closed, -Q**n, mu2, N=40)) / abs(Hre(n, mu2)) for n in (0, 2, -2))
          z = mp.mpc(0.55, 0.12)    # |Q| < |z| < 1
          lhs = mp.fsum(z**n * 2 * qp(-Q) * Hre(n, mu2) for n in range(-70, 71))
          J1 = qp(Q)
          rhs = mu2 * qp(Q / z) * J1**3 * j(-z * mu2) * j(-z / mu2) / (j(-z) * j(mu2)**2)
          print("Theorem 77 (b) at mu = %s, z = %s: re-indexing against the definition of H_mu (n = 0, +-2): %.1e; generating function against the product form: %.1e"
                % (mp.nstr(mu2, 3), mp.nstr(z, 3), float(d), float(abs(lhs / rhs - 1))))
