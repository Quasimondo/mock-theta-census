"""Addendum v56: the kernel integral of the family with two Jacobi variables below the real axis (Theorem 38), for general y.
   Notation of v34/v35: a point (a, c0, x), y = -q e^(2 pi i c0), kappa = c0 + x/2, a1 = a - c0, wt = e^(2 pi i c0/x), z = e^(2 pi i a), z1 = e^(2 pi i a1).
   J(a1/b; wt) = int e^(-pi i y^2 + 2 pi (a1/b) y)/(Phi_b(y) (1 + e^(2 pi y/b)/wt)) dy   over a line admissible for the strip 0 (v35).
   Im x < 0; s = y/b, w = e^(2 pi s); the line is  L* + i eta,  L* = sigma R, sigma = -i/(2x),  with  max(kh - 1, -1/2) < eta < min(kh, 1/2),  kh = Im kappa/Im x  (-1/2 < kh < 3/2).
   Theorem 38:  J(a1/b; wt)/b = N_Q(1/z1) [ rh0 mu(a) + C_wt(a1) mu(a1 - 1/2) + E_wt(a1) ] + rh0 Q0_c0(a) + C_wt(a1) Q1(a1),
     rh0 = e^(pi i c0^2/x + 2 pi i a1 c0/x)/(P wt; P^2)_inf,
     rho_k(wt) = (-1)^(k+1) wt P^(k^2+3k+1)/((P^2;P^2)_inf (P^2;P^2)_k (1 - wt P^(2k+1))),   C_wt, E_wt as C, E of v55 with these rho_k,
     Q0_c0(a) = i Q^(3/8) e^(-pi i a) sum_{j>m>=0} c_j e^(2 pi i j c0) z^(-m) Q^((2jm+j-1-m-m^2)/2),   Q1 as in v55.
   (a) the theorem against quadrature at several (x, c0, a): c0 = 0 (y = -q, v55), c0 = -x/2 (y = -q^(1/2)), c0 = 1/2 - x/2 (y = q^(1/2)), generic c0
   (b) the classical point of phi_0, phi_1 (c0 = -x/2, a1 = 1 and 1 + x): J from the formula against N(tau) of v38 (kernel integrals with the code of v38) and against the false theta form of v51
   (c) J through state integrals:  mu(a1 - 1/2) and mu(a) eliminated with I(a1/b) and I((a + 1/2)/b)  (Corollary of v56)
   (d) the relation between neighbouring state integrals below the axis:
         C''(a) I((a-1)/b) + C''(a-1) I(a/b) = b N_Q(1/z) [ C''(a) C''(a-1) gamma(a - 3/2) + C''(a) E''(a-1) + C''(a-1) E''(a) ]
Usage: python3 y1_below.py [a b c d]"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "v38")); sys.path.insert(0, os.path.join(here, "..", "v55"))
from mpmath import mp, mpf, mpc, exp, pi, sqrt, quad, nstr, qp, im
from k1_below import Below, H
from other import Nvec, false_theta, CH1, CH7, Smat, cfac, I
mp.dps = 22
parts = sys.argv[1:] or ["a", "b", "c", "d"]

class BelowY(Below):
    def __init__(self, x, c0):
        Below.__init__(self, x); self.c0 = c0 = mpc(c0); x = self.x
        self.wt = exp(2*pi*I*c0/x); self.kh = im(c0 + x/2)/im(x)
        assert -H < self.kh < mpf(3)/2, "kappa-hat outside (-1/2, 3/2)"
        self.eta = (max(self.kh - 1, -H) + min(self.kh, H))/2
        self.r0w = 1/qp(self.P*self.wt, self.P**2)
    def rhow(self, k):
        P = self.P; return -(-1)**k*self.wt*P**(k*k + 3*k + 1)/(self.PP*qp(P**2, P**2, k)*(1 - self.wt*P**(2*k + 1)))
    def Jy_direct(self, a):
        x = self.x; a1 = a - self.c0; P = self.P; Q = self.Q; qh = self.Qp(H); sh = self.sh; off = I*self.eta
        f = lambda s: exp(-pi*I*x*s*s + 2*pi*a1*s)*qp(-qh*exp(2*pi*x*s), Q)/(qp(-P*exp(2*pi*s), P**2)*(1 + exp(2*pi*s)/self.wt))
        return self.b*quad(lambda t: f(off + t*sh)*sh, [-12, -8, -5, -3, -2, -1, -0.5, 0, 0.5, 1, 2, 3, 5, 8, 12])
    def Q0c(self, a):
        z = exp(2*pi*I*a); e0 = exp(2*pi*I*self.c0); q0 = mpc(0)
        for j in range(1, 30):
            c = self.cj(j)*e0**j
            for m in range(0, j): q0 += c*z**(-m)*self.Qp(mpf(2*j*m + j - 1 - m - m*m)/2)
        return I*self.Qp(mpf(3)/8)*exp(-pi*I*a)*q0
    def Jy_formula(self, a):
        x = self.x; c0 = self.c0; a1 = a - c0; z1 = exp(2*pi*I*a1)
        rh0 = exp(pi*I*c0*c0/x + 2*pi*I*a1*c0/x)*self.r0w
        Cw = self.C(self.rhow, a1); q1 = self.Q01(a1)[1]
        return self.b*(self.NQ(1/z1)*(rh0*self.mu(a) + Cw*self.mu(a1 - H) + self.E(self.rhow, a1)) + rh0*self.Q0c(a) + Cw*q1)
    def Jy_states(self, a):
        """the same with mu(a1 - 1/2) and mu(a) replaced through the state integrals I(a1/b), I((a + 1/2)/b) (formula for I of Theorem 37)"""
        x = self.x; c0 = self.c0; a1 = a - c0; z1 = exp(2*pi*I*a1); b = self.b
        I1 = self.J_direct(a1, kernel=False); a2 = a + H; I2 = self.J_direct(a2, kernel=False)
        N1 = self.NQ(1/z1); N2 = self.NQ(exp(-2*pi*I*a2))
        mu1 = ((I1/b - self.C(self.rho2, a1)*self.Q01(a1)[1])/N1 - self.E(self.rho2, a1))/self.C(self.rho2, a1)       # mu(a1 - 1/2)
        mu2 = ((I2/b - self.C(self.rho2, a2)*self.Q01(a2)[1])/N2 - self.E(self.rho2, a2))/self.C(self.rho2, a2)       # mu(a)
        rh0 = exp(pi*I*c0*c0/x + 2*pi*I*a1*c0/x)*self.r0w; Cw = self.C(self.rhow, a1)
        return b*(N1*(rh0*mu2 + Cw*mu1 + self.E(self.rhow, a1)) + rh0*self.Q0c(a) + Cw*self.Q01(a1)[1])

if __name__ == "__main__":
    print(f"{mp.dps} digits")
    x1 = mpc("0.3", "-0.6"); x2 = mpc("-0.2", "-0.5")
    if "a" in parts:
        print("(a) Theorem 38: J(a1/b; wt) by quadrature on L* + i eta against the formula")
        for x, c0, a, name in ((x1, 0, mpc("0.37"), "y = -q"), (x1, -x1/2, mpc("0.37"), "y = -q^(1/2)"), (x2, -x2/2, mpc("0.8", "0.15"), "y = -q^(1/2)"),
                               (x1, H - x1/2, mpc("0.37"), "y = q^(1/2)"), (x2, H - x2/2, mpc("-0.3", "0.2"), "y = q^(1/2)"), (x1, mpc("0.21", "0.1"), mpc("0.6", "-0.1"), "generic"),
                               (x2, mpc("-0.4", "0.3"), mpc("0.1", "0.3"), "generic")):
            B = BelowY(x, c0); Jd = B.Jy_direct(a)
            print(f"   x = {nstr(x, 3)}, c0 = {nstr(mpc(c0), 3)} ({name}), a = {nstr(a, 3)}, kappa-hat = {nstr(B.kh, 3)}: J = {nstr(Jd, 12)}, difference {nstr(abs(Jd - B.Jy_formula(a)), 3)}", flush=True)
    if "b" in parts:
        print("(b) the classical point of (phi_0, phi_1): N(tau) from the formula of Theorem 38 against the kernel integrals of v38 and the false theta form of v51")
        for tau in (x1, x2):
            B = BelowY(tau, -tau/2); b = B.b
            qq = lambda al: exp(2*pi*I*tau*al); pre = I/b*exp(pi*I/(24*tau))
            Nf = [pre*qq(mpf(1)/60)*B.Jy_formula(1 - tau/2), pre*qq(mpf(19)/60)*B.Jy_formula(1 + tau - tau/2)]
            Nk = Nvec(tau)
            S = Smat(); th = lambda t: [false_theta(CH1, t), -false_theta(CH7, t)]
            t1 = th(tau); t2 = th(-1/tau); c = cfac(tau)
            Nt = [t1[0]/2 - c*(S[0, 0]*t2[0] + S[0, 1]*t2[1])/2, t1[1]/2 - c*(S[1, 0]*t2[0] + S[1, 1]*t2[1])/2]
            print(f"   tau = {nstr(tau, 3)}: N = ({nstr(Nf[0], 12)}, {nstr(Nf[1], 12)});  against v38: {nstr(max(abs(Nf[0] - Nk[0]), abs(Nf[1] - Nk[1])), 3)};  against (Theta^ - c S Theta^(-1/tau))/2: {nstr(max(abs(Nf[0] - Nt[0]), abs(Nf[1] - Nt[1])), 3)}", flush=True)
    if "c" in parts:
        print("(c) J with the two Mordell integrals replaced through state integrals:")
        for x, c0, a in ((x1, 0, mpc("0.37")), (x1, -x1/2, mpc("0.37")), (x2, mpc("-0.4", "0.3"), mpc("0.1", "0.3"))):
            B = BelowY(x, c0)
            print(f"   x = {nstr(x, 3)}, c0 = {nstr(mpc(c0), 3)}, a = {nstr(a, 3)}: difference {nstr(abs(B.Jy_direct(a) - B.Jy_states(a)), 3)}", flush=True)
    if "d" in parts:
        print("(d) the relation between I((a-1)/b) and I(a/b):")
        for x, a in ((x1, mpc("0.37")), (x2, mpc("0.8", "0.15")), (x1, mpc("1.6", "-0.2"))):
            B = Below(x); z = exp(2*pi*I*a); C2 = lambda t: B.C(B.rho2, t); E2 = lambda t: B.E(B.rho2, t)
            lhs = C2(a)*B.J_direct(a - 1, kernel=False) + C2(a - 1)*B.J_direct(a, kernel=False)
            rhs = B.b*B.NQ(1/z)*(C2(a)*C2(a - 1)*B.gam(a - mpf(3)/2) + C2(a)*E2(a - 1) + C2(a - 1)*E2(a))
            print(f"   x = {nstr(x, 3)}, a = {nstr(a, 3)}: left side {nstr(lhs, 12)}, difference {nstr(abs(lhs - rhs), 3)}", flush=True)
