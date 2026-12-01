# T8 of docs/related-tmin.md: the Turaev-Viro invariants of the Gieseking manifold against psi_1*.
# Gieseking manifold: one ideal tetrahedron, one edge.  Chen-Yang (arXiv:1503.02547, section 3.4.1; as read), r odd, q = h, h^2 = t of order r:
#     TV_r = sum_{a=0}^{[(r-2)/3]} [2a+1] |a a a; a a a|,   |a a a; a a a| = ([a]!^3/[3a+1]!)^2 sum_{z=3a}^{4a} (-1)^z [z+1]!/([z-3a]!^4 [4a-z]!^3),
#     [n] = (h^n - h^-n)/(h - 1/h).
# 1. this against their table;  2. TV_r = eta^4 <Omega_0, Omega_0, Omega_0> on the figure-eight knot with framing 0 and two meridians with
# framings -2, +2 (even colours; eta^-2 = sum of Delta_n^2 over even n): the closed manifold E(4_1) u K x~ I, the boundary of the orientation
# I-bundle of the Gieseking manifold;  3. TV_r = (1/2r) sum_{N mod r} (2 - h^N - h^-N) J_N(4_1; t), J_N = sum_n prod_{k<=n} (t^N + t^-N - t^k - t^-k);
# 4. TV_r = -1 + sum_{n=0}^{(r-1)/2} c_n, c_n = (-1)^n t^{-n(n+1)/2} sum_j [n j]_t^2 t^{j(j+1)} (the constant term in u of prod_{k<=n} (u + 1/u - t^k - t^-k));
# 5. TV_r against S_r = sum_{n<r} (-1)^n h^{n(n+1)/2} (-h;h)_n = 3 psi_1*(h) at h = e^{2 pi i/r};  6. Galois orbits.
from math import gcd
import numpy as np
from mpmath import *
from wrt_lib import setup
mp.dps = 40
def tv_gies(h, r):
    qi = [mpc(0)] + [(h**n - h**(-n))/(h - 1/h) for n in range(1, 2*r)]
    fac = [mpc(1)]
    for n in range(1, 2*r): fac.append(fac[-1]*qi[n])
    tot = mpc(0)
    for a in range((r - 2)//3 + 1):
        s = mpc(0)
        for z in range(3*a, 4*a + 1):
            if z + 1 >= r: break
            s += (-1)**z*fac[z + 1]/(fac[z - 3*a]**4*fac[4*a - z]**3)
        tot += qi[2*a + 1]*(fac[a]**3/fac[3*a + 1])**2*s
    return tot
def surgery_form(r, j):
    """eta^4 <Omega_0, Omega_0, Omega_0> on 4_1 (framing 0) with meridians of framings -2 and +2; A = e^{2 pi i j/(4r)}, h = A^2"""
    A, a, br, qi, Delta, mu = setup(r, j)
    w = lambda n, f: sum(Delta[k]*mu[k]**f*qi((n + 1)*(k + 1))/qi(n + 1) for k in range(0, r - 1, 2))
    tot = mpc(0)
    for N in range(1, r, 2):
        J = mpc(0)
        for n in range(0, N):
            p = mpc(1)
            for k in range(1, n + 1): p *= br[N + k]*br[N - k]
            J += p
        tot += qi(N)**2*J*w(N - 1, -2)*w(N - 1, 2)
    return tot/sum(Delta[n]**2 for n in range(0, r - 1, 2))**2
def colour_sum(h, r):
    tot = mpc(0)
    for N in range(1, r):
        x = h**(2*N) + h**(-2*N); p = mpc(1); s = mpc(1)
        for k in range(1, min(N, r - N)):
            p *= x - h**(2*k) - h**(-2*k); s += p
        tot += (2 - h**N - h**(-N))*s
    return tot/(2*r)
def constant_terms(h, r):
    t = h*h; fac = [mpc(1)]
    for n in range(1, r): fac.append(fac[-1]*(1 - t**n))
    binom = lambda n, j: fac[n]/(fac[j]*fac[n - j])
    return -1 + sum((-1)**n*t**(-n*(n + 1)//2)*sum(binom(n, j)**2*t**(j*(j + 1)) for j in range(n + 1)) for n in range((r - 1)//2 + 1))
def Speriod(z, Q, r):
    s = mpc(0); poch = mpc(1)
    for n in range(r):
        s += z**n*Q**(n*(n + 1)//2)*poch; poch *= 1 + Q**(n + 1)
    return s
if __name__ == "__main__":
    print("1. Chen-Yang's table, QV_r = 2 pi/(r - 2) log TV_r at h = e^{2 pi i/r}: printed 7: 1.81736, 11: 1.62276, 21: 1.43255, 101: 1.14319, 201: 1.08943")
    print("   here: " + ", ".join(f"{r}: {nstr(2*pi/(r - 2)*log(tv_gies(exp(2j*pi/r), r).real), 6)}" for r in (7, 11, 21, 101, 201)), flush=True)
    print("2.-4. the three other forms against the 6j form, largest difference over all primitive roots (relative)")
    for r in (7, 9, 11, 13, 17):
        d2 = d3 = d4 = mpf(0)
        for j in range(1, r):
            if gcd(j, r) != 1: continue
            h = exp(2j*pi*j/r); T = tv_gies(h, r)            # below: A = e^{2 pi i (2j)/(4r)}, A^2 = h
            d2 = max(d2, abs(surgery_form(r, 2*j) - T)/abs(T)); d3 = max(d3, abs(colour_sum(h, r) - T)/abs(T)); d4 = max(d4, abs(constant_terms(h, r) - T)/abs(T))
        print(f"   r = {r}: surgery form {nstr(d2, 3)}, sum over colours {nstr(d3, 3)}, constant terms {nstr(d4, 3)}", flush=True)
    print("5. at h = e^{2 pi i/r}: S_r = sum_{n<r} (-1)^n h^{n(n+1)/2} (-h;h)_n = 3 psi_1*(h);  w = S_r e^{-2 pi i (r + 14)/60}/TV_r")
    print("   pi/(2 sqrt 3) =", nstr(pi/(2*sqrt(3)), 6), ", pi/2 =", nstr(pi/2, 6))
    for r in (31, 41, 61, 81, 101, 151, 201):
        h = exp(2j*pi/r); T = tv_gies(h, r).real; S = Speriod(-1, h, r); w = S*exp(-2j*pi*mpf(r + 14)/60)/T
        print(f"   r = {r:3d}: TV_r = {nstr(T, 10):>16s}   |S_r|/TV_r = {nstr(abs(S)/T, 8)}   (1 - Re w) r = {nstr((1 - w.real)*r, 6)}   -(Im w) r = {nstr(-w.imag*r, 6)}", flush=True)
    print("6. Galois orbits, r = 17, 19, 23: TV_r against a0 + a1 P S(z; Q) + a2 (conjugate term), Q = h^(e/2), e = +-1, +-2, +-4, z = +-h^(k/2), |k| <= 12,")
    print("   P in {1, 1/(1-h), 1/(h-1/h), 1-h, 1/|1-h|^2}; and the ratio TV_r/|S(z; Q)|")
    RS = (17, 19, 23)
    T = {r: np.array([complex(tv_gies(exp(2j*pi*j/r), r)) for j in range(1, r)]) for r in RS}
    hs = {r: np.array([np.exp(2j*np.pi*j/r) for j in range(1, r)]) for r in RS}
    def S(r, e2, sig, k2): return np.array([complex(Speriod(sig*(mpmathify(h)**((r + 1)//2))**k2, (mpmathify(h)**((r + 1)//2))**e2, r)) for h in hs[r]])
    pref = {"1": lambda h: 1 + 0*h, "1/(1-h)": lambda h: 1/(1 - h), "1/(h-1/h)": lambda h: 1/(h - 1/h), "(1-h)": lambda h: 1 - h, "1/|1-h|^2": lambda h: 1/((1 - h)*(1 - 1/h))}
    best = 9.0; spread = 9.0
    for e2 in (2, -2, 4, -4, 1, -1):
        for sig in (1, -1):
            for k2 in range(-12, 13):
                wr = {pn: 0.0 for pn in pref}; sp = 0.0
                for r in RS:
                    B = S(r, e2, sig, k2); Bc = S(r, -e2, sig, -k2)
                    rat = T[r].real/np.abs(B); sp = max(sp, float(np.max(np.abs(rat - rat.mean()))/abs(rat.mean())))
                    for pn, pf in pref.items():
                        P = pf(hs[r]); M = np.stack([np.ones(len(B)), P*B, np.conj(P)*Bc], axis=1)
                        c, *_ = np.linalg.lstsq(M, T[r], rcond=None)
                        wr[pn] = max(wr[pn], float(np.linalg.norm(M @ c - T[r])/np.linalg.norm(T[r])))
                best = min(best, min(wr.values())); spread = min(spread, sp)
    print(f"   smallest largest residual of the linear fit: {best:.2f};  smallest largest spread of TV_r/|S| over an orbit: {spread:.2f}")
