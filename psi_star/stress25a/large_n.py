# 25a, Priority 1: Theorems 231 (v218), 233 (v220) and 243 (v232) at n between 3*10^4 and 10^5,
# with J = floor(sqrt(n)/2), against the exact coefficients of exact.py and the alpha_j, beta_j of coeffs.py.
#   C_J(n)  = (-1)^n sqrt(pi) Re[(1+i)(2/sqrt3)^{1/2} sum_{j<J} beta_j Bh_j(A1, n)],  Bh_j(A,n) = (A/n)^{(2j+1)/4} I_{-j-1/2}(2 sqrt(An))
#   F4_231  = e^{sqrt(Vn)/2}/sqrt(2n) [a+ cos(sqrt(Vn)/2 + pi/4 - pi n/2) + a- cos(sqrt(Vn)/2 + pi/4 + pi n/2)]
#   Thm 231: c(n) = C_J + F4_231 + O(n^-1 e^{sqrt(Vn)/2});  Thm 233: -2p(n) = C_J + O(e^{0.4999 sqrt n})
#   M_J = (2/sqrt5)^{1/2} sum alpha_j B_j(A0, n),  W_J = Re[(1+i)(2/sqrt3)^{1/2} sum beta_j B_j(A1, n)],
#   B_j(A, n) = (A/n)^{(j+1)/2} I_{j+1}(2 sqrt(An)),  F4_243 = 2 Re{ i^{-n} [ i a+ B_0(iV/8, n) + a- B_0(-iV/8, n) ] }
#   Thm 243: OE(n) = M_J + (-1)^n W_J + F4_243 + O(n^{-5/4} e^{sqrt(Vn)/2}).
# The remainder of Theorem 243 is split on windows of 12 consecutive n by a discrete Fourier
# transform: frequencies 4/12, 8/12 belong to q = omega (period 3), 3/12, 9/12 to q = +-i (period 4).
import sys, time, pickle, math
import mpmath as mp
mp.mp.dps = 280

with open("exact_160000.pkl", "rb") as fh:
    EX = pickle.load(fh)
with open("coeffs_162.pkl", "rb") as fh:
    CO = pickle.load(fh)
alpha = [mp.mpf(r) for (r, i) in CO["alpha"]]
beta = [mp.mpc(mp.mpf(r), mp.mpf(i)) for (r, i) in CO["beta"]]
V = mp.clsin(2, mp.pi / 3); A0 = mp.pi**2 / 20; A1 = 1j * V / 2
ap, am = (3 * (2 + mp.sqrt(3)))**mp.mpf(-0.25), (3 * (2 - mp.sqrt(3)))**mp.mpf(-0.25)
K3 = (1 + 1j) * mp.sqrt(2 / mp.sqrt(3))
K5 = mp.sqrt(2 / mp.sqrt(5))

def Bj(A, n, j):
    z = 2 * mp.sqrt(A * n)
    return (A / n)**(mp.mpf(j + 1) / 2) * mp.besseli(j + 1, z)

def Bh(A, n, j):
    z = 2 * mp.sqrt(A * n)
    return (A / n)**(mp.mpf(2 * j + 1) / 4) * mp.besseli(-j - mp.mpf(1) / 2, z)

def CJ(n, J):
    return (-1)**n * mp.sqrt(mp.pi) * mp.re(K3 * mp.fsum(beta[j] * Bh(A1, n, j) for j in range(J)))

def F4_231(n):
    w = mp.sqrt(V * n) / 2
    return mp.exp(w) / mp.sqrt(2 * n) * (ap * mp.cos(w + mp.pi / 4 - mp.pi * n / 2) + am * mp.cos(w + mp.pi / 4 + mp.pi * n / 2))

def MJ(n, J):
    return K5 * mp.fsum(alpha[j] * Bj(A0, n, j) for j in range(J))

def WJ(n, J):
    return mp.re(K3 * mp.fsum(beta[j] * Bj(A1, n, j) for j in range(J)))

def F4_243(n):
    return 2 * mp.re(mp.power(1j, -n) * (1j * ap * Bj(1j * V / 8, n, 0) + am * Bj(-1j * V / 8, n, 0)))

def J_of(n):
    return int(math.isqrt(n) // 2)

if __name__ == "__main__":
    t0 = time.time()
    NS = sorted(set(int(round(30000 * (100000 / 30000)**(k / 19))) for k in range(20)))
    NS[-1] = 100000
    print("== Theorems 231, 233, 243 at %d values of n (J = floor(sqrt n / 2)) ==" % len(NS))
    print("   n      J   R231=(c-C_J-F4)*n*e^{-w}   (-2p-C_J): log/sqrt n, and /e^{0.4999 sqrt n}   R243=(OE-M-(-1)^n W-F4)*n^{5/4}*e^{-w}   (w = sqrt(Vn)/2)")
    rows = []
    for n in NS:
        J = J_of(n)
        w = mp.sqrt(V * n) / 2
        C = CJ(n, J)
        c = mp.mpf(EX["c"][n]); p = mp.mpf(EX["p"][n]); OE = mp.mpf(EX["OE"][n])
        R231 = (c - C - F4_231(n)) * n * mp.exp(-w)
        d233 = -2 * p - C
        R243 = (OE - MJ(n, J) - (-1)**n * WJ(n, J) - F4_243(n)) * n**mp.mpf(1.25) * mp.exp(-w)
        rows.append((n, float(R231), float(R243)))
        print("%6d  %3d   %+.5f                     %.5f   %.3e          %+.5f" % (n, J, float(R231), float(mp.log(abs(d233)) / mp.sqrt(n)), float(abs(d233) / mp.exp(mp.mpf(0.4999) * mp.sqrt(n))), float(R243)), flush=True)
    print("   largest |R231| = %.4f, largest |R243| = %.4f [%.0f s]" % (max(abs(r[1]) for r in rows), max(abs(r[2]) for r in rows), time.time() - t0))
    # cut independence at n = 100000 for Theorem 231
    n = 100000; J = J_of(n); w = mp.sqrt(V * n) / 2
    for JJ in (J - 40, J - 20, J, J + 4):
        if JJ > len(beta): continue
        R = (mp.mpf(EX["c"][n]) - CJ(n, JJ) - F4_231(n)) * n * mp.exp(-w)
        print("   n = 100000, Theorem 231 with %d terms: R231 = %+.6f" % (JJ, float(R)))
    # the windows: Fourier split of the remainder of Theorem 243
    print("== Theorem 243: the remainder on windows of 12 consecutive n, split by period ==")
    print("   n0      |period-3 part| (q = omega)   |period-4 part| (q = +-i)   rest     [all in units n^{-5/4} e^{w}]   period-3 in units n^{-3/4} e^{0.468 sqrt n}: residues n = 0, 1, 2 mod 3")
    c468 = 2 * mp.sqrt(mp.pi**2 / 180)
    for n0 in (12000, 20004, 30000, 32004, 34008, 36000, 38004, 40008, 50004, 60000, 70008, 80004, 90000, 99984):
        Rs = []
        for n in range(n0, n0 + 12):
            J = J_of(n); w = mp.sqrt(V * n) / 2
            R = (mp.mpf(EX["OE"][n]) - MJ(n, J) - (-1)**n * WJ(n, J) - F4_243(n)) * n**mp.mpf(1.25) * mp.exp(-w)
            Rs.append(R)
        F = [mp.fsum(Rs[m] * mp.exp(-2j * mp.pi * k * m / 12) for m in range(12)) / 12 for k in range(12)]
        p3 = 2 * abs(F[4]); p4 = 2 * abs(F[3]); rest = math.sqrt(sum(float(abs(F[k]))**2 for k in range(12) if k not in (3, 4, 8, 9)))
        # the period-3 pattern in the units of 24b
        n = n0 + 6
        pat = [mp.re(F[4] * mp.exp(2j * mp.pi * 4 * m / 12) + F[8] * mp.exp(2j * mp.pi * 8 * m / 12)) for m in range(3)]
        scale = n**mp.mpf(-1.25) * mp.exp(mp.sqrt(V * n) / 2) / (n**mp.mpf(-0.75) * mp.exp(c468 * mp.sqrt(n)))
        res = {(n0 + m) % 3: float(pat[m] * scale) for m in range(3)}
        print("   %6d   %.4f                        %.4f                     %.4f                                     %+.3f %+.3f %+.3f" % (n0, float(p3), float(p4), rest, res[0], res[1], res[2]), flush=True)
    print("[%.0f s]" % (time.time() - t0))
