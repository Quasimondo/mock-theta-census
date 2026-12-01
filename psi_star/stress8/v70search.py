"""Priority 2, v70 Theorems 59, 60: a numerical search for the solution space of the homogeneous law
(H_F) A(tau) = sqrt2 (-i tau)^{-1/2} K B(-1/tau) among pairs of the shape A = (q^{11/60} ps(q), q^{-1/60} ps(q)),
B = (p^{-1/120} ps(p), p^{71/120} ps(p)) (q = e^{2 pi i tau}, p = e^{-pi i/tau}), and the same for (H_Psi) (S in place of K).
Unknowns: the first Nq coefficients of each A-series and Np of each B-series; equations: the law at points near the
arc |tau| = 1 where |q| and |p| are both small; columns scaled to unit norm. A solution space of dimension one shows as a
single singular value at the truncation level, with a gap to the next. The null vector's leading coefficients are
compared with v70's (3, 1 for A_h; 1, 2 for B_h)."""
import sys
import mpmath as mp

mp.mp.dps = 30
I = mp.mpc(0, 1)
PI = mp.pi
s1, s2 = mp.sin(PI / 5), mp.sin(2 * PI / 5)
K = (2 / mp.sqrt(5)) * mp.matrix([[s2, -s1], [s1, s2]])
S = (2 / mp.sqrt(5)) * mp.matrix([[s2, s1], [s1, -s2]])


def run(Mat, name, Nq=7, Np=15):
    pts = []
    for r in (0.85, 1.0, 1.15):
        for k in range(14):
            th = 1.0 + (PI - 2.0) * k / 13
            pts.append(r * mp.exp(I * th))
    ncol = 2 * Nq + 2 * Np
    rows = []
    for tau in pts:
        q = mp.exp(2 * PI * I * tau)
        sig = -1 / tau
        p = mp.exp(PI * I * sig)
        fac = mp.sqrt(2) * mp.power(-I * tau, -mp.mpf(1) / 2)
        qa = lambda a: mp.exp(2 * PI * I * tau * a)
        pa = lambda a: mp.exp(PI * I * sig * a)
        r1 = [mp.mpc(0)] * ncol
        r2 = [mp.mpc(0)] * ncol
        for n in range(Nq):           # A1 coefficients, A2 coefficients
            r1[n] = qa(mp.mpf(11) / 60 + n)
            r2[Nq + n] = qa(-mp.mpf(1) / 60 + n)
        for n in range(Np):           # minus fac * Mat * B
            b1 = pa(-mp.mpf(1) / 120 + n)
            b2 = pa(mp.mpf(71) / 120 + n)
            r1[2 * Nq + n] = -fac * Mat[0, 0] * b1
            r2[2 * Nq + n] = -fac * Mat[1, 0] * b1
            r1[2 * Nq + Np + n] = -fac * Mat[0, 1] * b2
            r2[2 * Nq + Np + n] = -fac * Mat[1, 1] * b2
        rows += [r1, r2]
    A = mp.matrix(rows)
    scale = [max(abs(A[i, j]) for i in range(A.rows)) for j in range(ncol)]
    for j in range(ncol):
        for i in range(A.rows):
            A[i, j] /= scale[j]
    U, sv, V = mp.svd_c(A)
    svl = sorted([sv[i] for i in range(len(sv))])
    print("   %s: %d equations, %d unknowns; smallest singular values: %s" % (name, A.rows, ncol, ", ".join(mp.nstr(v, 3) for v in svl[:5])))
    # null vector
    idx = min(range(len(sv)), key=lambda i: sv[i])
    v = [V[idx, j].conjugate() / scale[j] for j in range(ncol)]
    a1, a2, b1, b2 = v[0], v[Nq], v[2 * Nq], v[2 * Nq + Np]
    nrm = b1
    print("      null vector, leading coefficients / that of B1: A1 %s, A2 %s, B1 %s, B2 %s" %
          tuple(mp.nstr(z / nrm, 10) for z in (a1, a2, b1, b2)))
    print("      next coefficients: A1: %s  B2: %s" % (", ".join(mp.nstr(v[n] / nrm, 8) for n in range(1, 4)),
          ", ".join(mp.nstr(v[2 * Nq + Np + n] / nrm, 8) for n in range(1, 4))))
    sys.stdout.flush()


if __name__ == "__main__":
    print("v70 search: the homogeneous laws, 30 digits, 42 points")
    run(K, "(H_F)")
    run(S, "(H_Psi)")
    run(K, "(H_F), larger truncation", Nq=9, Np=19)
