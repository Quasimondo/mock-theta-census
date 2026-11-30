"""Priority 2 and 5 (v48 §7): the dual factor, in the w-plane, independently of the counts.

Method. On a ray arg w = theta close to pi/2 the dual nome p_N = e^{-4 pi^2/(N^2 w)} has |p_N| = e^{-4 pi^2 cos(theta)/(N^2|w|)},
while the primary series at the root (Borel singularity at distance |S| = 4 Cl2/N^2) truncated at its smallest term has
relative error about e^{-|S|/|w|}. For cos(theta) < Cl2/pi^2 = 0.103 the dual terms are far larger than that error, so
   r(w) = O(zeta e^{-w}) / [e^{E/w} sum_{j < J*} c_j w^j] - 1
measures the dual factor directly: r = d_1 p + d_2 p^2 + ... (v48: the factor is O(zeta-bar p_N), i.e. d_k = OE(k) zeta-bar^k;
claimed for N = 2, guessed for N = 4 from a fit, untested for N = 6, 8). The other exponential is smaller by e^{-2|E| sin(theta)/|w|}.
The primary coefficients c_j are fitted here from direct sums on arg w = +-1.2 (interpolation at Chebyshev nodes; second fit on
+-1.0), where the dual terms are below e^{-1400}. No counts, no v48 code.
"""
import sys
import time
from core5 import *

T0 = time.time()
Cl = mp.clsin(2, PI / 3)


def OEk(K):
    """OE(0..K) exactly"""
    N = K + 1
    v = [1] + [0] * (N - 1)
    out = [0] * N
    m = 0
    while m * (m + 1) // 2 < N:
        e_ = m * (m + 1) // 2
        for i in range(N - e_):
            out[i + e_] += v[i]
        m += 1
        st = 2 * m
        for i in range(st, N):
            v[i] += v[i - st]
    return out


OE = OEk(12)


def primary_fit(N, p, sg, D=80, dps=250):
    s = N * N / 4
    zeta = lambda: e(mp.mpf(p) / N)
    F = lambda w: O_direct(e(mp.mpf(p) / N) * mp.exp(-w), mp.mp.dps)[0]
    Phi = lambda: sg * 2 * I * mp.clsin(2, PI / 3) / (N * N)
    c1 = rayfit(F, Phi, 1.2 * sg, int(3000 * s), int(800 * s), D, dps)
    c2 = rayfit(F, Phi, 1.0 * sg, int(2800 * s), int(850 * s), D - 4, dps)
    return c1, c2


def run(N, p, sg, thetas, ks, K=9):
    t = time.time()
    c1, c2 = primary_fit(N, p, sg)
    mp.mp.dps = 60
    E = sg * 2 * I * mp.clsin(2, PI / 3) / (N * N)     # at the working precision (a 15-digit Cl2 costs 1e-16/|w|)
    ag = [abs(c1[j] - c2[j]) / max(abs(c1[j]), mp.mpf(10) ** -300) for j in range(70)]
    jmax = max(j for j in range(70) if ag[j] < mp.mpf(10) ** -6)
    lead = 0 if abs(c1[0]) > 1e-30 else 1
    print("e(%d/%d), E = %si Cl2/%d: primary fitted (two rays agree to %.0e at j = 10, %.0e at j = 40; usable to j = %d); c_%d = %s  [%.0f s]" %
          (p, N, "+" if sg > 0 else "-", N * N // 2, float(ag[10]), float(ag[40]), jmax, lead, mp.nstr(c1[lead], 15), time.time() - t))
    c = c1[:jmax + 1]
    rows, rhs, info = [], [], []
    for th in thetas:
        for k in ks:
            w = mp.exp(I * mp.mpf(th) * sg) / (N * N / 4 * k)
            ex, loss = O_direct(e(mp.mpf(p) / N) * mp.exp(-w), 50)
            terms = [c[j] * w ** j for j in range(len(c))]
            js = min(range(lead + 3, len(c)), key=lambda j: abs(terms[j]))
            pr = mp.exp(E / w) * sum(terms[:js])
            r = ex / pr - 1
            pN = mp.exp(-4 * PI ** 2 / (N * N * w))
            trunc = abs(terms[js]) / abs(sum(terms[:js]))
            other = mp.exp(-2 * abs(E) * mp.sin(th) / abs(w))
            rows.append([pN ** j for j in range(1, K + 1)])
            rhs.append(r)
            info.append((th, k, r, pN, trunc, other))
    A = mp.matrix(rows)
    b = mp.matrix(rhs)
    # least squares, rows weighted by 1/|p| so that every point counts
    W = [1 / abs(row[0]) for row in rows]
    Aw = mp.matrix([[W[i] * A[i, j] for j in range(K)] for i in range(len(rows))])
    bw = mp.matrix([W[i] * b[i] for i in range(len(rows))])
    AH = Aw.H
    d = mp.lu_solve(AH * Aw, AH * bw)
    res = max(abs(sum(A[i, j] * d[j] for j in range(K)) - b[i]) / abs(rows[i][0]) for i in range(len(rows)))
    zb = mp.conj(e(mp.mpf(p) / N))
    pred = [OE[k] * zb ** k for k in range(1, K + 1)]
    print("   %d points: |p_N| from %.1e to %.1e; truncation <= %.0e, other exponential <= %.0e (relative)" %
          (len(rows), float(min(abs(x[3]) for x in info)), float(max(abs(x[3]) for x in info)), float(max(x[4] for x in info)),
           float(max(x[5] for x in info))))
    print("   fitted d_k (k = 1..%d) against OE(k) zeta-bar^k [v48's pattern]; max residual / |p| = %.1e:" % (K, float(res)))
    for k in range(K):
        print("      d_%d = %-42s predicted %-28s |d - pred| = %.1e" % (k + 1, mp.nstr(d[k], 12), mp.nstr(pred[k], 8), float(abs(d[k] - pred[k]))))
    # the cleanest single number: r/p at the smallest |p|, against d_1
    sm = min(info, key=lambda x: abs(x[3]))
    print("   at the smallest |p| (theta %.4f, |w| = 1/%d): r/p = %s" % (sm[0], int(N * N / 4 * sm[1]), mp.nstr(sm[2] / sm[3], 14)))
    # direction scan: (r - sum_{k>=2} pred_k p^k)/p against pred_1, on rays farther from the imaginary axis
    cells = []
    for th in (1.48, 1.50, 1.52, 1.54):
        k = 40
        w = mp.exp(I * mp.mpf(th) * sg) / (N * N / 4 * k)
        ex, _ = O_direct(e(mp.mpf(p) / N) * mp.exp(-w), 50)
        terms = [c[j] * w ** j for j in range(len(c))]
        js = min(range(lead + 3, len(c)), key=lambda j: abs(terms[j]))
        pr = mp.exp(E / w) * sum(terms[:js])
        pN = mp.exp(-4 * PI ** 2 / (N * N * w))
        r = ex / pr - 1 - sum(pred[kk] * pN ** (kk + 1) for kk in range(1, K))
        cells.append("theta %.2f: |p| %.0e, trunc %.0e, d_1 = %s" % (th, float(abs(pN)), float(abs(terms[js]) / abs(sum(terms[:js]))),
                                                                     mp.nstr(r / pN, 8)))
    print("   direction scan at |w| = 1/%d: %s" % (int(N * N / 4 * 40), "; ".join(cells)))
    sys.stdout.flush()
    return d


if __name__ == "__main__":
    which = sys.argv[1:] or ["2", "4", "6", "8"]
    TH = [1.555, 1.5591, 1.563, 1.5655]
    KS = list(range(60, 101, 4))
    for Ns in which:
        N = int(Ns)
        for p in classes(N):
            for sg in (1, -1):
                run(N, p, sg, TH, KS)
    print("\nrun time %.0f s" % (time.time() - T0))
