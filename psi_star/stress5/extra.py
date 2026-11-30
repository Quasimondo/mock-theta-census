"""Priority 1, edges: an exponential beyond the principal one near the imaginary axis for odd N.

 D(w) = O(zeta e^{-w}) - e^{E/w} sum_{j<J*} c_j w^j (primary series fitted on arg w = 1.2, optimal truncation).
 Where |D| is far above the truncation error, fit log D(w) = E'/w + alpha log w + c0 + c1 w (complex logarithm, unwrapped along t)
 on the ray, at several t; E' should not depend on the ray if D is one exponential. Rays arg w = theta from 1.2 to 1.55,
 both signs; N = 3, 5, 7, 9 (p = 1, and p = 2 for N = 5).
"""
import sys
import time
from core5 import *

T0 = time.time()


def primary(N, p):
    s_ = N / 2
    F = lambda w: O_direct(e(mp.mpf(p) / N) * mp.exp(-w), mp.mp.dps)[0]
    return rayfit(F, lambda: PI ** 2 / (20 * N * N), 1.2, int(2000 * s_), int(600 * s_), 40, 120)


def D_at(N, p, c, w):
    E = PI ** 2 / (20 * N * N)
    ex, _ = O_direct(e(mp.mpf(p) / N) * mp.exp(-w), 60)
    terms = [c[j] * w ** j for j in range(len(c))]
    js = min(range(3, len(c)), key=lambda j: abs(terms[j]))
    pr = mp.exp(E / w) * sum(terms[:js])
    return ex - pr, abs(terms[js]) * abs(mp.exp(E / w)), ex


def extract(N, p, c, th, ks):
    """local estimate E'(k) = [log D(w_{k+1}) - log D(w_k)] / (1/w_{k+1} - 1/w_k), w_k = e^{i th}/k (phase step |E'| << pi),
    for the k where |D| is 1e6 times the truncation error; Richardson in 1/k (E'(k) = E' + alpha/k + ...)."""
    u = mp.exp(I * mp.mpf(th))
    est, sizes = [], []
    for k in ks:
        d1, tr1, ex1 = D_at(N, p, c, u / k)
        d2, tr2, ex2 = D_at(N, p, c, u / (k + 1))
        sizes.append((k, abs(d1) / abs(ex1), tr1 / abs(ex1)))
        if abs(d1) > 1e6 * tr1 and abs(d2) > 1e6 * tr2:
            L = mp.log(d2 / d1)          # principal: fine while |Im E' (1/w2 - 1/w1)| < pi
            est.append((k, L / (u ** -1)))
    if len(est) < 3:
        return None, sizes
    ks_, es = [x[0] for x in est], [x[1] for x in est]
    # Richardson with E'(k) = E' + a/k + b/k^2, on the last three points (k + 1/2 as the abscissa)
    kk = [mp.mpf(k) + mp.mpf(1) / 2 for k in ks_[-3:]]
    A = mp.matrix([[1, 1 / x, 1 / x ** 2] for x in kk])
    sol = mp.lu_solve(A, mp.matrix(es[-3:]))
    return (sol[0], sol[1], es), sizes


def q1():
    print("q = 1: D/(primary e^{(E' - E)/w}) with E' = -31 pi^2/20 (= E - 8 pi^2/5; v48 section 5: the second saddle x = (3+sqrt5)/2 on"
          " the sheet with Phi = -4 pi^2/15 - 3 pi^2)")
    F = lambda w: O_direct(mp.exp(-w), mp.mp.dps)[0]
    c = rayfit(F, lambda: PI ** 2 / 20, 0.0, 1000, 250, 110, 300)
    mp.mp.dps = 60
    E, Ec = PI ** 2 / 20, -31 * PI ** 2 / 20
    for th in (1.4, 1.5, 1.53, -1.5):
        cells = []
        for k in (15, 20, 30, 40):
            w = mp.exp(I * mp.mpf(th)) / k
            ex, _ = O_direct(mp.exp(-w), 50)
            terms = [c[j] * w ** j for j in range(80)]
            js = min(range(3, 80), key=lambda j: abs(terms[j]))
            pr = mp.exp(E / w) * sum(terms[:js])
            tr = abs(terms[js] / sum(terms[:js]))
            d = ex - pr
            cells.append("1/%d: |D/O| %.1e (trunc %.0e) ratio %s" % (k, float(abs(d / ex)), float(tr), mp.nstr(d / (pr * mp.exp((Ec - E) / w)), 7)))
        print("   theta %+.2f: %s" % (th, "; ".join(cells)))


def main():
    q1()
    mp.mp.dps = 60
    for N, p in [(3, 1), (5, 1), (5, 2), (7, 1), (9, 1), (9, 2)]:
        t = time.time()
        c = primary(N, p)
        E = PI ** 2 / (20 * N * N)
        print("e(%d/%d): E = pi^2/(20 N^2) = %s; primary fitted [%.0f s]" % (p, N, mp.nstr(E, 8), time.time() - t))
        for th in (1.2, 1.35, 1.4, 1.45, 1.5, 1.55, -1.5):
            out, sizes = extract(N, p, c, th, [100, 150, 200, 300, 400, 600, 800])
            sz = ", ".join("1/%d: %.0e/%.0e" % (k, float(a), float(b)) for k, a, b in sizes[::2])
            if out is None:
                print("   theta %+.2f: |D|/|O| against truncation/|O|: %s -> nothing resolved above the truncation" % (th, sz))
            else:
                Ep, a, es = out
                Ec = -31 * PI ** 2 / (20 * N * N)
                # the coefficient: D / (primary x e^{(E' - E)/w}) at the largest resolved k, with E' = -31 pi^2/(20 N^2)
                rat = []
                for k in (200, 400, 800):
                    w = mp.exp(I * mp.mpf(th)) / k
                    d, tr, ex = D_at(N, p, c, w)
                    if abs(d) > 1e6 * tr:
                        pr = ex - d
                        rat.append("1/%d: %s" % (k, mp.nstr(d / (pr * mp.exp((Ec - E) / w)), 8)))
                print("   theta %+.2f: |D|/|O| vs trunc: %s; local E'(k) -> E' = %s (a = %s); E' + 31 pi^2/(20 N^2) = %.1e;"
                      " D/(primary e^{(E'-E)/w}): %s" % (th, sz, mp.nstr(Ep, 9), mp.nstr(a, 4), float(abs(Ep - Ec)), "; ".join(rat)))
            sys.stdout.flush()
    print("\nrun time %.0f s" % (time.time() - T0))


if __name__ == "__main__":
    main()
