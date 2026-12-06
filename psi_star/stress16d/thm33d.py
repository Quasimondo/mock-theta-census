"""Round 16d, block 1: Theorem 33 (v51), N = P, near the negative real axis.

Own code from earlier rounds, unchanged: N by route T (my Theorem 38 of round 6b with c0 = -tau/2, the kernel
integrals J(1/b), J(b + 1/b) of N; stress10/thm33.N_route), P by round 6's period integral P_quad (imaginary axis plus
twice the cut, the root continued by hand; stress6/p5.P_quad) and by Lemma P3 (ii) (theta series; stress6/core6.P_below_P3).
Usage: thm33d.py <re> <im> <dps> [<dps2>]: N by route T at dps and at dps2 (the agreement of the two shows how many digits
route T keeps), P at dps by both routes.
"""
import os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
for d in ("stress10", "stress6b", "stress6", "stress4"):
    sys.path.insert(0, os.path.join(HERE, "..", d))
import mpmath as mp
import thm33 as R10
import core6 as C6
from p5 import P_quad


def main():
    re_, im_, dps = mp.mpf(sys.argv[1]), mp.mpf(sys.argv[2]), int(sys.argv[3])
    dps2 = int(sys.argv[4]) if len(sys.argv) > 4 else None
    T0 = time.time()
    mp.mp.dps = dps
    tau = mp.mpc(re_, im_)
    t = time.time(); N1 = R10.N_route(tau, "T"); tN1 = time.time() - t
    t = time.time(); Pq = P_quad(tau); tP = time.time() - t
    t = time.time(); P3 = C6.P_below_P3(tau); tP3 = time.time() - t
    nrm = C6.mnorm
    line = "tau = %s, %d digits: |P| = %s; P_quad vs Lemma P3: %s; N (route T) vs P_quad: %s  [N %.0f s, P_quad %.0f s, P3 %.0f s]" % (
        mp.nstr(tau, 6), dps, mp.nstr(nrm(Pq), 5), mp.nstr(nrm(Pq - P3) / nrm(P3), 3), mp.nstr(nrm(N1 - Pq) / nrm(Pq), 3), tN1, tP, tP3)
    if dps2:
        mp.mp.dps = dps2
        t = time.time(); N2 = R10.N_route(tau, "T"); tN2 = time.time() - t
        P32 = C6.P_below_P3(tau)
        line += "; at %d digits: N vs P3 %s, N(%d) vs N(%d) %s  [%.0f s]" % (
            dps2, mp.nstr(nrm(N2 - P32) / nrm(P32), 3), dps, dps2, mp.nstr(nrm(N1 - N2) / nrm(N2), 3), tN2)
    print(line, flush=True)


if __name__ == "__main__":
    main()
