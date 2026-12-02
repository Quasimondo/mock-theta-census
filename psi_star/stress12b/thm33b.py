"""Round 12b, item 2: v51 Theorem 33 (N = P) directly below the negative real axis at |Im tau| < 0.005. N by route T (my Theorem 38
of round 6, as in round 10's thm33.py), P by Lemma P3 (round 6's P_below_P3); each point at two working precisions d and d + 25,
and the digits actually lost measured as the disagreement of the two T values. One line per point appended to logs/thm33b.txt;
a point that exceeds its time limit (default 30 minutes) is dropped with the time spent.
usage: thm33b.py [index]"""
import os
import sys
import time
import signal
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress10"))
import thm33 as R10          # noqa: E402  (round 10: N_route, C6, rel)
import mpmath as mp          # noqa: E402

PTS = [(-2, "-0.002", 40), (-4, "-0.001", 40), (-0.05, "-0.002", 40), (-1, "-0.001", 40), (-4, "-0.01", 40), (-20, "-0.08", 40)]


class Out(Exception):
    pass


def handler(signum, frame):
    raise Out()


def main(start=0, limit=1800):
    signal.signal(signal.SIGALRM, handler)
    for re_, im_, d in PTS[start:]:
        t0 = time.time()
        res = {}
        signal.alarm(limit)
        try:
            for dps in (d, d + 25):
                mp.mp.dps = dps
                tau = mp.mpc(re_, mp.mpf(im_))
                N = R10.N_route(tau, "T")
                Pl = R10.C6.P_below_P3(tau)
                res[dps] = (N, Pl)
            signal.alarm(0)
            mp.mp.dps = d + 25
            (N1, P1), (N2, P2) = res[d], res[d + 25]
            line = ("   tau = %s%si: T vs P3 at %d digits %s, at %d digits %s; T(%d) vs T(%d) %s; |N| %s [%.0f s]" %
                    (re_, im_, d, R10.rel(N1, P1), d + 25, R10.rel(N2, P2), d, d + 25, R10.rel(N1, N2), mp.nstr(R10.C6.mnorm(P2), 4), time.time() - t0))
        except Out:
            line = "   tau = %s%si: DROPPED after %.0f s (limit %d s); finished precisions: %s" % (re_, im_, time.time() - t0, limit, sorted(res))
        with open(os.path.join(HERE, "logs", "thm33b.txt"), "a") as fh:
            fh.write(line + "\n")
        print(line)
        sys.stdout.flush()


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
