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


def one(re_, im_, dps, limit):
    """N by route T and P by Lemma P3 at one precision; returns (N, P, seconds) or None after the time limit"""
    signal.alarm(limit)
    t0 = time.time()
    try:
        mp.mp.dps = dps
        tau = mp.mpc(re_, mp.mpf(im_))
        N = R10.N_route(tau, "T")
        Pl = R10.C6.P_below_P3(tau)
        signal.alarm(0)
        return N, Pl, time.time() - t0
    except Out:
        return None


def log(line):
    with open(os.path.join(HERE, "logs", "thm33b.txt"), "a") as fh:
        fh.write(line + "\n")
    print(line)
    sys.stdout.flush()


def main(start=0, limit=1800):
    """pass 1: every point at its base precision d; pass 2: d + 25 (the digits lost = disagreement of the two passes)"""
    signal.signal(signal.SIGALRM, handler)
    first = {}
    for re_, im_, d in PTS[start:]:
        r = one(re_, im_, d, limit)
        if r is None:
            log("   tau = %s%si, %d digits: DROPPED after %d s" % (re_, im_, d, limit))
            continue
        N, Pl, t = r
        first[(re_, im_)] = (N, d)
        log("   tau = %s%si, %d digits: T vs P3 %s; |N| %s [%.0f s]" % (re_, im_, d, R10.rel(N, Pl), mp.nstr(R10.C6.mnorm(Pl), 4), t))
    for re_, im_, d in PTS[start:]:
        if (re_, im_) not in first:
            continue
        r = one(re_, im_, d + 25, limit)
        if r is None:
            log("   tau = %s%si, %d digits: DROPPED after %d s" % (re_, im_, d + 25, limit))
            continue
        N, Pl, t = r
        mp.mp.dps = d + 25
        log("   tau = %s%si, %d digits: T vs P3 %s; T(%d) vs T(%d) %s [%.0f s]" % (re_, im_, d + 25, R10.rel(N, Pl), d, d + 25,
            R10.rel(first[(re_, im_)][0], N), t))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
