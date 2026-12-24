"""Round 23d: compare the odd part of g_r (from the run log of p1.py) with the gcd of all traces of Z[rho]
(the Ramanujan sums c_r(m)), which divides every trace and so every g_r."""
import math, re, sys
from p2 import ramanujan

G = {}
for line in open(sys.argv[1] if len(sys.argv) > 1 else "run_log.txt"):
    m = re.search(r"r = +(\d+) .*g_r = 2\^(\d+) \* (\S+) \* (\d+)", line)
    if m:
        r = int(m.group(1)); two = int(m.group(2)); rp = m.group(3); rest = int(m.group(4)); v = 1
        if rp != "1":
            for t in rp.split("*"):
                p, e = t.split("^"); v *= int(p) ** int(e)
        G[r] = (two, v, rest)
bad = []
for r, (two, v, rest) in sorted(G.items()):
    g = 0
    for mm in range(r):
        g = math.gcd(g, ramanujan(r, mm))
    if g != v or rest != 1:
        bad.append((r, g, v, rest))
print("== the trace ideal: %d values of r; the odd part of g_r equals gcd_m c_r(m) (= prod p^{v_p(r)-1}) for all r except %s; the 2-part is nonzero only at r = %s" % (
    len(G), bad if bad else "none", [r for r, (two, v, rest) in sorted(G.items()) if two]))
