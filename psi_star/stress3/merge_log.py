"""Collect the outputs of the blocks into run_log.txt, in the order of the report."""
import os
here = os.path.dirname(os.path.abspath(__file__))
order = [("U", "out_u.txt"), ("T23", "out_t23.txt"), ("W", "out_w.txt"), ("B", "out_b.txt"), ("P2", "out_p2.txt"), ("P3", "out_p3.txt")]
with open(os.path.join(here, "run_log.txt"), "w") as out:
    for name, fn in order:
        path = os.path.join(here, fn)
        out.write("=" * 100 + "\n" + "block %s (%s)\n" % (name, fn) + "=" * 100 + "\n")
        out.write(open(path).read() if os.path.exists(path) else "(missing)\n")
        out.write("\n")
print("run_log.txt written")
