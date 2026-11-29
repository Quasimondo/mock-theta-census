"""Collect the outputs of the blocks into run_log.txt, in the order of the report."""
import os
here = os.path.dirname(os.path.abspath(__file__))
order = [("Y'", "out_y.txt"), ("26/27", "out_s.txt"), ("28", "out_28.txt"), ("W2/29", "out_w2.txt"), ("C/30", "out_c30.txt"),
         ("X", "out_x.txt"), ("H", "out_h.txt"), ("P2", "out_p2.txt"), ("P3", "out_p3.txt")]
with open(os.path.join(here, "run_log.txt"), "w") as out:
    for name, fn in order:
        path = os.path.join(here, fn)
        out.write("=" * 100 + "\n" + "block %s (%s)\n" % (name, fn) + "=" * 100 + "\n")
        out.write(open(path).read() if os.path.exists(path) else "(missing)\n")
        out.write("\n")
print("run_log.txt written")
