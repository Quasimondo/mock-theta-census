"""Collect the outputs of the blocks into run_log.txt."""
import os
here = os.path.dirname(os.path.abspath(__file__))
order = [("P1 selection rule (a) growth scan, (b) partial sums by residue", "out_sel.txt"),
         ("P1 (c) the same expansion on every ray", "out_sel_c.txt"), ("P1 (d) small-B cases", "out_sel_d.txt"),
         ("P1 the extra exponential at odd N", "out_extra.txt"), ("P2/P5 the dual factor in the w-plane", "out_dual.txt"),
         ("P2 Borel-Pade at real w", "out_borelpade.txt"), ("P2 Proposition K", "out_propk.txt"),
         ("P4 closed forms (a), integers (c)", "out_closed_ac.txt"), ("P4 (b) leading constants, zeros", "out_closed_bpart.txt"),
         ("P3 counts with own layers", "out_count.txt"), ("P5 Stokes constants", "out_borel.txt"),
         ("P3 rounding with v48's layers", "out_rounding.txt")]
with open(os.path.join(here, "run_log.txt"), "w") as out:
    for name, fn in order:
        out.write("=" * 100 + "\n%s (%s)\n" % (name, fn) + "=" * 100 + "\n")
        p = os.path.join(here, fn)
        out.write(open(p).read() if os.path.exists(p) else "(missing)\n")
        out.write("\n")
print("run_log.txt written")
