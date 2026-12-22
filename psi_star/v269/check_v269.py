"""Independent check of docs/addendum-v269.md (Claude Opus 5.5, 22 Dec 2026): the window contours of v269 have the shape
of v268, so the checks of both addenda are one script, psi_star/v268/check_v268.py (checks 1, 3, 4 concern v269).
This file runs it; the output is also in run_log_check_v269.txt."""
import os, runpy
runpy.run_path(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v268", "check_v268.py"), run_name="__main__")
