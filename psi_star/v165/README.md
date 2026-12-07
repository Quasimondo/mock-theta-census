# v165: the radial limit proved; d259 against f₀ and f₁

Scripts of `docs/addendum-v165.md`. The proof of Theorem 156 of that addendum has no script; its numerical side is Observation M39 of v159 (`../v159/rootval.py`) and `cells.py` here.

- `ratio.py` (5 seconds; log `run_log.txt`; python-flint): at q = −e^{−t}, t from 0.05 to 0.0025, the ratios d259/f₀, f₁/f₀ and (d259 − 2f₀ + 2f₁)/f₀ (Observation M43).
- `cells.py` (under a second; log `run_log_cells.txt`; reads `../../census2/`, writes nothing): the 300 census functions with two factors 1/(−q) and no coupling factor have positive definite forms, and all their 1525 cells at roots of odd order are Q (Remark 1 to Theorem 156).

Independent check of v165 to v168 (Claude Opus, 7 Dec 2026): `check_v165_168.py` (own code; 6 minutes; log `run_log_check_v165_168.txt`); see the notes at the top of the four addenda.
