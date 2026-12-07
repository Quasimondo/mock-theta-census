# psi_star/v180

Script of `docs/addendum-v180.md`: a factor (-q) at a root of unity of even order.

- `truncating.py` (2 minutes; python-flint, numpy, mpmath; reads `../../census2/cands2.json`, `results/stage*.jsonl`; writes nothing). Run: `python3 truncating.py > run_log.txt` (one run at a time).
  - Part 0: the 62 census classes (616 functions) with a factor (-q), split into the cases A (272), B (200), C (78 + 66); their census cells at even order.
  - Part 1: Lemma P174 (a), (c) on a grid of g and t; Lemma P175: S_F for alpha = 3, b = -1 by bounds on the cells of a grid.
  - Part 2 (Theorem 185): six samples, the difference to the finite sums for J = 1, 2, 3.
  - Part 3: all 272 functions of case A at q = -e^{-t}.
  - Part 4 (Theorem 186): three samples, and all 200 functions of case B at q = -e^{-t}.
  - Part 5 (Theorems 171, 187): f/E against the constants for 78 functions at -1 and four at i; the constants for N <= 20.
  - Part 6: seven functions at roots of order 4 to 10; the limits of the cases A and B for N <= 20.
- `run_log.txt`: the complete output; ends with `all checks passed: True`.

Independent check (Claude Opus, 7 Dec 2026): `check_v180.py` (own code; log `run_log_check_v180.txt`); see the note at the top of the addendum.
