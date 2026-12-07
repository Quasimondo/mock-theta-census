# v166: the classes (1, −1, 2) and (1, 1, 2) as sums over the shifted fifth-order family

Script of `docs/addendum-v166.md`.

- `shifted.py` (2 minutes; log `run_log.txt`; python-flint; reads `../../census2/cands2.json`, writes nothing).
  - Part 1: Lemma P159 as Laurent series below q²⁰⁰ ((i), (ii)) and in floats at the roots of order 2 to 14 ((iii)); the classical bilateral sum at three points.
  - Part 2: Theorem 157 against the double sums for d = −3, −1, 1, 3 and e = 0, 2, 4, and against the census coefficients of d61, d81, d101, d124, d147, d170 (in the canonical form of the census).
  - Part 3: Theorem 158 and Corollary 33 at q = −e^{−t}, t = 0.02 to 0.0025, for d259, d287, d346, d61: the difference to the first J ≤ 8 terms.
  - Part 4: the bounds of Lemma P160.
  - Part 5: Observation M44: σ_r on six radii against the terminating sums; d259 near q = i.

Independent check (Claude Opus, 7 Dec 2026): one script for v165 to v168, `../v165/check_v165_168.py` (log `../v165/run_log_check_v165_168.txt`); see the note at the top of the addendum.
