# v217: the odd-even partitions on the whole circle

Addendum: `docs/addendum-v217.md` (Lemmas P265 to P267, Theorem 230, Corollary 81).

- `circle.py` with `run_log.txt`: 9 checks, 13 seconds. Needs mpmath and numpy.
  - Part A: Lemma P265, the majorant S(t, beta) against pi^2/(6 k^2 |2t - i beta_0|) for 834 triples.
  - Part B: Lemma P266 on a grid (largest value 0.0263, bound 0.035) and the three bounds of its proof.
  - Part C: the inequality of Lemma P267 (c) on a grid.
  - Part D: the wide sectors: g_i against its expansion at sigma = 6, 10, 14; the sizes of g_i for sigma < 0 and of g_1 for sigma >= 1 (direct sums at 130 digits).
  - Part E: t log|O(q)| on the circle at t = 0.01, outside the sectors of Theorem 230.

Run: `python3 circle.py > run_log.txt`. The log ends with "all checks passed: True".
- `check_v217.py` (Claude Opus, 14 Dec 2026): independent check; output in `run_log_check_v217.txt`.
