# psi_star/v181

Script of `docs/addendum-v181.md`: the sign-twist functions that grow at the roots of unity of odd order and are not in v172 or v177.

- `oddgrowth.py` (4 minutes; python-flint, numpy, mpmath; reads `../../census2/cands2.json`, `results/stage*.jsonl`; writes nothing). Run: `python3 oddgrowth.py > run_log.txt` (one run at a time).
  - Part 0: the 222 functions of Theorem 188 and the 6 of Theorem 189; their census cells (q = 1 only).
  - Part 1: the hypothesis of Theorem 188 for the 19 forms; y_c, v_c, k_c(v_c); the maximiser of H_odd on a grid; the maximiser for the form (2, -1, 2).
  - Part 2: Theorem 188 at e(1/3) for 208 functions, by class.
  - Part 3: the 14 functions with b = -1 and no sign, at smaller t.
  - Part 4: e(2/5), e(1/7), q = 1; the constant of d262 against Theorem 166 of v172.
  - Part 5: Theorem 189 at e(1/3) (six functions) and e(2/5) (two).
  - Part 6: the constants at the primitive roots of odd order N <= 15.
- `run_log.txt`: the complete output; ends with `all checks passed: True`.

Independent check (Claude Opus, 8 Dec 2026): `check_v181.py` (own code; log `run_log_check_v181.txt`); see the note at the top of the addendum.
