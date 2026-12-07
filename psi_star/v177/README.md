# psi_star/v177

Script of `docs/addendum-v177.md`: a sign on a variable with the factor (-q)_m at the roots of unity of odd order.

- `oddroots.py` (8 minutes; python-flint, scipy; reads `../../census2/cands2.json`, `results/stage*.jsonl`; writes nothing). Run: `python3 oddroots.py > run_log.txt` (one run at a time: two runs writing the same log garble it).
  - Part 0: the two families of v176 and the census cells at roots of odd order.
  - Part 1 (Lemma P171): P_r(k) at integers, its bound on a grid, and its limit (-zeta; zeta)_r 2^k.
  - Part 2 (Theorem 178): the alternating sum I_n against the contour integral L_n (trapezoidal rule) and against the limit expression, at zeta = e(1/3).
  - Part 3 (Theorem 179): the radial limits f°(zeta) at e(1/3), e(1/5) (all 194 functions), e(2/5), e(1/7) (36 functions), N^2 t = 0.02, 0.01, 0.005.
  - Part 4 (Theorem 180): f/E_beta against Omega^-(zeta) at e(1/3) (all 194) and e(2/5) (a sample); Omega^- != 0 for N <= 15.
- Powers of q are formed as zeta^{k mod N} e^{-tk}, and long products as exponentials of sums of logarithms: an iterated rotation of a complex ball loses 0.45 bits a step.
- `run_log.txt`: the complete output; ends with `all checks passed: True`.

Independent check (Claude Opus, 7 Dec 2026): `check_v177.py` (own code; log `run_log_check_v177.txt`); see the note at the top of the addendum.
