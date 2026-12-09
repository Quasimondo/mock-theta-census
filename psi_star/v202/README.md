# psi_star/v202

Script of `docs/addendum-v202.md` (the middle rows of the second family).

- `middle.py` — exact; 13 seconds; sympy for the weights. Part 1: the weights ψ̃_r from the recurrence against the formal Bailey transform (Observation M80, r ≤ 7), ψ̃_r(1) = γ̃_r and the identity in the proof of Lemma P221. Part 2: Lemma P222 for the lattice values (r ≤ 5, κ ≤ 6). Part 3: Theorem 214 from the definition of the rule (sums over tuples with shifted lattice values) against the cone sums of (2k + 2, 2k + 1), k = 1, 2, 3, all ℓ, r ≤ k + 2. The class `S` and the functions `base_series`, `lattice`, `cone` are those of `psi_star/v196/rule2.py`.
- `run_log.txt` — the complete output; ends with "all checks passed: True".

Run: `python3 middle.py > run_log.txt` (one case: `python3 middle.py k L MMAX RMAX`).

- `check_v202.py` (Claude Opus, 9 Dec 2026): independent check; output in `run_log_check_v202.txt`.
