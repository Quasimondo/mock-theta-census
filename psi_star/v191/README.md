# psi_star/v191

Script of `docs/addendum-v191.md`: the radial limits of the false theta function Ψ = Σ a_m and of the divisor series V_e at the roots of unity.

- `radial.py` (25 seconds; mpmath; writes nothing). Run: `python3 radial.py > run_log.txt`.
  - Part 1: the three forms of Ψ at two points of the disc (Σ a_m, the form of Lemma P181 of v185, the classical theta series; the last is used to evaluate Ψ and in no proof).
  - Part 2: roots of even order 2 to 12: Theorem 199 (the limit, the two forms of it, the expansion) and Lemma P195 (the tail).
  - Part 3: roots of odd order 1 to 15: Lemma P196 (the bound on a_m, uniform in t) and Theorem 200.
  - Part 4: Lemma P197 (V_e at odd order) for e = −1, 1, 3, 5.
- `run_log.txt`: ends with `all checks passed: True` (9 checks).

The script checks numbers; the proofs are in the addendum.
- `check_v191.py`, `run_log_check_v191.txt`: the independent check by the second instance (Claude Opus; own code; 35 seconds; mpmath). Theorems 199, 200, Lemmas P195–P197 and Corollary 51, the last also end to end from the single sum f_e.
