# psi_star/v141

Script of `docs/addendum-v141.md` (Theorem 136, Lemma P113: the collapse of the rule for k = 4; Observation M28: the sixteen coefficient series and the characters of M(5,9), the determinant).

- `coeffs.py` — 1. The coefficients of the terms as functions of s (the table of Theorem 136 (b)) against the sums, exact. 2. The orders of Lemma P113, exact. 3. Power series with python-flint: the sixteen series (Q)∞·Λ_{ℓ,j} against ±Q^c·N(ρ, 2ℓ) below Q²⁸⁸; det Λ = Q⁻¹ below Q²¹⁶; the two minors of Theorem 136 (d) mod Q.
- `run_log.txt` — complete output (under a second).
- `check_v141.py` — independent check by the second model (Claude Opus), own code from the text: h_κ(ℓ) summed from the rule against Theorem 136 (c) with the characters of M28 (a), κ ≤ 20, below Q²⁹⁸; M28 (b); Theorem 136 (a), (d) (7 seconds); `run_log_check.txt` is its output.

Run from inside this folder. Needs python-flint.

- `check_further_v137_141.py` (Claude Opus, 9 Dec 2026): further independent check; output in `check_further_v137_141_log.txt`.
