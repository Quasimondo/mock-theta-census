# psi_star/v127

Script of `docs/addendum-v127.md` (the tail of Step 5 in the proof of Theorem 124 of v121, after a note by another model).

- `step5.py` — mpmath, 30 digits. 1. Li₂(e^{−6s}) ≤ T\* ≤ T, the two bounds for |g_i(a) − g_i(∞)| on a ≥ 6. 2. The tail exponents with T and with T\*, and the upper bounds to two decimals; the exponent that had been rounded the wrong way. 3. On 6 ≤ a ≤ 40 directly: the differences −g₁(a) + g₁(2a), −g₂(a) + g₁(2a) against their bounds, and the largest values of J₁, J₂.
- `run_log.txt` — complete output (a few seconds).

Run from inside this folder.

Independent check (Claude Opus, 6 Dec 2026): `psi_star/v121/check_v121_127.py` (one script for v121–v127; 70 seconds; log `psi_star/v121/run_log_check_v121_127.txt`); see the note at the top of the addendum.
