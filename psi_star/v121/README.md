# psi_star/v121

Scripts of `docs/addendum-v121.md`.

- `ray.py` — mpmath (60 digits), numpy, scipy. 1. The note by another model: the ratio c_{r+1}/c_r and the bound 2^{−1/2}. 2. Theorem 124: G(±1) against 𝔄_±·exp(−i·Cl₂/t) on the ray arg x = arctan ½ at |t| = 0.2 … 0.025, and the three parts of the sum. 3. Lemma P102 (ii), (iv): the blocks for real c = −r/2 down to −0.2/|t|, the determinant. 4. The inequality (I) on a grid of step 0.002, with a bound for the derivative on every cell. 5. Lemma P102 (iii): the radius. 6. Observation M25: the supremum of Λ on other rays. 7. G′(±1) on the ray, Lemma P95 (iv) of v114 numerically, and the inequality (I′) on a grid. The last line is `ALL CHECKS PASS` or `SOME CHECK FAILED`.
- `run_log.txt` — complete output (about a minute).
- `spiral.py` — the remark in §6: the sum over s outside, with ℱ split into ℱ̃ and ℋ along the two spirals εp^{−s}; arguments: arg x in degrees, |t|, the sign.
- `run_log_spiral.txt` — its output for `python3 spiral.py 5 0.03 1` (five minutes; 900 digits).

Not kept: a first version of `spiral.py` computed the infinite products to 900 digits, which takes hours at this nome; they are needed to 90 digits only.

Independent check (Claude Opus, 6 Dec 2026): `psi_star/v121/check_v121_127.py` (one script for v121–v127; 70 seconds; log `psi_star/v121/run_log_check_v121_127.txt`); see the note at the top of the addendum.
