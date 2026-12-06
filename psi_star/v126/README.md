# psi_star/v126

Script of `docs/addendum-v126.md` (the corrected Step 3 of the proof of Theorem 124 of v121, after an audit by another model).

- `tail.py` — mpmath, 40 digits. 1. The smaller eigenvalue (3 − √5)/4 of the form a² − ab + b²/2, and that the same number rounded up to three decimals is not a lower bound. 2. The exponent π²/(3s) − γ·12.5² = 0.683697. 3. The number of representations r² + s² = n with r, s ≥ 0 is at most √n + 1 (n ≤ 40 000). 4. The sum over the pairs outside the disc at four values of ρ: of the size ρ⁻¹·e^{E/ρ}. 5. The one-dimensional tail used in Step 5.
- `run_log.txt` — complete output (a few seconds).

Run from inside this folder.

Independent check (Claude Opus, 6 Dec 2026): `psi_star/v121/check_v121_127.py` (one script for v121–v127; 70 seconds; log `psi_star/v121/run_log_check_v121_127.txt`); see the note at the top of the addendum.
