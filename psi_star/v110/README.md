# psi_star/v110

Scripts of `docs/addendum-v110.md` (mpmath, 30 digits).

- `family.py` — 1. the inversion relation of Φ_b. 2. Lemma P90 (i) at 400 random (v, q). 3. Theorem 120 (Observation M17 of v109): the integral over the cone contour Γ(¼, ¼) and over two rays, the sum of the residues, the closed form. 4. The three solutions Ĝ^{(k)} of v86 at the lattice points against the lattice values u_{−m}; the equation off the lattice. 5. The residues of G_k (formula of §3) against contour integrals. 6. Theorem 121 and Observation M18: ∫_Γ F·G_k dy against the rule term plus the sum over the poles of G_k inside the cone, for k = 1, 2, 3, two pairs (x, u) with Γ(¼, ¼) and one with Γ(¾, ¾). The last line is `as stated` or `FAILURE`.
- `run_log.txt` — complete output (21 minutes).
- `factor.py` — 1. one direction d does not take the lattice values, the mean over d and 1/d does. 2. The residue of G₂ in closed form (a value of ω). 3. (C₂): the correction for k = 2 as a pairing of series in Q and in Q̃, against the sum over the lattice. Uses the classes of `family.py`.
- `run_log_factor.txt` — complete output (seconds).

Independent check (Claude Opus, 6 Dec 2026): `psi_star/v111/check_v109_111.py` (one script for v109–v111; 30 seconds; log `psi_star/v111/run_log_check_v109_111.txt`); see the note at the top of the addendum.
