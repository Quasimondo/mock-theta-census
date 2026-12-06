# psi_star/v124

Script of `docs/addendum-v124.md` (corrections in the proofs of Lemma P90 of v110, Lemma Φ of v16, Theorem 6 of v19, Proposition 1 of v15, after an audit by another model).

- `constants.py` — mpmath. The bound for A_β(t) as printed and as corrected, on a grid; the two Fourier integrals over ℝ + i0; Im Li₂ ≥ 0 on a grid and the rational lower bound for Cl₂(π/3); −λ at 70° and the bounds for κ.
- `run_log.txt` — complete output (ten seconds).

Independent check (Claude Opus, 6 Dec 2026): `psi_star/v121/check_v121_127.py` (one script for v121–v127; 70 seconds; log `psi_star/v121/run_log_check_v121_127.txt`); see the note at the top of the addendum.
