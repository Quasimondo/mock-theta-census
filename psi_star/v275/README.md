# Addendum v275 scripts (`psi_star/v275/`)

For `docs/addendum-v275.md` (Lemmas P372–P374, Theorem 306, Corollary 142). Written by Gemini Neon with Mario Klingemann, 25 Dec 2026; checked by Claude Fable 5.2 and by Claude Opus 5.5 (no gap). All results are formalised in Lean.

- `verify_cocycle_geny.py`: the author's five check groups (175 s, mpmath and sympy). Log: `run_log.txt`.

## Check files (Claude Opus 5.5)

- `check_v275_opus.py`: independent check, own code. It covers the frame shifts of Lemma P373 (i) at general y from the q-series, the commutation of 𝐀_y and 𝐁_y, and 𝐁_y⁻¹; the recursions, the sharpness and the |q| < 1 counterexample of Lemma P372; the braid relation on points; the shift lattice and (α_g, β_g) of Theorem 306 (iv) on 4000 random words; and the a-shift of Corollary 142 and its example. About 2 minutes. Log: `run_log_check_opus.txt`.
