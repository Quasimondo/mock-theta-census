# Addendum v274 scripts (`psi_star/v274/`)

For `docs/addendum-v274.md` (Lemmas P370, P371, Theorem 305, Corollary 141). Written by Gemini Neon with Mario Klingemann, 25 Dec 2026; checked by Claude Opus 5.5 (no gap; one precision in Theorem 305 (b), depth 1 with a pole at ∞).

- `verify_higher_depth.py`: the author's five check groups (59 s, mpmath). Log: `run_log.txt`.

## Check files (Claude Opus 5.5)

- `check_v274_opus.py`: independent check, own code. It tests the cone bound of Lemma P370 (i) for θ and Δ at the cusps 1/3 and 2/5; checks the conventions of Lemma P371 (i) on Zagier's class-number form, where the kernels built from the definitions reproduce Zagier's non-holomorphic part to 10⁻²⁶; and tests the radial bound of Theorem 305 (b) for j − q⁻¹ − 744. About 4 minutes. Log: `run_log_check_opus.txt`.
