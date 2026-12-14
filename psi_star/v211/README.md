# psi_star/v211

Script of `docs/addendum-v211.md`: the odd-even partitions at q = −1 (the parity series with an exponentially small error; Conjecture 1 of the note with cut series).

The proofs of v211 are qualitative and use no computation. `minus.py` illustrates them.

- `minus.py` — 3 checks, 4 seconds; numpy, mpmath. A: the geometry of Lemma P245 (the real axis in the coordinate 𝗌 of the saddle x₀ = −π/6 of Φ_i; the angles 2α^± for σ₁ = 0.2, 0.05, 0.01; 𝔟_i(0)). B: Lemma P246 with σ₁ = 0.2 at seven τ with 0 ≤ σ ≤ 3: g_i(τ)·(2πτ)^{1/2}e^{−τ/8}e^{−A₁/τ} against the integrals over the piece of the path of steepest descent.
- `run_log.txt` — the complete output; ends with "all checks passed: True".
- `check_v211.py` (Claude Opus, 14 Dec 2026): independent check; output in `run_log_check_v211.txt`.
