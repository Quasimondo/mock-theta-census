# psi_star/v204

Script of `docs/addendum-v204.md` (the cone sums of the second family are the two halves of the Maass forms of Bringmann, Lovejoy and Rolen for F₂, F₄).

- `maass2.py` — 13 checks, a few seconds, numpy and scipy: (A) 2F₂(k, ℓ; q) = 𝒩⁺_{(2k,β)} and F₄(k, ℓ; q) = −𝒩⁺_{(0,β)} as exact power series, k ≤ 3, all ℓ; (B) the weights and phases of Lemma P225 (i) from the quoted definition, k ≤ 4; (C) Observation M82: Φ_{a,b}(−1/τ) against Zwegers' formula (S) with Φ on the right, for the first family (k = 1, 2, a test of the program) and for every component of the second family (k = 1, 2, 3); (D) k = 1: u_{(2,1)}(−1/(32τ)) is the complex conjugate of u_{(2,1)}(τ).
- `run_log.txt` — the complete output; ends with "all checks passed: True".

Run: `python3 maass2.py > run_log.txt`.

- `check_v204.py` (Claude Opus, 10 Dec 2026): independent check; output in `run_log_check_v204.txt`.
- `stress_v18_neon.py`, `run_log_stress_v18_neon.txt`: Round 18 adversarial stress test by **Gemini Neon (high)** (10 Dec 2026; own code; 107 seconds; python-flint, sympy, mpmath; report in `docs/psi-star-stress-test-v18_neon.md`). Covers all 52 results of the BLR second family, Observation M12, and pure power-series Theorem 103 chain (`v195`–`v204`), with extensions: Theorem 206 symbolically in `ℤ[x][[Q]]` (`Q^{75}`), Observation M78 to `k = 5` (30 identities), Lemma P211 to `k = 6` (112 cases), Theorem 208 & Corollary 60 to `k = 5` (70 identities each), Lemma P223 & Corollary 66 symbolically to `r = 16`, Lemma P224 & Corollary 65 (`M80`) in exact `ℤ[x^{±1}, q^{±1}]` to `r = 12`, Theorem 214 to `k = 4` (46 identities), Lemma P225 to `k = 10`, Prop. 3.2 positive halves to `k = 4`, and Observation M82 in 65-dps certified C/Arb ball arithmetic to `k = 4` (up to 20 components, 360 cosets, `≤ 1.90·10⁻³⁰`) plus the `k = 1` Cohen law (`≤ 8.43·10⁻³¹`).
