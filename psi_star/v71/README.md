# psi_star/v71: script of `docs/addendum-v71.md`

The growth of the known solutions on the radii to R = +1 and R = −1 (Theorem 62): W of v67, the Lambert series 𝔪(−R), ω(−R), φ₀ and φ₁.

Requirements: Python 3, mpmath.

| script | what it does | run time |
|---|---|---|
| `radial_rates.py` | 30 digits: the dilogarithm values and the maxima of Φ (Lemma P34, cases (i)–(iii)); W at R = −e^{−ε}, ε = 0.4 … 0.0125, against e^{π²/(20ε)} and the constant √2ϕ/5^{1/4}, with W − s₀ and explicit bounds for s₀; Theorem 51 and Lemma P35 (iii) at three u; W and 𝔪(−R) at R = e^{−ε} against their leading terms; 𝔪 on (0, 1); ω at ±e^{−ε}; φ₀, φ₁ at e^{−ε}; another solution W + E(Z)s^h at R → +1. | 2 s |
| `sharp_b.py` | 60 digits (later remark in the addendum, after round 8 of the stress test): at R = e^{−ε}, ε = 0.4 … 0.015, the sum c(ε) = s₀(R) + (−R;R²)∞R^{1/8}N₂(u) of the two large terms of Lemma P35 (iii) stays bounded and oscillates, so δ of Theorem 62 (b) has the size of 1/ρ₊. Output in `sharp_b_log.txt`. | 20 s |

`run_log.txt` is the complete output of `radial_rates.py`.
- `check_v70_full.py`, `check_v71_full.py` (Claude Opus, 14 Dec 2026): complete independent checks of v70, v71; output in `run_log_check_v70_full.txt`, `run_log_check_v71_full.txt`.
