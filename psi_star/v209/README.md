# psi_star/v209

Script of `docs/addendum-v209.md`: the second family of Bringmann, Lovejoy and Rolen as a vector for the full modular group.

- `vector2.py` — 30 checks, a few seconds, numpy and scipy. A: the Weil representation of the lattice {(n, ν): n ≡ ν mod 2} with Q = p·r₁² − p′·r₂², the orbit of the k(k + 1) vectors of the family under S and T has dimension 6k(k + 1) and is spanned by the three blocks (k ≤ 3, floating point). B: the matrices of Theorem 219 (C₁C₁ᵀ, C₂², K₁², K₂², S² = 1, (ST)³ = 1; k ≤ 6). C: the laws of Lemma P237 and Theorem 219 for the K₀-series, k ≤ 3, two points τ, differences at most 2·10⁻¹⁵ (the weights are decided in integers). D: the hypotheses of the criterion, exact, k ≤ 8. E: the frequencies, non-vanishing (k ≤ 5) and linear independence of the 6k(k + 1) functions from their Fourier coefficients (exact rank modulo a prime, k ≤ 4). F: k = 1, the components with odd α against Cohen's coefficients T(n), |n| ≤ 960.
- `run_log.txt` — the complete output; ends with "all checks passed: True".
- `check_v209.py` (Claude Opus, 14 Dec 2026): independent check; output in `run_log_check_v209.txt`.
