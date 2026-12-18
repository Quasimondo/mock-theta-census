# psi_star/v236

Script for `docs/addendum-v236.md`: antiquantum identities for the z-family F(z; q), f₁(z; q) on every bounded arc of the unit circle and for all ten of Ramanujan's fifth-order mock theta functions at odd-order roots of unity (Lemmas P314, P315, Theorems 247, 248, Corollary 101).

    python antiquantum.py | tee run_log.txt    # 5 checks; ~7 seconds; mpmath

- Check 1 (Lemma P314): reversal identity f₁(z; ζ)/(2z) = F_{[m]}(z; ζ)/(2z^m − 1) across all odd m ≤ 15 and four values of z, plus O(t) radial continuity.
- Check 2 (Theorem 247): Euler partial-fraction vertical-integral identity; O(t) convergence F(z; ζe^{−t}) → F_{[m]}(z; ζ)/(1 − 2z^m) and exponential decay of B(z; ζe^{−t}) on bounded arcs a₀ < |α| ≤ ½ (including negative α and α = ½ with z ≠ −1).
- Check 3 (Lemma P315): exact S-law B(x) = (π/t)^{1/2}·𝒮·D(−1/x) at four points in ℍ; exact decay asymptotics 4(π/(mt))^{1/2}e^{−71π²/(60m²t)} for 2ψ₁ + f₁, 2ψ₀ + f₀ and 2(π/(mt))^{1/2}e^{−71π²/(120m²t)} for φ₀ + F₀(−q) − 1, φ₁ + qF₁(−q) at 5 | m.
- Check 4 (Theorem 248): reversal identities F₀(−ω) = 1 + (φ₀)_{[m]}(ω), F₁(−ω) = ω⁻¹(φ₁)_{[m]}(ω) (all odd m ≤ 17), and antiquantum radial limits for ψ₁, ψ₀, φ₀, φ₁ at m = 5, 15.
- Check 5 (Corollary 101): exact finite identities φ₀(−ζ²) = ½f₀(ζ) = (ψ₀)_{[m]}(ζ) and φ₁(−ζ²) = −(ζ/2)f₁(ζ) = −ζ(ψ₁)_{[m]}(ζ) for all primitive odd roots m ≤ 21, plus radial limits of F₀, χ₀, F₁, χ₁ at 5 | m.
- `check_v236.py` (Claude Opus, 18 Dec 2026): independent check; output in `run_log_check_v236.txt`.
