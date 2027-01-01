module

public import MockTheta.N77L9GT124
import Mathlib.Tactic

/-!
# v116 Observation M23 (b) on the ray `α = 0.9`

The ray `x = ρe^{iε}`, `ε = π/2 − 9/10` (`n77_l9_xr`; `α = 9/10`, `σ = −1` in v116). It lies
outside the range `arg x ≤ arctan ½` of Theorem 123 of v120 used in `MockTheta.N74FC123`; the
chain of v118–v122 is redone here on `0 < arg x ≤ arctan(4/5)` (`α ≥ 0.8961`):

* Theorems 122, 123 and Corollary 13 there: `MockTheta.N77L9C122`, `MockTheta.N77L9C123`,
  `MockTheta.N77L9Cor13` (the text's restriction `tan ε ≤ ½` enters only through constants);
* Lemma P102 (ii) there with `−0.3/|t| ≤ c ≤ 0` and the middle range `r ≤ 0.6/|t|`:
  `MockTheta.N77L9MP102`;
* Lemma P103 on this ray (`MockTheta.N77L9KP103`, checked by the kernel): `Λ ≤ 0.76` on
  `a ≥ 0.6`, `J₁ ≤ 0.27`, `J₂ ≤ 2`, against `Cl₂·cos ε ≥ 1.01·sin(9/10) ≥ 0.7911`
  (the split at `a = 0.4` of v121 fails on this ray: there `sup Λ = 0.835 > 0.795`);
* Theorem 124 with `O(|t|)` on this ray: `MockTheta.N77L9GT124`.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74 MockTheta.V118C MockTheta.V189

/-- **v116 Observation M23 (b) on the ray `α = 0.9`.** On the ray `x = ρe^{i(π/2 − 9/10)}`
(`α = 0.9`, `σ = −1`, `𝔄_ε^σ = 𝔄_ε`), for `ε = ±1` there are `K`, `δ` with, for `0 < ρ < δ`,
`|G′(ε)/(𝔄_ε·(1 + p₀)/2·exp(−i·Cl₂/T)) − 1| ≤ K·|t|`, and also
`|G(ε)/(𝔄_ε·exp(−i·Cl₂/T)) − 1| ≤ K·|t|` (`|t| = 2πρ`).

Scope: `T = t = −2πix`, `p₀ = e^{πix}`, `G`, `G′`, `𝔄_ε` as in `N74.n74_n_M23bc`; the measured
order `O(t)` of the error is proved (not only `o(1)`), the numerical tables are not formalised.
The statement for `G` (part (c) in the Lean tags) is a by-product: the text tests `G` only at
`|α| ≥ 1.2`. Theorems 122–124 of v118–v121 and Lemma P102 (ii) are proved here on the sector
`arg x ≤ arctan(4/5)` and Lemma P103 on this ray, with the constants of `MockTheta.N77L9KP103`.
[formalises: v116 Observation M23 (b on the ray α = 0.9)] -/
theorem n77_l9_M23b {ε : ℂ} (hε : ε = 1 ∨ ε = -1) : ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < δ →
    ‖n74_d_Gp ε (n74_d_p (n77_l9_xr ρ)) /
      (n74_d_A ε * ((1 + cexp (π * I * n77_l9_xr ρ)) / 2) * n74_d_fC (n77_l9_xr ρ)) - 1‖ ≤
      K * (2 * π * ρ) ∧
    ‖n74_d_G ε (n74_d_p (n77_l9_xr ρ)) / (n74_d_A ε * n74_d_fC (n77_l9_xr ρ)) - 1‖ ≤
      K * (2 * π * ρ) :=
  n77_l9_g_M23bc hε

end MockTheta.N77
