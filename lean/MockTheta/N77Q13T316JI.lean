module

public import MockTheta.N77Q13JI
import Mathlib.Tactic

/-!
# v280 Theorem 316 (2) on the patches `JI-1`–`JI-4`
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

/-- **v280 Theorem 316 (2) on the patches `JI-1`–`JI-4`**: on each patch (`JI-1`:
`a ∈ [0, 0.15]`, directions `[−30°, −16°]`; `JI-2`: `[0.12, 0.30]`, `[−23°, −14°]`; `JI-3`:
`[0.28, 0.44]`, `[−18°, −13°]`; `JI-4`: `[0.42, 0.55]`, `[−13°, −11.5°]`) there are uniform
`A, σ, R > 0` such that for every `a` the Borel transform `B` of `Σ c_k(z)tᵏ` (`z = e^{2πia}`)
continues holomorphically to the strips of width `1/σ` around the rays of the direction interval,
with the exponential bound of Nevanlinna–Sokal on narrower strips, `F(a; t) = 𝒮_{θ₀}[B](t)` on
`C_R(θ₀)` for every direction `θ₀` of the interval, and `iPe^{−πia}(J(a/b) − I(a/b)) =
𝒮_{θ₀}[B](t)` at real `0 < 2πx < R cos(θ₀ + 90°)`.
Scope: `F(a; ·) = n77_q10_Fp (n77_q13_P e₁ e₂) (a + 1)`, the integral of `H̃_a = H_{a+1}` over a
straight symmetric block (the unique continuation of `iPe^{−πia}(J − I)(a/b)` from the real axis,
`n77_q13_T307FJI1` etc.), whose Gevrey bound on the closed sector is proved on the one-bend right
contours of Lemma P387 for `ε ≤ 0` and on V-shaped contours for `ε ≥ −½°`; `JI-1` is taken on
the closed range `a ∈ [0, 0.15]`.
[formalises: v280 Theorem 316 (2 on the patches JI-1 to JI-4)] -/
theorem n77_q13_thm316_two_JI :
    n77_q10_T308F (n77_q13_P (-60) 328) {a : ℝ | 0 ≤ a ∧ a ≤ 3 / 20} (fun a ↦ a + 1)
      n77_m9_tgtJI (n77_m9_deg (-30)) (n77_m9_deg (-16)) ∧
    n77_q10_T308F (n77_q13_P (-46) 332) {a : ℝ | 3 / 25 ≤ a ∧ a ≤ 3 / 10} (fun a ↦ a + 1)
      n77_m9_tgtJI (n77_m9_deg (-23)) (n77_m9_deg (-14)) ∧
    n77_q10_T308F (n77_q13_P (-36) 334) {a : ℝ | 7 / 25 ≤ a ∧ a ≤ 11 / 25} (fun a ↦ a + 1)
      n77_m9_tgtJI (n77_m9_deg (-18)) (n77_m9_deg (-13)) ∧
    n77_q10_T308F (n77_q13_P (-26) 337) {a : ℝ | 21 / 50 ≤ a ∧ a ≤ 11 / 20} (fun a ↦ a + 1)
      n77_m9_tgtJI (n77_m9_deg (-13)) (n77_q10_hd (-23)) :=
  ⟨n77_q13_T308FJI1, n77_q13_T308FJI2, n77_q13_T308FJI3, n77_q13_T308FJI4⟩

end MockTheta.N77
