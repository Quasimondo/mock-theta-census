module

public import MockTheta.N77Q11V
public import MockTheta.N77Q11Phi
import Mathlib.Tactic

/-!
# v280 Lemma P386 (1)(a): the shift identity on decoupled V-shaped contours

`n77_q11_shiftV` (module `MockTheta.N77Q11V`) for `H_a`, together with the same identity for
`H̃_a = H_{a+1}` (same `z = e^{2πia}`).  The condition on `N` is `N|t| ≤ c₁` with
`d ≤ π cos α_max − c₁`, `0 < d ≤ 1`, instead of the text's `(N − ½)|t| cos γ < π cos α`.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N43 MockTheta.N49 MockTheta.N62

/-- **Lemma P386 (1)(a), shift identity.** Scope: on every decoupled V-shaped contour
`Γ_{γ_L,γ_R}` with both rays admissible inside the parameter box of `n77_q10_Par`, for `H_a`
and for `H̃_a`, for every `N` with `N|t| ≤ c₁` and `0 < d ≤ min(1, π cos α_max − c₁)` (a
stronger condition on `N` than the text's); the `ψ₀*` versions are not covered.
[formalises: v280 Lemma P386 (1a, the shift identity for H and H̃ when N|t| ≤ c₁)] -/
theorem n77_q11_P386_shift {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm) (hC0 : 0 < C0)
    (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {x : ℂ} (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0)
    (hx4 : ‖x‖ ≤ 1 / 4) (hε : |arg x| ≤ εm) {δL δR : ℝ} (hL1 : 0 < δL)
    (hL2 : |arg x / 2 - δL| ≤ αm) (hL3 : |arg x / 2 + δL| ≤ γm) (hR1 : 0 < δR)
    (hR2 : |arg x / 2 - δR| ≤ αm) (hR3 : |arg x / 2 + δR| ≤ γm) (a : ℝ) {d : ℝ} (hd0 : 0 < d)
    (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁)
    (hdc : d ≤ π * Real.cos αm - c₁) :
    (cexp (n62_s_t x / 8) * n77_q10_IV (n77_m9_H x a) x δL δR =
      ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
        (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
          n77_q10_IV (fun s ↦ n77_m9_H x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N)
            x δL δR) ∧
    (cexp (n62_s_t x / 8) * n77_q10_IV (n77_m9_Ht x a) x δL δR =
      ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
        (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
          n77_q10_IV (fun s ↦ n77_m9_Ht x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N)
            x δL δR) := by
  refine ⟨n77_q11_shiftV hP hC0 hΦ hx0 hxs hx4 hε hL1 hL2 hL3 hR1 hR2 hR3 a hd0 hd1 hN hdc, ?_⟩
  have hz : cexp (2 * π * I * ((a + 1 : ℝ) : ℂ)) = cexp (2 * π * I * a) := by
    rw [show 2 * π * I * ((a + 1 : ℝ) : ℂ) = 2 * π * I * a + 2 * π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h := n77_q11_shiftV hP hC0 hΦ hx0 hxs hx4 hε hL1 hL2 hL3 hR1 hR2 hR3 (a + 1) hd0 hd1 hN
    hdc
  rw [hz] at h
  have e1 : n77_m9_Ht x a = n77_m9_H x (a + 1) := funext (n77_m9_Ht_eq x a)
  simp only [e1]
  exact h

end MockTheta.N77
