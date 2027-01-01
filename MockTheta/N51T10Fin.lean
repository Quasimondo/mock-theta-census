module

public import MockTheta.N51T10
public import MockTheta.N51Dec
public import MockTheta.N51GrowThm
import Mathlib.Tactic

/-!
# v19 Theorem 6 and v20 Theorem 10 at real `x`: assembling
-/

@[expose] public section

open Complex Finset Filter
open scoped QTheory Real

noncomputable section

namespace MockTheta.N51

open MockTheta.N33 MockTheta.N29 MockTheta.N47 MockTheta.N43 MockTheta.Z9 QSeries.Modular

lemma n51_dM6_eq {x : ℝ} (hx : 0 < x) : n51_dM6 x = n51_Md x := by
  rw [n51_dM6, n51_Md, n29_b_real hx, n51_Cl]
  have h3 : (3 : ℂ) ^ (-(1 / 4 : ℂ)) = (((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) := by
    rw [ofReal_cpow (by norm_num)]; push_cast; ring_nf
  rw [h3]
  simp only [n51_t]
  push_cast
  ring_nf

lemma n51_G6_eq {x : ℝ} (hx : 0 < x) :
    (-2 * π * I * x / (2 * π)) ^ (1 / 2 : ℂ) * ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) *
      cexp (-(π * I / 12)) * (1 / z9_b x) *
      cexp ((-(5 * (π : ℂ) ^ 2 / 12) - I * (MockTheta.V189.Cl2 (π / 3) : ℂ)) /
        (-2 * π * I * x)) = n51_Mg x := by
  rw [n51_Mg, n29_b_real hx, n51_Cl]
  simp only [n51_t]
  ring_nf

lemma n51_unit_mul_le {u M F : ℂ} (hu : ‖u‖ = 1) {C x : ℝ}
    (h : ‖F - u * M‖ ≤ C * x * ‖u * M‖) : ‖F - u * M‖ ≤ C * x * ‖M‖ := by
  rwa [norm_mul, hu, one_mul] at h

/-- **Theorem 6** of v19 at real `x`: with `t = −2πix`, `b = √x`, `Cl = Cl₂(π/3)`, the state
integrals `I(u)` along `L = e^{−iδ}ℝ` satisfy, for real `x → 0⁺`,
`I(−1/(2b)) = Mg·(1 + O(t))`, `I(b − 1/(2b)) = e^{2πi/3}·Mg·(1 + O(t))` (growing) and
`I(1/(2b)) = Md·(1 + O(t))`, `I(b + 1/(2b)) = e^{−2πi/3}·Md·(1 + O(t))` (decaying), where
`Mg, Md = (t/2π)^{1/2}·3^{−1/4}·e^{∓iπ/12}·b^{−1}·exp((−5π²/12 ∓ i·Cl)/t)`.

Scope: real `x > 0` only (the text has `0 ≤ arg x ≤ 60°` for the decaying and
`−60° ≤ arg x ≤ 0` for the growing integrals); every `0 < δ < π/2`; `I = n29_FI δ x`; the error
is stated as `|I − M| ≤ C·x·|M|`.
[formalises: v19 Theorem 6 (at real x)] -/
theorem n51_thm6 {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < π / 2) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI δ x (-(1 / (2 * z9_b x))) - n51_Mg x‖ ≤ C * x * ‖n51_Mg x‖ ∧
      ‖n29_FI δ x (z9_b x - 1 / (2 * z9_b x)) - cexp (2 * π * I / 3) * n51_Mg x‖ ≤
        C * x * ‖n51_Mg x‖ ∧
      ‖n29_FI δ x (1 / (2 * z9_b x)) - n51_Md x‖ ≤ C * x * ‖n51_Md x‖ ∧
      ‖n29_FI δ x (z9_b x + 1 / (2 * z9_b x)) - cexp (-(2 * π * I / 3)) * n51_Md x‖ ≤
        C * x * ‖n51_Md x‖ := by
  obtain ⟨C1, x1, hx1, h1⟩ := n51_grow_thm6 hδ hδ2
  obtain ⟨C2, x2, hx2, h2⟩ := n51_dec_thm6 hδ hδ2
  have hu1 : ‖cexp (2 * π * I / 3)‖ = 1 := by
    rw [show 2 * (π : ℂ) * I / 3 = ((2 * π / 3 : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have hu2 : ‖cexp (-(2 * π * I / 3))‖ = 1 := by
    rw [show -(2 * (π : ℂ) * I / 3) = ((-(2 * π / 3)) : ℝ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  refine ⟨max C1 C2, min x1 x2, lt_min hx1 hx2, fun x hx hxx ↦ ?_⟩
  obtain ⟨g1, g2⟩ := h1 x hx (hxx.trans (min_le_left _ _))
  obtain ⟨d1, d2⟩ := h2 x hx (hxx.trans (min_le_right _ _))
  rw [n51_G6_eq hx] at g1 g2
  rw [n51_dM6_eq hx] at d1 d2
  rw [neg_div] at g1
  have m1 : ∀ (M : ℂ), C1 * x * ‖M‖ ≤ max C1 C2 * x * ‖M‖ := fun M ↦ by
    gcongr; exact le_max_left _ _
  have m2 : ∀ (M : ℂ), C2 * x * ‖M‖ ≤ max C1 C2 * x * ‖M‖ := fun M ↦ by
    gcongr; exact le_max_right _ _
  exact ⟨g1.trans (m1 _), (n51_unit_mul_le hu1 g2).trans (m1 _), d1.trans (m2 _),
    (n51_unit_mul_le hu2 d2).trans (m2 _)⟩

/-- **Theorem 10** of v20: for `X = 2M → ∞` through even integers, with `q₀ = e^{2πi/X}`,
`ψ₁*(q₀) = Σ_{n<M} (−1)ⁿq₀^{n(n+1)/2}(−q₀; q₀)_n` and
`ψ₀*(q₀) = Σ_{n<M} (−1)ⁿq₀^{(n+1)(n+2)/2}(−q₀; q₀)_n`:
`ψ₁*(q₀) = L·(1 + O(1/X))` and `ψ₀*(q₀) = e^{2πi/3}·L·(1 + O(1/X))`,
`L = 3^{−1/4}(X/2)^{1/2}e^{Cl·X/2π}e^{i(2π/3 − πX/6)}`, `Cl = Cl₂(π/3)`.

Scope: the error is stated as `|ψ* − main| ≤ K/X·|L|` for `X ≥ X₀`; `L = n51_Lead (1/X)`; the
sums are the finite sums of Theorem 9 of v20 (`n47_thm9`).
[formalises: v20 Theorem 10] -/
theorem n51_thm10 :
    ∃ K : ℝ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ‖∑ n ∈ range M, (-1) ^ n * n47_q0 (2 * M) ^ (n * (n + 1) / 2) *
          (-n47_q0 (2 * M); n47_q0 (2 * M))_n - n51_Lead (1 / (2 * M))‖ ≤
        K / (2 * M) * ‖n51_Lead (1 / (2 * M))‖ ∧
      ‖∑ n ∈ range M, (-1) ^ n * n47_q0 (2 * M) ^ ((n + 1) * (n + 2) / 2) *
          (-n47_q0 (2 * M); n47_q0 (2 * M))_n - cexp (2 * π * I / 3) * n51_Lead (1 / (2 * M))‖ ≤
        K / (2 * M) * ‖n51_Lead (1 / (2 * M))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C, x₁, hx₁, h⟩ := n51_thm6 (δ := π / 18) (by positivity) (by linarith)
  exact n51_thm10_of ⟨C, x₁, hx₁, fun x hx hxx ↦ (h x hx hxx).1⟩
    ⟨C, x₁, hx₁, fun x hx hxx ↦ (h x hx hxx).2.2.1⟩
    ⟨C, x₁, hx₁, fun x hx hxx ↦ (h x hx hxx).2.1⟩
    ⟨C, x₁, hx₁, fun x hx hxx ↦ (h x hx hxx).2.2.2⟩

end MockTheta.N51
