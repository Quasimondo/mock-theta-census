module

public import MockTheta.N66DThm
public import MockTheta.N62FThm
import Mathlib.Tactic

/-!
# v19 Theorem 8 with the Borel sum

Notation of `MockTheta.N62FThm`: `0 < arg x ≤ 10°`, `t = −2πix`, `p` the dual nome,
`A = (π/√3)^{1/2}`, `S = π²/3 − i·Cl₂(π/3)`. `B`, `B⁰` are the Borel transforms of
`Φ₁ = Σ ãₖtᵏ`, `Φ₀ = Σ ã⁰ₖtᵏ` from v17 Theorem 5 (`n66_thm5`), and `𝒮[Φ] = borelSum (−π/2) B`
is the Borel sum in the direction `θ₀ = −90°`.

* `n66_thm8`: the forward laws of v19 Theorem 8 with `𝒮[Φ₁]`, `𝒮[Φ₀]` in place of `P·J`
  (`N62.n62_thm8` and `P·J = 𝒮[Φ]` on the disc `Re(1/(2πx)) > 100`, which contains
  `0 < arg x ≤ 10°`, `|x| ≤ 1/(800π)`).
-/

@[expose] public section

open Complex Metric MockTheta.Z9 QSeries.Modular QSeries.Borel
open scoped Real Nat

noncomputable section

namespace MockTheta.N66

open MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N49 MockTheta.N62

/-- For `0 < arg x ≤ 10°` and `|x| ≤ 1/(800π)`, `2πx` lies in the disc `Re(1/z) > 100`. -/
lemma n66_sector_disc {x : ℂ} (hx : ‖x‖ ≤ 1 / (800 * π)) (h0 : 0 < arg x)
    (h1 : arg x ≤ π / 18) : (2 * π * x : ℂ) ∈ borelDisc (1 / 100) := by
  have hpi := Real.pi_pos
  have hx0 : x ≠ 0 := by rintro rfl; simp at h0
  have hn := norm_pos_iff.2 hx0
  have hcone : ‖x‖ ≤ 2 * x.re := n49_cone_of_arg (by rw [abs_of_pos h0]; linarith)
  simp only [borelDisc, Set.mem_ofPred_eq, one_div_one_div]
  have e : (2 * π * x : ℂ)⁻¹ = ((1 / (2 * π) : ℝ) : ℂ) * x⁻¹ := by
    have hpc : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
    push_cast; rw [mul_inv]; field_simp
  rw [e, re_ofReal_mul, inv_re, Complex.normSq_eq_norm_sq]
  have h2 : 1 / (2 * ‖x‖) ≤ x.re / ‖x‖ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h3 : 400 * π ≤ 1 / (2 * ‖x‖) := by
    rw [le_div_iff₀ (by positivity)]
    calc 400 * π * (2 * ‖x‖) ≤ 400 * π * (2 * (1 / (800 * π))) := by gcongr
      _ = 1 := by field_simp; ring
  have h4 : (100 : ℝ) < 1 / (2 * π) * (400 * π) := by
    field_simp; nlinarith
  calc (100 : ℝ) < 1 / (2 * π) * (400 * π) := h4
    _ ≤ 1 / (2 * π) * (x.re / ‖x‖ ^ 2) := by gcongr; exact h3.trans h2

/-- **v19 Theorem 8: the forward laws with the Borel sum.** There are `B`, `B⁰`, the Borel
transforms of `Φ₁`, `Φ₀` (`B(ξ) = Σ ãₖξᵏ/k!` for `|ξ| < 1/240`, holomorphic on the strip
`dist(iξ, [0, ∞)) < 1/240`), and `C`, `x₁ > 0` such that for `0 < arg x ≤ 10°`, `|x| ≤ x₁`:
`ψ₁* = 𝒮[Φ₁](t) + A·t^{−1/2}·[e^{5πi/12}e^{−S̄/t}W(p)(1 + e₁)e^{t/6} +
e^{−5πi/12}e^{−S/t}pW₃(p)(1 + e₃)e^{t/6}]`, the same for `ψ₀*` with `𝒮[Φ₀]`, and for
`f₁*`, `f₀*` with `2𝒮[Φ]`, `F_a`, `F_b` (signs and phases as in the text), `|eⱼ| ≤ C|x|`;
`𝒮[Φ] = borelSum (−π/2) B` is the Borel sum along `−i[0, ∞)`.

Scope: `Im x > 0`, `0 < arg x ≤ 10°`. `Φ₁`, `Φ₀` are the termwise expansions
`Σ_k (Σ_n (−1)ⁿ[tᵏ]τₙ) tᵏ` of `½f₁*`, `½f₀*` (`n62_s_a`, `n62_s_a0`), which is how v3 defines
`Φ` (v13 §1, v17 §7 item 6); the Borel direction is `θ₀ = −90°`, within 90° of `arg t` as the
text requires, so `𝒮[Φ]` is the Borel sum used in the text. `O(t)` is written `C·|x|`, and
`e^{t/6} = 1 + O(t)` (and `q^{1/2}` for `ψ₀*`, `f₀*`) is kept exact, as in `N62.n62_thm8`.
[formalises: v19 Theorem 8] -/
theorem n66_thm8 : ∃ B B0 : ℂ → ℂ,
    DifferentiableOn ℂ B {ξ : ℂ | cexp (-(((-(π / 2) : ℝ) : ℂ) * I)) * ξ ∈ borelStrip 240⁻¹} ∧
    DifferentiableOn ℂ B0 {ξ : ℂ | cexp (-(((-(π / 2) : ℝ) : ℂ) * I)) * ξ ∈ borelStrip 240⁻¹} ∧
    (∀ ξ ∈ ball (0 : ℂ) 240⁻¹, HasSum (fun k ↦ n62_s_a k * ξ ^ k / (k ! : ℂ)) (B ξ)) ∧
    (∀ ξ ∈ ball (0 : ℂ) 240⁻¹, HasSum (fun k ↦ n62_s_a0 k * ξ ^ k / (k ! : ℂ)) (B0 ξ)) ∧
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, ‖x‖ ≤ x₁ → 0 < arg x → arg x ≤ π / 18 →
    ∃ e₁ e₂ e₃ e₄ : ℂ, ‖e₁‖ ≤ C * ‖x‖ ∧ ‖e₂‖ ≤ C * ‖x‖ ∧ ‖e₃‖ ≤ C * ‖x‖ ∧ ‖e₄‖ ≤ C * ‖x‖ ∧
    let t : ℂ := -2 * π * I * x
    let p := n21_p x
    let E := cexp (t / 6)
    n21_F (qOf x) (-1) = borelSum (-(π / 2)) B t +
      n62_A * t ^ (-(1 / 2) : ℂ) *
        (cexp (5 * π * I / 12) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_W p 1 *
            ((1 + e₁) * E) +
          cexp (-(5 * π * I / 12)) * cexp (-n62_S / t) * (p * n21_W p (p ^ 2)) *
            ((1 + e₃) * E)) ∧
    qOf x * n21_F (qOf x) (-qOf x) = borelSum (-(π / 2)) B0 t -
      n62_A * t ^ (-(1 / 2) : ℂ) *
        (cexp (π * I / 12) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_W p 1 *
            ((1 + e₂) * E * qOf (x / 2)) +
          cexp (-(π * I / 12)) * cexp (-n62_S / t) * (p * n21_W p (p ^ 2)) *
            ((1 + e₄) * E * qOf (x / 2))) ∧
    n21_Fc (qOf x) (-1) = 2 * borelSum (-(π / 2)) B t -
      2 * n62_A * t ^ (-(1 / 2) : ℂ) *
        (cexp (5 * π * I / 12) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_Fa p *
            ((1 + e₁) * E) +
          cexp (-(5 * π * I / 12)) * cexp (-n62_S / t) * n21_Fb p * ((1 + e₃) * E)) ∧
    n21_Fc (qOf x) (-(qOf x)⁻¹) = 2 * borelSum (-(π / 2)) B0 t +
      2 * n62_A * t ^ (-(1 / 2) : ℂ) *
        (cexp (π * I / 12) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_Fa p *
            ((1 + e₂) * E * qOf (x / 2)) +
          cexp (-(π * I / 12)) * cexp (-n62_S / t) * n21_Fb p *
            ((1 + e₄) * E * qOf (x / 2))) := by
  obtain ⟨B, B0, hB1, hB2, hB3, hB4, -, hB⟩ := n66_thm5
  obtain ⟨C, x₁, hx₁, h⟩ := n62_thm8
  have hpi := Real.pi_pos
  refine ⟨B, B0, hB1, hB2, hB3, hB4, C, min x₁ (1 / (800 * π)), lt_min hx₁ (by positivity),
    fun x hx h0 h1 ↦ ?_⟩
  obtain ⟨e₁, e₂, e₃, e₄, b₁, b₂, b₃, b₄, hlaw⟩ := h x (hx.trans (min_le_left _ _)) h0 h1
  refine ⟨e₁, e₂, e₃, e₄, b₁, b₂, b₃, b₄, ?_⟩
  have hxi : 0 < x.im := n62_f_im_pos h0 (by linarith)
  obtain ⟨hS1, hS0⟩ := hB x (n66_sector_disc (hx.trans (min_le_right _ _)) h0 h1)
  have hJ : ∀ u, n29_FJ (π / 18) x u = n21_J x (π / 18) u := fun u ↦ by
    simp [n29_FJ, hxi]
  have hP : n33_P x = n21_P x := (n21_m_P hxi).symm
  rw [hJ, hP] at hS1 hS0
  have hS0' : qOf (x / 2) * n21_P x * n21_J x (π / 18) (z9_b x + 1 / (2 * z9_b x)) =
      borelSum (-(π / 2)) B0 (n62_s_t x) := by rw [← hS0]; ring
  dsimp only at hlaw ⊢
  rw [hS1, hS0'] at hlaw
  exact hlaw

end MockTheta.N66
