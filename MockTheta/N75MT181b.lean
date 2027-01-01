module

public import MockTheta.N75MT181a
import Mathlib.Tactic

/-!
# v178 Theorem 181: the pointwise bound for `g_r(k)`

For `κ = Re k ≥ −J − ½`, with `U = N²tκ`, `U⁺ = max(U, 0)`, `Θ = N²t|Im k|`, `v = gt`, `V = Nv`:
`|g_r(k)| ≤ (C/t^p)·exp((−αU⁺²/2 − bVU⁺ + R(U⁺; Θ) + αΘ²/2)/(N²t) + |δ|U⁺/(2N) + c₀ + c₁v)`
(`n75_m_G_le`), from Lemma P172 (c) and the Gaussian factor (`n75_m_gauss_le`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.V189

variable {M : ℕ} {ζ : ℂ} {α δ b : ℤ}

/-! ### `W(V)` -/

/-- The function under the supremum of `W(V)`. -/
def n75_m_f (α b : ℤ) (V U : ℝ) : ℝ := -(α * U ^ 2 / 2) - b * V * U + n75_R U (n75_Θ0 α)

lemma n75_m_f_le (hα : 0 < α) (b : ℤ) (V : ℝ) {U : ℝ} (hU : 0 ≤ U) :
    n75_m_f α b V U ≤ (b : ℝ) ^ 2 * V ^ 2 / (2 * α) + π ^ 2 / 3 := by
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  have hR := n75_R_le hU (n75_Θ0 α)
  have hsq : -((α : ℝ) * U ^ 2 / 2) - b * V * U ≤ (b : ℝ) ^ 2 * V ^ 2 / (2 * α) := by
    rw [show (b : ℝ) ^ 2 * V ^ 2 / (2 * α) = -((α : ℝ) * U ^ 2 / 2) - b * V * U +
      ((α : ℝ) * U + b * V) ^ 2 / (2 * α) by field_simp; ring]
    have : 0 ≤ ((α : ℝ) * U + b * V) ^ 2 / (2 * α) := by positivity
    linarith
  unfold n75_m_f; linarith

lemma n75_m_le_W (hα : 0 < α) (b : ℤ) (V : ℝ) {U : ℝ} (hU : 0 ≤ U) :
    n75_m_f α b V U ≤ n75_W α b V := by
  unfold n75_W
  refine le_csSup ⟨(b : ℝ) ^ 2 * V ^ 2 / (2 * α) + π ^ 2 / 3, ?_⟩ ⟨U, hU, rfl⟩
  rintro _ ⟨U', hU', rfl⟩
  exact n75_m_f_le hα b V hU'

lemma n75_m_Θ0_pos (hα : 1 ≤ α) : 0 < n75_Θ0 α := by
  unfold n75_Θ0
  have : (1 : ℝ) ≤ α := by exact_mod_cast hα
  exact div_pos Real.pi_pos (by linarith)

lemma n75_m_Θ0_le (hα : 1 ≤ α) : n75_Θ0 α ≤ π := by
  unfold n75_Θ0
  have : (1 : ℝ) ≤ α := by exact_mod_cast hα
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Real.pi_pos]

lemma n75_m_W_nonneg (hα : 1 ≤ α) (b : ℤ) (V : ℝ) : 0 ≤ n75_W α b V := by
  have h := n75_m_le_W (α := α) (by omega) b V (le_refl 0)
  unfold n75_m_f at h
  have h0 := n75_m_Θ0_pos hα
  have h1 := n75_m_Θ0_le hα
  rw [n75_R_zero h0.le (by linarith [Real.pi_pos])] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    neg_zero, sub_zero, zero_sub] at h
  nlinarith [Real.pi_pos]

/-- `(α/2 − ¼)Θ₀ = π/4`. -/
lemma n75_m_Θ0_identity (hα : 1 ≤ α) : ((α : ℝ) / 2 - 1 / 4) * n75_Θ0 α = π / 4 := by
  unfold n75_Θ0
  have : (1 : ℝ) ≤ α := by exact_mod_cast hα
  have hne : (2 * (α : ℝ) - 1) ≠ 0 := by linarith
  rw [← mul_div_assoc, div_eq_div_iff hne (by norm_num)]
  ring

/-! ### The Gaussian factor -/

lemma n75_m_re_Phi (t : ℝ) (g : ℕ) (z : ℂ) :
    (-(t * n75_m_Phi α δ b g z)).re =
      -(t * ((α * (z.re ^ 2 - z.im ^ 2) + δ * z.re) / 2 + b * g * z.re)) := by
  unfold n75_m_Phi
  have : ((α : ℂ) * z ^ 2 + δ * z) / 2 + b * g * z =
      (((α : ℝ) / 2 : ℝ) : ℂ) * z ^ 2 + (((δ : ℝ) / 2 + b * g : ℝ) : ℂ) * z := by
    push_cast; ring
  rw [this]
  simp only [neg_re, add_re, pow_two, mul_re, ofReal_re, ofReal_im]
  ring

lemma n75_m_norm_cexp_Phi (t : ℝ) (g r : ℕ) (k : ℂ) :
    ‖cexp (-(t * n75_m_Phi α δ b g (2 * M * k + r)))‖ =
      Real.exp (-(t * ((α * ((2 * M * k.re + r) ^ 2 - (2 * M * k.im) ^ 2) +
        δ * (2 * M * k.re + r)) / 2 + b * g * (2 * M * k.re + r)))) := by
  rw [Complex.norm_exp, n75_m_re_Phi]
  simp

/-- The Gaussian factor: for `κ ≥ −J − ½`, `0 ≤ r < N`, `0 < t ≤ 1`, `α ≥ 1`. -/
lemma n75_m_gauss_le (hα : 1 ≤ α) {J : ℕ} {t κ τ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hκ : -(J : ℝ) - 1 / 2 ≤ κ) (g r : ℕ) (hr : r < 2 * M) :
    -(t * ((α * ((2 * M * κ + r) ^ 2 - (2 * M * τ) ^ 2) + δ * (2 * M * κ + r)) / 2 +
        b * g * (2 * M * κ + r))) ≤
      (-(α * (max ((2 * M : ℝ) ^ 2 * t * κ) 0) ^ 2 / 2) -
          b * (2 * M * (g * t)) * max ((2 * M : ℝ) ^ 2 * t * κ) 0 +
          α * ((2 * M : ℝ) ^ 2 * t * |τ|) ^ 2 / 2) / ((2 * M : ℝ) ^ 2 * t) +
        |(δ : ℝ)| * max ((2 * M : ℝ) ^ 2 * t * κ) 0 / (2 * (2 * M)) +
        |(δ : ℝ)| * (2 * M) * (J + 2) / 2 + |(b : ℝ)| * (2 * M) * (J + 2) * (g * t) := by
  have hα' : (1 : ℝ) ≤ α := by exact_mod_cast hα
  have hM : (0 : ℝ) < M := by
    have : 0 < M := by omega
    exact_mod_cast this
  have hr' : (r : ℝ) + 1 ≤ 2 * M := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  have hJ : (0 : ℝ) ≤ J := J.cast_nonneg
  have hN2 : (0 : ℝ) < (2 * M : ℝ) ^ 2 * t := by positivity
  have hτ2 : α * ((2 * M : ℝ) ^ 2 * t * |τ|) ^ 2 / 2 / ((2 * M : ℝ) ^ 2 * t) =
      t * (α * (2 * M * τ) ^ 2 / 2) := by
    rw [mul_pow, sq_abs]; field_simp
  have habsδ := abs_nonneg (δ : ℝ)
  have habsb := abs_nonneg (b : ℝ)
  have hNJ : (0 : ℝ) ≤ 2 * M * (J + 2) := by positivity
  rcases le_total 0 κ with hk | hk
  · rw [max_eq_left (by positivity)]
    have e : (-(α * ((2 * M : ℝ) ^ 2 * t * κ) ^ 2 / 2) - b * (2 * M * (g * t)) *
        ((2 * M : ℝ) ^ 2 * t * κ) + α * ((2 * M : ℝ) ^ 2 * t * |τ|) ^ 2 / 2) /
        ((2 * M : ℝ) ^ 2 * t) = -(t * α * (2 * M * κ) ^ 2 / 2) - t * b * g * (2 * M * κ) +
        t * (α * (2 * M * τ) ^ 2 / 2) := by
      rw [add_div, hτ2]; congr 1; field_simp
    have e2 : |(δ : ℝ)| * ((2 * M : ℝ) ^ 2 * t * κ) / (2 * (2 * M)) =
        |(δ : ℝ)| * t * (2 * M * κ) / 2 := by field_simp
    rw [e, e2]
    have hNk : 0 ≤ t * (2 * M * κ) := by positivity
    have h1 : -(δ * (t * (2 * M * κ))) ≤ |(δ : ℝ)| * (t * (2 * M * κ)) := by
      have := neg_abs_le (δ : ℝ)
      have := mul_le_mul_of_nonneg_right this hNk
      linarith
    have htr : t * r ≤ 2 * M * (J + 2) := by
      have : t * r ≤ 1 * r := mul_le_mul_of_nonneg_right ht1 hr0
      nlinarith
    have h2 : -(δ * (t * r)) ≤ |(δ : ℝ)| * (2 * M * (J + 2)) := by
      have := neg_abs_le (δ : ℝ)
      have h3 := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ t * r)
      have h4 := mul_le_mul_of_nonneg_left htr habsδ
      linarith
    have hr2 : (r : ℝ) ≤ 2 * M * (J + 2) := by nlinarith
    have h5 : -(b * (g * t * r)) ≤ |(b : ℝ)| * (2 * M * (J + 2)) * (g * t) := by
      have := neg_abs_le (b : ℝ)
      have h3 := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ g * t * r)
      have h4 := mul_le_mul_of_nonneg_left hr2 (by positivity : (0 : ℝ) ≤ |(b : ℝ)| * (g * t))
      linarith
    have h6 : 0 ≤ t * α * (2 * M * κ) * r := by positivity
    have h7 : 0 ≤ t * α * r ^ 2 := by positivity
    linear_combination (h1 + h2) / 2 + h5 + h6 + h7 / 2
  · rw [max_eq_right (by nlinarith)]
    rw [show (-(α * (0 : ℝ) ^ 2 / 2) - b * (2 * M * (g * t)) * 0 +
      α * ((2 * M : ℝ) ^ 2 * t * |τ|) ^ 2 / 2) / ((2 * M : ℝ) ^ 2 * t) =
      t * (α * (2 * M * τ) ^ 2 / 2) by rw [← hτ2]; ring_nf]
    rw [mul_zero, zero_div, add_zero]
    set X : ℝ := 2 * M * κ + r with hX
    have hXa : |X| ≤ 2 * M * (J + 2) := by
      rw [abs_le]; constructor <;> nlinarith
    have hXt : t * |X| ≤ 2 * M * (J + 2) := by
      have : t * |X| ≤ 1 * |X| := mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
      linarith
    have h1 : -(δ * (t * X)) ≤ |(δ : ℝ)| * (2 * M * (J + 2)) := by
      have h3 : -(δ * (t * X)) ≤ |(δ : ℝ)| * (t * |X|) := by
        have := neg_abs_le (δ * (t * X))
        rw [abs_mul, abs_mul, abs_of_pos ht] at this
        linarith
      have h4 := mul_le_mul_of_nonneg_left hXt habsδ
      linarith
    have h5 : -(b * (g * t * X)) ≤ |(b : ℝ)| * (2 * M * (J + 2)) * (g * t) := by
      have h3 : -(b * (g * t * X)) ≤ |(b : ℝ)| * (g * t) * |X| := by
        have := neg_abs_le (b * (g * t * X))
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ g * t)] at this
        linarith
      have h4 := mul_le_mul_of_nonneg_left hXa (by positivity : (0 : ℝ) ≤ |(b : ℝ)| * (g * t))
      linarith
    have h6 : 0 ≤ t * α * X ^ 2 := by positivity
    linear_combination h1 / 2 + h5 + h6 / 2

end MockTheta.N75
