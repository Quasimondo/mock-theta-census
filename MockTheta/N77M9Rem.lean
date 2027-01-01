module

public import MockTheta.N77M9Fact
public import MockTheta.N77M9P375
public import QSeries.Analytic.Faddeev
import Mathlib.Tactic

/-!
# v276 Theorem 307: the shift remainder and the unified estimate

Notation of `MockTheta.N77M9P375`. This file contains the step of the proof of v276 Theorem 307
that is common to all its parts, for an arbitrary integrand bound
`|H(s)| ≤ C_U·e^{−κ|s|}` on the contour `Γ_γ` (with `s = r·e^{−iγ}`, `|s| = |r|`):

* `n77_m9_rem`: with `N|t| ≤ c₁`, `L(d)c₁ ≤ κ/2` and `d ≤ π|cos α| − c₁`,
  `|∫_Γ H·D_N(w) ds| ≤ (4C_U/κ)·e^{−(log 2 − L(d)c₁)N}` (Lemma P375 (2) through
  `n77_m9_corG`);
* `n77_m9_unified`: the unified estimate. If `e^{t/8}∫_Γ H_a` satisfies the shift identity of
  Lemma P375 (1) for `N = ⌊c₁/|t|⌋` and `|H_a| ≤ C_U·e^{−κ|s|}` on `Γ`, then
  `|e^{t/8}∫_Γ H_a − Σ_{k<K} c_k(z)tᵏ| ≤ A·K!·(B|t|)ᴷ` with `B = 10/c₁` and `c₁` from `κ`
  (`n77_m9_c1`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N43 MockTheta.N62 MockTheta.N69

variable {x : ℂ} {δ : ℝ}

lemma n77_m9_norm_eg (x : ℂ) (δ : ℝ) : ‖n62_s_eg x δ‖ = 1 := by
  rw [n62_s_eg, show -((n62_s_gam x δ : ℂ) * I) = ((-n62_s_gam x δ : ℝ) : ℂ) * I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- `w = i·t·s = 2π|x|·r·e^{iα}` on `Γ_γ`, `α = arg x/2 − δ`. -/
lemma n77_m9_w_eq (x : ℂ) (δ r : ℝ) :
    I * n62_s_t x * (r * n62_s_eg x δ) =
      ((2 * π * ‖x‖ * r : ℝ) : ℂ) * cexp ((arg x / 2 - δ : ℝ) * I) := by
  have hx := Complex.norm_mul_exp_arg_mul_I x
  rw [n62_s_eg, n62_s_gam, n62_s_t]
  have e : cexp ((arg x : ℂ) * I) * cexp (-((arg x / 2 + δ : ℝ) * I)) =
      cexp ((arg x / 2 - δ : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h1 : I * (-2 * π * I * x) * (r * cexp (-((arg x / 2 + δ : ℝ) * I))) =
      2 * π * r * (x * cexp (-((arg x / 2 + δ : ℝ) * I))) := by
    ring_nf; rw [I_sq]; ring
  have h2 : x * cexp (-((arg x / 2 + δ : ℝ) * I)) =
      ‖x‖ * cexp (arg x * I) * cexp (-((arg x / 2 + δ : ℝ) * I)) := by rw [hx]
  rw [h1, h2, mul_assoc (‖x‖ : ℂ), e]
  push_cast
  ring

/-- **The shift remainder** (proof of v276 Theorem 307): if `|H(r·e^{−iγ})| ≤ C·e^{−κ|r|}`,
`N|t| ≤ c₁`, `L(d)·c₁ ≤ κ/2` and `d ≤ π|cos α| − c₁`, then
`|∫ H(s)·D_N(w) ds| ≤ (4C/κ)·e^{−(log 2 − L(d)c₁)N}`. -/
theorem n77_m9_rem (hx : x ≠ 0) {H : ℂ → ℂ} {C κ : ℝ} (hκ : 0 < κ)
    (hH : ∀ r : ℝ, ‖H (r * n62_s_eg x δ)‖ ≤ C * Real.exp (-(κ * |r|)))
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hLc : n77_m9_L d * c₁ ≤ κ / 2) {N : ℕ} (hN : N * ‖n62_s_t x‖ ≤ c₁)
    (hα : d ≤ π * |Real.cos (arg x / 2 - δ)| - c₁) :
    ‖∫ r : ℝ, H (r * n62_s_eg x δ) *
        n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ‖ ≤
      4 * C / κ * Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) := by
  have hpi := Real.pi_pos
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have htn : ‖n62_s_t x‖ = 2 * π * ‖x‖ := n62_s_norm_t x
  have ht : n62_s_t x ≠ 0 := by
    intro h0; rw [h0, norm_zero] at htn; nlinarith
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hH 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  set L := n77_m9_L d
  set ν := Real.log 2 - L * c₁
  have hpt : ∀ r : ℝ, ‖H (r * n62_s_eg x δ) *
      n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ‖ ≤
      C * Real.exp (-(ν * N)) * Real.exp (-(κ / 2 * |r|)) := fun r ↦ by
    rw [norm_mul, norm_mul, n77_m9_norm_eg, mul_one, n77_m9_w_eq]
    have hD := n77_m9_corG hd0 hd1 ht hc₁ hN (ρ := 2 * π * ‖x‖ * r) hα
    have hq : ‖((2 * π * ‖x‖ * r : ℝ) : ℂ) * cexp ((arg x / 2 - δ : ℝ) * I)‖ /
        ‖n62_s_t x‖ = |r| := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * π * ‖x‖), htn]
      field_simp
    rw [hq] at hD
    calc ‖H (r * n62_s_eg x δ)‖ *
          ‖n43_D (n62_s_t x) (((2 * π * ‖x‖ * r : ℝ) : ℂ) *
            cexp ((arg x / 2 - δ : ℝ) * I)) N‖
        ≤ C * Real.exp (-(κ * |r|)) * Real.exp (-(ν * N) + L * c₁ * |r|) :=
          mul_le_mul (hH r) hD (norm_nonneg _) (by positivity)
      _ = C * Real.exp (-(ν * N)) * Real.exp (-(κ * |r|) + L * c₁ * |r|) := by
          rw [mul_assoc C, mul_assoc C, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ C * Real.exp (-(ν * N)) * Real.exp (-(κ / 2 * |r|)) := by
          gcongr
          nlinarith [abs_nonneg r]
  have hint := integrable_exp_neg_mul_abs (half_pos hκ)
  refine (norm_integral_le_of_norm_le (hint.const_mul (C * Real.exp (-(ν * N))))
    (Eventually.of_forall hpt)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_exp_neg_mul_abs (half_pos hκ)]
  field_simp
  ring

/-- The choice of `c₁` in the proof of v276 Theorem 307: `c₁ = min(1/25, κ/(2L), 2/(5L))`. -/
def n77_m9_c1 (d κ : ℝ) : ℝ := min (1 / 25) (min (κ / (2 * n77_m9_L d)) (2 / (5 * n77_m9_L d)))

lemma n77_m9_c1_props {d κ : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) (hκ : 0 < κ) :
    0 < n77_m9_c1 d κ ∧ n77_m9_c1 d κ ≤ 1 / 25 ∧ n77_m9_L d * n77_m9_c1 d κ ≤ κ / 2 ∧
      1 / 5 ≤ Real.log 2 - n77_m9_L d * n77_m9_c1 d κ ∧
      Real.log 2 - n77_m9_L d * n77_m9_c1 d κ ≤ 1 := by
  have hL := n77_m9_L_pos hd0 hd1
  have h1 : n77_m9_c1 d κ ≤ κ / (2 * n77_m9_L d) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h2 : n77_m9_c1 d κ ≤ 2 / (5 * n77_m9_L d) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hpos : 0 < n77_m9_c1 d κ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  refine ⟨hpos, min_le_left _ _, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left h1 hL.le
    rwa [show n77_m9_L d * (κ / (2 * n77_m9_L d)) = κ / 2 by field_simp] at this
  · have := mul_le_mul_of_nonneg_left h2 hL.le
    rw [show n77_m9_L d * (2 / (5 * n77_m9_L d)) = 2 / 5 by field_simp] at this
    linarith
  · nlinarith [mul_pos hL hpos]

/-- **The unified estimate of the proof of v276 Theorem 307**: let `|z| = 1`, `0 < d ≤ 1`,
`κ > 0`, `c₁ = n77_m9_c1 d κ`, `N = ⌊c₁/|t|⌋`, `0 < |t| ≤ c₁/4`, `d ≤ π|cos α| − c₁`. If
`F = Σ_{n<N}(−z^{−n−1})τₙ(t) + ζ·∫_Γ H·D_N` with `|ζ| ≤ E` and `|H| ≤ C_U·e^{−κ|s|}` on `Γ_γ`,
then `|F − Σ_{k<K} c_k(z)tᵏ| ≤ A·K!·(10|t|/c₁)ᴷ`, `A = (4EC_U/κ)·e + 8e^{0.3}`. -/
theorem n77_m9_unified (hx : x ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) {d κ C E : ℝ} (hd0 : 0 < d)
    (hd1 : d ≤ 1) (hκ : 0 < κ) (hE : 0 ≤ E) {H : ℂ → ℂ}
    (hH : ∀ r : ℝ, ‖H (r * n62_s_eg x δ)‖ ≤ C * Real.exp (-(κ * |r|)))
    (ht1 : ‖n62_s_t x‖ ≤ n77_m9_c1 d κ / 4)
    (hα : d ≤ π * |Real.cos (arg x / 2 - δ)| - n77_m9_c1 d κ) {F ζ : ℂ} (hζ : ‖ζ‖ ≤ E)
    (hF : F = ∑ n ∈ Finset.range ⌊n77_m9_c1 d κ / ‖n62_s_t x‖⌋₊,
        -(z⁻¹) ^ (n + 1) * n43_tau n (n62_s_t x) +
      ζ * ∫ r : ℝ, H (r * n62_s_eg x δ) * n43_D (n62_s_t x)
        (I * n62_s_t x * (r * n62_s_eg x δ)) ⌊n77_m9_c1 d κ / ‖n62_s_t x‖⌋₊ * n62_s_eg x δ)
    (K : ℕ) :
    ‖F - ∑ k ∈ Finset.range K, n77_m9_c k z * n62_s_t x ^ k‖ ≤
      ((E * (4 * C / κ)) * Real.exp 1 + 16 * (Real.exp (3 / 10) / 2)) * K ! *
        (10 / n77_m9_c1 d κ * ‖n62_s_t x‖) ^ K := by
  obtain ⟨hc0, hc25, hLc, hν0, hν1⟩ := n77_m9_c1_props hd0 hd1 hκ
  have hpi := Real.pi_pos
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have htn : ‖n62_s_t x‖ = 2 * π * ‖x‖ := n62_s_norm_t x
  have htp : 0 < ‖n62_s_t x‖ := by rw [htn]; positivity
  have ht : n62_s_t x ≠ 0 := norm_pos_iff.1 htp
  set c₁ := n77_m9_c1 d κ
  set N := ⌊c₁ / ‖n62_s_t x‖⌋₊
  have hN : (N : ℝ) * ‖n62_s_t x‖ ≤ c₁ := by
    have := Nat.floor_le (a := c₁ / ‖n62_s_t x‖) (by positivity)
    rwa [le_div_iff₀ htp] at this
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hH 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hR := n77_m9_rem hx hκ hH hd0 hd1 hc0.le hLc hN hα
  have hF' : ‖F - ∑ n ∈ Finset.range N, -(z⁻¹) ^ (n + 1) * n43_tau n (n62_s_t x)‖ ≤
      E * (4 * C / κ) * Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) := by
    rw [hF, add_sub_cancel_left, norm_mul, mul_assoc]
    exact mul_le_mul hζ hR (norm_nonneg _) hE
  exact n77_m9_fact_w hz hc0 hc25 hν0 hν1 (by positivity) ht ht1 hF' K

end MockTheta.N77
