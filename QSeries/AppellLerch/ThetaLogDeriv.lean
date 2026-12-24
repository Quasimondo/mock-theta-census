module

public import QSeries.AppellLerch.ThetaLog
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-!
# The derivative of `L(ζ; q)`: `ζ∂_ζ L = P`

For `0 < |q| < 1`, `ζ ≠ 0`, `ζ ∉ q^ℤ`: `ζ·L′(ζ) = P(ζ)` (`hasDerivAt_thetaL`), with
`L = thetaL` (`ζ∂_ζ log j`) and `P = weierP`; so `P = (ζ∂_ζ)² log j(ζ; q)`.

The tool is `hasDerivAt_tsum_of_tail`: a series over `ℕ` whose terms are differentiable at `ζ`
and, from some index on, holomorphic and uniformly summable on a ball around `ζ`, may be
differentiated term by term at `ζ`.
-/

@[expose] public section

namespace QSeries.AppellLerch

open Filter Topology Finset Set Metric

variable {q : ℂ}

/-- Term-by-term derivative of `Σ_{k≥0} F_k` at `ζ`, given derivatives of all terms at `ζ` and a
summable uniform bound of the tail `k ≥ N` on a ball around `ζ`, where the tail is holomorphic. -/
theorem hasDerivAt_tsum_of_tail {F F' : ℕ → ℂ → ℂ} {ζ : ℂ} {r : ℝ} (hr : 0 < r) (N : ℕ)
    {u : ℕ → ℝ} (hu : Summable u) (hd0 : ∀ k, HasDerivAt (F k) (F' k ζ) ζ)
    (hdt : ∀ k, DifferentiableOn ℂ (F (k + N)) (ball ζ r))
    (hb : ∀ k w, w ∈ ball ζ r → ‖F (k + N) w‖ ≤ u k) :
    HasDerivAt (fun w ↦ ∑' k, F k w) (∑' k, F' k ζ) ζ := by
  set T : ℂ → ℂ := fun w ↦ ∑' k, F (k + N) w with hT
  have hζ : ζ ∈ ball ζ r := mem_ball_self hr
  have hTd : DifferentiableOn ℂ T (ball ζ r) :=
    Complex.differentiableOn_tsum_of_summable_norm hu hdt isOpen_ball hb
  have hTs := Complex.hasSum_deriv_of_summable_norm hu hdt isOpen_ball hb hζ
  have hTD : HasDerivAt T (deriv T ζ) ζ :=
    ((hTd ζ hζ).differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt
  have e1 : (fun k ↦ deriv (F (k + N)) ζ) = fun k ↦ F' (k + N) ζ :=
    funext fun k ↦ (hd0 (k + N)).deriv
  rw [e1] at hTs
  have hfin : HasDerivAt (fun w ↦ ∑ k ∈ range N, F k w) (∑ k ∈ range N, F' k ζ) ζ :=
    HasDerivAt.fun_sum fun k _ ↦ hd0 k
  have hsum := hfin.add hTD
  have hS' : Summable fun k ↦ F' k ζ := (summable_nat_add_iff N).mp hTs.summable
  rw [← hS'.sum_add_tsum_nat_add N, hTs.tsum_eq]
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hζ] with w hw
  have hs : Summable fun k ↦ F k w :=
    (summable_nat_add_iff N).mp (Summable.of_norm_bounded hu fun k ↦ hb k w hw)
  exact (hs.sum_add_tsum_nat_add N).symm

/-- `‖y/(1 − y)‖ ≤ 2‖y‖` for `‖y‖ ≤ ½`. -/
theorem norm_div_one_sub_le {y : ℂ} (hy : ‖y‖ ≤ 1 / 2) : ‖y / (1 - y)‖ ≤ 2 * ‖y‖ := by
  have h1 : 1 / 2 ≤ ‖1 - y‖ := by
    have := norm_sub_norm_le (1 : ℂ) y
    rw [norm_one] at this
    linarith
  have h0 : 0 < ‖1 - y‖ := by linarith
  rw [norm_div, div_le_iff₀ h0]
  nlinarith [norm_nonneg y]

/-- **`ζ∂_ζ L = P`**: `L′(ζ) = P(ζ)/ζ` for `ζ ≠ 0`, `ζ ∉ q^ℤ`. -/
theorem hasDerivAt_thetaL (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hζ : ∀ k : ℤ, ζ ≠ q ^ k) : HasDerivAt (thetaL q) (weierP q ζ / ζ) ζ := by
  have hn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
  have hr : 0 < ‖ζ‖ / 2 := by linarith
  have hqn : 0 ≤ ‖q‖ := norm_nonneg q
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (lt_min (by positivity : (0 : ℝ) < 1 / (4 * ‖ζ‖))
    (by linarith : (0 : ℝ) < ‖ζ‖ / 4)) hq
  have hN1 : ‖q‖ ^ N ≤ 1 / (4 * ‖ζ‖) := (hN.trans_le (min_le_left _ _)).le
  have hN2 : ‖q‖ ^ N ≤ ‖ζ‖ / 4 := (hN.trans_le (min_le_right _ _)).le
  have hball : ∀ w ∈ ball ζ (‖ζ‖ / 2), ‖ζ‖ / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * ‖ζ‖ := fun w hw ↦ by
    rw [mem_ball, dist_eq_norm] at hw
    have a1 := norm_sub_norm_le ζ w
    have a2 := norm_sub_norm_le w ζ
    rw [norm_sub_rev] at a1
    constructor <;> linarith
  have hpk : ∀ k : ℕ, ‖q‖ ^ k ≤ 1 := fun k ↦ pow_le_one₀ hqn hq.le
  -- the first sum
  have hf1 : ∀ k : ℕ, 1 - ζ * q ^ k ≠ 0 := fun k ↦ by
    have := one_sub_mul_zpow_ne_zero hζ k; rwa [zpow_natCast, mul_comm] at this
  have hd1 : ∀ k : ℕ, HasDerivAt (fun w ↦ w * q ^ k / (1 - w * q ^ k))
      (q ^ k / (1 - ζ * q ^ k) ^ 2) ζ := fun k ↦ by
    have h : HasDerivAt (fun w ↦ w * q ^ k / (1 - w * q ^ k)) _ ζ :=
      ((hasDerivAt_id ζ).mul_const (q ^ k)).div
        ((hasDerivAt_const ζ (1 : ℂ)).sub ((hasDerivAt_id ζ).mul_const (q ^ k))) (hf1 k)
    refine h.congr_deriv ?_
    have := hf1 k
    simp only [id]
    field_simp
    ring
  have hy1 : ∀ k : ℕ, ∀ w ∈ ball ζ (‖ζ‖ / 2), ‖w * q ^ (k + N)‖ ≤ 1 / 2 := fun k w hw ↦ by
    rw [norm_mul, norm_pow, pow_add]
    have := (hball w hw).2
    calc ‖w‖ * (‖q‖ ^ k * ‖q‖ ^ N) ≤ (2 * ‖ζ‖) * (1 * (1 / (4 * ‖ζ‖))) := by
          gcongr; exact hpk k
      _ = 1 / 2 := by field_simp; ring
  have hD1 : HasDerivAt (fun w ↦ ∑' k : ℕ, w * q ^ k / (1 - w * q ^ k))
      (∑' k : ℕ, q ^ k / (1 - ζ * q ^ k) ^ 2) ζ := by
    refine hasDerivAt_tsum_of_tail (F := fun k w ↦ w * q ^ k / (1 - w * q ^ k))
      (F' := fun k w ↦ q ^ k / (1 - w * q ^ k) ^ 2) hr N
      (u := fun k ↦ 2 * (1 / 2) * ‖q‖ ^ k) ?_ hd1 ?_ ?_
    · exact (summable_geometric_of_lt_one hqn hq).mul_left _
    · intro k w hw
      have h1 : ‖w * q ^ (k + N)‖ < 1 := (hy1 k w hw).trans_lt (by norm_num)
      have h2 : 1 - w * q ^ (k + N) ≠ 0 := fun h ↦ by
        rw [sub_eq_zero] at h; rw [← h, norm_one] at h1; exact lt_irrefl _ h1
      have : DifferentiableAt ℂ (fun w ↦ w * q ^ (k + N) / (1 - w * q ^ (k + N))) w := by
        fun_prop (disch := exact h2)
      exact this.differentiableWithinAt
    · intro k w hw
      refine (norm_div_one_sub_le (hy1 k w hw)).trans ?_
      have : ‖w * q ^ (k + N)‖ ≤ 1 / 2 * ‖q‖ ^ k := by
        rw [norm_mul, norm_pow, pow_add]
        have := (hball w hw).2
        calc ‖w‖ * (‖q‖ ^ k * ‖q‖ ^ N) ≤ (2 * ‖ζ‖) * (‖q‖ ^ k * (1 / (4 * ‖ζ‖))) := by
              gcongr
          _ = 1 / 2 * ‖q‖ ^ k := by field_simp; ring
      linarith
  -- the second sum
  have hf2 : ∀ k : ℕ, ζ - q ^ (k + 1) ≠ 0 := fun k h ↦ hζ (k + 1) (by
    rw [sub_eq_zero] at h; rw [h]; norm_cast)
  have hd2 : ∀ k : ℕ, HasDerivAt (fun w ↦ q ^ (k + 1) / w / (1 - q ^ (k + 1) / w))
      (-(q ^ (k + 1) / ζ / (1 - q ^ (k + 1) / ζ) ^ 2) / ζ) ζ := fun k ↦ by
    have h := (hasDerivAt_const ζ (q ^ (k + 1))).div ((hasDerivAt_id ζ).sub_const (q ^ (k + 1)))
      (hf2 k)
    have e : (fun w ↦ q ^ (k + 1) / w / (1 - q ^ (k + 1) / w)) =ᶠ[𝓝 ζ]
        fun w ↦ q ^ (k + 1) / (id w - q ^ (k + 1)) := by
      filter_upwards [isOpen_ne.mem_nhds hζ0] with w hw
      have hw' : w - q ^ (k + 1) ≠ 0 ∨ w - q ^ (k + 1) = 0 := em' _
      rcases hw' with h' | h'
      · simp only [id]; field_simp
      · have : 1 - q ^ (k + 1) / w = 0 := by
          rw [sub_eq_zero] at h'; rw [← h', div_self hw, sub_self]
        simp only [id, h', this, div_zero]
    refine (h.congr_of_eventuallyEq e).congr_deriv ?_
    have hf := hf2 k
    simp only [id]
    have e2 : 1 - q ^ (k + 1) / ζ = (ζ - q ^ (k + 1)) / ζ := by field_simp
    rw [e2]
    field_simp
    ring
  have hy2 : ∀ k : ℕ, ∀ w ∈ ball ζ (‖ζ‖ / 2), ‖q ^ (k + N + 1) / w‖ ≤ 1 / 2 * ‖q‖ ^ k :=
    fun k w hw ↦ by
    have h1 := (hball w hw).1
    have hw0 : 0 < ‖w‖ := by linarith
    rw [norm_div, norm_pow, div_le_iff₀ hw0, pow_add, pow_add, pow_one]
    have hq1 : ‖q‖ ≤ 1 := hq.le
    calc ‖q‖ ^ k * ‖q‖ ^ N * ‖q‖ ≤ ‖q‖ ^ k * (‖ζ‖ / 4) * 1 := by gcongr
      _ ≤ 1 / 2 * ‖q‖ ^ k * ‖w‖ := by nlinarith [pow_nonneg hqn k]
  have hD2 : HasDerivAt (fun w ↦ ∑' k : ℕ, q ^ (k + 1) / w / (1 - q ^ (k + 1) / w))
      (∑' k : ℕ, -(q ^ (k + 1) / ζ / (1 - q ^ (k + 1) / ζ) ^ 2) / ζ) ζ := by
    refine hasDerivAt_tsum_of_tail (F := fun k w ↦ q ^ (k + 1) / w / (1 - q ^ (k + 1) / w))
      (F' := fun k w ↦ -(q ^ (k + 1) / w / (1 - q ^ (k + 1) / w) ^ 2) / w) hr N
      (u := fun k ↦ 2 * (1 / 2 * ‖q‖ ^ k)) ?_ hd2 ?_ ?_
    · exact ((summable_geometric_of_lt_one hqn hq).mul_left _).mul_left _
    · intro k w hw
      have hw0 : w ≠ 0 := fun h ↦ by
        have := (hball w hw).1; rw [h, norm_zero] at this; linarith
      have h1 : ‖q ^ (k + N + 1) / w‖ < 1 :=
        (hy2 k w hw).trans_lt (by nlinarith [hpk k])
      have h2 : 1 - q ^ (k + N + 1) / w ≠ 0 := fun h ↦ by
        rw [sub_eq_zero] at h; rw [← h, norm_one] at h1; exact lt_irrefl _ h1
      have : DifferentiableAt ℂ
          (fun w ↦ q ^ (k + N + 1) / w / (1 - q ^ (k + N + 1) / w)) w := by
        fun_prop (disch := assumption)
      exact this.differentiableWithinAt
    · intro k w hw
      have h := hy2 k w hw
      have h' : ‖q ^ (k + N + 1) / w‖ ≤ 1 / 2 := h.trans (by nlinarith [hpk k])
      exact (norm_div_one_sub_le h').trans (by linarith)
  -- combine
  have e : thetaL q = fun w ↦ -(∑' k : ℕ, w * q ^ k / (1 - w * q ^ k)) +
      ∑' k : ℕ, q ^ (k + 1) / w / (1 - q ^ (k + 1) / w) := funext fun w ↦ rfl
  rw [e]
  refine (hD1.neg.add hD2).congr_deriv ?_
  rw [weierP_eq_nat hq0 hq hζ0 hζ, tsum_div_const]
  have e1 : ∑' k : ℕ, ζ * q ^ k / (1 - ζ * q ^ k) ^ 2 =
      ζ * ∑' k : ℕ, q ^ k / (1 - ζ * q ^ k) ^ 2 := by
    rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring
  have e2 : ∑' k : ℕ, -(q ^ (k + 1) / ζ / (1 - q ^ (k + 1) / ζ) ^ 2) =
      -∑' k : ℕ, q ^ (k + 1) / ζ / (1 - q ^ (k + 1) / ζ) ^ 2 := tsum_neg
  rw [e1, e2]
  field_simp
  ring

end QSeries.AppellLerch
