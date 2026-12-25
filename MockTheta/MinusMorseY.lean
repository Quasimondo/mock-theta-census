module

public import MockTheta.MinusMorseYTree
import Mathlib.Tactic

/-!
# v212: the Morse map on `|𝗌| ≤ 0.70` and the saddle data with `d = 0.6`

The bound `Re(2Q(h)/f″(û₀)) ≥ 0.77` on `|h| ≤ 0.86` comes from the certified
`Re(f″(û₀ + y)/f″(û₀)) ≥ m_j` on `|y| ≤ 0.86·j/40` (`MinusMorseYCert.lean`) and
`2Q(h)/f″(û₀) = 2∫₀¹(1 − s)f″(û₀ + sh)/f″(û₀)ds`, split into the forty pieces
`[(j − 1)/40, j/40]`. With `|Q′| ≤ 0.75` on `|h| ≤ 0.86` the map `h ↦ 𝗌φ(h)` of
`MinusMorseX.lean` contracts `|h| ≤ 0.86` for `|𝗌| ≤ 0.70`. On the real axis
`Re f″(û₀ + x) = 3/4`, so `Re 𝗌(x)² = 3x²/4` exactly: with `d = 0.6` this gives
`Re (𝗌^±)² = 0.27` and the gain `κ_L = min(11d²/32, 1/4, 0.27/2) = 0.12375` of the Laplace lemma.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.V211

/-! ### `Re(2Q(h)/f″(û₀)) ≥ 0.77` on `|h| ≤ 0.86` -/

lemma ratio_seg {h : ℂ} (hh : ‖h‖ ≤ 0.86) {k : ℕ} (hk : k < 40) {s : ℝ}
    (hs : s ∈ Icc ((k : ℝ) / 40) ((k + 1 : ℕ) / 40)) :
    (Ball.MY.mt (k + 1) : ℝ) / 1000 ≤ (F2 ((s : ℂ) * h) / F2 0).re := by
  have hs0 : 0 ≤ s := le_trans (by positivity) hs.1
  have hk' : ((k + 1 : ℕ) : ℝ) ≤ 40 := by exact_mod_cast hk
  have hn : ‖(s : ℂ) * h‖ ≤ 43 * ((k + 1 : ℕ) : ℝ) / 2000 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
    calc s * ‖h‖ ≤ ((k + 1 : ℕ) : ℝ) / 40 * 0.86 :=
          mul_le_mul hs.2 hh (norm_nonneg _) (by positivity)
      _ = 43 * ((k + 1 : ℕ) : ℝ) / 2000 := by ring
  exact Ball.MY.concl (hn.trans (by linarith)) (k + 1) (by omega) (by omega) hn

/-- `∫_a^b (1 − s)c ds`. -/
lemma integral_one_sub_mul (a b c : ℝ) :
    ∫ s in a..b, (1 - s) * c = c * ((b - a) - (b ^ 2 - a ^ 2) / 2) := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub (f := fun _ ↦ (1 : ℝ))
    (g := fun x ↦ x) intervalIntegrable_const (continuous_id.intervalIntegrable a b), integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- `Σ_j m_j(79 − 2j) = 1232016` (`j = 0, …, 39`, thresholds `mt (j + 1)`). -/
lemma mt_sum : ∑ k ∈ Finset.range 40, Ball.MY.mt (k + 1) * (79 - 2 * (k : ℤ)) = 1232016 := by
  decide +kernel

lemma wQ_re_key {h : ℂ} (hh : ‖h‖ ≤ 0.86) (h0 : h ≠ 0) : 0.77 ≤ (wQ h).re := by
  have hh1 : ‖h‖ < 1 := by linarith
  set g : ℝ → ℝ := fun s ↦ (1 - s) * (F2 ((s : ℂ) * h) / F2 0).re
  have hcF : ContinuousOn (fun s : ℝ ↦ F2 ((s : ℂ) * h) / F2 0) [[(0 : ℝ), 1]] :=
    (continuousOn_F2_seg hh1).div_const _
  have hcg : ContinuousOn g [[(0 : ℝ), 1]] :=
    (continuousOn_const.sub continuousOn_id).mul (Complex.continuous_re.comp_continuousOn hcF)
  have hint : ∀ a b : ℝ, a ∈ [[(0 : ℝ), 1]] → b ∈ [[(0 : ℝ), 1]] →
      IntervalIntegrable g volume a b := fun a b ha hb ↦
    (hcg.mono (uIcc_subset_uIcc ha hb)).intervalIntegrable
  have e1 : (wQ h).re = 2 * ∫ s in (0 : ℝ)..1, g s := by
    have hi : IntervalIntegrable (fun s : ℝ ↦ (((1 - s : ℝ)) : ℂ) * (F2 ((s : ℂ) * h) / F2 0))
        volume 0 1 :=
      ((by fun_prop : Continuous fun s : ℝ ↦ (((1 - s : ℝ)) : ℂ)).continuousOn.mul
        hcF).intervalIntegrable
    have e : wQ h = 2 * ∫ s in (0 : ℝ)..1, (((1 - s : ℝ)) : ℂ) * (F2 ((s : ℂ) * h) / F2 0) := by
      rw [wQ, Qf_int hh1 h0, mul_div_assoc, ← intervalIntegral.integral_div]
      congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      push_cast; ring
    rw [e, show ∀ z : ℂ, (2 * z).re = 2 * z.re from fun z ↦ by simp]
    congr 1
    rw [← RCLike.re_to_complex, ← intervalIntegral.intervalIntegral_re hi]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [g, RCLike.re_to_complex, re_ofReal_mul]
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g)
    (a := fun k : ℕ ↦ (k : ℝ) / 40) (n := 40) fun k hk ↦ by
      have hk' : (k : ℝ) + 1 ≤ 40 := by exact_mod_cast hk
      refine hint _ _ ?_ ?_ <;> rw [uIcc_of_le zero_le_one] <;> constructor <;> push_cast <;>
        first | positivity | linarith
  simp only [Nat.cast_zero, zero_div, Nat.cast_ofNat, div_self (by norm_num : (40 : ℝ) ≠ 0)]
    at hsplit
  have hpiece : ∀ k ∈ Finset.range 40, (Ball.MY.mt (k + 1) : ℝ) / 1000 *
      ((79 - 2 * (k : ℝ)) / 3200) ≤ ∫ s in ((k : ℝ) / 40)..(((k + 1 : ℕ) : ℝ) / 40), g s := by
    intro k hk
    have hk := Finset.mem_range.1 hk
    have hk' : (k : ℝ) + 1 ≤ 40 := by exact_mod_cast hk
    have hab : (k : ℝ) / 40 ≤ ((k + 1 : ℕ) : ℝ) / 40 := by push_cast; linarith
    have e := integral_one_sub_mul ((k : ℝ) / 40) (((k + 1 : ℕ) : ℝ) / 40)
      ((Ball.MY.mt (k + 1) : ℝ) / 1000)
    have e2 : (Ball.MY.mt (k + 1) : ℝ) / 1000 * ((79 - 2 * (k : ℝ)) / 3200) =
        (Ball.MY.mt (k + 1) : ℝ) / 1000 * ((((k + 1 : ℕ) : ℝ) / 40 - (k : ℝ) / 40) -
          ((((k + 1 : ℕ) : ℝ) / 40) ^ 2 - ((k : ℝ) / 40) ^ 2) / 2) := by push_cast; ring
    rw [e2, ← e]
    refine intervalIntegral.integral_mono_on hab
      ((by fun_prop : Continuous fun s : ℝ ↦
        (1 - s) * ((Ball.MY.mt (k + 1) : ℝ) / 1000)).intervalIntegrable _ _)
      (hint _ _ ?_ ?_) fun s hs ↦ ?_
    · rw [uIcc_of_le zero_le_one]; constructor <;> first | positivity | linarith
    · rw [uIcc_of_le zero_le_one]; constructor <;> push_cast <;> first | positivity | linarith
    · have h1s : 0 ≤ 1 - s := by
        have := hs.2; push_cast at this; linarith
      exact mul_le_mul_of_nonneg_left (ratio_seg hh hk hs) h1s
  have hsum := Finset.sum_le_sum hpiece
  rw [hsplit] at hsum
  have hval : ∑ k ∈ Finset.range 40, (Ball.MY.mt (k + 1) : ℝ) / 1000 *
      ((79 - 2 * (k : ℝ)) / 3200) = 1232016 / 3200000 := by
    have := congrArg (fun n : ℤ ↦ (n : ℝ)) mt_sum
    push_cast at this
    rw [show ∑ k ∈ Finset.range 40, (Ball.MY.mt (k + 1) : ℝ) / 1000 * ((79 - 2 * (k : ℝ)) / 3200) =
      (∑ k ∈ Finset.range 40, (Ball.MY.mt (k + 1) : ℝ) * (79 - 2 * (k : ℝ))) / 3200000 by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
    rw [this]
  rw [e1]
  linarith

lemma wQ_reY {h : ℂ} (hh : ‖h‖ ≤ 0.86) : 0.77 ≤ (wQ h).re := by
  rcases eq_or_ne h 0 with rfl | h0
  · have hc : ContinuousAt (fun x ↦ -(wQ x).re) 0 :=
      (Complex.continuous_re.continuousAt.comp
        ((continuousAt_const.mul continuousAt_Qf).div_const (F2 0))).neg
    have := bound_at_zero (g := fun x ↦ -(wQ x).re) (c := -0.77) hc
      (fun x hx hx7 ↦ by have := wQ_re_key (by linarith) hx; linarith)
    linarith
  · exact wQ_re_key hh h0

lemma wQ_normY {h : ℂ} (hh : ‖h‖ ≤ 0.86) : 0.77 ≤ ‖wQ h‖ := (wQ_reY hh).trans (re_le_norm _)

lemma wQ_slitY {h : ℂ} (hh : ‖h‖ ≤ 0.86) : wQ h ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inl (lt_of_lt_of_le (by norm_num) (wQ_reY hh)))

/-! ### `|Q′(h)| ≤ 0.75` on `|h| ≤ 0.86` -/

/-- `|f″(û₀ + y) − f″(û₀)| ≤ (|y|/2)·cosh(ρ/2)/(1 − 3|y|/π)` for `|y| ≤ ρ ≤ 0.86`. -/
lemma norm_F2_sub_leY {y : ℂ} {ρ : ℝ} (hy : ‖y‖ ≤ ρ) (hρ : ρ ≤ 0.86) :
    ‖F2 y - F2 0‖ ≤ ‖y‖ / 2 * Real.cosh (ρ / 2) / (1 - 3 * ‖y‖ / π) := by
  have hπ := Real.pi_gt_d4
  have hπ0 := Real.pi_pos
  have hy1 : ‖y‖ < 1 := by linarith
  have hy2 : ‖y / 2‖ = ‖y‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
  have hs := norm_sin_le (a := y / 2) (ρ := ρ / 2) (by rw [hy2]; linarith)
  have hs' := norm_sin_ge (a := y / 2) (by rw [hy2]; rw [le_div_iff₀ (by norm_num)]; nlinarith)
  rw [hy2] at hs hs'
  have hd : 0 < 1 - 3 * ‖y‖ / π := by
    rw [sub_pos, div_lt_one hπ0]; nlinarith [norm_nonneg y]
  have hd' : 1 / 2 - 3 * (‖y‖ / 2) / π = (1 - 3 * ‖y‖ / π) / 2 := by ring
  rw [hd'] at hs'
  have hS0 : 0 < ‖Complex.sin ((π / 6 : ℝ) + y / 2)‖ := lt_of_lt_of_le (by positivity) hs'
  rw [F2_sub hy1, norm_div, norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
  rw [div_le_div_iff₀ hS0 hd]
  have hC : 0 ≤ ‖y‖ / 2 * Real.cosh (ρ / 2) := by positivity
  calc 1 / 2 * ‖Complex.sin (y / 2)‖ * (1 - 3 * ‖y‖ / π)
      ≤ 1 / 2 * (‖y‖ / 2 * Real.cosh (ρ / 2)) * (1 - 3 * ‖y‖ / π) := by gcongr
    _ = ‖y‖ / 2 * Real.cosh (ρ / 2) * ((1 - 3 * ‖y‖ / π) / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs' hC

/-- `b = 0.8213 ≥ 3·0.86/π`. -/
def bY : ℝ := 0.8213

lemma bY_ge : 3 * 0.86 / π ≤ bY := by
  rw [div_le_iff₀ Real.pi_pos, bY]; linarith [Real.pi_gt_d4]

lemma cosh_leY : Real.cosh (0.86 / 2) ≤ 1.097 := by
  refine (Real.cosh_le_exp_half_sq _).trans ?_
  have h := Real.exp_bound' (x := (0.86 / 2) ^ 2 / 2) (by norm_num) (by norm_num) (n := 3)
    (by norm_num)
  refine h.trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The polynomial majorant of `s/(1 − bs)`. -/
def pK (s : ℝ) : ℝ := ∑ k ∈ Finset.range 20, bY ^ k * s ^ (k + 1) + bY ^ 20 / (1 - bY) * s ^ 21

lemma pK_ge {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : s / (1 - bY * s) ≤ pK s := by
  have hb0 : 0 ≤ bY := by norm_num [bY]
  have hb : bY < 1 := by norm_num [bY]
  have hxb : bY * s ≤ bY := mul_le_of_le_one_right hb0 hs.2
  have h1 : 0 < 1 - bY * s := by linarith
  have e : 1 / (1 - bY * s) = ∑ k ∈ Finset.range 20, (bY * s) ^ k +
      (bY * s) ^ 20 / (1 - bY * s) := by
    field_simp; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  have h2 : (bY * s) ^ 20 / (1 - bY * s) ≤ (bY * s) ^ 20 / (1 - bY) := by
    gcongr
  have e2 : pK s = s * (∑ k ∈ Finset.range 20, (bY * s) ^ k + (bY * s) ^ 20 / (1 - bY)) := by
    simp only [pK, Finset.sum_range_succ, Finset.sum_range_zero]; ring
  rw [e2, div_eq_mul_one_div, e]
  exact mul_le_mul_of_nonneg_left (by linarith) hs.1

lemma continuous_pK : Continuous pK := by unfold pK; fun_prop

lemma integral_pK : ∫ s in (0 : ℝ)..1, pK s ≤ 1.3405 := by
  have e : ∫ s in (0 : ℝ)..1, pK s = ∑ k ∈ Finset.range 20, bY ^ k * (1 / (k + 2)) +
      bY ^ 20 / (1 - bY) * (1 / 22) := by
    unfold pK
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_finsetSum
      (fun k _ ↦ by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_pow]
      push_cast; ring
    · rw [integral_pow]; norm_num
  rw [e]
  norm_num [Finset.sum_range_succ, bY]

/-- `|Q′(h)| ≤ 0.75` for `|h| ≤ 0.86`. -/
lemma norm_deriv_Qf_leY {h : ℂ} (hh : ‖h‖ ≤ 0.86) : ‖deriv Qf h‖ ≤ 0.75 := by
  have key : ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 0.86 → ‖deriv Qf x‖ ≤ 0.75 := by
    intro x hx0 hx
    have hx1 : ‖x‖ < 1 := by linarith
    have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hi1 := intervalIntegrable_F2 hx1 (g := fun s ↦ 2 * (s : ℂ) - 1) (by fun_prop)
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ (2 * (s : ℂ) - 1) * F2 0) volume 0 1 :=
      (by fun_prop : Continuous fun s : ℝ ↦ (2 * (s : ℂ) - 1) * F2 0).intervalIntegrable _ _
    have e : deriv Qf x =
        1 / x * ∫ s in (0 : ℝ)..1, (2 * (s : ℂ) - 1) * (F2 ((s : ℂ) * x) - F2 0) := by
      have ef : (fun s : ℝ ↦ (2 * (s : ℂ) - 1) * (F2 ((s : ℂ) * x) - F2 0)) =
          fun s : ℝ ↦ (2 * (s : ℂ) - 1) * F2 ((s : ℂ) * x) - (2 * (s : ℂ) - 1) * F2 0 := by
        funext s; ring
      rw [deriv_Qf hx1 hx0, ef, intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_mul_const, integral_two_mul_sub, zero_mul, sub_zero]
    have hb : ‖∫ s in (0 : ℝ)..1, (2 * (s : ℂ) - 1) * (F2 ((s : ℂ) * x) - F2 0)‖ ≤
        ∫ s in (0 : ℝ)..1, ‖x‖ * (1.097 / 2) * pK s := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
        ((continuous_pK.const_smul (‖x‖ * (1.097 / 2))).intervalIntegrable _ _)
      refine Eventually.of_forall fun s hs ↦ ?_
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      have h2s : ‖(2 * (s : ℂ) - 1)‖ ≤ 1 := by
        rw [show (2 * (s : ℂ) - 1) = ((2 * s - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hs.1, hs.2]
      have hsh : ‖(s : ℂ) * x‖ = s * ‖x‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs'.1]
      have hy : ‖(s : ℂ) * x‖ ≤ 0.86 := by rw [hsh]; nlinarith [hs.2, norm_nonneg x]
      have h1 := norm_F2_sub_leY (ρ := 0.86) hy le_rfl
      have hbb := bY_ge
      have hb1 : bY < 1 := by norm_num [bY]
      have hd1 : 3 * ‖(s : ℂ) * x‖ / π ≤ bY * s := by
        rw [hsh]
        calc 3 * (s * ‖x‖) / π ≤ 3 * (s * 0.86) / π := by
              gcongr; exact hs'.1
          _ = 3 * 0.86 / π * s := by ring
          _ ≤ bY * s := mul_le_mul_of_nonneg_right hbb hs'.1
      have hd2 : 0 < 1 - bY * s := by
        have : bY * s ≤ bY := mul_le_of_le_one_right (by norm_num [bY]) hs'.2
        linarith
      have hsx : 0 ≤ s * ‖x‖ := mul_nonneg hs'.1 (norm_nonneg x)
      have hn : ‖(s : ℂ) * x‖ / 2 * Real.cosh (0.86 / 2) ≤ s * ‖x‖ / 2 * 1.097 := by
        rw [hsh]; exact mul_le_mul le_rfl cosh_leY (Real.cosh_pos _).le (by linarith)
      have hF : ‖F2 ((s : ℂ) * x) - F2 0‖ ≤ s * ‖x‖ / 2 * 1.097 / (1 - bY * s) :=
        h1.trans (div_le_div₀ (by linarith) hn hd2 (by linarith))
      have hP := pK_ge hs'
      rw [norm_mul]
      calc ‖(2 * (s : ℂ) - 1)‖ * ‖F2 ((s : ℂ) * x) - F2 0‖
          ≤ 1 * (s * ‖x‖ / 2 * 1.097 / (1 - bY * s)) :=
            mul_le_mul h2s hF (norm_nonneg _) zero_le_one
        _ = ‖x‖ * (1.097 / 2) * (s / (1 - bY * s)) := by ring
        _ ≤ ‖x‖ * (1.097 / 2) * pK s := by gcongr
    rw [intervalIntegral.integral_const_mul] at hb
    rw [e, norm_mul, norm_div, norm_one]
    have hJ := integral_pK
    calc 1 / ‖x‖ * ‖∫ s in (0 : ℝ)..1, (2 * (s : ℂ) - 1) * (F2 ((s : ℂ) * x) - F2 0)‖
        ≤ 1 / ‖x‖ * (‖x‖ * (1.097 / 2) * 1.3405) := by
          gcongr; exact hb.trans (by gcongr)
      _ = 1.097 / 2 * 1.3405 := by field_simp
      _ ≤ 0.75 := by norm_num
  rcases eq_or_ne h 0 with rfl | h0
  · exact bound_at_zero (g := fun x ↦ ‖deriv Qf x‖) continuousAt_deriv_Qf.norm
      fun x hx hx7 ↦ key x hx (by linarith)
  · exact key h h0 hh

/-! ### The fixed point on `|h| ≤ 0.86`, `|𝗌| ≤ 0.70` -/

lemma norm_phiM_leY {h : ℂ} (hh : ‖h‖ ≤ 0.86) : ‖phiM h‖ ≤ (√(√3 / 2 * 0.77))⁻¹ := by
  rw [phiM, norm_mul, norm_inv, norm_cpow_neg_half, norm_cc, ← mul_inv,
    ← Real.sqrt_mul (by positivity)]
  gcongr
  exact wQ_normY hh

lemma hasDerivAt_phiMY {h : ℂ} (hh : ‖h‖ ≤ 0.86) :
    HasDerivAt phiM (cc⁻¹ * (-(1 / 2 : ℂ) * wQ h ^ (-(1 / 2 : ℂ) - 1) *
      (2 * deriv Qf h / F2 0))) h := by
  have hd := (differentiableOn_Qf.differentiableAt (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.2 (by linarith : ‖h‖ < 1)))).hasDerivAt
  exact (((hd.const_mul 2).div_const _).cpow_const (wQ_slitY hh)).const_mul _

/-- The Lipschitz constant of `φ` on `|h| ≤ 0.86`. -/
def LMY : ℝ := 0.75 / (√3 / 2) * (√(√3 / 2) * (0.77 * √0.77))⁻¹

lemma norm_deriv_phiM_leY {h : ℂ} (hh : ‖h‖ ≤ 0.86) :
    ‖cc⁻¹ * (-(1 / 2 : ℂ) * wQ h ^ (-(1 / 2 : ℂ) - 1) * (2 * deriv Qf h / F2 0))‖ ≤ LMY := by
  have hw0 : wQ h ≠ 0 := slitPlane_ne_zero (wQ_slitY hh)
  have hwn := wQ_normY hh
  simp only [norm_mul, norm_inv, norm_neg, norm_div, norm_one, Complex.norm_ofNat, norm_F2_zero,
    norm_cc, norm_cpow_neg_three_half hw0]
  have hQ := norm_deriv_Qf_leY hh
  have h3 : (‖wQ h‖ * √‖wQ h‖)⁻¹ ≤ (0.77 * √0.77)⁻¹ := by
    gcongr
  rw [LMY]
  calc (√(√3 / 2))⁻¹ * (1 / 2 * (‖wQ h‖ * √‖wQ h‖)⁻¹ * (2 * ‖deriv Qf h‖ / (√3 / 2)))
      = ‖deriv Qf h‖ / (√3 / 2) * ((√(√3 / 2))⁻¹ * (‖wQ h‖ * √‖wQ h‖)⁻¹) := by ring
    _ ≤ 0.75 / (√3 / 2) * ((√(√3 / 2))⁻¹ * (0.77 * √0.77)⁻¹) := by gcongr
    _ = 0.75 / (√3 / 2) * (√(√3 / 2) * (0.77 * √0.77))⁻¹ := by simp only [mul_inv]

lemma phiM_lipY {x y : ℂ} (hx : x ∈ closedBall (0 : ℂ) 0.86)
    (hy : y ∈ closedBall (0 : ℂ) 0.86) : ‖phiM x - phiM y‖ ≤ LMY * ‖x - y‖ :=
  (convex_closedBall (0 : ℂ) 0.86).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := phiM) (fun _ hz ↦ (hasDerivAt_phiMY (mem_closedBall_zero_iff.1 hz)).hasDerivWithinAt)
    (fun _ hz ↦ norm_deriv_phiM_leY (mem_closedBall_zero_iff.1 hz)) hy hx

lemma LMY_le : LMY ≤ 1.378 := by
  have hs := sqrt3_bounds
  have h1 : 0.9306 ≤ √(√3 / 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h2 : 0.8774 ≤ √(0.77 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  unfold LMY
  generalize √(√3 / 2) = a at h1 ⊢
  generalize √(0.77 : ℝ) = b at h2 ⊢
  generalize √3 = t at hs ⊢
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have ht : 0 < t := by linarith
  rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]
  have hq : 0.9306 * (0.77 * 0.8774) ≤ a * (0.77 * b) := by gcongr
  nlinarith

lemma fpDataY : FPData phiM 0.86 0.70 LMY 0.97 where
  hr := by norm_num
  hR := by norm_num
  hk0 := by norm_num
  hk1 := by norm_num
  hL0 := (norm_nonneg _).trans (norm_deriv_phiM_leY (h := 0) (by norm_num))
  diff x hx := (hasDerivAt_phiMY (mem_closedBall_zero_iff.1 hx)).differentiableAt
  bound x hx := by
    have h1 := norm_phiM_leY (mem_closedBall_zero_iff.1 hx)
    have hs := sqrt3_bounds
    have h2 : 0.8166 ≤ √(√3 / 2 * 0.77) := Real.le_sqrt_of_sq_le (by nlinarith)
    have h3 : (√(√3 / 2 * 0.77))⁻¹ ≤ 0.8166⁻¹ := by gcongr
    nlinarith [norm_nonneg (phiM x)]
  lip x hx y hy := phiM_lipY hx hy
  hRL := by nlinarith [LMY_le]

/-- The Morse identity: `Φ̂(û₀ + h(𝗌)) = A₁ − 𝗌²/2` on `|𝗌| ≤ 0.70`. -/
lemma phiW_fpLY {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 0.70) :
    PhiW (w0 + FPData.fpL phiM z) = A1 - z ^ 2 / 2 := by
  have hm := fpDataY.fpL_mem hz
  have hfix := fpDataY.fixed hz
  generalize FPData.fpL phiM z = h at hm hfix ⊢
  have hh : ‖h‖ ≤ 0.86 := mem_closedBall_zero_iff.1 hm
  have hw0 : wQ h ≠ 0 := slitPlane_ne_zero (wQ_slitY hh)
  have hsq := cpow_half_sq (wQ h)
  rw [phiM, cpow_neg] at hfix
  generalize wQ h ^ (1 / 2 : ℂ) = u at hsq hfix
  have hu : u ≠ 0 := by rintro rfl; apply hw0; rw [← hsq]; ring
  have hc0 : F2 0 ≠ 0 := by rw [← cc_sq]; exact pow_ne_zero 2 cc_ne
  have hP : PhiW (w0 + h) = A1 - psiF h := by
    rw [psiF, PsiA_eq]; ring
  have hQ : Qf h = wQ h * F2 0 / 2 := by rw [wQ]; field_simp
  have key : h ^ 2 * wQ h = z ^ 2 / F2 0 := by
    rw [← hsq, ← hfix, ← cc_sq]; field_simp
  rw [hP, psiF_eq, hQ, show h ^ 2 * (wQ h * F2 0 / 2) = h ^ 2 * wQ h * F2 0 / 2 by ring, key]
  field_simp

lemma fpL_spXY {x : ℝ} (hx : |x| ≤ 0.6) : FPData.fpL phiM (spX x) = x := by
  have hx7 : |x| ≤ 0.7 := by linarith
  have hz : spX x ∈ closedBall (0 : ℂ) 0.70 := by
    rw [mem_closedBall_zero_iff]; have := norm_spX hx7; nlinarith [abs_nonneg x]
  have hm : (x : ℂ) ∈ closedBall (0 : ℂ) 0.86 := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
  exact (fpDataY.unique hz hm (spX_fixed hx7)).symm

/-! ### `Re 𝗌(x)² = 3x²/4` -/

/-- `Re f″(û₀ + x) = 3/4` on the real axis. -/
lemma F2_re_real {x : ℝ} (hx : |x| < 1) : (F2 x).re = 3 / 4 := by
  have hx' : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hu := one_sub_ne hx'
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = π / 3 + x := ⟨_, rfl⟩
  have e : cexp (I * (w0 + x)) = ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * I := by
    rw [show I * (w0 + x) = ((θ : ℝ) : ℂ) * I by rw [w0, hθ]; push_cast; ring,
      Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  rw [e] at hu
  have hn : 0 < Complex.normSq (1 - (((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * I)) :=
    Complex.normSq_pos.2 hu
  have hns : Complex.normSq (1 - (((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * I)) =
      2 * (1 - Real.cos θ) := by
    rw [Complex.normSq_apply]
    simp only [sub_re, add_re, one_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, sub_im, add_im,
      one_im, mul_im]
    linear_combination Real.sin_sq_add_cos_sq θ
  set u := 1 - (((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * I)
  have hur : u.re = 1 - Real.cos θ := by
    simp only [u, sub_re, one_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im]; ring
  have hr : (1 / (2 * u)).re = u.re / (2 * Complex.normSq u) := by
    rw [one_div, mul_inv, show (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul,
      inv_re]
    ring
  rw [F2, e, add_re, hr, hur, hns]
  rw [hns] at hn
  have h1 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have hc : 1 - Real.cos θ ≠ 0 := by linarith
  rw [h1, show (1 - Real.cos θ) / (2 * (2 * (1 - Real.cos θ))) = 1 / 4 by field_simp; ring]
  norm_num

lemma Qf_re_real {x : ℝ} (hx : |x| < 1) (h0 : x ≠ 0) : (Qf x).re = 3 / 8 := by
  have hx' : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hi := intervalIntegrable_F2 hx' (g := fun s ↦ 1 - (s : ℂ)) (by fun_prop)
  rw [Qf_int hx' (by exact_mod_cast h0), ← RCLike.re_to_complex,
    ← intervalIntegral.intervalIntegral_re hi]
  have e : ∀ s ∈ [[(0 : ℝ), 1]],
      RCLike.re ((1 - (s : ℂ)) * F2 ((s : ℂ) * x)) = (1 - s) * (3 / 4) := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    rw [RCLike.re_to_complex, show (1 - (s : ℂ)) = ((1 - s : ℝ) : ℂ) by push_cast; ring,
      re_ofReal_mul, show (s : ℂ) * x = ((s * x : ℝ) : ℂ) by push_cast; ring, F2_re_real]
    rw [abs_mul, abs_of_nonneg hs.1]
    calc s * |x| ≤ 1 * |x| := by gcongr; exact hs.2
      _ < 1 := by linarith
  rw [intervalIntegral.integral_congr e, integral_one_sub_mul]
  norm_num

lemma spX_sq_re {x : ℝ} (hx : |x| ≤ 0.7) : (spX x ^ 2).re = 3 * x ^ 2 / 4 := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [spX]
  have hx' : ‖(x : ℂ)‖ ≤ 0.7 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have e : spX x ^ 2 = ((x ^ 2 : ℝ) : ℂ) * (2 * Qf x) := by
    have hc0 : F2 0 ≠ 0 := by rw [← cc_sq]; exact pow_ne_zero 2 cc_ne
    rw [spX, mul_pow, mul_pow, cpow_half_sq, cc_sq, wQ]
    push_cast; field_simp
  rw [e, re_ofReal_mul, show ∀ z : ℂ, (2 * z).re = 2 * z.re from fun z ↦ by simp,
    Qf_re_real (by linarith) h0]
  ring

/-! ### The saddle data -/

lemma ball_sub_GdWY : closedBall w0 0.87 ⊆ GdW := by
  intro w hw
  rw [mem_closedBall, dist_eq_norm] at hw
  have hπ := Real.pi_gt_d2
  have hπ4 := Real.pi_lt_d2
  have e : w = w0 + (w - w0) := by ring
  refine ⟨e ▸ slit_of_norm (by linarith), ?_⟩
  have hw0 : ‖w0‖ = π / 3 := norm_w0
  have h1 : ‖w‖ ≤ π / 3 + 0.87 := by
    calc ‖w‖ = ‖w0 + (w - w0)‖ := by rw [← e]
      _ ≤ ‖w0‖ + ‖w - w0‖ := norm_add_le _ _
      _ ≤ π / 3 + 0.87 := by rw [hw0]; linarith
  have h2 : π / 3 - 0.87 ≤ ‖w‖ := by
    have := norm_sub_norm_le w0 (w0 - w)
    rw [sub_sub_cancel, hw0, norm_sub_rev] at this
    linarith
  rw [V210.infDist_S2pi (by linarith)]
  nlinarith

/-- **The saddle data for Theorem 224**: `R = 0.70`, `ρ₁ = 0.87`, `d = 0.6`. -/
def saddleY : SaddleData where
  uh s := w0 + FPData.fpL phiM s
  R := 0.70
  ρ1 := 0.87
  d := 0.6
  sp := spX 0.6
  sm := spX (-0.6)
  hR := by norm_num
  hR1 := by norm_num
  hρ1 := by norm_num
  hball := ball_sub_GdWY
  diff := (differentiableOn_const _).add fpDataY.differentiableOn_fpL
  maps s hs := by
    have := fpDataY.fpL_mem (ball_subset_closedBall hs)
    rw [mem_closedBall_zero_iff] at this
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
  phi s hs := phiW_fpLY (ball_subset_closedBall hs)
  hd := by norm_num
  hdρ := by norm_num
  sp_norm := (norm_spX (by norm_num [abs_of_pos])).trans_lt (by norm_num [abs_of_pos])
  sm_norm := (norm_spX (by norm_num [abs_of_neg])).trans_lt (by norm_num [abs_of_neg])
  sp_eq := by
    rw [fpL_spXY (by norm_num [abs_of_pos])]
  sm_eq := by
    rw [fpL_spXY (by norm_num [abs_of_neg])]; push_cast; ring
  sp_re := by
    obtain ⟨h1, -, -, -⟩ := spX_bounds (x := 0.6) (by norm_num [abs_of_pos])
    rw [(spX_re_im _).1]; nlinarith
  sp_im := by
    obtain ⟨-, h2, -, -⟩ := spX_bounds (x := 0.6) (by norm_num [abs_of_pos])
    rw [(spX_re_im _).2]; nlinarith
  sp_cone := by
    obtain ⟨h1, h2, h3, -⟩ := spX_bounds (x := 0.6) (by norm_num [abs_of_pos])
    rw [(spX_re_im _).1, (spX_re_im _).2]; nlinarith
  sm_re := by
    obtain ⟨h1, -, -, -⟩ := spX_bounds (x := -0.6) (by norm_num [abs_of_neg])
    rw [(spX_re_im _).1]; nlinarith
  sm_im := by
    obtain ⟨-, h2, -, -⟩ := spX_bounds (x := -0.6) (by norm_num [abs_of_neg])
    rw [(spX_re_im _).2]; nlinarith
  sm_cone := by
    obtain ⟨h1, h2, h3, -⟩ := spX_bounds (x := -0.6) (by norm_num [abs_of_neg])
    rw [(spX_re_im _).1, (spX_re_im _).2]; nlinarith

lemma saddleY_sq_re : saddleY.sp.re ^ 2 - saddleY.sp.im ^ 2 = 0.27 ∧
    saddleY.sm.re ^ 2 - saddleY.sm.im ^ 2 = 0.27 := by
  have h1 := spX_sq_re (x := 0.6) (by norm_num [abs_of_pos])
  have h2 := spX_sq_re (x := -0.6) (by norm_num [abs_of_neg])
  rw [sq, mul_re, ← sq, ← sq] at h1 h2
  change (spX 0.6).re ^ 2 - (spX 0.6).im ^ 2 = 0.27 ∧
    (spX (-0.6)).re ^ 2 - (spX (-0.6)).im ^ 2 = 0.27
  exact ⟨by rw [h1]; norm_num, by rw [h2]; norm_num⟩

end MockTheta.V211
