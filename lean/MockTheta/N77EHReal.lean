module

public import MockTheta.N77EHK
public import MockTheta.N71C2Real
public import MockTheta.N71C3Core
import Mathlib.Tactic

/-!
# v225 Lemma P286: fact (i) on the real points of `G″`

As `N71C2Real` (v218, real points of `G_i`), on the longer real segment of `G″`
(`x̂ = x + π/2 ∈ [0.03, 2.33]`): `π/6 ≤ arg f(x) < 3π/10` for `x < x₀` (`n77_e_harg_left`) and
`0 < arg f(x) < 3π/10` for `x > x₀` (`n77_e_harg_right`); both are below `θ*`. For `x̂ < 0.15`
the bound `V − Cl₂(x̂) < δ²` uses `Cl₂(x̂) ≥ Cl₂(a) ≥ a − a·log a`, `a = 0.1, 0.03`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N71 MockTheta.V189
open QSeries.Ball QSeries.Ball.CBall QSeries.Ball.RatPoly

/-- `0 < V − Cl₂(π/3 + δ) ≤ (√3/4)δ²` for `0 < δ ≤ 1.29` (as `n71_c2_right`). -/
theorem n77_e_hright {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1.29) :
    0 < V210.Vcl - Cl2 (π / 3 + δ) ∧ V210.Vcl - Cl2 (π / 3 + δ) ≤ √3 / 4 * δ ^ 2 := by
  have hp := Real.pi_gt_three
  refine ⟨?_, ?_⟩
  · have := n71_c2_Cl2_strictAntiOn ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith : π / 3 < π / 3 + δ)
    rw [V210.Vcl_eq]; linarith
  have key := n71_c2_two_step (D := δ)
    (g := fun y ↦ √3 / 4 * y ^ 2 - (V210.Vcl - Cl2 (π / 3 + 1 * y)))
    (g1 := fun y ↦ √3 / 4 * (2 * y) -
      -(-Real.log (2 * Real.sin ((π / 3 + 1 * y) / 2)) * 1))
    (g2 := fun y ↦ √3 / 4 * (2 * 1) - -(-(Real.cos ((π / 3 + 1 * y) / 2) * 1 /
        (2 * Real.sin ((π / 3 + 1 * y) / 2))) * 1)) ?_ ?_ ?_ ?_ ?_ δ ⟨h0.le, le_rfl⟩
  · rw [one_mul] at key; linarith
  · intro y hy
    exact (n71_c2_hd_sq _ y).sub ((n71_c2_hd_Cl2 (π / 3) 1 y (by linarith [hy.1])
      (by linarith [hy.2])).const_sub _)
  · intro y hy
    have := (n71_c2_hd_log (π / 3) 1 y (by linarith [hy.1]) (by linarith [hy.2]))
    exact (n71_c2_hd_lin2 _ y).sub (this.neg.mul_const 1).neg
  · simp [V210.Vcl_eq]
  · simp only [mul_zero, add_zero, mul_one, neg_neg]
    rw [show π / 3 / 2 = π / 6 by ring, Real.sin_pi_div_six]; norm_num
  · intro y hy
    set b := (π / 3 + 1 * y) / 2
    have hb0 : π / 6 ≤ b := by simp only [b]; linarith [hy.1]
    have hb1 : b ≤ π / 2 := by simp only [b]; linarith [hy.2]
    have hsb2 : 1 / 2 ≤ Real.sin b := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hb1 hb0
    have hcb : Real.cos b ≤ √3 / 2 := by
      rw [← Real.cos_pi_div_six]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hb0
    have : Real.cos b / (2 * Real.sin b) ≤ √3 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.sqrt_nonneg 3]
    have e : -(-(Real.cos b * 1 / (2 * Real.sin b)) * 1) =
        Real.cos b / (2 * Real.sin b) := by ring
    rw [e]; linarith


/-- `log 10 ≥ 2.2`. -/
lemma n77_e_hlog10 : 2.2 ≤ Real.log 10 := by
  have h2 := Real.log_two_gt_d9
  have h3 := Real.one_sub_inv_le_log_of_pos (x := 5 / 4) (by norm_num)
  have e : Real.log 10 = 3 * Real.log 2 + Real.log (5 / 4) := by
    rw [show (10 : ℝ) = 2 * 2 * 2 * (5 / 4) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  norm_num at h3
  linarith

/-- `log(100/3) ≥ 3.5`. -/
lemma n77_e_hlog33 : 3.5 ≤ Real.log (100 / 3) := by
  have h2 := Real.log_two_gt_d9
  have h3 := Real.one_sub_inv_le_log_of_pos (x := 25 / 24) (by norm_num)
  have e : Real.log (100 / 3) = 5 * Real.log 2 + Real.log (25 / 24) := by
    rw [show (100 / 3 : ℝ) = 2 * 2 * 2 * 2 * 2 * (25 / 24) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  norm_num at h3
  linarith

/-- `V − Cl₂(π/3 − δ) < δ²` for `0 < δ ≤ π/3 − 0.03`. -/
theorem n77_e_hleft_upper {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ π / 3 - 0.03) :
    V210.Vcl - Cl2 (π / 3 - δ) < δ ^ 2 := by
  have hp := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hV := V210.Vcl_le'
  rcases le_or_gt δ (π / 3 - 0.15) with h | h
  · have := n71_c2_left_upper h0 h
    nlinarith
  rcases le_or_gt δ (π / 3 - 0.1) with h' | h'
  · have hm := Cl2_monotoneOn (a := 0.1) (b := π / 3 - δ) ⟨by norm_num, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
    have hc := N69.n69_f_Cl2_ge (x := 0.1) (by norm_num) (by linarith)
    have hl : Real.log 0.1 ≤ -2.2 := by
      have := n77_e_hlog10
      rw [show (0.1 : ℝ) = 10⁻¹ by norm_num, Real.log_inv]; linarith
    nlinarith
  · have hm := Cl2_monotoneOn (a := 0.03) (b := π / 3 - δ) ⟨by norm_num, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
    have hc := N69.n69_f_Cl2_ge (x := 0.03) (by norm_num) (by linarith)
    have hl : Real.log 0.03 ≤ -3.5 := by
      have := n77_e_hlog33
      rw [show (0.03 : ℝ) = (100 / 3)⁻¹ by norm_num, Real.log_inv]; linarith
    nlinarith

/-- `tan(3π/10) ≥ 1.37`. -/
lemma n77_e_htan54 : 1.37 ≤ Real.tan (3 * π / 10) := by
  have hc := (n71_c3_cos_of_check (n := 3) (d := 10) (pl := 0) (ql := 1) (ph := 58779)
    (qh := 100000) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)).2
  have hs := (n71_c3_cos_of_check (n := 1) (d := 5) (pl := 80901) (ql := 100000) (ph := 1)
    (qh := 1) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)).1
  have e1 : Real.cos (π * ((3 : ℤ) / (10 : ℤ) : ℝ)) = Real.cos (3 * π / 10) := by
    congr 1; push_cast; ring
  have e2 : Real.cos (π * ((1 : ℤ) / (5 : ℤ) : ℝ)) = Real.sin (3 * π / 10) := by
    rw [← Real.cos_pi_div_two_sub]; congr 1; push_cast; ring
  rw [e1] at hc; rw [e2] at hs
  have hp := Real.pi_gt_three
  have hc0 : 0 < Real.cos (3 * π / 10) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc0]
  push_cast at hc hs
  nlinarith

/-- Fact (i), `x < x₀`: `π/6 ≤ arg f(x) < 3π/10` for `x̂ ≥ 0.03`. -/
theorem n77_e_harg_left {x : ℝ} (h1 : -(π / 2) + 0.03 ≤ x) (hlt : x < -(π / 6)) :
    π / 6 ≤ arg (n71_fi x) ∧ arg (n71_fi x) < 3 * π / 10 := by
  have hp := Real.pi_gt_d2
  obtain ⟨hre, him⟩ := n71_c2_fi_re_im (x := x) (by linarith) (by linarith)
  set δ := -(π / 6) - x with hδ
  have hδ0 : 0 < δ := by linarith
  have ex : x + π / 2 = π / 3 - δ := by rw [hδ]; ring
  have ex2 : (x + π / 6) ^ 2 = δ ^ 2 := by rw [hδ]; ring
  rw [ex] at him; rw [ex2] at hre
  have hre0 : 0 < (n71_fi x).re := by rw [hre]; positivity
  have hs3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √3 := by positivity
  refine ⟨?_, ?_⟩
  · rw [n71_c2_le_arg_iff hre0 (by linarith) (by linarith), Real.tan_pi_div_six,
      div_le_div_iff₀ hs0 hre0, him, hre]
    have := n71_c2_left_lower hδ0.le (by linarith)
    nlinarith
  · rw [n71_c2_arg_lt_iff hre0 (by linarith) (by linarith), div_lt_iff₀ hre0, him, hre]
    have := n77_e_hleft_upper hδ0 (by linarith)
    have := n77_e_htan54
    nlinarith [sq_nonneg δ]

/-- Fact (i), `x > x₀`: `0 < arg f(x) < 3π/10` for `x ≤ 0.76`. -/
theorem n77_e_harg_right {x : ℝ} (hgt : -(π / 6) < x) (h2 : x ≤ 0.76) :
    0 < arg (n71_fi x) ∧ arg (n71_fi x) < 3 * π / 10 := by
  have hp := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  obtain ⟨hre, him⟩ := n71_c2_fi_re_im (x := x) (by linarith) (by linarith)
  set δ := x + π / 6 with hδ
  have hδ0 : 0 < δ := by linarith
  have ex : x + π / 2 = π / 3 + δ := by rw [hδ]; ring
  rw [ex] at him
  have hre0 : 0 < (n71_fi x).re := by rw [hre]; positivity
  obtain ⟨hpos, hle⟩ := n77_e_hright hδ0 (by linarith)
  have hs3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √3 := by positivity
  have hs1 : √3 < 1.75 := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [n71_c2_lt_arg_iff hre0 (by linarith) (by linarith), Real.tan_zero]
    rw [him, hre]; positivity
  · rw [n71_c2_arg_lt_iff hre0 (by linarith) (by linarith), div_lt_iff₀ hre0, him, hre]
    have := n77_e_htan54
    nlinarith [sq_nonneg δ]

end MockTheta.N77
