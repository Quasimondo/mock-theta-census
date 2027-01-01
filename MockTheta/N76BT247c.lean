module

public import MockTheta.N76BT247a
import Mathlib.Tactic

/-!
# v236 Theorem 247: real-variable estimates for the vertical pieces

Elementary bounds used for the three vertical integrals on `Re x = ½` in the proof of
Theorem 247 of v236:
* `(1 + u)²e^{−au} ≤ (1 + 4/a)²e^{−au/2}` (`n76_poly_exp`);
* `|∫_0^b g| ≤ A/a + R|b|` for `|g(y)| ≤ Ae^{−a|y|} + R` (`n76_int_bound`);
* the pointwise bounds for the difference `F_z − F_{[m]}e^{λx}` against the kernels
  (`n76_W34_pt`) and along the segment from `½` to `½ + iy*/T` (`n76_W1_pt`);
* the two horizontal sides of the rectangle `[½, 3/2] × [−η, η]` for `e^{λx}K(x)`
  (`n76_side_bounds`).
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z10 QSeries.Analytic

/-- `(1 + u)²e^{−au} ≤ (1 + 4/a)²e^{−au/2}` for `a > 0`, `u ≥ 0`. -/
lemma n76_poly_exp {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    (1 + u) ^ 2 * Real.exp (-(a * u)) ≤ (1 + 4 / a) ^ 2 * Real.exp (-(a / 2 * u)) := by
  have h4 : 0 ≤ 4 / a := by positivity
  have h1 : 1 + u ≤ (1 + 4 / a) * Real.exp (a * u / 4) := by
    have he := Real.add_one_le_exp (a * u / 4)
    have hm : (4 / a) * (a * u / 4) = u := by field_simp
    have hau : 0 ≤ a * u / 4 := by positivity
    calc 1 + u ≤ (1 + 4 / a) * (a * u / 4 + 1) := by nlinarith [mul_nonneg h4 hau]
      _ ≤ _ := by gcongr
  have h2 : (1 + u) ^ 2 ≤ (1 + 4 / a) ^ 2 * Real.exp (a * u / 2) := by
    have : Real.exp (a * u / 2) = Real.exp (a * u / 4) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) h1 2
  calc (1 + u) ^ 2 * Real.exp (-(a * u)) ≤
        (1 + 4 / a) ^ 2 * Real.exp (a * u / 2) * Real.exp (-(a * u)) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- `|∫_0^b g| ≤ A/a + R|b|` for `|g(y)| ≤ Ae^{−a|y|} + R` on `Ι 0 b`. -/
lemma n76_int_bound {a b A R : ℝ} (ha : 0 < a) (hA : 0 ≤ A) {g : ℝ → ℂ}
    (hg : ∀ y ∈ Ι 0 b, ‖g y‖ ≤ A * Real.exp (-(a * |y|)) + R) :
    ‖∫ y in (0 : ℝ)..b, g y‖ ≤ A / a + R * |b| := by
  have hint := z10_integral_exp_neg_le ha
  rcases le_total 0 b with hb | hb
  · refine (intervalIntegral.norm_integral_le_of_norm_le
      (g := fun y ↦ A * Real.exp (-(a * y)) + R)
      hb (Eventually.of_forall fun y hy ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
      ).trans ?_
    · have := hg y (by rw [uIoc_of_le hb]; exact hy)
      rwa [abs_of_pos hy.1] at this
    · rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, abs_of_nonneg hb, sub_zero]
      have h1 := mul_le_mul_of_nonneg_left (hint b) hA
      have e : A * (1 / a) = A / a := by ring
      linarith [mul_comm b R]
  · rw [intervalIntegral.integral_symm, norm_neg]
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (g := fun y ↦ A * Real.exp (-(a * -y)) + R)
      hb (Eventually.of_forall fun y hy ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
      ).trans ?_
    · have := hg y (by rw [uIoc_of_ge hb]; exact hy)
      rwa [abs_of_nonpos hy.2] at this
    · rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_neg (fun y ↦ Real.exp (-(a * y))), neg_zero,
        intervalIntegral.integral_const, smul_eq_mul, abs_of_nonpos hb, zero_sub]
      have h1 := mul_le_mul_of_nonneg_left (hint (-b)) hA
      have e : A * (1 / a) = A / a := by ring
      linarith [mul_comm b R]

/-- The pointwise bound against the kernels (`|Ty| ≤ 1/10`, kernel `≤ e^{−2π|y|}`). -/
lemma n76_W34_pt {T δ Cp K F α y : ℝ} {g : ℂ} (hT : 0 < T) (hT1 : T ≤ 1) (hδ : 0 < δ)
    (hK : 0 ≤ K) (hF : 0 ≤ F) (hα : |α| ≤ 1 / 2) (hy : |T * y| ≤ 1 / 10)
    (hnear : |T * y| ≤ δ → ‖g‖ ≤ Cp * T * (1 + |y|) ^ 2 *
      Real.exp (1 / 2 + 3 * T * y ^ 2 / 4 - 2 * π * α * y))
    (hfar : ‖g‖ ≤ K * Real.exp (1 / 2 + (3 * (T * y) ^ 2 / 4 - 2 * π * α * (T * y)) / T) +
      2 * F * Real.exp (-(2 * π * α * y))) :
    ‖g‖ * Real.exp (-(2 * π * |y|)) ≤
      (|Cp| * Real.exp (1 / 2) + (K + 2 * F) * Real.exp (1 / 2) / δ ^ 2) *
        T * (1 + |y|) ^ 2 * Real.exp (-|y|) := by
  have hπ := Real.pi_gt_d2
  have hu := abs_nonneg y
  have hTy : |T * y| = T * |y| := by rw [abs_mul, abs_of_pos hT]
  rw [hTy] at hy
  have hq : 3 * T * y ^ 2 / 4 ≤ 3 * |y| / 40 := by
    have : T * y ^ 2 = (T * |y|) * |y| := by rw [← sq_abs]; ring
    nlinarith
  have hal := z10_alpha_le hα y
  have hy1 : (1 : ℝ) ≤ (1 + |y|) ^ 2 := one_le_pow₀ (by linarith)
  set A1 := |Cp| * Real.exp (1 / 2)
  set A2 := (K + 2 * F) * Real.exp (1 / 2) / δ ^ 2
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  have hP : 0 ≤ T * (1 + |y|) ^ 2 * Real.exp (-|y|) := by positivity
  by_cases hd : T * |y| ≤ δ
  · have h := hnear (by rw [hTy]; exact hd)
    have hexp : Real.exp (1 / 2 + 3 * T * y ^ 2 / 4 - 2 * π * α * y) *
        Real.exp (-(2 * π * |y|)) ≤ Real.exp (1 / 2) * Real.exp (-|y|) := by
      rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2
      nlinarith [mul_nonneg (sub_nonneg.2 hπ.le) hu]
    calc ‖g‖ * Real.exp (-(2 * π * |y|)) ≤ (Cp * T * (1 + |y|) ^ 2 *
          Real.exp (1 / 2 + 3 * T * y ^ 2 / 4 - 2 * π * α * y)) *
            Real.exp (-(2 * π * |y|)) := by gcongr
      _ = Cp * (T * (1 + |y|) ^ 2) * (Real.exp (1 / 2 + 3 * T * y ^ 2 / 4 - 2 * π * α * y) *
            Real.exp (-(2 * π * |y|))) := by ring
      _ ≤ |Cp| * (T * (1 + |y|) ^ 2) * (Real.exp (1 / 2) * Real.exp (-|y|)) := by
          gcongr
          exact le_abs_self Cp
      _ = A1 * (T * (1 + |y|) ^ 2 * Real.exp (-|y|)) := by simp only [A1]; ring
      _ ≤ (A1 + A2) * (T * (1 + |y|) ^ 2 * Real.exp (-|y|)) := by
          gcongr; linarith
      _ = _ := by ring
  · replace hd := not_le.1 hd
    have hX : (3 * (T * y) ^ 2 / 4 - 2 * π * α * (T * y)) / T =
        3 * T * y ^ 2 / 4 - 2 * π * α * y := by field_simp
    rw [hX] at hfar
    have h2 : ‖g‖ ≤ (K + 2 * F) * Real.exp (1 / 2 + (π + 3 / 40) * |y|) := by
      refine hfar.trans ?_
      have e1 : Real.exp (1 / 2 + (3 * T * y ^ 2 / 4 - 2 * π * α * y)) ≤
          Real.exp (1 / 2 + (π + 3 / 40) * |y|) := by gcongr; nlinarith
      have e2 : Real.exp (-(2 * π * α * y)) ≤ Real.exp (1 / 2 + (π + 3 / 40) * |y|) := by
        gcongr; nlinarith
      calc K * Real.exp (1 / 2 + (3 * T * y ^ 2 / 4 - 2 * π * α * y)) +
            2 * F * Real.exp (-(2 * π * α * y)) ≤
            K * Real.exp (1 / 2 + (π + 3 / 40) * |y|) +
              2 * F * Real.exp (1 / 2 + (π + 3 / 40) * |y|) := by gcongr
        _ = _ := by ring
    have hδT : δ / T < |y| := by rw [div_lt_iff₀ hT]; linarith
    have h3 : Real.exp (1 / 2 + (π + 3 / 40) * |y|) * Real.exp (-(2 * π * |y|)) ≤
        Real.exp (1 / 2) * Real.exp (-|y|) * Real.exp (-(2 * δ / T)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have : 2 * δ / T = 2 * (δ / T) := by ring
      rw [this]; nlinarith [mul_nonneg (sub_nonneg.2 hπ.le) hu]
    have h4 : Real.exp (-(2 * δ / T)) ≤ T / δ ^ 2 := by
      calc Real.exp (-(2 * δ / T)) ≤ 4 / (2 * δ / T) ^ 2 := z10_exp_neg_le_sq (by positivity)
        _ = T * T / δ ^ 2 := by field_simp; ring
        _ ≤ T / δ ^ 2 := by gcongr; nlinarith
    have hKF : 0 ≤ K + 2 * F := by positivity
    calc ‖g‖ * Real.exp (-(2 * π * |y|)) ≤ (K + 2 * F) *
          Real.exp (1 / 2 + (π + 3 / 40) * |y|) * Real.exp (-(2 * π * |y|)) := by gcongr
      _ = (K + 2 * F) * (Real.exp (1 / 2 + (π + 3 / 40) * |y|) *
          Real.exp (-(2 * π * |y|))) := by ring
      _ ≤ (K + 2 * F) * (Real.exp (1 / 2) * Real.exp (-|y|) * (T / δ ^ 2)) := by
          gcongr (K + 2 * F) * ?_
          exact h3.trans (by gcongr)
      _ = A2 * (T * Real.exp (-|y|)) := by simp only [A2]; ring
      _ ≤ (A1 + A2) * (T * (1 + |y|) ^ 2 * Real.exp (-|y|)) := by
          have : T * Real.exp (-|y|) ≤ T * (1 + |y|) ^ 2 * Real.exp (-|y|) := by
            have h0 : 0 ≤ T * Real.exp (-|y|) := by positivity
            nlinarith
          calc A2 * (T * Real.exp (-|y|)) ≤ A2 * (T * (1 + |y|) ^ 2 * Real.exp (-|y|)) := by
                gcongr
            _ ≤ _ := by gcongr; linarith
      _ = _ := by ring

/-- The pointwise bound along the segment from `½` to `½ + iy₀/T` (`0 ≤ αy`, `|Ty| ≤ |y₀|`),
with `0 < y_c ≤ min(δ, π|α|, |y₀|)` and `3y₀²/4 − 2παy₀ ≤ M₀ − c₀`. -/
lemma n76_W1_pt {T δ Cp K F α y y₀ yc M₀ c₀ : ℝ} {g : ℂ} (hT : 0 < T) (hK : 0 ≤ K)
    (hF : 0 ≤ F) (hα0 : α ≠ 0) (hc₀ : 0 < c₀) (hyc : 0 < yc) (hycδ : yc ≤ δ)
    (hycα : yc ≤ π * |α|) (hyc₀ : yc ≤ |y₀|) (hαy : 0 ≤ α * y) (hαy₀ : 0 < α * y₀)
    (hy : |T * y| ≤ |y₀|) (hμ : 3 * y₀ ^ 2 / 4 - 2 * π * α * y₀ ≤ M₀ - c₀)
    (hnear : |T * y| ≤ δ → ‖g‖ ≤ Cp * T * (1 + |y|) ^ 2 *
      Real.exp (1 / 2 + 3 * T * y ^ 2 / 4 - 2 * π * α * y))
    (hfar : ‖g‖ ≤ K * Real.exp (1 / 2 + (3 * (T * y) ^ 2 / 4 - 2 * π * α * (T * y)) / T) +
      2 * F * Real.exp (-(2 * π * α * y))) :
    ‖g‖ ≤ |Cp| * Real.exp (1 / 2) * (1 + 4 / (π * |α|)) ^ 2 * T *
        Real.exp (-(π * |α| / 2 * |y|)) +
      (K * Real.exp (1 / 2) * (4 * T ^ 2 / (5 / 4 * π * |α| * yc) ^ 2 +
        Real.exp (M₀ / T) * (4 * T ^ 2 / c₀ ^ 2)) +
        2 * F * (4 * T ^ 2 / (2 * π * |α| * yc) ^ 2)) := by
  have hπ := Real.pi_gt_d2
  set a := |α| with had
  have ha : 0 < a := abs_pos.2 hα0
  have hu := abs_nonneg y
  have hTy : |T * y| = T * |y| := by rw [abs_mul, abs_of_pos hT]
  rw [hTy] at hy
  have hαy' : α * y = a * |y| := by rw [had, ← abs_mul, abs_of_nonneg hαy]
  have hαy₀' : α * y₀ = a * |y₀| := by rw [had, ← abs_mul, abs_of_pos hαy₀]
  have hNear0 : 0 ≤ |Cp| * Real.exp (1 / 2) * (1 + 4 / (π * a)) ^ 2 * T *
      Real.exp (-(π * a / 2 * |y|)) := by positivity
  have hR0 : 0 ≤ K * Real.exp (1 / 2) * (4 * T ^ 2 / (5 / 4 * π * a * yc) ^ 2 +
      Real.exp (M₀ / T) * (4 * T ^ 2 / c₀ ^ 2)) + 2 * F * (4 * T ^ 2 / (2 * π * a * yc) ^ 2) := by
    positivity
  by_cases hd : T * |y| ≤ yc
  · have h := hnear (by rw [hTy]; linarith)
    have hq : 3 * T * y ^ 2 / 4 ≤ 3 / 4 * (π * a) * |y| := by
      have : T * y ^ 2 = (T * |y|) * |y| := by rw [← sq_abs]; ring
      nlinarith
    have hexp : Real.exp (1 / 2 + 3 * T * y ^ 2 / 4 - 2 * π * α * y) ≤
        Real.exp (1 / 2) * Real.exp (-(π * a * |y|)) := by
      rw [← Real.exp_add]; gcongr
      have : 2 * π * α * y = 2 * π * (a * |y|) := by rw [← hαy']; ring
      rw [this]; nlinarith [mul_nonneg ha.le hu]
    have hpe := n76_poly_exp (a := π * a) (u := |y|) (by positivity) hu
    have : ‖g‖ ≤ |Cp| * Real.exp (1 / 2) * (1 + 4 / (π * a)) ^ 2 * T *
        Real.exp (-(π * a / 2 * |y|)) := by
      calc ‖g‖ ≤ Cp * T * (1 + |y|) ^ 2 * Real.exp (1 / 2 + 3 * T * y ^ 2 / 4 - 2 * π * α * y) :=
            h
        _ ≤ |Cp| * T * (1 + |y|) ^ 2 * (Real.exp (1 / 2) * Real.exp (-(π * a * |y|))) := by
            gcongr; exact le_abs_self Cp
        _ = |Cp| * Real.exp (1 / 2) * T * ((1 + |y|) ^ 2 * Real.exp (-(π * a * |y|))) := by ring
        _ ≤ |Cp| * Real.exp (1 / 2) * T * ((1 + 4 / (π * a)) ^ 2 *
            Real.exp (-(π * a / 2 * |y|))) := by gcongr
        _ = _ := by ring
    linarith
  · replace hd := not_le.1 hd
    set v := T * |y| with hv
    have hX : (3 * (T * y) ^ 2 / 4 - 2 * π * α * (T * y)) / T =
        (3 * v ^ 2 / 4 - 2 * π * a * v) / T := by
      rw [hv]
      have e1 : (T * y) ^ 2 = (T * |y|) ^ 2 := by rw [← sq_abs, abs_mul, abs_of_pos hT]
      have e2 : α * (T * y) = a * (T * |y|) := by
        rw [mul_left_comm, hαy']; ring
      rw [e1, show 2 * π * α * (T * y) = 2 * π * (α * (T * y)) by ring, e2]; ring
    rw [hX] at hfar
    -- convexity of `μ(v) = 3v²/4 − 2πav`
    have hμ0 : 3 * |y₀| ^ 2 / 4 - 2 * π * a * |y₀| ≤ M₀ - c₀ := by
      rw [sq_abs, mul_assoc, ← hαy₀']; linarith
    have hμc : 3 * yc ^ 2 / 4 - 2 * π * a * yc ≤ -(5 / 4 * π * a * yc) := by
      have h' : yc * yc ≤ yc * (π * a) := mul_le_mul_of_nonneg_left hycα hyc.le
      have : yc ^ 2 = yc * yc := sq yc
      linarith
    have hmax : 3 * v ^ 2 / 4 - 2 * π * a * v ≤ -(5 / 4 * π * a * yc) ∨
        3 * v ^ 2 / 4 - 2 * π * a * v ≤ M₀ - c₀ := by
      rcases le_or_gt (3 * (v + yc) / 4) (2 * π * a) with h | h
      · left
        have : 3 * v ^ 2 / 4 - 2 * π * a * v - (3 * yc ^ 2 / 4 - 2 * π * a * yc) =
            (v - yc) * (3 * (v + yc) / 4 - 2 * π * a) := by ring
        have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hd.le) (sub_nonpos.2 h)
        linarith
      · right
        have : 3 * v ^ 2 / 4 - 2 * π * a * v - (3 * |y₀| ^ 2 / 4 - 2 * π * a * |y₀|) =
            (v - |y₀|) * (3 * (v + |y₀|) / 4 - 2 * π * a) := by ring
        have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hy)
          (by linarith : (0 : ℝ) ≤ 3 * (v + |y₀|) / 4 - 2 * π * a)
        linarith
    have hE1 : Real.exp (-(5 / 4 * π * a * yc) / T) ≤ 4 * T ^ 2 / (5 / 4 * π * a * yc) ^ 2 := by
      calc Real.exp (-(5 / 4 * π * a * yc) / T) = Real.exp (-((5 / 4 * π * a * yc) / T)) := by
            rw [neg_div]
        _ ≤ 4 / ((5 / 4 * π * a * yc) / T) ^ 2 := z10_exp_neg_le_sq (by positivity)
        _ = _ := by field_simp
    have hE2 : Real.exp ((M₀ - c₀) / T) ≤ Real.exp (M₀ / T) * (4 * T ^ 2 / c₀ ^ 2) := by
      calc Real.exp ((M₀ - c₀) / T) = Real.exp (M₀ / T) * Real.exp (-(c₀ / T)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (M₀ / T) * (4 / (c₀ / T) ^ 2) := by
            gcongr; exact z10_exp_neg_le_sq (by positivity)
        _ = _ := by field_simp
    have hf1 : Real.exp (1 / 2 + (3 * v ^ 2 / 4 - 2 * π * a * v) / T) ≤
        Real.exp (1 / 2) * (4 * T ^ 2 / (5 / 4 * π * a * yc) ^ 2 +
          Real.exp (M₀ / T) * (4 * T ^ 2 / c₀ ^ 2)) := by
      rw [Real.exp_add]
      gcongr
      rcases hmax with h | h
      · have h1 := Real.exp_le_exp.2 (div_le_div_of_nonneg_right h hT.le)
        have : 0 ≤ Real.exp (M₀ / T) * (4 * T ^ 2 / c₀ ^ 2) := by positivity
        linarith [hE1]
      · have h1 := Real.exp_le_exp.2 (div_le_div_of_nonneg_right h hT.le)
        have : 0 ≤ 4 * T ^ 2 / (5 / 4 * π * a * yc) ^ 2 := by positivity
        linarith [hE2]
    have hf2 : Real.exp (-(2 * π * α * y)) ≤ 4 * T ^ 2 / (2 * π * a * yc) ^ 2 := by
      have hyc' : yc / T < |y| := by rw [div_lt_iff₀ hT]; linarith
      calc Real.exp (-(2 * π * α * y)) ≤ Real.exp (-((2 * π * a * yc) / T)) := by
            gcongr
            have : 2 * π * α * y = 2 * π * a * |y| := by
              rw [show 2 * π * α * y = 2 * π * (α * y) by ring, hαy']; ring
            rw [this, mul_div_assoc]
            have : 0 < 2 * π * a := by positivity
            have := mul_le_mul_of_nonneg_left hyc'.le this.le
            linarith
        _ ≤ 4 / ((2 * π * a * yc) / T) ^ 2 := z10_exp_neg_le_sq (by positivity)
        _ = _ := by field_simp
    have : ‖g‖ ≤ K * Real.exp (1 / 2) * (4 * T ^ 2 / (5 / 4 * π * a * yc) ^ 2 +
        Real.exp (M₀ / T) * (4 * T ^ 2 / c₀ ^ 2)) + 2 * F * (4 * T ^ 2 / (2 * π * a * yc) ^ 2) := by
      refine hfar.trans ?_
      have h1 := mul_le_mul_of_nonneg_left hf1 hK
      have h2 := mul_le_mul_of_nonneg_left hf2 (by positivity : (0 : ℝ) ≤ 2 * F)
      calc _ ≤ K * (Real.exp (1 / 2) * (4 * T ^ 2 / (5 / 4 * π * a * yc) ^ 2 +
            Real.exp (M₀ / T) * (4 * T ^ 2 / c₀ ^ 2))) +
              2 * F * (4 * T ^ 2 / (2 * π * a * yc) ^ 2) := add_le_add h1 h2
        _ = _ := by ring
    exact this.trans (le_add_of_nonneg_left hNear0)

/-- The two horizontal sides of `[½, 3/2] × [−η, η]` for `e^{λx}K(x)` with `Re λ ≤ log 2`,
`ε ≤ Im λ ≤ 2π − ε`, `2πη ≥ 1`: both `≤ 8e^{−εη}`. -/
lemma n76_side_bounds {lam : ℂ} (hre : lam.re ≤ Real.log 2) {ε : ℝ} (him1 : ε ≤ lam.im)
    (him2 : lam.im ≤ 2 * π - ε) {η : ℝ} (hη : 1 ≤ 2 * π * η) :
    ‖∫ x : ℝ in (1 / 2 : ℝ)..(3 / 2), cexp (lam * (x + (-η : ℝ) * I)) *
        sumKer (x + (-η : ℝ) * I)‖ ≤ 8 * Real.exp (-(ε * η)) ∧
      ‖∫ x : ℝ in (1 / 2 : ℝ)..(3 / 2), cexp (lam * (x + η * I)) * sumKer (x + η * I)‖ ≤
        8 * Real.exp (-(ε * η)) := by
  have hπ := Real.pi_pos
  have hη0 : 0 < η := by
    by_contra h; replace h := not_lt.1 h; nlinarith
  have hl2 : (3 / 2 : ℝ) * Real.log 2 ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    push_cast; linarith
  have he2 : 2 ≤ Real.exp (2 * π * η) := by linarith [Real.add_one_le_exp (2 * π * η)]
  have hlen : |(3 / 2 : ℝ) - 1 / 2| = 1 := by norm_num
  have hx : ∀ x ∈ Ι (1 / 2 : ℝ) (3 / 2), 0 ≤ x ∧ x ≤ 3 / 2 := fun x hx ↦ by
    rw [uIoc_of_le (by norm_num)] at hx; exact ⟨by linarith [hx.1], hx.2⟩
  constructor
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x hxm ↦ ?_).trans
      (by rw [hlen, mul_one])
    obtain ⟨hx0, hx1⟩ := hx x hxm
    rw [norm_mul, Complex.norm_exp]
    have hre' : (lam * ((x : ℂ) + ((-η : ℝ) : ℂ) * I)).re = lam.re * x + lam.im * η := by
      simp [Complex.mul_re]
    have hk := norm_sumKer_le_of_im_neg (x := (x : ℂ) + ((-η : ℝ) : ℂ) * I) (by simpa using hη0)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add, mul_neg, neg_neg] at hk
    have hk' : ‖sumKer ((x : ℂ) + ((-η : ℝ) : ℂ) * I)‖ ≤ 2 * Real.exp (-(2 * π * η)) := by
      refine hk.trans ?_
      rw [Real.exp_neg, div_le_iff₀ (by linarith)]
      have := Real.exp_pos (2 * π * η)
      field_simp
      linarith
    rw [hre']
    have hlog : lam.re * x ≤ Real.log 4 := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      have := mul_le_mul_of_nonneg_right hre hx0
      nlinarith
    calc Real.exp (lam.re * x + lam.im * η) * ‖sumKer ((x : ℂ) + ((-η : ℝ) : ℂ) * I)‖ ≤
          Real.exp (Real.log 4 + (2 * π - ε) * η) * (2 * Real.exp (-(2 * π * η))) := by
          gcongr
      _ = 8 * Real.exp (-(ε * η)) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
          have : Real.exp ((2 * π - ε) * η) * Real.exp (-(2 * π * η)) =
              Real.exp (-(ε * η)) := by rw [← Real.exp_add]; ring_nf
          linear_combination 8 * this
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x hxm ↦ ?_).trans
      (by rw [hlen, mul_one])
    obtain ⟨hx0, hx1⟩ := hx x hxm
    rw [norm_mul, Complex.norm_exp]
    have hre' : (lam * ((x : ℂ) + (η : ℂ) * I)).re = lam.re * x - lam.im * η := by
      simp [Complex.mul_re]
    have hk := norm_sumKer_add_one_le_of_im_pos (x := (x : ℂ) + (η : ℂ) * I) (by simpa using hη0)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add] at hk
    have hk' : ‖sumKer ((x : ℂ) + (η : ℂ) * I)‖ ≤ 2 := by
      have h1 : ‖sumKer ((x : ℂ) + (η : ℂ) * I)‖ ≤
          ‖sumKer ((x : ℂ) + (η : ℂ) * I) + 1‖ + 1 := by
        have := norm_sub_le (sumKer ((x : ℂ) + (η : ℂ) * I) + 1) 1
        simpa using this
      have h2 : 1 / (Real.exp (2 * π * η) - 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith
    rw [hre']
    have hlog : lam.re * x ≤ Real.log 4 := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      have := mul_le_mul_of_nonneg_right hre hx0
      nlinarith
    calc Real.exp (lam.re * x - lam.im * η) * ‖sumKer ((x : ℂ) + (η : ℂ) * I)‖ ≤
          Real.exp (Real.log 4 + -(ε * η)) * 2 := by
          gcongr
          nlinarith
      _ = 8 * Real.exp (-(ε * η)) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]; ring

end MockTheta.N76
