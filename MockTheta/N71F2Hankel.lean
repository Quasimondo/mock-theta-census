module

public import MockTheta.N71F2Theta
import Mathlib.Tactic

/-!
# The sector at `q = i` (v218, proof of Theorem 231): completing the segments

For `A = iα`, `α ≥ 0`, the segment from `t` to `t(1 + iL)` (`L ≥ 1`) is completed to the contour
of Lemma P199 (a) (`N60.n60d_p199_a` with `a = t`, `b = t`, `c = Lt`): on the lower ray and on the
segment from `t − it` to `t`, `Re(A/τ) ≤ 0`; on the upper ray `Re(A/τ) ≤ α/(Lt)`. So
`(1/2πi)∫ e^{A/τ+nτ}τ^{−1/2}dτ = 𝔅^{½}_0(A, n) + O(t^{−1/2}e^{nt + α/(Lt)})`
(`n71_f2_hankel_plus`). For `A = −iα` and the segment from `t(1 − iL)` to `t` the integral is
the complex conjugate (`n71_f2_hankel_minus`).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.N71

open MockTheta.V210 MockTheta.N60

lemma n71_f2_re_div (α x y : ℝ) :
    (I * (α : ℂ) / ((x : ℂ) + y * I)).re = α * y / (x ^ 2 + y ^ 2) := by
  rw [Complex.div_re]
  simp only [mul_re, I_re, ofReal_re, I_im, ofReal_im, mul_im, add_re, add_im, normSq_apply]
  ring_nf

/-- `|g(τ)| ≤ e^{Re(A/τ) + n Re τ}/√t` for `|τ| ≥ t`, `j = 0`. -/
lemma n71_f2_norm_g_le (A : ℂ) (n : ℝ) {τ : ℂ} {t : ℝ} (ht : 0 < t) (hτ : t ≤ ‖τ‖) :
    ‖n60d_g A n 0 τ‖ ≤ Real.exp ((A / τ).re + n * τ.re) / √t := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hτ; linarith
  rw [n60d_norm_g _ _ _ hτ0]
  have h := n60d_rpow_le 0 ht hτ le_rfl
  rw [pow_zero] at h
  calc Real.exp ((A / τ).re + n * τ.re) * ‖τ‖ ^ (((0 : ℕ) : ℝ) - 1 / 2)
      ≤ Real.exp ((A / τ).re + n * τ.re) * (1 / √t) := by gcongr
    _ = _ := by ring

/-- `e^{nx} ≤ e^{nt − t}e^{x}` for `x ≤ t`, `n ≥ 1`. -/
lemma n71_f2_exp_le {n x t : ℝ} (hn : 1 ≤ n) (hx : x ≤ t) :
    Real.exp (n * x) ≤ Real.exp (n * t - t) * Real.exp x := by
  rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)

/-- The completed segment at `q = i`: for `A = iα`, `α ≥ 0`, `n ≥ 1`, `0 < t ≤ 1`, `L ≥ 1`,
`|(t/2π)∫_0^L e^{A/τ+nτ}τ^{−1/2}dσ − 𝔅^{½}_0(A, n)| ≤ 3t^{−1/2}e^{nt + α/(Lt)}`,
`τ = t(1 + iσ)`. -/
lemma n71_f2_hankel_plus {α n t L : ℝ} (hα : 0 ≤ α) (hn : 1 ≤ n) (ht : 0 < t) (ht1 : t ≤ 1)
    (hL : 1 ≤ L) :
    ‖((t / (2 * π) : ℝ) : ℂ) *
        (∫ σ in (0 : ℝ)..L, n60d_g (I * α) n 0 ((t : ℂ) * (1 + σ * I))) -
      n60d_B (I * α) n 0‖ ≤ 3 * Real.exp (n * t + α / (L * t)) / √t := by
  have hn0 : 0 < n := by linarith
  have hL0 : 0 < L := by linarith
  have ha := n60d_p199_a (I * α) (n := n) hn0 ht ht (mul_pos hL0 ht) 0
  set g : ℂ → ℂ := n60d_g (I * α) n 0
  have hcv := n60d_continuous_g_vert (I * α) n 0 ht
  have hvi : ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ ↦ g (t + y * I) * I) volume a b :=
    fun a b ↦ (hcv.mul continuous_const).intervalIntegrable a b
  set lo := ∫ x in Iic t, g (x - t * I)
  set up := ∫ x in Iic t, g (x + (L * t : ℝ) * I)
  set vm := ∫ y in (-t)..0, g (t + y * I) * I
  set S := ∫ σ in (0 : ℝ)..L, g ((t : ℂ) * (1 + σ * I))
  have hsub : ∫ y in (0 : ℝ)..(L * t), g (t + y * I) * I = t * I * S := by
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := L)
      (fun y : ℝ ↦ g (t + y * I) * I) ht.ne'
    rw [mul_zero, mul_comm t L] at h
    have e : ∀ σ : ℝ, g (t + ((t * σ : ℝ) : ℂ) * I) * I = g ((t : ℂ) * (1 + σ * I)) * I :=
      fun σ ↦ by congr 2; push_cast; ring
    simp only [e, intervalIntegral.integral_mul_const] at h
    rw [Complex.real_smul] at h
    push_cast at h
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [intervalIntegral.integral_mul_const]
    have h2 : (∫ y in (0 : ℝ)..(L * t), g (t + y * I)) * I = t * (S * I) := by
      simp only [S]; rw [h, ← mul_assoc, mul_inv_cancel₀ ht', one_mul]
    rw [h2]; ring
  have hH : n60d_H (I * α) n 0 t t (L * t) = lo + (vm + t * I * S) - up := by
    rw [n60d_H, ← intervalIntegral.integral_add_adjacent_intervals (hvi _ 0) (hvi 0 _), hsub]
  have hdiff : ((t / (2 * π) : ℝ) : ℂ) * S - n60d_B (I * α) n 0 =
      -((2 * π * I)⁻¹ * (lo + vm - up)) := by
    rw [← ha, hH]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp; ring
  set E := Real.exp (n * t + α / (L * t)) / √t
  have hsq : 0 < √t := Real.sqrt_pos.2 ht
  have hEt : Real.exp (n * t) / √t ≤ E := by
    simp only [E]; gcongr; have : 0 ≤ α / (L * t) := by positivity
    linarith
  -- the lower ray
  have hlo : ‖lo‖ ≤ E := by
    have hb : ∀ y ≤ t, ‖g (y - t * I)‖ ≤ Real.exp (n * t - t) / √t * Real.exp y := by
      intro y hy
      have hτ : (y : ℂ) - t * I = y + ((-t : ℝ) : ℂ) * I := by push_cast; ring
      have h1 : t ≤ ‖(y : ℂ) - t * I‖ := by
        have := Complex.abs_im_le_norm ((y : ℂ) - t * I); simp at this
        rwa [abs_of_pos ht] at this
      refine (n71_f2_norm_g_le _ _ ht h1).trans ?_
      rw [hτ, n71_f2_re_div]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      have : α * -t / (y ^ 2 + (-t) ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
      calc Real.exp (α * -t / (y ^ 2 + (-t) ^ 2) + n * y) / √t ≤ Real.exp (n * y) / √t := by
            gcongr; linarith
        _ ≤ Real.exp (n * t - t) * Real.exp y / √t := by gcongr; exact n71_f2_exp_le hn hy
        _ = _ := by ring
    refine (n60d_ray_le hb).trans ?_
    rw [div_mul_eq_mul_div, ← Real.exp_add, sub_add_cancel]
    exact hEt
  -- the upper ray
  have hup : ‖up‖ ≤ E := by
    have hb : ∀ y ≤ t, ‖g (y + (L * t : ℝ) * I)‖ ≤
        Real.exp (n * t + α / (L * t) - t) / √t * Real.exp y := by
      intro y hy
      have h1 : t ≤ ‖(y : ℂ) + (L * t : ℝ) * I‖ := by
        have := Complex.abs_im_le_norm ((y : ℂ) + (L * t : ℝ) * I)
        have him : ((y : ℂ) + (L * t : ℝ) * I).im = L * t := by simp
        rw [him, abs_of_pos (by positivity : 0 < L * t)] at this; nlinarith
      refine (n71_f2_norm_g_le _ _ ht h1).trans ?_
      rw [n71_f2_re_div]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      have hLt : 0 < L * t := by positivity
      have hre : α * (L * t) / (y ^ 2 + (L * t) ^ 2) ≤ α / (L * t) := by
        rw [div_le_div_iff₀ (by positivity) hLt]
        nlinarith [mul_nonneg hα (sq_nonneg y), mul_nonneg hα (sq_nonneg (L * t))]
      calc Real.exp (α * (L * t) / (y ^ 2 + (L * t) ^ 2) + n * y) / √t
          ≤ Real.exp (α / (L * t) + n * y) / √t := by gcongr
        _ = Real.exp (α / (L * t)) * Real.exp (n * y) / √t := by rw [Real.exp_add]
        _ ≤ Real.exp (α / (L * t)) * (Real.exp (n * t - t) * Real.exp y) / √t := by
            gcongr; exact n71_f2_exp_le hn hy
        _ = _ := by
            rw [show n * t + α / (L * t) - t = α / (L * t) + (n * t - t) by ring, Real.exp_add]
            ring
    refine (n60d_ray_le hb).trans (le_of_eq ?_)
    rw [div_mul_eq_mul_div, ← Real.exp_add, sub_add_cancel]
  -- the segment from `t − it` to `t`
  have hvm : ‖vm‖ ≤ E := by
    have hb : ∀ y ∈ Ι (-t) 0, ‖g (t + y * I) * I‖ ≤ Real.exp (n * t) / √t := by
      intro y hy
      rw [uIoc_of_le (by linarith)] at hy
      rw [norm_mul, norm_I, mul_one]
      have h1 : t ≤ ‖(t : ℂ) + y * I‖ := by
        have := Complex.re_le_norm ((t : ℂ) + y * I); simpa using this
      refine (n71_f2_norm_g_le _ _ ht h1).trans ?_
      rw [n71_f2_re_div]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      have : α * y / (t ^ 2 + y ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hα hy.2) (by positivity)
      gcongr; linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
    rw [show (0 : ℝ) - -t = t by ring, abs_of_pos ht]
    exact (mul_le_of_le_one_right (by positivity) ht1).trans hEt
  rw [hdiff, norm_neg, norm_mul, norm_inv]
  have h2π : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  rw [h2π]
  have hsum : ‖lo + vm - up‖ ≤ 3 * E := by
    have := norm_sub_le (lo + vm) up; have := norm_add_le lo vm; linarith
  have hE0 : 0 ≤ E := by positivity
  have h2π1 : (2 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  calc (2 * π)⁻¹ * ‖lo + vm - up‖ ≤ 1 * (3 * E) := by gcongr
    _ = _ := by simp only [E]; ring

/-- `e^{−iα/τ̄ + nτ̄}τ̄^{−1/2} = conj(e^{iα/τ + nτ}τ^{−1/2})` for `Re τ > 0`. -/
lemma n71_f2_g_conj (α n : ℝ) {τ : ℂ} (hτ : 0 < τ.re) :
    n60d_g (-(I * α)) n 0 (starRingEnd ℂ τ) = starRingEnd ℂ (n60d_g (I * α) n 0 τ) := by
  have harg : (starRingEnd ℂ τ).arg ≠ π := by
    intro h
    have := Complex.arg_eq_pi_iff.1 h
    simp at this; linarith [this.1]
  have hc := Complex.cpow_conj (starRingEnd ℂ τ) (((0 : ℕ) : ℂ) - 1 / 2) harg
  rw [Complex.conj_conj] at hc
  have hs : starRingEnd ℂ (((0 : ℕ) : ℂ) - 1 / 2) = ((0 : ℕ) : ℂ) - 1 / 2 := by
    rw [map_sub, map_div₀, map_one, map_natCast, map_ofNat]
  rw [hs] at hc
  rw [n60d_g, n60d_g, map_mul, ← Complex.exp_conj, hc]
  congr 2
  simp [map_div₀, Complex.conj_ofReal]

/-- The completed segment for `A = −iα` and `−L ≤ σ ≤ 0`: the complex conjugate of
`n71_f2_hankel_plus`. -/
lemma n71_f2_hankel_minus {α n t L : ℝ} (hα : 0 ≤ α) (hn : 1 ≤ n) (ht : 0 < t) (ht1 : t ≤ 1)
    (hL : 1 ≤ L) :
    ‖((t / (2 * π) : ℝ) : ℂ) *
        (∫ σ in (-L)..0, n60d_g (-(I * α)) n 0 ((t : ℂ) * (1 + σ * I))) -
      starRingEnd ℂ (n60d_B (I * α) n 0)‖ ≤ 3 * Real.exp (n * t + α / (L * t)) / √t := by
  have e : ∫ σ in (-L)..0, n60d_g (-(I * α)) n 0 ((t : ℂ) * (1 + σ * I)) =
      starRingEnd ℂ (∫ σ in (0 : ℝ)..L, n60d_g (I * α) n 0 ((t : ℂ) * (1 + σ * I))) := by
    rw [← intervalIntegral.intervalIntegral_conj]
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := L)
      (fun σ : ℝ ↦ n60d_g (-(I * α)) n 0 ((t : ℂ) * (1 + σ * I)))
    rw [neg_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    have hc : (t : ℂ) * (1 + ((-σ : ℝ) : ℂ) * I) = starRingEnd ℂ ((t : ℂ) * (1 + σ * I)) := by
      simp [Complex.conj_ofReal]
    rw [hc, n71_f2_g_conj α n (by simpa using ht)]
  rw [e, ← Complex.conj_ofReal, ← map_mul, ← map_sub, Complex.norm_conj]
  exact n71_f2_hankel_plus hα hn ht ht1 hL

end MockTheta.N71
