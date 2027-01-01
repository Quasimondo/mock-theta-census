module

public import MockTheta.N75GDefs
public import MockTheta.N71F2Hankel
public import MockTheta.N71F3Hankel
import Mathlib.Tactic

/-!
# The cut segments at `q = ±i` completed to Hankel contours, uniformly in `J = J₄(n)` (v219)

With `t = t_n` (`nt² = V/16`), `J₄ = ⌊√n/8⌋ ≤ κ₄/t`, `κ₄ = √V/32`, `α = V/8`, `λ = √15`:
for `j ≤ J₄` the segment `τ = t(1 + iσ)`, `0 ≤ σ ≤ λ`, of `e^{iα/τ+nτ}τ^{j−1/2}` differs from
`𝔅^{½}_j(iα, n)` by at most `(2π)^{−1}(2e + 1)(4t)^j e^{E}/√t`, `E = nt + α/(λt)`
(`n75_g_one`; the contour of `N60.n60d_p199_a` with `a = b = t`, `c = λt`: the lower ray
`Im τ = −t`, the segment from `t − it` to `t` and the upper ray `Im τ = λt`; on them
`Re(iα/τ) ≤ max(0, α/(λt))`, `|τ| ≤ 4t·e^{|x|/(4t)}` and `n − j/(4t) ≥ 1`). The segment
`−λ ≤ σ ≤ 0` of `e^{−iα/τ+nτ}τ^{j−1/2}` is the complex conjugate, and
`𝔅^{½}_j(−iα, n) = conj 𝔅^{½}_j(iα, n)` (`n75_g_B_conj`). Summed over `j < J₄` with
`|a_j| ≤ K·j!·0.096^{−j}` (`4κ₄ < e·0.096`): `O(t^{−3}e^{x*/t})` (`n75_g_hankel`), since
`V/16 + V/(8λ) = 0.0962 < x*`.
-/

@[expose] public section

open Complex Real Set MeasureTheory Finset
open scoped Interval

noncomputable section

namespace MockTheta.N75

open MockTheta.V210 MockTheta.N60 MockTheta.N71

/-- `Re(iα/(x + iy)) = αy/(x² + y²)`. -/
lemma n75_g_re_div (α x y : ℝ) :
    (I * (α : ℂ) / ((x : ℂ) + y * I)).re = α * y / (x ^ 2 + y ^ 2) := by
  rw [Complex.div_re]
  simp only [mul_re, I_re, ofReal_re, I_im, ofReal_im, mul_im, add_re, add_im, normSq_apply]
  field_simp
  ring

/-- `𝔅^{½}_j(−iα, n) = conj 𝔅^{½}_j(iα, n)` for real `α` and `n > 0`. -/
lemma n75_g_B_conj (α : ℝ) {n : ℝ} (hn : 0 < n) (j : ℕ) :
    n60d_B (-(I * (α : ℂ))) n j = starRingEnd ℂ (n60d_B (I * (α : ℂ)) n j) := by
  rw [n60d_B, n60d_B, Complex.conj_tsum]
  congr 1; funext m
  have harg : ((n : ℂ)).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg hn.le]; exact Real.pi_pos.ne
  have hc := Complex.cpow_conj (n : ℂ) ((m : ℂ) - j - 1 / 2) harg
  rw [Complex.conj_ofReal] at hc
  have hs : starRingEnd ℂ ((m : ℂ) - j - 1 / 2) = (m : ℂ) - j - 1 / 2 := by
    simp [map_sub, map_ofNat]
  rw [hs] at hc
  have hG : starRingEnd ℂ (Complex.Gamma ((m : ℂ) - j + 1 / 2)) =
      Complex.Gamma ((m : ℂ) - j + 1 / 2) := by
    rw [← Complex.Gamma_conj]; congr 1; simp [map_sub, map_add, map_ofNat]
  rw [map_div₀, map_mul, map_mul, map_pow, ← hc, hG, map_natCast]
  congr 2
  simp [Complex.conj_ofReal]

/-- `e^{−iα/τ̄ + nτ̄}τ̄^{j−1/2} = conj(e^{iα/τ + nτ}τ^{j−1/2})` for `Re τ > 0`. -/
lemma n75_g_g_conj (α n : ℝ) (j : ℕ) {τ : ℂ} (hτ : 0 < τ.re) :
    n60d_g (-(I * α)) n j (starRingEnd ℂ τ) = starRingEnd ℂ (n60d_g (I * α) n j τ) := by
  have harg : (starRingEnd ℂ τ).arg ≠ π := by
    intro h
    have := Complex.arg_eq_pi_iff.1 h
    simp at this; linarith [this.1]
  have hc := Complex.cpow_conj (starRingEnd ℂ τ) ((j : ℂ) - 1 / 2) harg
  rw [Complex.conj_conj] at hc
  have hs : starRingEnd ℂ ((j : ℂ) - 1 / 2) = (j : ℂ) - 1 / 2 := by
    rw [map_sub, map_div₀, map_one, map_natCast, map_ofNat]
  rw [hs] at hc
  rw [n60d_g, n60d_g, map_mul, ← Complex.exp_conj, hc]
  congr 2
  simp [map_div₀, Complex.conj_ofReal]

set_option maxHeartbeats 1600000 in
-- one long proof with three contour pieces, as `N71.n71_f3_one`
/-- One term at `q = i`: for `α ≥ 0`, `0 < t ≤ 1`, `n − j/(4t) ≥ 1`:
`|(t/2π)∫_0^λ e^{iα/τ+nτ}τ^{j−1/2}dσ − 𝔅^{½}_j(iα, n)| ≤
(2π)^{−1}(2e + 1)(4t)^j e^{nt + α/(λt)}/√t`, `τ = t(1 + iσ)`, `λ = √15`. -/
lemma n75_g_one {α n t : ℝ} (hα : 0 ≤ α) (ht : 0 < t) (ht1 : t ≤ 1) {j : ℕ}
    (hl4 : 1 ≤ n - j / (4 * t)) :
    ‖((t / (2 * π) : ℝ) : ℂ) *
        (∫ σ in (0 : ℝ)..√15, n60d_g (I * α) n j ((t : ℂ) * (1 + σ * I))) -
      n60d_B (I * α) n j‖ ≤
      (2 * π)⁻¹ * (2 * Real.exp 1 + 1) *
        ((4 * t) ^ j * Real.exp (n * t + α / (√15 * t)) / √t) := by
  have hj0 : (0 : ℝ) ≤ j / (4 * t) := by positivity
  have hn1 : 1 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  set L := √15 with hLdef
  have hL : 0 < L := by positivity
  have hL4 : L ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hL2 : L ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  set Et := n * t + α / (L * t) with hEtdef
  have hα0 : 0 ≤ α / (L * t) := by positivity
  have hntE : n * t ≤ Et := by linarith
  have hnt0 : 0 ≤ n * t := by positivity
  -- part (a)
  have ha := n60d_p199_a (I * α) (n := n) hn0 ht ht (mul_pos hL ht) j
  set g : ℂ → ℂ := n60d_g (I * α) n j
  have hcv := n60d_continuous_g_vert (I * α) n j ht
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
  have hH : n60d_H (I * α) n j t t (L * t) = lo + (vm + t * I * S) - up := by
    rw [n60d_H, ← intervalIntegral.integral_add_adjacent_intervals (hvi _ 0) (hvi 0 _), hsub]
  have hdiff : ((t / (2 * π) : ℝ) : ℂ) * S - n60d_B (I * α) n j =
      -((2 * π * I)⁻¹ * (lo + vm - up)) := by
    rw [← ha, hH]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp; ring
  set K : ℝ := (4 * t) ^ j * Real.exp Et / √t
  have hK0 : 0 ≤ K := by positivity
  have hr0 : 0 ≤ 4 * t := by positivity
  have hconv : ∀ y : ℝ, (4 * t) ^ j * Real.exp (Et + y) / √t = K * Real.exp y := by
    intro y; simp only [K]; rw [Real.exp_add]; ring
  -- the lower ray
  have hlo : ‖lo‖ ≤ K * Real.exp t := by
    refine n60d_ray_le fun y hy ↦ ?_
    have hτ : (y : ℂ) - t * I = y + ((-t : ℝ) : ℂ) * I := by push_cast; ring
    have hne : (y : ℂ) - t * I ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have h1 : t ≤ ‖(y : ℂ) - t * I‖ := by
      have h := Complex.abs_im_le_norm ((y : ℂ) - t * I)
      have him : ((y : ℂ) - t * I).im = -t := by simp
      rwa [him, abs_neg, abs_of_pos ht] at h
    have h2 : ‖(y : ℂ) - t * I‖ ≤ |y| + t := by
      refine (norm_sub_le _ _).trans ?_; simp [abs_of_pos ht]
    have hre : (I * (α : ℂ) / ((y : ℂ) - t * I)).re ≤ 0 := by
      rw [hτ, n75_g_re_div]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    have hτre : ((y : ℂ) - t * I).re = y := by simp
    rw [← hconv]
    rcases le_total y 0 with hy0 | hy0
    · refine n71_f3_pt (I * α) n j (s := -y / (4 * t)) hne ht h1 hr0 ?_ ?_
      · rw [abs_of_nonpos hy0] at h2
        have := n71_f3_lin_exp (u := -y) (by positivity : 0 < 4 * t)
        have he : 0 ≤ Real.exp (-y / (4 * t)) := (Real.exp_pos _).le
        nlinarith
      · rw [hτre]
        have e : (j : ℝ) * (-y / (4 * t)) = -((j : ℝ) / (4 * t)) * y := by ring
        rw [e]
        have : (n - j / (4 * t) - 1) * y ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) hy0
        nlinarith
    · refine n71_f3_pt (I * α) n j (s := 0) hne ht h1 hr0 ?_ ?_
      · rw [abs_of_nonneg hy0] at h2
        rw [Real.exp_zero, mul_one]; nlinarith
      · rw [hτre, mul_zero, add_zero]
        have : n * y ≤ n * t := by nlinarith
        linarith
  -- the upper ray
  have hup : ‖up‖ ≤ K * Real.exp t := by
    refine n60d_ray_le fun y hy ↦ ?_
    have hne : (y : ℂ) + (L * t : ℝ) * I ≠ 0 := fun h ↦ by
      have h' := congrArg Complex.im h
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add,
        zero_im] at h'
      have : 0 < L * t := by positivity
      linarith
    have him : ((y : ℂ) + (L * t : ℝ) * I).im = L * t := by simp
    have h1 : t ≤ ‖(y : ℂ) + (L * t : ℝ) * I‖ := by
      have := Complex.abs_im_le_norm ((y : ℂ) + (L * t : ℝ) * I)
      rw [him, abs_of_pos (by positivity : 0 < L * t)] at this
      have hL1 : 1 ≤ L := Real.le_sqrt_of_sq_le (by norm_num)
      nlinarith
    have hτre : ((y : ℂ) + (L * t : ℝ) * I).re = y := by simp
    have hre : (I * (α : ℂ) / ((y : ℂ) + (L * t : ℝ) * I)).re ≤ α / (L * t) := by
      rw [n75_g_re_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ α * (L * t) * y ^ 2 := by positivity
      nlinarith
    rw [← hconv]
    rcases le_total y 0 with hy0 | hy0
    · refine n71_f3_pt (I * α) n j (s := -y / (4 * t)) hne ht h1 hr0 ?_ ?_
      · have h2 : ‖(y : ℂ) + (L * t : ℝ) * I‖ ≤ -y + 4 * t := by
          refine (norm_add_le _ _).trans ?_
          simp only [Complex.norm_real, norm_mul, norm_I, mul_one, Real.norm_eq_abs]
          rw [abs_of_nonpos hy0, abs_of_pos hL, abs_of_pos ht]
          nlinarith
        have := n71_f3_lin_exp (u := -y) (by positivity : 0 < 4 * t)
        have he : 0 ≤ Real.exp (-y / (4 * t)) := (Real.exp_pos _).le
        nlinarith
      · rw [hτre]
        have e : (j : ℝ) * (-y / (4 * t)) = -((j : ℝ) / (4 * t)) * y := by ring
        rw [e]
        have : (n - j / (4 * t) - 1) * y ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) hy0
        nlinarith
    · refine n71_f3_pt (I * α) n j (s := 0) hne ht h1 hr0 ?_ ?_
      · rw [Real.exp_zero, mul_one, Complex.norm_add_mul_I, Real.sqrt_le_left hr0]
        have : (L * t) ^ 2 = 15 * t ^ 2 := by rw [mul_pow, hL2]
        nlinarith
      · rw [hτre, mul_zero, add_zero]
        have : n * y ≤ n * t := by nlinarith
        linarith
  -- the segment from `t − it` to `t`
  have hvm : ‖vm‖ ≤ K * t := by
    have hb : ∀ y ∈ Ι (-t) 0, ‖g (t + y * I) * I‖ ≤ K := by
      intro y hy
      rw [uIoc_of_le (by linarith)] at hy
      have hne : (t : ℂ) + y * I ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      rw [norm_mul, norm_I, mul_one]
      have h1 : t ≤ ‖(t : ℂ) + y * I‖ := by
        have := Complex.re_le_norm ((t : ℂ) + y * I); simpa using this
      have h2 : ‖(t : ℂ) + y * I‖ ≤ 2 * t := by
        refine (norm_add_le _ _).trans ?_
        simp only [norm_real, norm_eq_abs, Complex.norm_mul, norm_I, mul_one]
        rw [abs_of_pos ht, abs_of_nonpos hy.2]; linarith [hy.1]
      have hre : (I * (α : ℂ) / ((t : ℂ) + y * I)).re ≤ 0 := by
        rw [n75_g_re_div]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hy.2]) (by positivity)
      have hτre : ((t : ℂ) + y * I).re = t := by simp
      refine n71_f3_pt (I * α) n j (s := 0) hne ht h1 hr0 ?_ ?_
      · rw [Real.exp_zero, mul_one]; nlinarith
      · rw [hτre, mul_zero, add_zero]; linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
    rw [show (0 : ℝ) - -t = t by ring, abs_of_pos ht]
  -- assembling
  rw [hdiff, norm_neg, norm_mul, norm_inv]
  have h2π : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  rw [h2π]
  have het : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.2 ht1
  have hsum : ‖lo + vm - up‖ ≤ (2 * Real.exp 1 + 1) * K := by
    have hn1 : ‖lo + vm - up‖ ≤ ‖lo‖ + ‖vm‖ + ‖up‖ := by
      have := norm_sub_le (lo + vm) up; have := norm_add_le lo vm; linarith
    refine hn1.trans ?_
    have : K * Real.exp t ≤ K * Real.exp 1 := by gcongr
    have : K * t ≤ K * 1 := by gcongr
    nlinarith
  calc (2 * π)⁻¹ * ‖lo + vm - up‖ ≤ (2 * π)⁻¹ * ((2 * Real.exp 1 + 1) * K) := by gcongr
    _ = _ := by ring

/-- One term at `q = −i`, `−λ ≤ σ ≤ 0`, with `𝔅^{½}_j(−iα, n)`: the complex conjugate of
`n75_g_one`. -/
lemma n75_g_one_minus {α n t : ℝ} (hα : 0 ≤ α) (ht : 0 < t) (ht1 : t ≤ 1) {j : ℕ}
    (hl4 : 1 ≤ n - j / (4 * t)) :
    ‖((t / (2 * π) : ℝ) : ℂ) *
        (∫ σ in (-√15)..0, n60d_g (-(I * α)) n j ((t : ℂ) * (1 + σ * I))) -
      n60d_B (-(I * α)) n j‖ ≤
      (2 * π)⁻¹ * (2 * Real.exp 1 + 1) *
        ((4 * t) ^ j * Real.exp (n * t + α / (√15 * t)) / √t) := by
  have hn0 : 0 < n := by
    have : (0 : ℝ) ≤ j / (4 * t) := by positivity
    linarith
  have e : ∫ σ in (-√15)..0, n60d_g (-(I * α)) n j ((t : ℂ) * (1 + σ * I)) =
      starRingEnd ℂ (∫ σ in (0 : ℝ)..√15, n60d_g (I * α) n j ((t : ℂ) * (1 + σ * I))) := by
    rw [← intervalIntegral.intervalIntegral_conj]
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := √15)
      (fun σ : ℝ ↦ n60d_g (-(I * α)) n j ((t : ℂ) * (1 + σ * I)))
    rw [neg_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    have hc : (t : ℂ) * (1 + ((-σ : ℝ) : ℂ) * I) = starRingEnd ℂ ((t : ℂ) * (1 + σ * I)) := by
      simp [Complex.conj_ofReal]
    rw [hc, n75_g_g_conj α n j (by simpa using ht)]
  rw [e, n75_g_B_conj α hn0 j, ← Complex.conj_ofReal, ← map_mul, ← map_sub, Complex.norm_conj]
  exact n75_g_one hα ht ht1 hl4

/-! ### The sums over `j < J₄(n)` -/

/-- `J₄(n) ≤ κ₄/t_n`, `κ₄ = √V/32`. -/
lemma n75_g_J4_le {n : ℕ} (hn : 1 ≤ n) : (n75_b2_J4 n : ℝ) ≤ √Vcl / 32 / n71_f_t n := by
  have ht := n71_f_t_pos hn
  have h : √(n : ℝ) / 8 = √Vcl / 32 / n71_f_t n := by
    rw [n71_f_sqrt_n hn]; field_simp; ring
  rw [← h, n75_b2_J4]
  exact Nat.floor_le (by positivity)

/-- `κ₄/t_n − 1 < J₄(n)`. -/
lemma n75_g_J4_gt {n : ℕ} (hn : 1 ≤ n) : √Vcl / 32 / n71_f_t n - 1 < n75_b2_J4 n := by
  have ht := n71_f_t_pos hn
  have h : √(n : ℝ) / 8 = √Vcl / 32 / n71_f_t n := by
    rw [n71_f_sqrt_n hn]; field_simp; ring
  rw [← h, n75_b2_J4]
  have := Nat.lt_floor_add_one (√(n : ℝ) / 8)
  linarith

/-- `n − j/(4t_n) ≥ 1` for `j ≤ J₄(n)`, `n ≥ 2`. -/
lemma n75_g_l4 {n : ℕ} (hn : 2 ≤ n) {j : ℕ} (hj : j ≤ n75_b2_J4 n) :
    1 ≤ (n : ℝ) - j / (4 * n71_f_t n) := by
  have hn1 : 1 ≤ n := by omega
  have hV := n71_f_Vpos
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set t := n71_f_t n
  have ht : 0 < t := n71_f_t_pos hn1
  have htn : (n : ℝ) * t ^ 2 = Vcl / 16 := n71_f_t_sq hn1
  have h1 : (j : ℝ) ≤ √Vcl / 32 / t := (Nat.cast_le.2 hj).trans (n75_g_J4_le hn1)
  have h2 : √Vcl ≤ Vcl := by
    rw [Real.sqrt_le_left hV.le]; nlinarith [Vcl_ge]
  have h3 : (j : ℝ) * t ≤ √Vcl / 32 := by rwa [le_div_iff₀ ht] at h1
  have h4 : (j : ℝ) * t ≤ 2 * n * t * t := by nlinarith
  have hjt : (j : ℝ) / (4 * t) ≤ n / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := le_of_mul_le_mul_right (a := t) (b := (j : ℝ)) (c := 2 * n * t) (by linarith) ht
    linarith
  linarith

/-- `Σ_{j<J₄}|a_j|(4t)^j ≤ K(1 + e)t^{−2}` for `|a_j| ≤ K·j!·0.096^{−j}`. -/
lemma n75_g_sum_t {a : ℕ → ℂ} {K : ℝ} (hK : ∀ j : ℕ, ‖a j‖ ≤ K * j.factorial * (1 / 0.096) ^ j)
    {n : ℕ} (hn : 1 ≤ n) (ht1 : n71_f_t n ≤ 1) :
    ∑ j ∈ range (n75_b2_J4 n), ‖a j‖ * (4 * n71_f_t n) ^ j ≤
      K * (1 + Real.exp 1) * (1 / n71_f_t n) ^ 2 := by
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hK 0); simpa using this
  set t := n71_f_t n
  have ht := n71_f_t_pos hn
  have hJ := n75_g_J4_le hn
  have hJt : (n75_b2_J4 n : ℝ) * t ≤ √Vcl / 32 := by rwa [le_div_iff₀ ht] at hJ
  have hz : (n75_b2_J4 n : ℝ) * (4 * t) ≤ Real.exp 1 * 0.096 := by
    have := n71_f_s_hi
    have := Real.exp_one_gt_d9
    nlinarith
  refine (n75_g_sum_le (by norm_num) hK (by positivity) hz).trans ?_
  have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hJ1 : (n75_b2_J4 n : ℝ) ≤ 1 / t :=
    hJ.trans (div_le_div_of_nonneg_right (by linarith [n71_f_s_hi]) ht.le)
  have hJ2 : (n75_b2_J4 n : ℝ) ^ 2 ≤ (1 / t) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hJ1 2
  have hJ1' : (n75_b2_J4 n : ℝ) ≤ (1 / t) ^ 2 := hJ1.trans (by nlinarith)
  calc K * ((n75_b2_J4 n : ℝ) + Real.exp 1 * (n75_b2_J4 n : ℝ) ^ 2)
      ≤ K * ((1 / t) ^ 2 + Real.exp 1 * (1 / t) ^ 2) := by gcongr
    _ = K * (1 + Real.exp 1) * (1 / t) ^ 2 := by ring

/-- `E = nt + V/(8λt) ≤ x*/t` at `t = t_n`. -/
lemma n75_g_E_le {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * n71_f_t n + Vcl / 8 / (√15 * n71_f_t n) ≤ n75_b3_xs / n71_f_t n := by
  have ht := n71_f_t_pos hn
  have hV := n71_f_Vpos
  have hV2 := Vcl_le'
  have h15 : (3.87 : ℝ) ≤ √15 := Real.le_sqrt_of_sq_le (by norm_num)
  have e : (n : ℝ) * n71_f_t n + Vcl / 8 / (√15 * n71_f_t n) =
      (Vcl / 16 + Vcl / 8 / √15) / n71_f_t n := by
    rw [n71_f_nt hn]; field_simp
  rw [e]
  refine div_le_div_of_nonneg_right ?_ ht.le
  have h1 : Vcl / 8 / √15 ≤ Vcl / 8 / 3.87 := by gcongr
  have := n75_g_xs_lo
  have : Vcl / 8 / 3.87 ≤ 0.033 := by rw [div_le_iff₀ (by norm_num)]; linarith
  linarith

/-- **The completed segments at `q = ±i`**, summed over `j < J₄(n)`: for `s = ±1` and
`|a_j| ≤ K·j!·0.096^{−j}`, `|(t/2π)Σ_{j<J₄} a_j∫ e^{s·iV/(8τ)+nτ}τ^{j−1/2}dσ −
Σ_{j<J₄} a_j𝔅^{½}_j(s·iV/8, n)| ≤ C·t^{−3}e^{x*/t}` (`σ` over `[0, λ]` for `s = 1` and over
`[−λ, 0]` for `s = −1`), `t = t_n`, `n ≥ 2`. -/
theorem n75_g_hankel {a : ℕ → ℂ} {K : ℝ} (hK : ∀ j : ℕ, ‖a j‖ ≤ K * j.factorial * (1 / 0.096) ^ j)
    (A : ℂ) (lo hi : ℝ) (hA : (A = I * ((Vcl / 8 : ℝ) : ℂ) ∧ lo = 0 ∧ hi = √15) ∨
      (A = -(I * ((Vcl / 8 : ℝ) : ℂ)) ∧ lo = -√15 ∧ hi = 0)) :
    ∀ n : ℕ, 2 ≤ n →
      ‖((n71_f_t n / (2 * π) : ℝ) : ℂ) * ∑ j ∈ range (n75_b2_J4 n), a j *
          (∫ σ in lo..hi, n60d_g A n j ((n71_f_t n : ℂ) * (1 + σ * I))) -
        ∑ j ∈ range (n75_b2_J4 n), a j * n60d_B A n j‖ ≤
      (2 * π)⁻¹ * (2 * Real.exp 1 + 1) * (K * (1 + Real.exp 1)) * (1 / n71_f_t n) ^ 3 *
        Real.exp (n75_b3_xs / n71_f_t n) := by
  intro n hn
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hK 0); simpa using this
  have hn1 : 1 ≤ n := by omega
  set t := n71_f_t n with htdef
  have ht : 0 < t := n71_f_t_pos hn1
  have ht1 : t ≤ 1 := n71_f_t_le one_pos (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith [Vcl_le])
  set c : ℝ := (2 * π)⁻¹ * (2 * Real.exp 1 + 1)
  have hc : 0 ≤ c := by positivity
  set X : ℝ := Real.exp ((n : ℝ) * t + Vcl / 8 / (√15 * t)) / √t
  have e : ((t / (2 * π) : ℝ) : ℂ) * ∑ j ∈ range (n75_b2_J4 n), a j *
        (∫ σ in lo..hi, n60d_g A n j ((t : ℂ) * (1 + σ * I))) -
      ∑ j ∈ range (n75_b2_J4 n), a j * n60d_B A n j =
      ∑ j ∈ range (n75_b2_J4 n), a j * (((t / (2 * π) : ℝ) : ℂ) *
        (∫ σ in lo..hi, n60d_g A n j ((t : ℂ) * (1 + σ * I))) - n60d_B A n j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e]
  have hterm : ∀ j ∈ range (n75_b2_J4 n),
      ‖a j * (((t / (2 * π) : ℝ) : ℂ) *
        (∫ σ in lo..hi, n60d_g A n j ((t : ℂ) * (1 + σ * I))) - n60d_B A n j)‖ ≤
      c * X * (‖a j‖ * (4 * t) ^ j) := by
    intro j hj
    rw [norm_mul]
    have hl4 := n75_g_l4 hn (Finset.mem_range.1 hj).le
    have hα : (0 : ℝ) ≤ Vcl / 8 := by have := n71_f_Vpos; positivity
    have h : ‖((t / (2 * π) : ℝ) : ℂ) *
        (∫ σ in lo..hi, n60d_g A n j ((t : ℂ) * (1 + σ * I))) - n60d_B A n j‖ ≤
        c * ((4 * t) ^ j * Real.exp ((n : ℝ) * t + Vcl / 8 / (√15 * t)) / √t) := by
      rcases hA with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact n75_g_one hα ht ht1 hl4
      · exact n75_g_one_minus hα ht ht1 hl4
    calc ‖a j‖ * _ ≤ ‖a j‖ * (c * ((4 * t) ^ j * Real.exp ((n : ℝ) * t + Vcl / 8 / (√15 * t)) /
          √t)) := by gcongr
      _ = c * X * (‖a j‖ * (4 * t) ^ j) := by simp only [X]; ring
  have hS := n75_g_sum_t hK hn1 ht1
  have hX : X ≤ (1 / t) * Real.exp (n75_b3_xs / t) := by
    have h1 : t ≤ √t := by rw [Real.le_sqrt' ht]; nlinarith
    have h2 : 1 / √t ≤ 1 / t := one_div_le_one_div_of_le ht h1
    have h3 := Real.exp_le_exp.2 (n75_g_E_le hn1)
    calc X = Real.exp ((n : ℝ) * t + Vcl / 8 / (√15 * t)) * (1 / √t) := by simp only [X]; ring
      _ ≤ Real.exp (n75_b3_xs / t) * (1 / t) := by gcongr
      _ = _ := by ring
  have hX0 : 0 ≤ X := by positivity
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  calc c * X * ∑ j ∈ range (n75_b2_J4 n), ‖a j‖ * (4 * t) ^ j
      ≤ c * ((1 / t) * Real.exp (n75_b3_xs / t)) * (K * (1 + Real.exp 1) * (1 / t) ^ 2) := by
        gcongr
    _ = _ := by simp only [c]; ring

end MockTheta.N75
