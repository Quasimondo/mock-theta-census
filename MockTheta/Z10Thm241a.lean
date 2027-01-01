module

public import MockTheta.Z10Lap
import Mathlib.Tactic

/-!
# v231 Theorem 241 (a) for general `z`

Assembly: `F(z; q) = H + V + O(1)` (`z10_main` at the height `c = y*`), `H` = the Laplace
window (`z10_laplace`) plus the two sides of the line `Im X = y*` (`Re V_α ≤ Φ* − (2/5)δ²`
there, by Lemma P302 (c)), and the vertical segment `V` from `½` to `½ + iy*/T`, where
`Re V_α(T/2 + iY) ≤ T/2 + 3Y²/4 − 2παY` lies below the chord through `0` and
`Re V_α(iy*) ≤ Φ* − (2/5)s*²`.
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.Z10

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z2 QSeries.Analytic

/-- `e^{−u} ≤ 4/u²` for `u > 0`. -/
lemma z10_exp_neg_le_sq {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ 4 / u ^ 2 := by
  have h1 := Real.add_one_le_exp (u / 2)
  have h2 : Real.exp u = Real.exp (u / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : u ^ 2 / 4 ≤ Real.exp u := by rw [h2]; nlinarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
  linarith

/-- `∫_0^b e^{−Ly} dy ≤ 1/L` for `L > 0`. -/
lemma z10_integral_exp_neg_le {L : ℝ} (hL : 0 < L) (b : ℝ) :
    ∫ y in (0 : ℝ)..b, Real.exp (-(L * y)) ≤ 1 / L := by
  have e := intervalIntegral.integral_comp_mul_left (fun y ↦ Real.exp (-y)) hL.ne' (a := 0) (b := b)
  rw [e, mul_zero, intervalIntegral.integral_comp_neg (fun y ↦ Real.exp y), integral_exp, neg_zero,
    Real.exp_zero, smul_eq_mul, one_div]
  have := Real.exp_pos (-(L * b))
  have : 0 < L⁻¹ := inv_pos.2 hL
  nlinarith

/-- An integral along `[0, b]` (either sign of `b`) of a function bounded by `Ce^{−L|y|}`. -/
lemma z10_norm_integral_decay {L b C : ℝ} (hL : 0 < L) (hC : 0 ≤ C) {g : ℝ → ℂ}
    (hg : ∀ y ∈ Ι 0 b, ‖g y‖ ≤ C * Real.exp (-(L * |y|))) :
    ‖∫ y in (0 : ℝ)..b, g y‖ ≤ C / L := by
  rcases le_total 0 b with hb | hb
  · refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun y ↦ C * Real.exp (-(L * y)))
      hb (Eventually.of_forall fun y hy ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
      ).trans ?_
    · have := hg y (by rw [uIoc_of_le hb]; exact hy)
      rwa [abs_of_pos hy.1] at this
    · rw [intervalIntegral.integral_const_mul]
      have := z10_integral_exp_neg_le hL b
      calc C * _ ≤ C * (1 / L) := by gcongr
        _ = C / L := by ring
  · rw [intervalIntegral.integral_symm, norm_neg]
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun y ↦ C * Real.exp (-(L * -y)))
      hb (Eventually.of_forall fun y hy ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
      ).trans ?_
    · have := hg y (by rw [uIoc_of_ge hb]; exact hy)
      rwa [abs_of_nonpos hy.2] at this
    · rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_neg (fun y ↦ Real.exp (-(L * y))), neg_zero]
      have := z10_integral_exp_neg_le hL (-b)
      calc C * _ ≤ C * (1 / L) := by gcongr
        _ = C / L := by ring

/-- `|F_z(x)| ≤ K e^{Re V_α(X)/T}`, `X = Tx`, `Re X ≥ 0`, `|Im X| ≤ 3`. -/
theorem z10_bound_V {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ K t₁, 0 < K ∧ 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ → ∀ z : ℂ, ‖z‖ = 1 → ∀ α : ℝ,
      ∀ x : ℂ, 0 ≤ ((m : ℂ) ^ 2 * t * x).re → |((m : ℂ) ^ 2 * t * x).im| ≤ 3 →
      ‖z10_F m ζ t z α x‖ ≤
        K * Real.exp ((z10_V α ((m : ℂ) ^ 2 * t * x)).re / ((m : ℝ) ^ 2 * t)) := by
  obtain ⟨K, t₁, hK, ht₁, hb⟩ := z10_bound_f hodd hζ
  have hm := hodd.pos
  refine ⟨m * K, t₁, by positivity, ht₁, fun t ht ht1 z hz α x hx hxi ↦ ?_⟩
  set T := (m : ℝ) ^ 2 * t with hT
  have hT0 : 0 < T := by positivity
  have hX : (m : ℂ) ^ 2 * t * x = (T : ℂ) * x := by rw [hT]; push_cast; ring
  have him : ((m : ℂ) ^ 2 * t * x).im = T * x.im := by rw [hX, im_ofReal_mul]
  have he : ‖cexp (2 * π * I * α * x)‖ = Real.exp (-(2 * π * α * (T * x.im)) / T) := by
    rw [Complex.norm_exp]; congr 1
    field_simp
    simp
  rw [z10_F, norm_mul, he, z10_V_re, him]
  calc Real.exp (-(2 * π * α * (T * x.im)) / T) * ‖∑ r ∈ range m, z ^ r * z8_f m ζ t r x‖ ≤
        Real.exp (-(2 * π * α * (T * x.im)) / T) * ∑ r ∈ range m,
          K * Real.exp ((z8_U ((m : ℂ) ^ 2 * t * x)).re / T) := by
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum fun r hr ↦ ?_)
        rw [norm_mul, norm_pow, hz, one_pow, one_mul]
        exact hb t ht ht1 r (mem_range.1 hr) x hx hxi
    _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul, sub_div, Real.exp_sub, neg_div, Real.exp_neg]
        field_simp

/-- **The vertical segment** from `½` to `½ + iy*/T`: `O(1 + Te^{Φ*/T})`. -/
theorem z10_vert {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {α : ℝ}
    (hα : |α| < 1 / 2) {w : ℂ} (hw : w ^ 2 + w = cexp (-(2 * π * I * α))) (hw1 : ‖w‖ < 1) :
    ∃ Cv t₁, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ → ∀ z : ℂ, ‖z‖ = 1 →
      ‖∫ y in (0 : ℝ)..((z10_Xs w).im / ((m : ℝ) ^ 2 * t)),
        z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
        Cv * (1 + (m : ℝ) ^ 2 * t * Real.exp ((z10_V α (z10_Xs w)).re / ((m : ℝ) ^ 2 * t))) := by
  obtain ⟨K, t₁, hK, ht₁, hb⟩ := z10_bound_F hodd hζ
  have hm := hodd.pos
  obtain ⟨hs0, -, hy3, hcos, hαy, -⟩ := z10_Xs_facts hα hw hw1
  set Xs := z10_Xs w with hXsd
  set s₀ := Xs.re
  set y₀ := Xs.im
  have hXs : Xs = (s₀ : ℂ) + (y₀ : ℂ) * I := (Complex.re_add_im Xs).symm
  have hy₀π : |y₀| < π := by linarith [Real.pi_pos]
  have hy₀3 : |y₀| ≤ 3 := by linarith [Real.pi_lt_d2]
  set Φ := (z10_V α Xs).re with hΦ
  set c₀ := 2 / 5 * s₀ ^ 2 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set lam := 3 * |y₀| / 4 - 2 * π * |α| with hlam
  -- `Re V_α(iy*) ≤ Φ* − c₀`
  have hc : (z8_U1 ((s₀ : ℂ) + y₀ * I)).re = 0 := by
    rw [← hXs, hXsd, z10_U1_Xs hα hw hw1]; simp
  have hVi : 3 * y₀ ^ 2 / 4 - 2 * π * α * y₀ ≤ Φ - c₀ := by
    have h := z10_concave hy₀π hcos.le hs0.le hc (s := 0) le_rfl
    rw [← hXs] at h
    have e : ((0 : ℝ) : ℂ) + y₀ * I = (y₀ : ℂ) * I := by simp
    rw [e, z10_re_U_I hy₀π] at h
    rw [hΦ, z10_V_re, hc₀]
    nlinarith
  have hαy' : 2 * π * α * y₀ = 2 * π * |α| * |y₀| := by
    have : α * y₀ = |α| * |y₀| := by rw [← abs_mul, abs_of_nonneg hαy]
    linear_combination 2 * π * this
  refine ⟨K * Real.exp (1 / 2) * (|lam|⁻¹ + 12 / c₀ ^ 2), t₁, ht₁,
    fun t ht ht1 z hz ↦ ?_⟩
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT : 0 < T := by positivity
  have hE0 : 0 ≤ Real.exp (Φ / T) := (Real.exp_pos _).le
  -- the pointwise bound
  have hpt : ∀ y ∈ Ι 0 (y₀ / T), ‖z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
      K * Real.exp (1 / 2) * Real.exp (|T * y| * lam / T) := fun y hy ↦ by
    have hY : |T * y| ≤ |y₀| ∧ 0 ≤ α * (T * y) := by
      rcases lt_trichotomy y₀ 0 with h | h | h
      · rw [uIoc_of_ge (by have : y₀ / T < 0 := div_neg_of_neg_of_pos h hT; linarith)] at hy
        have h1 : y₀ < T * y := by
          have := hy.1; rwa [div_lt_iff₀' hT] at this
        have h2 : T * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hT.le hy.2
        have hα0 : α ≤ 0 := by
          by_contra hc; replace hc := not_le.1 hc; nlinarith
        refine ⟨?_, by nlinarith⟩
        rw [abs_of_nonpos h2, abs_of_neg h]; linarith
      · rw [h, zero_div] at hy; simp at hy
      · rw [uIoc_of_le (by positivity)] at hy
        have h1 : T * y ≤ y₀ := by
          have := hy.2; rwa [le_div_iff₀' hT] at this
        have h2 : 0 < T * y := mul_pos hT hy.1
        have hα0 : 0 ≤ α := by
          by_contra hc; replace hc := not_le.1 hc; nlinarith
        refine ⟨?_, by positivity⟩
        rw [abs_of_pos h2, abs_of_pos h]; linarith
    have hx3 : |(m : ℝ) ^ 2 * t * (((1 / 2 : ℝ) : ℂ) + y * I).im| ≤ 3 := by
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, zero_add,
        add_zero]
      exact hY.1.trans hy₀3
    have hb' := hb t ht ht1 z hz α _ (by simp) hx3
    have e1 : (((1 / 2 : ℝ) : ℂ) + y * I).re = 1 / 2 := by simp
    have e2 : (((1 / 2 : ℝ) : ℂ) + y * I).im = y := by simp
    rw [e1, e2, ← hTd] at hb'
    refine hb'.trans ?_
    rw [mul_assoc K (Real.exp (1 / 2)), ← Real.exp_add]
    gcongr
    have h1 := z10_U_le_self (s := T * (1 / 2)) (by positivity)
    have h2 : 3 * (T * y) ^ 2 / 4 ≤ 3 * |T * y| * |y₀| / 4 := by
      rw [← sq_abs, sq]
      have := mul_le_mul_of_nonneg_left hY.1 (abs_nonneg (T * y))
      linarith
    have h3 : 2 * π * α * (T * y) = 2 * π * |α| * |T * y| := by
      have : α * (T * y) = |α| * |T * y| := by rw [← abs_mul, abs_of_nonneg hY.2]
      linear_combination 2 * π * this
    have key : (z8_U ((T * (1 / 2) : ℝ) : ℂ)).re + 3 * (T * y) ^ 2 / 4 - 2 * π * α * (T * y) ≤
        T / 2 + |T * y| * lam := by
      rw [hlam]; nlinarith
    calc _ ≤ (T / 2 + |T * y| * lam) / T := by gcongr
      _ = 1 / 2 + |T * y| * lam / T := by field_simp
  rcases lt_or_ge lam 0 with hl | hl
  · -- the exponent decreases along the segment
    have hL : 0 < -lam := by linarith
    have := z10_norm_integral_decay (L := -lam) (b := y₀ / T) hL (by positivity)
      (C := K * Real.exp (1 / 2)) fun y hy ↦ by
        refine (hpt y hy).trans (le_of_eq ?_)
        congr 2
        rw [abs_mul, abs_of_pos hT]; field_simp
    refine this.trans ?_
    rw [div_eq_mul_inv, abs_of_neg hl]
    have hP : 0 ≤ T * Real.exp (Φ / T) := by positivity
    have hB : 0 ≤ 12 / c₀ ^ 2 := by positivity
    have hQ : 0 ≤ (-lam)⁻¹ := by positivity
    have hA : 0 ≤ K * Real.exp (1 / 2) := by positivity
    set A := K * Real.exp (1 / 2)
    set P := T * Real.exp (Φ / T)
    have h := add_nonneg (mul_nonneg hA hB) (mul_nonneg hA (mul_nonneg (add_nonneg hQ hB) hP))
    calc A * (-lam)⁻¹ ≤ A * (-lam)⁻¹ + (A * (12 / c₀ ^ 2) +
          A * (((-lam)⁻¹ + 12 / c₀ ^ 2) * P)) := le_add_of_nonneg_right h
      _ = _ := by ring
  · -- the exponent is at most `Φ* − c₀`
    have hpt' : ∀ y ∈ Ι 0 (y₀ / T), ‖z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
        K * Real.exp (1 / 2) * (Real.exp (Φ / T) * (4 * T ^ 2 / c₀ ^ 2)) := fun y hy ↦ by
      refine (hpt y hy).trans ?_
      gcongr
      have hy' : |T * y| ≤ |y₀| := by
        rcases le_total 0 y₀ with h | h
        · rw [uIoc_of_le (by positivity)] at hy
          rw [abs_of_pos (mul_pos hT hy.1), abs_of_nonneg h]
          have := hy.2; rwa [le_div_iff₀' hT] at this
        · rw [uIoc_of_ge (div_nonpos_of_nonpos_of_nonneg h hT.le)] at hy
          rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hT.le hy.2), abs_of_nonpos h]
          have := hy.1; rw [div_lt_iff₀' hT] at this; linarith
      calc Real.exp (|T * y| * lam / T) ≤ Real.exp ((Φ - c₀) / T) := by
            gcongr
            calc |T * y| * lam ≤ |y₀| * lam := by gcongr
              _ = 3 * y₀ ^ 2 / 4 - 2 * π * α * y₀ := by rw [hlam, hαy', ← sq_abs]; ring
              _ ≤ Φ - c₀ := hVi
        _ = Real.exp (Φ / T) * Real.exp (-(c₀ / T)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (Φ / T) * (4 / (c₀ / T) ^ 2) := by
            gcongr; exact z10_exp_neg_le_sq (by positivity)
        _ = _ := by field_simp
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt').trans ?_
    have hl3 : |y₀ / T - 0| ≤ 3 / T := by
      rw [sub_zero, abs_div, abs_of_pos hT]; gcongr
    calc K * Real.exp (1 / 2) * (Real.exp (Φ / T) * (4 * T ^ 2 / c₀ ^ 2)) * |y₀ / T - 0| ≤
          K * Real.exp (1 / 2) * (Real.exp (Φ / T) * (4 * T ^ 2 / c₀ ^ 2)) * (3 / T) := by
          gcongr
      _ = K * Real.exp (1 / 2) * (12 / c₀ ^ 2) * (T * Real.exp (Φ / T)) := by
          field_simp; ring
      _ ≤ _ := by
          have hQ : 0 ≤ |lam|⁻¹ := by positivity
          have hA : 0 ≤ K * Real.exp (1 / 2) := by positivity
          have hP : 0 ≤ T * Real.exp (Φ / T) := by positivity
          have hB : 0 ≤ 12 / c₀ ^ 2 := by positivity
          set A := K * Real.exp (1 / 2)
          set P := T * Real.exp (Φ / T)
          have h := add_nonneg (mul_nonneg hA (add_nonneg hQ hB)) (mul_nonneg hA (mul_nonneg hQ hP))
          calc A * (12 / c₀ ^ 2) * P ≤ A * (12 / c₀ ^ 2) * P +
                (A * (|lam|⁻¹ + 12 / c₀ ^ 2) + A * (|lam|⁻¹ * P)) := le_add_of_nonneg_right h
            _ = _ := by ring

set_option maxHeartbeats 1000000 in
-- the proof assembles all the estimates in one context
/-- **Theorem 241 (a)**, with `ζ` a primitive `m`-th root of unity and `z^m = e^{2πiα}`. -/
theorem z10_thm241a_aux {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {α : ℝ}
    (hα : |α| < 1 / 2) {w : ℂ} (hw : w ^ 2 + w = cexp (-(2 * π * I * α))) (hw1 : ‖w‖ < 1)
    {z : ℂ} (hz : ‖z‖ = 1) (hzm : z ^ m = cexp (2 * π * I * α)) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz z (ζ * cexp (-(t : ℂ))) -
        (2 * π / ((m : ℂ) ^ 2 * t * ((1 + 2 * w) / (1 + w)))) ^ (1 / 2 : ℂ) *
          cexp (z10_V α (z10_Xs w) / ((m : ℂ) ^ 2 * t)) *
          (zf_g m ζ (cexp (-z10_Xs w / m)) * zf_Wc m ζ z (cexp (-z10_Xs w / m)) 0)‖ ≤
        C * (√t * Real.exp ((z10_V α (z10_Xs w)).re / ((m : ℝ) ^ 2 * t)) + 1) := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨C₀, t₀₀, ht₀₀, hmain⟩ := z10_main hodd hζ
  obtain ⟨CL, T₁, hT₁, hlap⟩ := z10_laplace hodd hζ hα hw hw1 hz
  obtain ⟨K', t₁, hK', ht₁, hV⟩ := z10_bound_V hodd hζ
  obtain ⟨Cv, t₂, ht₂, hvert⟩ := z10_vert hodd hζ hα hw hw1
  obtain ⟨hs0, hslog, hy3, hcos, hαy, -⟩ := z10_Xs_facts hα hw hw1
  obtain ⟨-, -, -, h1w, hre2, -⟩ := z10_w_facts hw hw1
  set Xs := z10_Xs w with hXsd
  set s₀ := Xs.re with hs₀d
  set y₀ := Xs.im with hy₀d
  have hXs : Xs = (s₀ : ℂ) + (y₀ : ℂ) * I := (Complex.re_add_im Xs).symm
  have hy₀π : |y₀| < π := by linarith [Real.pi_pos]
  have hy₀3 : |y₀| ≤ 3 := by linarith [Real.pi_lt_d2]
  have hlog2 : Real.log 2 < 7 / 10 := by
    have := Real.log_two_lt_d9; linarith
  set β := (1 + 2 * w) / (1 + w) with hβd
  have hβ0 : β ≠ 0 := by
    have h1 : 1 + 2 * w ≠ 0 := fun h ↦ by rw [h] at hre2; simp at hre2
    have h2 : 1 + w ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1w; linarith
    exact div_ne_zero h1 h2
  have hπβ : 2 * π / β ≠ 0 := div_ne_zero (by simp [Real.pi_ne_zero]) hβ0
  set G := ‖(2 * π / β) ^ (1 / 2 : ℂ)‖ with hGd
  set Φ := (z10_V α Xs).re with hΦd
  set δ := s₀ / 2 with hδd
  set κ := 2 / 5 * δ ^ 2 with hκd
  have hκ : 0 < κ := by positivity
  have hc : (z8_U1 ((s₀ : ℂ) + y₀ * I)).re = 0 := by
    rw [← hXs, hXsd, z10_U1_Xs hα hw hw1]; simp
  refine ⟨|C₀| + |Cv| + m * (72 * K' / κ ^ 2 + G * |CL| + |Cv|),
    min (min t₀₀ (min t₁ t₂)) (min (T₁ / (2 * (m : ℝ) ^ 2)) (min (1 / (m : ℝ) ^ 2)
      (s₀ / (m : ℝ) ^ 2))), by
      refine lt_min (lt_min ht₀₀ (lt_min ht₁ ht₂)) (lt_min (by positivity)
        (lt_min (by positivity) (by positivity))), fun t ht ht0 ↦ ?_⟩
  have htt₀ : t ≤ t₀₀ := ht0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htt₁ : t ≤ t₁ :=
    ht0.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htt₂ : t ≤ t₂ :=
    ht0.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have htT₁ : t ≤ T₁ / (2 * (m : ℝ) ^ 2) := ht0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht1 : t ≤ 1 / (m : ℝ) ^ 2 :=
    ht0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hts : t ≤ s₀ / (m : ℝ) ^ 2 :=
    ht0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT : 0 < T := by positivity
  have hTT₁ : T < T₁ := by
    rw [le_div_iff₀ (by positivity)] at htT₁; rw [hTd]; nlinarith
  have hT1 : T ≤ 1 := by rw [le_div_iff₀ (by positivity)] at ht1; rw [hTd]; linarith
  have hTs : T ≤ s₀ := by rw [le_div_iff₀ (by positivity)] at hts; rw [hTd]; linarith
  have hTc : (m : ℂ) ^ 2 * (t : ℂ) = ((T : ℝ) : ℂ) := by rw [hTd]; push_cast; ring
  have hsqT : √T ≤ 1 := Real.sqrt_le_one.mpr hT1
  have hTsq : T ≤ √T := by
    have := Real.sq_sqrt hT.le
    nlinarith [Real.sqrt_nonneg T]
  set E := Real.exp (Φ / T) with hEd
  have hE0 : 0 < E := Real.exp_pos _
  -- the pieces
  have hM := hmain t ht htt₀ z hz α hα.le hzm y₀ hy₀3
  have hVt := hvert t ht htt₂ z hz
  obtain ⟨e, he, hW⟩ := hlap t ht hTT₁
  clear hmain hlap hvert
  set J := ⌈7 / T⌉₊ with hJd
  have hJ7 : 7 ≤ T * J := by
    have := Nat.le_ceil (7 / T); rw [← hJd, div_le_iff₀ hT] at this; linarith
  have hJ8 : T * J ≤ 8 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 7 / T by positivity)
    rw [← hJd] at this
    have h2 : T * J < T * (7 / T + 1) := mul_lt_mul_of_pos_left this hT
    rw [mul_add, mul_div_cancel₀ _ hT.ne', mul_one] at h2
    linarith
  set g : ℝ → ℂ := fun x ↦ z10_F m ζ t z α (x + ((y₀ / T : ℝ) : ℂ) * I) with hgd
  have hgc : ∀ x : ℝ, 0 ≤ x → ContinuousAt g x := fun x hx ↦
    ContinuousAt.comp (g := z10_F m ζ t z α) (f := fun x : ℝ ↦ (x : ℂ) + ((y₀ / T : ℝ) : ℂ) * I)
      (z10_contAt_F hm hζ.pow_eq_one ht z α (by simpa using hx)) (by fun_prop)
  have hgi : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable g volume a b := fun a b ha hb ↦
    ContinuousOn.intervalIntegrable fun x hx ↦ (hgc x (by
      rcases le_total a b with h | h
      · rw [uIcc_of_le h] at hx; linarith [hx.1]
      · rw [uIcc_of_ge h] at hx; linarith [hx.1])).continuousWithinAt
  set p := (s₀ - δ) / T with hpd
  set q := (s₀ + δ) / T with hqd
  have hp : 1 / 2 ≤ p := by rw [hpd, le_div_iff₀ hT, hδd]; linarith
  have hpq : p ≤ q := by rw [hpd, hqd]; gcongr; linarith
  have hq : q ≤ J + 1 / 2 := by
    rw [hqd, div_le_iff₀ hT, hδd, show ((J : ℝ) + 1 / 2) * T = T * J + T / 2 by ring]
    linarith only [hJ7, hslog, hlog2, hT]
  have hsplit : (∫ x in (1 / 2 : ℝ)..(J + 1 / 2), g x) =
      (∫ x in (1 / 2 : ℝ)..p, g x) + (∫ x in p..q, g x) + ∫ x in q..(J + 1 / 2), g x := by
    rw [integral_add_adjacent_intervals (hgi _ _ (by norm_num) (by linarith))
      (hgi _ _ (by linarith) (by linarith)),
      integral_add_adjacent_intervals (hgi _ _ (by norm_num) (by linarith))
      (hgi _ _ (by linarith) (by linarith))]
  -- the sides
  have hside : ∀ x : ℝ, 0 ≤ x → δ ≤ |T * x - s₀| → ‖g x‖ ≤ K' * (E * (4 * T ^ 2 / κ ^ 2)) :=
    fun x hx hxd ↦ by
      have e1 : (m : ℂ) ^ 2 * t * ((x : ℂ) + ((y₀ / T : ℝ) : ℂ) * I) =
          ((T * x : ℝ) : ℂ) + (y₀ : ℂ) * I := by
        rw [hTc]; apply Complex.ext <;> simp; field_simp
      have h := hV t ht htt₁ z hz α ((x : ℂ) + ((y₀ / T : ℝ) : ℂ) * I)
        (by
          rw [e1]
          simp only [ofReal_mul, add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re,
            I_im, mul_one, sub_self, add_zero]
          positivity) (by rw [e1]; simpa using hy₀3)
      rw [e1, ← hTd] at h
      refine h.trans ?_
      gcongr
      have hcc := z10_concave hy₀π hcos.le hs0.le hc (s := T * x) (by positivity)
      rw [← hXs] at hcc
      have hVre : (z10_V α (((T * x : ℝ) : ℂ) + (y₀ : ℂ) * I)).re ≤ Φ - κ := by
        rw [hΦd, z10_V_re, z10_V_re]
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          zero_add]
        have : δ ^ 2 ≤ (T * x - s₀) ^ 2 := by
          rw [← sq_abs (T * x - s₀)]; gcongr
        rw [hκd]; nlinarith
      calc Real.exp ((z10_V α (((T * x : ℝ) : ℂ) + (y₀ : ℂ) * I)).re / T) ≤
            Real.exp ((Φ - κ) / T) := by gcongr
        _ = E * Real.exp (-(κ / T)) := by rw [hEd, ← Real.exp_add]; congr 1; ring
        _ ≤ E * (4 / (κ / T) ^ 2) := by gcongr; exact z10_exp_neg_le_sq (by positivity)
        _ = E * (4 * T ^ 2 / κ ^ 2) := by field_simp
  clear hV
  have hS1 : ‖∫ x in (1 / 2 : ℝ)..p, g x‖ ≤ 36 * K' / κ ^ 2 * T * E := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := K' * (E * (4 * T ^ 2 / κ ^ 2))) fun x hx ↦ ?_).trans ?_
    · rw [uIoc_of_le hp] at hx
      refine hside x (by linarith [hx.1]) ?_
      have : T * x ≤ s₀ - δ := by have := hx.2; rwa [hpd, le_div_iff₀' hT] at this
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hl : |p - 1 / 2| ≤ 9 / T := by
        rw [abs_of_nonneg (by linarith), hpd, hδd]
        rw [sub_le_iff_le_add, div_le_iff₀ hT]
        have : 9 / T * T = 9 := div_mul_cancel₀ _ hT.ne'
        nlinarith
      calc K' * (E * (4 * T ^ 2 / κ ^ 2)) * |p - 1 / 2| ≤ K' * (E * (4 * T ^ 2 / κ ^ 2)) *
            (9 / T) := by gcongr
        _ = _ := by field_simp; ring
  have hS2 : ‖∫ x in q..(J + 1 / 2), g x‖ ≤ 36 * K' / κ ^ 2 * T * E := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := K' * (E * (4 * T ^ 2 / κ ^ 2))) fun x hx ↦ ?_).trans ?_
    · rw [uIoc_of_le hq] at hx
      have hq0 : 0 ≤ q := by linarith
      refine hside x (by linarith [hx.1]) ?_
      have : s₀ + δ < T * x := by have := hx.1; rwa [hqd, div_lt_iff₀' hT] at this
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hl : |(J : ℝ) + 1 / 2 - q| ≤ 9 / T := by
        have hq0 : 0 ≤ q := by linarith
        rw [abs_of_nonneg (by linarith), le_div_iff₀ hT]
        nlinarith
      calc K' * (E * (4 * T ^ 2 / κ ^ 2)) * |(J : ℝ) + 1 / 2 - q| ≤
            K' * (E * (4 * T ^ 2 / κ ^ 2)) * (9 / T) := by gcongr
        _ = _ := by field_simp; ring
  -- the window
  have hW' : (∫ x in p..q, g x) = (2 * π / ((T : ℂ) * β)) ^ (1 / 2 : ℂ) *
      cexp (z10_V α Xs / (T : ℂ)) * (z10_aS m ζ z Xs 0 + e) := by
    have e1 : (2 * π * (T : ℂ) / β) = (T : ℂ) * (2 * π / β) := by ring
    have e2 : 2 * π / ((T : ℂ) * β) = ((T⁻¹ : ℝ) : ℂ) * (2 * π / β) := by
      push_cast; field_simp
    have e3 : ((T : ℂ))⁻¹ * (√T : ℂ) = ((√(T⁻¹) : ℝ) : ℂ) := by
      rw [Real.sqrt_inv]; push_cast
      have : (√T : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hT).ne'
      have h2 : (T : ℂ) = (√T : ℂ) ^ 2 := by
        rw [← ofReal_pow, Real.sq_sqrt hT.le]
      rw [h2]; field_simp
    rw [hgd]
    simp only
    rw [hW, e1, e2, z10_cpow_half_mul hT hπβ, z10_cpow_half_mul (inv_pos.2 hT) hπβ,
      ← mul_assoc, e3]
  have ha0 : z10_aS m ζ z Xs 0 = zf_g m ζ (cexp (-Xs / m)) * zf_Wc m ζ z (cexp (-Xs / m)) 0 := by
    rw [z10_aS]
    simp only [add_zero]
    exact z10_sum_a hodd hζ z hs0 hy₀π
  have hWL : ‖(∫ x in p..q, g x) - (2 * π / ((T : ℂ) * β)) ^ (1 / 2 : ℂ) *
      cexp (z10_V α Xs / (T : ℂ)) * (zf_g m ζ (cexp (-Xs / m)) *
        zf_Wc m ζ z (cexp (-Xs / m)) 0)‖ ≤ G * |CL| * √T * E := by
    rw [hW', ← ha0, mul_add, add_sub_cancel_left, norm_mul, norm_mul]
    have e2 : 2 * π / ((T : ℂ) * β) = ((T⁻¹ : ℝ) : ℂ) * (2 * π / β) := by
      push_cast; field_simp
    rw [e2, z10_cpow_half_mul (inv_pos.2 hT) hπβ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), ← hGd, Complex.norm_exp, div_ofReal_re, ← hΦd]
    have hsq : √(T⁻¹) * T = √T := by
      rw [Real.sqrt_inv]
      have := Real.sq_sqrt hT.le
      have h0 : 0 < √T := Real.sqrt_pos.2 hT
      field_simp; linarith
    have he' : ‖e‖ ≤ |CL| * T := he.trans (by gcongr; exact le_abs_self CL)
    calc √(T⁻¹) * G * E * ‖e‖ ≤ √(T⁻¹) * G * E * (|CL| * T) := by gcongr
      _ = G * |CL| * (√(T⁻¹) * T) * E := by ring
      _ = _ := by rw [hsq]
  -- assemble
  have hmain' : ‖Fz z (ζ * cexp (-(t : ℂ))) - ((∫ x in (1 / 2 : ℝ)..(J + 1 / 2), g x) +
      I * ∫ y in (0 : ℝ)..(y₀ / T), z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I))‖ ≤ C₀ := hM
  have hL : (2 * π / ((m : ℂ) ^ 2 * t * β)) ^ (1 / 2 : ℂ) *
      cexp (z10_V α Xs / ((m : ℂ) ^ 2 * t)) = (2 * π / ((T : ℂ) * β)) ^ (1 / 2 : ℂ) *
        cexp (z10_V α Xs / (T : ℂ)) := by rw [hTc]
  rw [hL]
  set Lm := (2 * π / ((T : ℂ) * β)) ^ (1 / 2 : ℂ) * cexp (z10_V α Xs / (T : ℂ)) *
    (zf_g m ζ (cexp (-Xs / m)) * zf_Wc m ζ z (cexp (-Xs / m)) 0)
  set Vi := ∫ y in (0 : ℝ)..(y₀ / T), z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I)
  set F := Fz z (ζ * cexp (-(t : ℂ)))
  rw [hsplit] at hmain'
  set S1 := ∫ x in (1 / 2 : ℝ)..p, g x
  set W := ∫ x in p..q, g x
  set S2 := ∫ x in q..(J + 1 / 2), g x
  have hid : F - Lm = (F - (S1 + W + S2 + I * Vi)) + S1 + S2 + (W - Lm) + I * Vi := by ring
  have hsqt : √T = m * √t := by
    rw [hTd, Real.sqrt_mul (by positivity), Real.sqrt_sq hm'.le]
  have hVi : ‖I * Vi‖ ≤ |Cv| + |Cv| * √T * E := by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine hVt.trans ?_
    have : T * E ≤ √T * E := by gcongr
    have h1 : Cv * (1 + T * E) ≤ |Cv| * (1 + T * E) := by
      gcongr; exact le_abs_self Cv
    nlinarith [abs_nonneg Cv, mul_le_mul_of_nonneg_left this (abs_nonneg Cv)]
  rw [hid]
  have h1 := norm_add_le (F - (S1 + W + S2 + I * Vi) + S1 + S2 + (W - Lm)) (I * Vi)
  have h2 := norm_add_le (F - (S1 + W + S2 + I * Vi) + S1 + S2) (W - Lm)
  have h3 := norm_add_le (F - (S1 + W + S2 + I * Vi) + S1) S2
  have h4 := norm_add_le (F - (S1 + W + S2 + I * Vi)) S1
  have hC0 : C₀ ≤ |C₀| := le_abs_self C₀
  have hTE : T * E ≤ √T * E := by gcongr
  have hK0 : 0 ≤ 36 * K' / κ ^ 2 := by positivity
  have hsE : √T * E = m * (√t * E) := by rw [hsqt]; ring
  have hfin : ‖F - (S1 + W + S2 + I * Vi)‖ + ‖S1‖ + ‖S2‖ + ‖W - Lm‖ + ‖I * Vi‖ ≤
      (|C₀| + |Cv|) + (72 * K' / κ ^ 2 + G * |CL| + |Cv|) * (√T * E) := by
    have h72 : 0 ≤ 72 * K' / κ ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hTE h72
    refine (add_le_add (add_le_add (add_le_add (add_le_add hmain' hS1) hS2) hWL) hVi).trans ?_
    have e1 : C₀ + 36 * K' / κ ^ 2 * T * E + 36 * K' / κ ^ 2 * T * E + G * |CL| * √T * E +
        (|Cv| + |Cv| * √T * E) =
        C₀ + |Cv| + 72 * K' / κ ^ 2 * (T * E) + (G * |CL| + |Cv|) * (√T * E) := by ring
    have e2 : (|C₀| + |Cv|) + (72 * K' / κ ^ 2 + G * |CL| + |Cv|) * (√T * E) =
        |C₀| + |Cv| + 72 * K' / κ ^ 2 * (√T * E) + (G * |CL| + |Cv|) * (√T * E) := by ring
    rw [e1, e2]
    linarith only [this, hC0]
  rw [hsE] at hfin
  have hsE0 : 0 ≤ √t * E := by positivity
  have hA : 0 ≤ |C₀| + |Cv| := by positivity
  have hB : 0 ≤ (72 * K' / κ ^ 2 + G * |CL| + |Cv|) := by positivity
  calc ‖F - (S1 + W + S2 + I * Vi) + S1 + S2 + (W - Lm) + I * Vi‖ ≤
        ‖F - (S1 + W + S2 + I * Vi)‖ + ‖S1‖ + ‖S2‖ + ‖W - Lm‖ + ‖I * Vi‖ := by
        linarith only [h1, h2, h3, h4]
    _ ≤ (|C₀| + |Cv|) + (72 * K' / κ ^ 2 + G * |CL| + |Cv|) * (m * (√t * E)) := hfin
    _ ≤ (|C₀| + |Cv| + m * (72 * K' / κ ^ 2 + G * |CL| + |Cv|)) * (√t * E + 1) := by
        have := mul_nonneg hA hsE0
        have e : (|C₀| + |Cv| + m * (72 * K' / κ ^ 2 + G * |CL| + |Cv|)) * (√t * E + 1) =
            (|C₀| + |Cv|) + (72 * K' / κ ^ 2 + G * |CL| + |Cv|) * (m * (√t * E)) +
            ((|C₀| + |Cv|) * (√t * E) + m * (72 * K' / κ ^ 2 + G * |CL| + |Cv|)) := by ring
        rw [e]
        have : 0 ≤ (m : ℝ) * (72 * K' / κ ^ 2 + G * |CL| + |Cv|) := by positivity
        linarith only [this, mul_nonneg hA hsE0]

/-- **Theorem 241 (a)** of v231: for odd `m`, `gcd(h, m) = 1`, `ζ = e^{2πih/m}`, `z = e^{2πia}`,
`α = m·a − N` with `|α| < ½`, `w` the root of `w² + w = e^{−2πiα}` with `|w| < 1`,
`X* = −log w`, `y = e^{−X*/m}`, `β = (1 + 2w)/(1 + w)`: as `t → 0⁺`,
`F(z; ζe^{−t}) = (2π/(m²tβ))^{1/2}e^{V_α(X*)/(m²t)}(𝔤(y)A + O(t)) + O(1)`, stated as
`|F(z; ζe^{−t}) − (2π/(m²tβ))^{1/2}e^{V_α(X*)/(m²t)}𝔤(y)A| ≤ C(t^{1/2}e^{Re V_α(X*)/(m²t)} + 1)`
for `0 < t ≤ t₀`.

[formalises: v231 Theorem 241 (a)]

Scope: every `z` on the unit circle with `|α| < ½` (`z = 1` is `α = 0`, also covered by
`theorem241_a_one`); `V_α` is `z10_V α`, `X*` is `z10_Xs w = −log w` (principal), `𝔤(y)` is
`zf_g` and `A = A(h/m; z)` is `zf_Wc m ζ z y 0`, the powers principal; `F(z; q)` is `Fz z`.
The summation formula Lemma P301 of v231 is replaced by the boundary integral of
`F_z(x)/(e^{2πix} − 1)` over a rectangle (`QSeries.Analytic.sum_eq_shifted_contour`) and Cauchy's
theorem; Lemma P300 and the parts of Lemma P302 used (the saddle `V_α′(X*) = 0`, `U″(X*) = −β`,
concavity along horizontal lines, the bounds (d), (e)) are proved here (`MockTheta/Z10U.lean`,
`Z10P300.lean`, `Z10Saddle.lean`); Lemmas P185 and P188 of v189 are `lemmaP185`, `lemmaP188`. -/
theorem theorem241_a {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) {a : ℝ} {N : ℤ}
    (hα : |m * a - N| < 1 / 2) {w : ℂ}
    (hw : w ^ 2 + w = cexp (-(2 * π * I * ((m * a - N : ℝ) : ℂ)))) (hw1 : ‖w‖ < 1) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ))) -
        (2 * π / ((m : ℂ) ^ 2 * t * ((1 + 2 * w) / (1 + w)))) ^ (1 / 2 : ℂ) *
          cexp (z10_V (m * a - N) (z10_Xs w) / ((m : ℂ) ^ 2 * t)) *
          (zf_g m ζ (cexp (-z10_Xs w / m)) *
            zf_Wc m ζ (cexp (2 * π * I * a)) (cexp (-z10_Xs w / m)) 0)‖ ≤
        C * (√t * Real.exp ((z10_V (m * a - N) (z10_Xs w)).re / ((m : ℝ) ^ 2 * t)) + 1) := by
  have hζ : IsPrimitiveRoot ζ m :=
    hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hodd.pos.ne' hcop
  refine z10_thm241a_aux hodd hζ hα hw hw1 ?_ ?_
  · rw [show 2 * π * I * (a : ℂ) = ((2 * π * a : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  · rw [← Complex.exp_nat_mul]
    have e : (m : ℂ) * (2 * π * I * a) = 2 * π * I * ((m * a - N : ℝ) : ℂ) + N * (2 * π * I) := by
      push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end MockTheta.Z10
