module

public import MockTheta.N77AA3Lap
public import MockTheta.N77AA1P400a
import Mathlib.Tactic

/-!
# v284 Theorem 327: the integral over the whole line through the saddle

`n77_aa3_line_laplace`: for a critical point `X*` of `V_α` with `|Im X*| ≤ 2π/3`,
`∫_ℝ F(x + iy*/T) dx = T⁻¹(2πT/β)^{1/2}e^{V_α(X*)/T}(Σ_r z^r𝔞_r(X*) + e)`, `|e| ≤ CT`,
`β = −U″(X*)`: the window `|s − s*| ≤ 1` by Lemma P188 (`n77_aa3_window`), the two tails by
`Re V_α(s + iy*) ≤ Re V_α(X*) − (3/8)(s − s*)²` (`n77_aa3_line_le`) and `n77_aa3_gauss`.
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z10 MockTheta.N76 MockTheta.N44

/-- `√(8π/T)·T = 2√b·√(2πT/b)`. -/
lemma n77_aa3_sqrt_id {T b : ℝ} (hT : 0 < T) (hb : 0 < b) :
    √(8 * π / T) * T = 2 * √b * √(2 * π * T / b) := by
  have h4 : √4 = (2 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc √(8 * π / T) * T = √(8 * π / T) * √(T ^ 2) := by rw [Real.sqrt_sq hT.le]
    _ = √(8 * π / T * T ^ 2) := (Real.sqrt_mul (by positivity) _).symm
    _ = √(4 * b * (2 * π * T / b)) := by congr 1; field_simp; ring
    _ = √4 * √b * √(2 * π * T / b) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    _ = 2 * √b * √(2 * π * T / b) := by rw [h4]

/-- `e^{−u} ≤ 4/u²` for `u > 0`. -/
lemma n77_aa3_exp_neg_le_sq {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ 4 / u ^ 2 := by
  have h1 := Real.add_one_le_exp (u / 2)
  have h2 : Real.exp u = Real.exp (u / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : u ^ 2 / 4 ≤ Real.exp u := by rw [h2]; nlinarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
  linarith

/-- An exponentially smaller term, relative to `T⁻¹√(2πT/b)e^{Φ/T}`, is `O(T)`. -/
lemma n77_aa3_ratio {T D g Φ b : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hg : 0 < g) (hb : 0 < b)
    (hD : 0 ≤ D) {R : ℂ} (hR : ‖R‖ ≤ D * Real.exp ((Φ - g) / T) * √(8 * π / T)) :
    ‖R‖ / (T⁻¹ * √(2 * π * T / b) * Real.exp (Φ / T)) ≤ 8 * D * √b / g ^ 2 * T := by
  have hp : 0 < √(2 * π * T / b) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_iff₀ (by positivity)]
  refine hR.trans ?_
  have he : Real.exp ((Φ - g) / T) = Real.exp (Φ / T) * Real.exp (-(g / T)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp : Real.exp (-(g / T)) ≤ 4 / (g / T) ^ 2 := n77_aa3_exp_neg_le_sq (by positivity)
  have hs := n77_aa3_sqrt_id hT hb
  have hs' : √(8 * π / T) = 2 * √b * √(2 * π * T / b) / T := by
    rw [eq_div_iff hT.ne', hs]
  rw [he, hs']
  have e1 : 4 / (g / T) ^ 2 = 4 * T ^ 2 / g ^ 2 := by field_simp
  rw [e1] at hexp
  have hE := Real.exp_pos (Φ / T)
  have hsb := Real.sqrt_nonneg b
  calc D * (Real.exp (Φ / T) * Real.exp (-(g / T))) * (2 * √b * √(2 * π * T / b) / T) ≤
      D * (Real.exp (Φ / T) * (4 * T ^ 2 / g ^ 2)) * (2 * √b * √(2 * π * T / b) / T) := by
        gcongr
    _ = 8 * D * √b / g ^ 2 * T * (T * (T⁻¹ * √(2 * π * T / b) * Real.exp (Φ / T))) := by
        field_simp; ring
    _ ≤ 8 * D * √b / g ^ 2 * T * (T⁻¹ * √(2 * π * T / b) * Real.exp (Φ / T)) := by
        have h0 : 0 ≤ 8 * D * √b / g ^ 2 * T := by positivity
        have h1 : 0 ≤ T⁻¹ * √(2 * π * T / b) * Real.exp (Φ / T) := by positivity
        have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h1 hT1) h0
        linarith

/-- `‖T⁻¹(2πT/β)^{1/2}e^{V/T}‖ = T⁻¹√(2πT/|β|)e^{Re V/T}`. -/
lemma n77_aa3_norm_pref {T : ℝ} (hT : 0 < T) {β : ℂ} (hβ : β ≠ 0) (V : ℂ) :
    ‖((T : ℝ) : ℂ)⁻¹ * (2 * π * ((T : ℝ) : ℂ) / β) ^ (1 / 2 : ℂ) * cexp (V / ((T : ℝ) : ℂ))‖ =
      T⁻¹ * √(2 * π * T / ‖β‖) * Real.exp (V.re / T) := by
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.le,
    Complex.norm_exp, div_ofReal_re]
  congr 2
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real,
    Real.sqrt_eq_rpow]
  congr 1
  simp [norm_div, abs_of_pos hT, abs_of_pos Real.pi_pos]

/-- `Re(−U″(X)) ≥ 3/2 − √3/3 > 0` for `|Im X| ≤ 2π/3`. -/
lemma n77_aa3_beta_re {X : ℂ} (hy : |X.im| ≤ 2 * π / 3) : 3 / 4 < (-z8_U2 X).re := by
  have h := n77_aa1_re_U2_le (s := X.re) hy
  rw [Complex.re_add_im] at h
  rw [neg_re]
  linarith [n77_aa1_const_gt]

set_option maxHeartbeats 1000000 in
-- window and tails are assembled in one context
/-- **Laplace's method on the whole line** `Im X = y*` through a critical point `X*` of `V_α`
with `|Im X*| ≤ 2π/3`. -/
theorem n77_aa3_line_laplace {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    {α : ℝ} {Xs : ℂ} (hU1 : z8_U1 Xs = -(2 * π * I * α)) (hy : |Xs.im| ≤ 2 * π / 3)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ C t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ → ∃ e : ℂ,
      ‖e‖ ≤ C * ((m : ℝ) ^ 2 * t) ∧
      ∫ x : ℝ, n77_aa3_F m ζ t z α (x + ((Xs.im / ((m : ℝ) ^ 2 * t) : ℝ) : ℂ) * I) =
        (((m : ℝ) ^ 2 * t : ℝ) : ℂ)⁻¹ *
          (2 * π * (((m : ℝ) ^ 2 * t : ℝ) : ℂ) / (-z8_U2 Xs)) ^ (1 / 2 : ℂ) *
          cexp (z10_V α Xs / (((m : ℝ) ^ 2 * t : ℝ) : ℂ)) * (z10_aS m ζ z Xs 0 + e) := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hπ := Real.pi_pos
  obtain ⟨CW, T₁, hT₁, hW⟩ := n77_aa3_window hodd hζ hU1 hy hz
  obtain ⟨K, t₀, hK, ht₀, hb⟩ := n77_aa3_bound hodd hζ
  obtain ⟨t₀', ht₀', hdec⟩ := n77_aa3_decay hodd hζ
  set β := -z8_U2 Xs with hβd
  have hβre := n77_aa3_beta_re hy
  have hβ0 : β ≠ 0 := fun h ↦ by rw [← hβd, h, zero_re] at hβre; linarith
  have hβn : 0 < ‖β‖ := norm_pos_iff.2 hβ0
  set s₀ := Xs.re with hs₀
  set y₀ := Xs.im with hy₀
  set Φ := (z10_V α Xs).re with hΦ
  set D := K * Real.exp (2 * |s₀| + 8) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨|CW| + 8 * D * √‖β‖ / (1 / 8) ^ 2,
    min (min t₀ t₀') (min (T₁ / (2 * (m : ℝ) ^ 2)) (1 / (m : ℝ) ^ 2)),
    lt_min (lt_min ht₀ ht₀') (lt_min (by positivity) (by positivity)), fun t ht htt ↦ ?_⟩
  have ht1 : t ≤ t₀ := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : t ≤ t₀' := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht3 : t ≤ T₁ / (2 * (m : ℝ) ^ 2) := htt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht4 : t ≤ 1 / (m : ℝ) ^ 2 := htt.trans ((min_le_right _ _).trans (min_le_right _ _))
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT : 0 < T := by positivity
  have hTT₁ : T < T₁ := by
    rw [le_div_iff₀ (by positivity)] at ht3; rw [hTd]; nlinarith
  have hT1 : T ≤ 1 := by rw [le_div_iff₀ (by positivity)] at ht4; rw [hTd]; linarith
  obtain ⟨eW, heW, hWeq⟩ := hW t ht hTT₁
  obtain ⟨Cd, hCd⟩ := hdec t ht ht2 z hz α
  set h : ℝ → ℂ := fun x ↦ n77_aa3_F m ζ t z α (x + ((y₀ / T : ℝ) : ℂ) * I) with hhd
  have hyT : |y₀ / T| ≤ 2 * π / 3 / T := by
    rw [abs_div, abs_of_pos hT]; gcongr
  have hstrip : ∀ x : ℝ, (x : ℂ) + ((y₀ / T : ℝ) : ℂ) * I ∈ n76_strip m t := fun x ↦ by
    change |(m : ℝ) ^ 2 * t * ((x : ℂ) + ((y₀ / T : ℝ) : ℂ) * I).im| < π
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, zero_add,
      add_zero]
    rw [← hTd, mul_div_cancel₀ _ hT.ne']; linarith
  have hhi : Integrable h := by
    refine n77_aa1_integrable_line (g := n77_aa3_F m ζ t z α) (K := Cd)
      (fun x ↦ ((n77_aa3_F_diff hodd hζ.pow_eq_one ht z α).differentiableAt
        ((n76_isOpen_strip m t).mem_nhds (hstrip x))).continuousAt) (fun x ↦ ?_)
    have := hCd ((x : ℂ) + ((y₀ / T : ℝ) : ℂ) * I) (by
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, zero_add,
        add_zero]
      exact hyT)
    simpa using this
  -- the split
  set a := (s₀ - 1) / T with had
  set b := (s₀ + 1) / T with hbd
  have hab : a ≤ b := by rw [had, hbd]; gcongr; linarith
  have hsplit : ∫ x : ℝ, h x = (∫ x in a..b, h x) + ∫ x : ℝ, (Ioc a b)ᶜ.indicator h x := by
    rw [intervalIntegral.integral_of_le hab,
      MeasureTheory.integral_indicator measurableSet_Ioc.compl,
      integral_add_compl measurableSet_Ioc hhi]
  have hWeq' : (∫ x in a..b, h x) = (((m : ℝ) ^ 2 * t : ℝ) : ℂ)⁻¹ *
      (2 * π * (((m : ℝ) ^ 2 * t : ℝ) : ℂ) / β) ^ (1 / 2 : ℂ) *
      cexp (z10_V α Xs / (((m : ℝ) ^ 2 * t : ℝ) : ℂ)) * (z10_aS m ζ z Xs 0 + eW) := hWeq
  -- the tails
  have htail : ‖∫ x : ℝ, (Ioc a b)ᶜ.indicator h x‖ ≤
      D * Real.exp ((Φ - 1 / 8) / T) * √(8 * π / T) := by
    have hg := n77_aa3_gauss (c := Φ - 1 / 8) (s₀ := s₀) hT hT1 hK
      (g := (Ioc a b)ᶜ.indicator h) (fun x ↦ ?_)
    · refine hg.trans_eq ?_
      rw [hD, show (Φ - 1 / 8) / T + 2 * |s₀| + 8 = (Φ - 1 / 8) / T + (2 * |s₀| + 8) by ring,
        Real.exp_add]
      ring
    by_cases hx : x ∈ (Ioc a b)ᶜ
    · rw [indicator_of_mem hx]
      have hX : (m : ℂ) ^ 2 * t * ((x : ℂ) + ((y₀ / T : ℝ) : ℂ) * I) =
          ((T * x : ℝ) : ℂ) + y₀ * I := by
        have : (m : ℂ) ^ 2 * t = ((T : ℝ) : ℂ) := by rw [hTd]; push_cast; ring
        rw [this]; apply Complex.ext <;> simp <;> field_simp
      have hxi : |(m : ℝ) ^ 2 * t * ((x : ℂ) + ((y₀ / T : ℝ) : ℂ) * I).im| ≤ 2 * π / 3 := by
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          zero_add, add_zero]
        rw [← hTd, mul_div_cancel₀ _ hT.ne']; exact hy
      have hbx := hb t ht ht1 z hz α _ hxi
      rw [hX, ← hTd] at hbx
      refine hbx.trans ?_
      have hre : (((T * x : ℝ) : ℂ) + (y₀ : ℂ) * I).re = T * x := by simp
      rw [hre]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
      have hl := n77_aa3_line_le hU1 hy (T * x)
      have hu : 1 ≤ (T * x - s₀) ^ 2 := by
        have hx' : x ∉ Ioc a b := hx
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx'
        rcases hx' with hx | hx
        · rw [had, le_div_iff₀ hT] at hx
          nlinarith
        · rw [hbd, div_lt_iff₀ hT] at hx
          nlinarith
      have : (z10_V α (((T * x : ℝ) : ℂ) + (y₀ : ℂ) * I)).re / T ≤
          (Φ - 1 / 8 - (T * x - s₀) ^ 2 / 4) / T := by
        apply div_le_div_of_nonneg_right _ hT.le
        nlinarith
      linarith
    · rw [indicator_of_notMem hx, norm_zero]; positivity
  -- assemble
  set P := (((m : ℝ) ^ 2 * t : ℝ) : ℂ)⁻¹ *
      (2 * π * (((m : ℝ) ^ 2 * t : ℝ) : ℂ) / β) ^ (1 / 2 : ℂ) *
      cexp (z10_V α Xs / (((m : ℝ) ^ 2 * t : ℝ) : ℂ)) with hPd
  have hPn : ‖P‖ = T⁻¹ * √(2 * π * T / ‖β‖) * Real.exp (Φ / T) := n77_aa3_norm_pref hT hβ0 _
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hPn
    have : 0 < T⁻¹ * √(2 * π * T / ‖β‖) * Real.exp (Φ / T) := by
      have := Real.sqrt_pos.2 (show 0 < 2 * π * T / ‖β‖ by positivity)
      positivity
    linarith
  set R := ∫ x : ℝ, (Ioc a b)ᶜ.indicator h x
  have hR := n77_aa3_ratio hT hT1 (by norm_num : (0 : ℝ) < 1 / 8) hβn hD0 htail
  rw [← hPn] at hR
  refine ⟨eW + R / P, ?_, ?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_div]
    have h1 : ‖eW‖ ≤ |CW| * T := heW.trans (by gcongr; exact le_abs_self _)
    linarith
  · rw [hsplit, hWeq', mul_add, mul_add, mul_add, mul_div_cancel₀ _ hP0]; ring

end MockTheta.N77
