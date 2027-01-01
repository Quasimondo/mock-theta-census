module

public import MockTheta.N77B9Coef
public import MockTheta.N77B9P
public import MockTheta.N77B9Vert
import Mathlib.Tactic

/-!
# v231 Observation M96 (b): Theorem 241 (a) at `m = 1` to second order

At `m = 1` (`ζ = 1`, `z = e^{2πiα}`, `|α| < ½`), with `β = (1 + 2w)/(1 + w)` and `E = e^{Φ*/t}`:

`F(z; e^{−t}) = (2π/(tβ))^{1/2}e^{V_α(X*)/t}𝔞(X*)(1 + c₁(w)t) + O(t^{3/2}E + 1)`,

`c₁(w) = (1 + w)(20w² + 9w + 2)/(12(1 + 2w)³)`. The assembly is that of `z10_thm241a_aux`, with
the Laplace window of `N77B9Lap` (to order `t^{5/2}`), its coefficients (`N77B9Coef`),
`P(t) = 1 + t/24 + O(t²)` (`N77B9P`), the sides bounded with `e^{−u} ≤ 24/u⁴` and the vertical
segment of `N77B9Vert`.
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.V189 MockTheta.V190 MockTheta.Z8 MockTheta.Z2 MockTheta.Z10
  QSeries.Analytic

set_option maxHeartbeats 1600000 in
-- the proof assembles all the estimates in one context
/-- **Theorem 241 (a) at `m = 1` to second order.** -/
theorem n77_b9_asm {α : ℝ} (hα : |α| < 1 / 2) {w : ℂ}
    (hw : w ^ 2 + w = cexp (-(2 * π * I * α))) (hw1 : ‖w‖ < 1) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz (cexp (2 * π * I * α)) (cexp (-(t : ℂ))) -
        (2 * π / ((t : ℂ) * ((1 + 2 * w) / (1 + w)))) ^ (1 / 2 : ℂ) *
          cexp (z10_V α (z10_Xs w) / t) *
          (z8_a 1 1 0 (z10_Xs w) * (1 + n77_b9_c1f w * t))‖ ≤
        C * (t * √t * Real.exp ((z10_V α (z10_Xs w)).re / t) + 1) := by
  have hodd : Odd 1 := odd_one
  have hζ : IsPrimitiveRoot (1 : ℂ) 1 := IsPrimitiveRoot.one
  set z := cexp (2 * π * I * α) with hzd
  have hz : ‖z‖ = 1 := by
    rw [hzd, show 2 * π * I * (α : ℂ) = ((2 * π * α : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hzm : z ^ 1 = cexp (2 * π * I * α) := pow_one z
  obtain ⟨C₀, t₀₀, ht₀₀, hmain⟩ := z10_main hodd hζ
  obtain ⟨CW, T₁, hT₁, hlap⟩ := n77_b9_window hα hw hw1 z
  obtain ⟨K', t₁, hK', ht₁, hV⟩ := z10_bound_V hodd hζ
  obtain ⟨Cv, t₂, ht₂, hvert⟩ := n77_b9_vert hodd hζ hα hw hw1
  obtain ⟨CP, hP⟩ := n77_b9_P_expand
  obtain ⟨hc0, hc1⟩ := n77_b9_coefs hα hw hw1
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
  set c₀ := z8_a 1 1 0 Xs with hc₀d
  set c := n77_b9_c1f w with hcd
  set D := G * ‖c₀‖ * (CP * (1 + ‖c - 1 / 24‖) + ‖c - 1 / 24‖ / 24) with hDd
  refine ⟨|C₀| + |Cv| + (432 * K' / κ ^ 4 + 2 * Real.exp 1 * |CW| + |D| + |Cv|),
    min (min t₀₀ (min t₁ t₂)) (min T₁ (min 1 s₀)), by
      refine lt_min (lt_min ht₀₀ (lt_min ht₁ ht₂)) (lt_min hT₁ (lt_min one_pos hs0)),
      fun t ht ht0 ↦ ?_⟩
  have htt₀ : t ≤ t₀₀ := ht0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htt₁ : t ≤ t₁ :=
    ht0.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htt₂ : t ≤ t₂ :=
    ht0.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have htT₁ : t ≤ T₁ := ht0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hT1 : t ≤ 1 :=
    ht0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hTs : t ≤ s₀ :=
    ht0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h1t : ((1 : ℕ) : ℝ) ^ 2 * t = t := by simp
  have h1tc : ((1 : ℕ) : ℂ) ^ 2 * (t : ℂ) = (t : ℂ) := by simp
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hsqT : √t ≤ 1 := Real.sqrt_le_one.mpr hT1
  have hsq0 : 0 < √t := Real.sqrt_pos.2 ht
  have hTsq : t ≤ √t := by
    have := Real.sq_sqrt ht.le
    nlinarith [Real.sqrt_nonneg t]
  have ht3 : t ^ 3 ≤ t * √t := by
    have : t ^ 2 ≤ 1 := by nlinarith
    nlinarith
  set E := Real.exp (Φ / t) with hEd
  have hE0 : 0 < E := Real.exp_pos _
  -- the pieces
  have hM := hmain t ht htt₀ z hz α hα.le hzm y₀ hy₀3
  have hVt := hvert t ht htt₂ z hz
  obtain ⟨e, he, hW⟩ := hlap t ht htT₁
  obtain ⟨hP1, hP2⟩ := hP t ht hT1
  clear hmain hlap hvert hP
  rw [h1t] at hM hVt
  simp only [one_mul] at hM
  set J := ⌈7 / t⌉₊ with hJd
  have hJ7 : 7 ≤ t * J := by
    have := Nat.le_ceil (7 / t); rw [← hJd, div_le_iff₀ ht] at this; linarith
  set g : ℝ → ℂ := fun x ↦ z10_F 1 1 t z α (x + ((y₀ / t : ℝ) : ℂ) * I) with hgd
  have hgc : ∀ x : ℝ, 0 ≤ x → ContinuousAt g x := fun x hx ↦
    ContinuousAt.comp (g := z10_F 1 1 t z α) (f := fun x : ℝ ↦ (x : ℂ) + ((y₀ / t : ℝ) : ℂ) * I)
      (z10_contAt_F one_pos hζ.pow_eq_one ht z α (by simpa using hx)) (by fun_prop)
  have hgi : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable g volume a b := fun a b ha hb ↦
    ContinuousOn.intervalIntegrable fun x hx ↦ (hgc x (by
      rcases le_total a b with h | h
      · rw [uIcc_of_le h] at hx; linarith [hx.1]
      · rw [uIcc_of_ge h] at hx; linarith [hx.1])).continuousWithinAt
  set p := (s₀ - δ) / t with hpd
  set q := (s₀ + δ) / t with hqd
  have hp : 1 / 2 ≤ p := by rw [hpd, le_div_iff₀ ht, hδd]; linarith
  have hpq : p ≤ q := by rw [hpd, hqd]; gcongr; linarith
  have hq : q ≤ J + 1 / 2 := by
    rw [hqd, div_le_iff₀ ht, hδd, show ((J : ℝ) + 1 / 2) * t = t * J + t / 2 by ring]
    linarith only [hJ7, hslog, hlog2, ht]
  have hsplit : (∫ x in (1 / 2 : ℝ)..(J + 1 / 2), g x) =
      (∫ x in (1 / 2 : ℝ)..p, g x) + (∫ x in p..q, g x) + ∫ x in q..(J + 1 / 2), g x := by
    rw [integral_add_adjacent_intervals (hgi _ _ (by norm_num) (by linarith))
      (hgi _ _ (by linarith) (by linarith)),
      integral_add_adjacent_intervals (hgi _ _ (by norm_num) (by linarith))
      (hgi _ _ (by linarith) (by linarith))]
  -- the sides
  have hside : ∀ x : ℝ, 0 ≤ x → δ ≤ |t * x - s₀| →
      ‖g x‖ ≤ K' * (E * (24 * t ^ 4 / κ ^ 4)) := fun x hx hxd ↦ by
    have e1 : ((1 : ℕ) : ℂ) ^ 2 * t * ((x : ℂ) + ((y₀ / t : ℝ) : ℂ) * I) =
        ((t * x : ℝ) : ℂ) + (y₀ : ℂ) * I := by
      rw [h1tc]; apply Complex.ext <;> simp; field_simp
    have h := hV t ht htt₁ z hz α ((x : ℂ) + ((y₀ / t : ℝ) : ℂ) * I)
      (by
        rw [e1]
        simp only [ofReal_mul, add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re,
          I_im, mul_one, sub_self, add_zero]
        positivity) (by rw [e1]; simpa using hy₀3)
    rw [e1, h1t] at h
    refine h.trans ?_
    gcongr
    have hcc := z10_concave hy₀π hcos.le hs0.le hc (s := t * x) (by positivity)
    rw [← hXs] at hcc
    have hVre : (z10_V α (((t * x : ℝ) : ℂ) + (y₀ : ℂ) * I)).re ≤ Φ - κ := by
      rw [hΦd, z10_V_re, z10_V_re]
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        zero_add]
      have : δ ^ 2 ≤ (t * x - s₀) ^ 2 := by
        rw [← sq_abs (t * x - s₀)]; gcongr
      rw [hκd]; nlinarith
    calc Real.exp ((z10_V α (((t * x : ℝ) : ℂ) + (y₀ : ℂ) * I)).re / t) ≤
          Real.exp ((Φ - κ) / t) := by gcongr
      _ = E * Real.exp (-(κ / t)) := by rw [hEd, ← Real.exp_add]; congr 1; ring
      _ ≤ E * (24 / (κ / t) ^ 4) := by gcongr; exact n77_b9_exp_neg_le_four (by positivity)
      _ = E * (24 * t ^ 4 / κ ^ 4) := by field_simp
  clear hV
  have hS1 : ‖∫ x in (1 / 2 : ℝ)..p, g x‖ ≤ 216 * K' / κ ^ 4 * t ^ 3 * E := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := K' * (E * (24 * t ^ 4 / κ ^ 4))) fun x hx ↦ ?_).trans ?_
    · rw [uIoc_of_le hp] at hx
      refine hside x (by linarith [hx.1]) ?_
      have : t * x ≤ s₀ - δ := by have := hx.2; rwa [hpd, le_div_iff₀' ht] at this
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hl : |p - 1 / 2| ≤ 9 / t := by
        rw [abs_of_nonneg (by linarith), hpd, hδd]
        rw [sub_le_iff_le_add, div_le_iff₀ ht]
        have : 9 / t * t = 9 := div_mul_cancel₀ _ ht.ne'
        nlinarith
      calc K' * (E * (24 * t ^ 4 / κ ^ 4)) * |p - 1 / 2| ≤ K' * (E * (24 * t ^ 4 / κ ^ 4)) *
            (9 / t) := by gcongr
        _ = _ := by field_simp; ring
  have hS2 : ‖∫ x in q..(J + 1 / 2), g x‖ ≤ 216 * K' / κ ^ 4 * t ^ 3 * E := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := K' * (E * (24 * t ^ 4 / κ ^ 4))) fun x hx ↦ ?_).trans ?_
    · rw [uIoc_of_le hq] at hx
      have hq0 : 0 ≤ q := by linarith
      refine hside x (by linarith [hx.1]) ?_
      have : s₀ + δ < t * x := by have := hx.1; rwa [hqd, div_lt_iff₀' ht] at this
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hJ8 : t * J ≤ 8 := by
        have := Nat.ceil_lt_add_one (show 0 ≤ 7 / t by positivity)
        rw [← hJd] at this
        have h2 : t * J < t * (7 / t + 1) := mul_lt_mul_of_pos_left this ht
        rw [mul_add, mul_div_cancel₀ _ ht.ne', mul_one] at h2
        linarith
      have hl : |(J : ℝ) + 1 / 2 - q| ≤ 9 / t := by
        have hq0 : 0 ≤ q := by linarith
        rw [abs_of_nonneg (by linarith), le_div_iff₀ ht]
        nlinarith
      calc K' * (E * (24 * t ^ 4 / κ ^ 4)) * |(J : ℝ) + 1 / 2 - q| ≤
            K' * (E * (24 * t ^ 4 / κ ^ 4)) * (9 / t) := by gcongr
        _ = _ := by field_simp; ring
  -- the window
  set G0 := (2 * π / β) ^ (1 / 2 : ℂ) with hG0
  have hsq1 : (2 * π * (t : ℂ) / β) ^ (1 / 2 : ℂ) = (√t : ℂ) * G0 := by
    rw [show 2 * π * (t : ℂ) / β = (t : ℂ) * (2 * π / β) by ring, z10_cpow_half_mul ht hπβ]
  have hsq2 : (2 * π / ((t : ℂ) * β)) ^ (1 / 2 : ℂ) = (√(t⁻¹) : ℂ) * G0 := by
    have e2 : 2 * π / ((t : ℂ) * β) = ((t⁻¹ : ℝ) : ℂ) * (2 * π / β) := by
      push_cast; field_simp
    rw [e2, z10_cpow_half_mul (inv_pos.2 ht) hπβ]
  have hst : (t : ℂ)⁻¹ * (√t : ℂ) = (√(t⁻¹) : ℂ) := by
    rw [Real.sqrt_inv]; push_cast
    have : (√t : ℂ) ≠ 0 := by exact_mod_cast hsq0.ne'
    have h2 : (t : ℂ) = (√t : ℂ) ^ 2 := by
      rw [← ofReal_pow, Real.sq_sqrt ht.le]
    rw [h2]; field_simp
  have hsqi : √(t⁻¹) * t = √t := by
    rw [Real.sqrt_inv]
    have := Real.sq_sqrt ht.le
    field_simp; linarith
  rw [hc0, hc1] at hW
  set Lm := (2 * π / ((t : ℂ) * β)) ^ (1 / 2 : ℂ) * cexp (z10_V α Xs / t) *
    (c₀ * (1 + c * t)) with hLm
  have hWL : ‖(∫ x in p..q, g x) - Lm‖ ≤ (2 * Real.exp 1 * |CW| + |D|) * (t * √t * E) := by
    have hWe : (∫ x in p..q, g x) - Lm = (√(t⁻¹) : ℂ) * G0 * cexp (z10_V α Xs / t) *
        (c₀ * ((n77_b9_P t - 1 - t / 24) * (1 + (c - 1 / 24) * t) +
          (c - 1 / 24) * t ^ 2 / 24)) + (t : ℂ)⁻¹ * cexp (z10_V α Xs / t) * n77_b9_P t * e := by
      change (∫ x in ((z10_Xs w).re - (z10_Xs w).re / 2) / t..((z10_Xs w).re +
        (z10_Xs w).re / 2) / t, z10_F 1 1 t z α (x + (((z10_Xs w).im / t : ℝ) : ℂ) * I)) - Lm = _
      rw [hW, hLm, hsq1, hsq2, ← hst]
      ring
    rw [hWe]
    refine (norm_add_le _ _).trans ?_
    have hn1 : ‖cexp (z10_V α Xs / t)‖ = E := by
      rw [Complex.norm_exp, div_ofReal_re]
    have hA : ‖(√(t⁻¹) : ℂ) * G0 * cexp (z10_V α Xs / t) *
        (c₀ * ((n77_b9_P t - 1 - t / 24) * (1 + (c - 1 / 24) * t) +
          (c - 1 / 24) * t ^ 2 / 24))‖ ≤ |D| * (t * √t * E) := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), hn1, ← hGd]
      have hb : ‖(n77_b9_P t - 1 - t / 24) * (1 + (c - 1 / 24) * t) +
          (c - 1 / 24) * t ^ 2 / 24‖ ≤ (CP * (1 + ‖c - 1 / 24‖) + ‖c - 1 / 24‖ / 24) * t ^ 2 := by
        refine (norm_add_le _ _).trans ?_
        have h1 : ‖1 + (c - 1 / 24) * (t : ℂ)‖ ≤ 1 + ‖c - 1 / 24‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
          nlinarith [norm_nonneg (c - 1 / 24)]
        have h2 : ‖(c - 1 / 24) * (t : ℂ) ^ 2 / 24‖ = ‖c - 1 / 24‖ / 24 * t ^ 2 := by
          rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
          norm_num; ring
        rw [norm_mul, h2]
        have := mul_le_mul hP1 h1 (norm_nonneg _) (by
          have := norm_nonneg (n77_b9_P t - 1 - t / 24); nlinarith)
        nlinarith
      calc √(t⁻¹) * G * E * (‖c₀‖ * ‖(n77_b9_P t - 1 - t / 24) * (1 + (c - 1 / 24) * t) +
            (c - 1 / 24) * t ^ 2 / 24‖) ≤ √(t⁻¹) * G * E * (‖c₀‖ *
            ((CP * (1 + ‖c - 1 / 24‖) + ‖c - 1 / 24‖ / 24) * t ^ 2)) := by gcongr
        _ = D * ((√(t⁻¹) * t) * t * E) := by rw [hDd]; ring
        _ = D * (t * √t * E) := by rw [hsqi]; ring
        _ ≤ |D| * (t * √t * E) := by gcongr; exact le_abs_self D
    have hB : ‖(t : ℂ)⁻¹ * cexp (z10_V α Xs / t) * n77_b9_P t * e‖ ≤
        2 * Real.exp 1 * |CW| * (t * √t * E) := by
      rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.le,
        hn1]
      have he' : ‖e‖ ≤ |CW| * (t ^ 2 * √t) := he.trans (by gcongr; exact le_abs_self CW)
      calc t⁻¹ * E * ‖n77_b9_P t‖ * ‖e‖ ≤ t⁻¹ * E * (2 * Real.exp 1) * (|CW| * (t ^ 2 * √t)) := by
            gcongr
        _ = 2 * Real.exp 1 * |CW| * (t * √t * E) := by field_simp
    linarith
  -- assemble
  have hmain' : ‖Fz z (cexp (-(t : ℂ))) - ((∫ x in (1 / 2 : ℝ)..(J + 1 / 2), g x) +
      I * ∫ y in (0 : ℝ)..(y₀ / t), z10_F 1 1 t z α (((1 / 2 : ℝ) : ℂ) + y * I))‖ ≤ C₀ := hM
  set Vi := ∫ y in (0 : ℝ)..(y₀ / t), z10_F 1 1 t z α (((1 / 2 : ℝ) : ℂ) + y * I)
  set F := Fz z (cexp (-(t : ℂ)))
  rw [hsplit] at hmain'
  set S1 := ∫ x in (1 / 2 : ℝ)..p, g x
  set W := ∫ x in p..q, g x
  set S2 := ∫ x in q..(J + 1 / 2), g x
  have hid : F - Lm = (F - (S1 + W + S2 + I * Vi)) + S1 + S2 + (W - Lm) + I * Vi := by ring
  have hVi : ‖I * Vi‖ ≤ |Cv| + |Cv| * (t * √t * E) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine hVt.trans ?_
    have : t ^ 3 * E ≤ t * √t * E := by gcongr
    have h1 : Cv * (1 + t ^ 3 * E) ≤ |Cv| * (1 + t ^ 3 * E) := by
      gcongr; exact le_abs_self Cv
    have h2 := mul_le_mul_of_nonneg_left this (abs_nonneg Cv)
    calc Cv * (1 + t ^ 3 * E) ≤ |Cv| * (1 + t ^ 3 * E) := h1
      _ = |Cv| + |Cv| * (t ^ 3 * E) := by ring
      _ ≤ |Cv| + |Cv| * (t * √t * E) := by linarith only [h2]
  rw [hid]
  have h1 := norm_add_le (F - (S1 + W + S2 + I * Vi) + S1 + S2 + (W - Lm)) (I * Vi)
  have h2 := norm_add_le (F - (S1 + W + S2 + I * Vi) + S1 + S2) (W - Lm)
  have h3 := norm_add_le (F - (S1 + W + S2 + I * Vi) + S1) S2
  have h4 := norm_add_le (F - (S1 + W + S2 + I * Vi)) S1
  have hC0 : C₀ ≤ |C₀| := le_abs_self C₀
  have hTE : t ^ 3 * E ≤ t * √t * E := by gcongr
  have h216 : 0 ≤ 216 * K' / κ ^ 4 := by positivity
  have hX0 : 0 ≤ t * √t * E := by positivity
  have hfin : ‖F - (S1 + W + S2 + I * Vi)‖ + ‖S1‖ + ‖S2‖ + ‖W - Lm‖ + ‖I * Vi‖ ≤
      (|C₀| + |Cv|) + (432 * K' / κ ^ 4 + 2 * Real.exp 1 * |CW| + |D| + |Cv|) * (t * √t * E) := by
    have := mul_le_mul_of_nonneg_left hTE h216
    refine (add_le_add (add_le_add (add_le_add (add_le_add hmain' hS1) hS2) hWL) hVi).trans ?_
    have e1 : C₀ + 216 * K' / κ ^ 4 * t ^ 3 * E + 216 * K' / κ ^ 4 * t ^ 3 * E +
        (2 * Real.exp 1 * |CW| + |D|) * (t * √t * E) + (|Cv| + |Cv| * (t * √t * E)) =
        C₀ + |Cv| + 2 * (216 * K' / κ ^ 4 * (t ^ 3 * E)) +
          (2 * Real.exp 1 * |CW| + |D| + |Cv|) * (t * √t * E) := by ring
    have e2 : (|C₀| + |Cv|) + (432 * K' / κ ^ 4 + 2 * Real.exp 1 * |CW| + |D| + |Cv|) *
        (t * √t * E) = |C₀| + |Cv| + 2 * (216 * K' / κ ^ 4 * (t * √t * E)) +
          (2 * Real.exp 1 * |CW| + |D| + |Cv|) * (t * √t * E) := by ring
    rw [e1, e2]
    linarith only [this, hC0]
  have hA : 0 ≤ |C₀| + |Cv| := by positivity
  have hB : 0 ≤ (432 * K' / κ ^ 4 + 2 * Real.exp 1 * |CW| + |D| + |Cv|) := by positivity
  calc ‖F - (S1 + W + S2 + I * Vi) + S1 + S2 + (W - Lm) + I * Vi‖ ≤
        ‖F - (S1 + W + S2 + I * Vi)‖ + ‖S1‖ + ‖S2‖ + ‖W - Lm‖ + ‖I * Vi‖ := by
        linarith only [h1, h2, h3, h4]
    _ ≤ _ := hfin
    _ ≤ _ := by
        have h5 := mul_nonneg hA hX0
        have e : (|C₀| + |Cv| + (432 * K' / κ ^ 4 + 2 * Real.exp 1 * |CW| + |D| + |Cv|)) *
            (t * √t * E + 1) = (|C₀| + |Cv|) + (432 * K' / κ ^ 4 + 2 * Real.exp 1 * |CW| + |D| +
              |Cv|) * (t * √t * E) + ((|C₀| + |Cv|) * (t * √t * E) +
              (432 * K' / κ ^ 4 + 2 * Real.exp 1 * |CW| + |D| + |Cv|)) := by ring
        rw [e]
        linarith only [h5, hB]

end MockTheta.N77
