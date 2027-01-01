module

public import MockTheta.Z10Thm241b
public import MockTheta.N76BT247e
import Mathlib.Tactic

/-!
# v236 Theorem 247: the horizontal integral

The horizontal integral at the saddle height `y*/T` of the proof of Theorem 241 (a) of v231
(`MockTheta/Z10Thm241a.lean`), with the same proof: it is the saddle term
`(2π/(m²tβ))^{1/2}e^{V_α(X*)/(m²t)}𝔤(y)A` up to `O(t^{1/2}e^{Re V_α(X*)/(m²t)})` (`n76_H`);
and at `α = ½` the horizontal integral at height `2π/3` is `O(T)` (`n76_H_half`).
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z2 MockTheta.Z10 QSeries.Analytic

set_option maxHeartbeats 1000000 in
-- the proof of `z10_thm241a_aux`, restricted to the horizontal integral
/-- **The horizontal integral at the saddle height** (from the proof of Theorem 241 (a) of v231):
`|∫_{1/2}^{J+1/2} F_z(x + iy*/T) dx − 𝔏(t)| ≤ Ct^{1/2}e^{Re V_α(X*)/(m²t)}`, `J = ⌈7/T⌉`. -/
theorem n76_H {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {α : ℝ}
    (hα : |α| < 1 / 2) {w : ℂ} (hw : w ^ 2 + w = cexp (-(2 * π * I * α))) (hw1 : ‖w‖ < 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖(∫ x : ℝ in (1 / 2)..(⌈7 / ((m : ℝ) ^ 2 * t)⌉₊ + 1 / 2),
          z10_F m ζ t z α (x + (((z10_Xs w).im / ((m : ℝ) ^ 2 * t) : ℝ) : ℂ) * I)) -
        (2 * π / ((m : ℂ) ^ 2 * t * ((1 + 2 * w) / (1 + w)))) ^ (1 / 2 : ℂ) *
          cexp (z10_V α (z10_Xs w) / ((m : ℂ) ^ 2 * t)) *
          (zf_g m ζ (cexp (-z10_Xs w / m)) * zf_Wc m ζ z (cexp (-z10_Xs w / m)) 0)‖ ≤
        C * (√t * Real.exp ((z10_V α (z10_Xs w)).re / ((m : ℝ) ^ 2 * t))) := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨CL, T₁, hT₁, hlap⟩ := z10_laplace hodd hζ hα hw hw1 hz
  obtain ⟨K', t₁, hK', ht₁, hV⟩ := z10_bound_V hodd hζ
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
  refine ⟨m * (72 * K' / κ ^ 2 + G * |CL|),
    min t₁ (min (T₁ / (2 * (m : ℝ) ^ 2)) (min (1 / (m : ℝ) ^ 2)
      (s₀ / (m : ℝ) ^ 2))), by
      refine lt_min ht₁ (lt_min (by positivity)
        (lt_min (by positivity) (by positivity))), fun t ht ht0 ↦ ?_⟩
  have htt₁ : t ≤ t₁ := ht0.trans (min_le_left _ _)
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
  obtain ⟨e, he, hW⟩ := hlap t ht hTT₁
  clear hlap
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
  have hL : (2 * π / ((m : ℂ) ^ 2 * t * β)) ^ (1 / 2 : ℂ) *
      cexp (z10_V α Xs / ((m : ℂ) ^ 2 * t)) = (2 * π / ((T : ℂ) * β)) ^ (1 / 2 : ℂ) *
        cexp (z10_V α Xs / (T : ℂ)) := by rw [hTc]
  rw [hL]
  change ‖(∫ x in (1 / 2 : ℝ)..(J + 1 / 2), g x) - _‖ ≤ _
  rw [hsplit]
  set Lm := (2 * π / ((T : ℂ) * β)) ^ (1 / 2 : ℂ) * cexp (z10_V α Xs / (T : ℂ)) *
    (zf_g m ζ (cexp (-Xs / m)) * zf_Wc m ζ z (cexp (-Xs / m)) 0)
  set S1 := ∫ x in (1 / 2 : ℝ)..p, g x
  set W := ∫ x in p..q, g x
  set S2 := ∫ x in q..(J + 1 / 2), g x
  have hsqt : √T = m * √t := by
    rw [hTd, Real.sqrt_mul (by positivity), Real.sqrt_sq hm'.le]
  have h1 : ‖S1 + W + S2 - Lm‖ ≤ ‖S1‖ + ‖S2‖ + ‖W - Lm‖ := by
    rw [show S1 + W + S2 - Lm = S1 + S2 + (W - Lm) by ring]
    exact (norm_add_le _ _).trans (by linarith [norm_add_le S1 S2])
  refine h1.trans ?_
  have hTE : T * E ≤ √T * E := by gcongr
  have h72 : 0 ≤ 36 * K' / κ ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hTE h72
  calc ‖S1‖ + ‖S2‖ + ‖W - Lm‖ ≤ 36 * K' / κ ^ 2 * T * E + 36 * K' / κ ^ 2 * T * E +
        G * |CL| * √T * E := by linarith [hS1, hS2, hWL]
    _ ≤ (72 * K' / κ ^ 2 + G * |CL|) * (√T * E) := by
        have e : (72 * K' / κ ^ 2 + G * |CL|) * (√T * E) =
            2 * (36 * K' / κ ^ 2 * (√T * E)) + G * |CL| * √T * E := by ring
        rw [e]; nlinarith
    _ = m * (72 * K' / κ ^ 2 + G * |CL|) * (√t * E) := by rw [hsqt]; ring

/-- **The horizontal integral at `α = ½`**, height `2π/3`: `O(T)`. -/
theorem n76_H_half {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ z : ℂ, ‖z‖ = 1 →
      ‖∫ x : ℝ in (1 / 2)..(⌈7 / ((m : ℝ) ^ 2 * t)⌉₊ + 1 / 2),
          z10_F m ζ t z (1 / 2) (x + ((2 * π / 3 / ((m : ℝ) ^ 2 * t) : ℝ) : ℂ) * I)‖ ≤
        C * ((m : ℝ) ^ 2 * t) := by
  have hm := hodd.pos
  obtain ⟨K', t₁, hK', ht₁, hV⟩ := z10_bound_V hodd hζ
  set c : ℝ := 2 * π / 3 with hcd
  have hπ := Real.pi_gt_d2
  have hπ' := Real.pi_lt_d2
  have hc3 : |c| ≤ 3 := by rw [abs_of_pos (by positivity)]; linarith
  have hcπ : |c| < π := by rw [abs_of_pos (by positivity)]; linarith
  have hc1 : (z8_U1 (((0 : ℝ) : ℂ) + (c : ℂ) * I)).re = 0 := by
    rw [ofReal_zero, zero_add, hcd, z10_U1_half]; simp
  have hcos : -(1 / 2) ≤ Real.cos c := by rw [hcd, z10_cos_two_pi_div_three]
  have hUc : (z8_U ((c : ℂ) * I)).re = 3 * c ^ 2 / 4 := z10_re_U_I hcπ
  refine ⟨8 * (K' * (4 / (π ^ 2 / 3) ^ 2)), min t₁ (1 / (m : ℝ) ^ 2),
    lt_min ht₁ (by positivity), fun t ht ht0 z hz ↦ ?_⟩
  have htt₁ : t ≤ t₁ := ht0.trans (min_le_left _ _)
  have ht1 : t ≤ 1 / (m : ℝ) ^ 2 := ht0.trans (min_le_right _ _)
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT : 0 < T := by positivity
  have hT1 : T ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at ht1; rw [hTd]; linarith
  have hTc : (m : ℂ) ^ 2 * (t : ℂ) = ((T : ℝ) : ℂ) := by rw [hTd]; push_cast; ring
  set J := ⌈7 / T⌉₊ with hJd
  have hJ8 : T * J ≤ 8 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 7 / T by positivity)
    rw [← hJd] at this
    have h2 : T * J < T * (7 / T + 1) := mul_lt_mul_of_pos_left this hT
    rw [mul_add, mul_div_cancel₀ _ hT.ne', mul_one] at h2
    linarith
  have hpt : ∀ x ∈ Ι (1 / 2 : ℝ) (J + 1 / 2),
      ‖z10_F m ζ t z (1 / 2) (x + ((c / T : ℝ) : ℂ) * I)‖ ≤
        K' * (4 / (π ^ 2 / 3) ^ 2 * T ^ 2) := by
    intro x hx
    rw [uIoc_of_le (by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)])] at hx
    have hx0 : 0 ≤ T * x := by nlinarith [hx.1]
    have e1 : (m : ℂ) ^ 2 * t * ((x : ℂ) + ((c / T : ℝ) : ℂ) * I) =
        ((T * x : ℝ) : ℂ) + (c : ℂ) * I := by
      rw [hTc]; apply Complex.ext <;> simp; field_simp
    have h := hV t ht htt₁ z hz (1 / 2) ((x : ℂ) + ((c / T : ℝ) : ℂ) * I)
      (by rw [e1]; simpa using hx0) (by rw [e1]; simpa using hc3)
    rw [e1, ← hTd] at h
    refine h.trans ?_
    gcongr
    have hcc := z10_concave hcπ hcos le_rfl hc1 hx0
    rw [ofReal_zero, zero_add, hUc] at hcc
    have hVre : (z10_V (1 / 2) (((T * x : ℝ) : ℂ) + (c : ℂ) * I)).re ≤ -(π ^ 2 / 3) := by
      rw [z10_V_re]
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        zero_add]
      rw [hcd] at hcc ⊢
      nlinarith [sq_nonneg (T * x)]
    calc Real.exp ((z10_V (1 / 2) (((T * x : ℝ) : ℂ) + (c : ℂ) * I)).re / T) ≤
          Real.exp (-((π ^ 2 / 3) / T)) := by
          gcongr; rw [← neg_div]; exact div_le_div_of_nonneg_right hVre hT.le
      _ ≤ _ := n76_exp_div (by positivity) hT
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
  rw [show (J : ℝ) + 1 / 2 - 1 / 2 = J by ring, abs_of_nonneg (Nat.cast_nonneg J)]
  have h0 : 0 ≤ K' * (4 / (π ^ 2 / 3) ^ 2) := by positivity
  have e : K' * (4 / (π ^ 2 / 3) ^ 2 * T ^ 2) * J = K' * (4 / (π ^ 2 / 3) ^ 2) * T * (T * J) := by
    ring
  rw [e]
  calc K' * (4 / (π ^ 2 / 3) ^ 2) * T * (T * J) ≤ K' * (4 / (π ^ 2 / 3) ^ 2) * T * 8 :=
        mul_le_mul_of_nonneg_left hJ8 (mul_nonneg h0 hT.le)
    _ = _ := by ring

end MockTheta.N76
