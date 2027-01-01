module

public import MockTheta.Z10Thm241a
import Mathlib.Tactic

/-!
# v231 Observation M96 (b): the vertical segment to order `T³e^{Φ*/T}`

`z10_vert` bounds the vertical segment of the contour by `C(1 + Te^{Φ*/T})`, enough for
Theorem 241 (a); for the second-order term of Observation M96 (b) the same proof with
`e^{−u} ≤ 24/u⁴` gives `C(1 + T³e^{Φ*/T})`.
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z2 MockTheta.Z10 QSeries.Analytic

/-- `e^{−u} ≤ 24/u⁴` for `u > 0`. -/
lemma n77_b9_exp_neg_le_four {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ 24 / u ^ 4 := by
  have h := Real.pow_div_factorial_le_exp (x := u) hu.le 4
  norm_num [Nat.factorial] at h
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
  linarith

/-- **The vertical segment** from `½` to `½ + iy*/T`: `O(1 + T³e^{Φ*/T})` (`z10_vert` with
`e^{−u} ≤ 24/u⁴` in place of `4/u²`). -/
theorem n77_b9_vert {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {α : ℝ}
    (hα : |α| < 1 / 2) {w : ℂ} (hw : w ^ 2 + w = cexp (-(2 * π * I * α))) (hw1 : ‖w‖ < 1) :
    ∃ Cv t₁, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ → ∀ z : ℂ, ‖z‖ = 1 →
      ‖∫ y in (0 : ℝ)..((z10_Xs w).im / ((m : ℝ) ^ 2 * t)),
        z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
        Cv * (1 + ((m : ℝ) ^ 2 * t) ^ 3 *
          Real.exp ((z10_V α (z10_Xs w)).re / ((m : ℝ) ^ 2 * t))) := by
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
  refine ⟨K * Real.exp (1 / 2) * (|lam|⁻¹ + 72 / c₀ ^ 4), t₁, ht₁,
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
    have hP : 0 ≤ T ^ 3 * Real.exp (Φ / T) := by positivity
    have hB : 0 ≤ 72 / c₀ ^ 4 := by positivity
    have hQ : 0 ≤ (-lam)⁻¹ := by positivity
    have hA : 0 ≤ K * Real.exp (1 / 2) := by positivity
    set A := K * Real.exp (1 / 2)
    set P := T ^ 3 * Real.exp (Φ / T)
    have h := add_nonneg (mul_nonneg hA hB) (mul_nonneg hA (mul_nonneg (add_nonneg hQ hB) hP))
    calc A * (-lam)⁻¹ ≤ A * (-lam)⁻¹ + (A * (72 / c₀ ^ 4) +
          A * (((-lam)⁻¹ + 72 / c₀ ^ 4) * P)) := le_add_of_nonneg_right h
      _ = _ := by ring
  · -- the exponent is at most `Φ* − c₀`
    have hpt' : ∀ y ∈ Ι 0 (y₀ / T), ‖z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
        K * Real.exp (1 / 2) * (Real.exp (Φ / T) * (24 * T ^ 4 / c₀ ^ 4)) := fun y hy ↦ by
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
        _ ≤ Real.exp (Φ / T) * (24 / (c₀ / T) ^ 4) := by
            gcongr; exact n77_b9_exp_neg_le_four (by positivity)
        _ = _ := by field_simp
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt').trans ?_
    have hl3 : |y₀ / T - 0| ≤ 3 / T := by
      rw [sub_zero, abs_div, abs_of_pos hT]; gcongr
    calc K * Real.exp (1 / 2) * (Real.exp (Φ / T) * (24 * T ^ 4 / c₀ ^ 4)) * |y₀ / T - 0| ≤
          K * Real.exp (1 / 2) * (Real.exp (Φ / T) * (24 * T ^ 4 / c₀ ^ 4)) * (3 / T) := by
          gcongr
      _ = K * Real.exp (1 / 2) * (72 / c₀ ^ 4) * (T ^ 3 * Real.exp (Φ / T)) := by
          field_simp; ring
      _ ≤ _ := by
          have hQ : 0 ≤ |lam|⁻¹ := by positivity
          have hA : 0 ≤ K * Real.exp (1 / 2) := by positivity
          have hP : 0 ≤ T ^ 3 * Real.exp (Φ / T) := by positivity
          have hB : 0 ≤ 72 / c₀ ^ 4 := by positivity
          set A := K * Real.exp (1 / 2)
          set P := T ^ 3 * Real.exp (Φ / T)
          have h := add_nonneg (mul_nonneg hA (add_nonneg hQ hB)) (mul_nonneg hA (mul_nonneg hQ hP))
          calc A * (72 / c₀ ^ 4) * P ≤ A * (72 / c₀ ^ 4) * P +
                (A * (|lam|⁻¹ + 72 / c₀ ^ 4) + A * (|lam|⁻¹ * P)) := le_add_of_nonneg_right h
            _ = _ := by ring

end MockTheta.N77
