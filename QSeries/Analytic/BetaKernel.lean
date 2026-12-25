module

public import QSeries.Analytic.TaylorBall
public import QSeries.Analytic.ParamTaylorCoeff
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# The kernel `∫₀¹ K(yw, (1 − y²)w²/2) dy` near `w = 0`

* `integral_pow_mul_one_sub_sq_pow`: the Beta integral
  `∫₀¹ y^{2m}(1 − y²)^i dy = (2m − 1)!!·2^i·i!/(2m + 2i + 1)!!`.
* `betaKernel_expansion`: if `(p, x) ↦ K(p, x)` is holomorphic on `|p|, |x| < r`, then for real
  `w → 0⁺`, `∫₀¹ K(yw, (1 − y²)w²/2) dy = Σ_{a,b<N} κ_{a,b}·β_{a,b}·w^{a+2b} + O(w^N)`, where
  `κ_{a,b} = [p^a][x^b]K` and `β_{a,b} = ∫₀¹ y^a((1 − y²)/2)^b dy`.

Source: the computation of the coefficients of `𝔟*` in the proof of Lemma P298 (a) of v230
(`MockTheta/N77DBorel.lean`).
-/

@[expose] public section

namespace QSeries.Analytic

open Metric Set Filter Topology MeasureTheory Complex Finset
open scoped Interval

noncomputable section

lemma doubleFactorial_two_mul_add_one (m : ℕ) :
    ((2 * m + 1).doubleFactorial : ℝ) = (2 * m + 1) * (2 * m - 1).doubleFactorial := by
  rcases m with _ | m
  · simp
  · rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, Nat.doubleFactorial_add_two,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    push_cast; ring

/-- **The Beta integral** `∫₀¹ y^{2m}(1 − y²)^i dy = (2m − 1)!!·2^i·i!/(2m + 2i + 1)!!`. -/
theorem integral_pow_mul_one_sub_sq_pow (m i : ℕ) :
    ∫ y in (0 : ℝ)..1, y ^ (2 * m) * (1 - y ^ 2) ^ i =
      ((2 * m - 1).doubleFactorial : ℝ) * 2 ^ i * i.factorial /
        ((2 * m + 2 * i + 1).doubleFactorial : ℝ) := by
  induction i generalizing m with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [doubleFactorial_two_mul_add_one]
    have h1 : ((2 * m - 1).doubleFactorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    simp
  | succ i ih =>
    have e : ∀ y : ℝ, y ^ (2 * m) * (1 - y ^ 2) ^ (i + 1) =
        y ^ (2 * m) * (1 - y ^ 2) ^ i - y ^ (2 * (m + 1)) * (1 - y ^ 2) ^ i := by
      intro y; ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun y : ℝ ↦ y ^ (2 * m) *
      (1 - y ^ 2) ^ i).intervalIntegrable 0 1) ((by fun_prop : Continuous fun y : ℝ ↦
      y ^ (2 * (m + 1)) * (1 - y ^ 2) ^ i).intervalIntegrable 0 1), ih, ih]
    rw [show 2 * (m + 1) + 2 * i + 1 = (2 * m + 2 * i + 1) + 2 by ring,
      Nat.doubleFactorial_add_two, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      show 2 * m + 2 * (i + 1) + 1 = (2 * m + 2 * i + 1) + 2 by ring, Nat.doubleFactorial_add_two]
    push_cast
    rw [doubleFactorial_two_mul_add_one]
    have h1 : ((2 * m + 2 * i + 1).doubleFactorial : ℝ) ≠ 0 := by positivity
    have h2 : (2 * (m : ℝ) + 2 * i + 1 + 2) ≠ 0 := by positivity
    field_simp
    rw [Nat.factorial_succ]
    push_cast
    ring

/-- `β_{a,b} = ∫₀¹ y^a((1 − y²)/2)^b dy`. -/
def betaK (a b : ℕ) : ℝ := ∫ y in (0 : ℝ)..1, y ^ a * ((1 - y ^ 2) / 2) ^ b

/-- `β_{2m,b} = (2m − 1)!!·b!/(2m + 2b + 1)!!`. -/
lemma betaK_even (m b : ℕ) :
    betaK (2 * m) b = (2 * m - 1).doubleFactorial * b.factorial /
      (2 * m + 2 * b + 1).doubleFactorial := by
  have e : ∀ y : ℝ, y ^ (2 * m) * ((1 - y ^ 2) / 2) ^ b =
      (2 ^ b)⁻¹ * (y ^ (2 * m) * (1 - y ^ 2) ^ b) := by
    intro y; rw [div_pow]; ring
  rw [betaK]
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_sq_pow]
  have : (2 : ℝ) ^ b ≠ 0 := by positivity
  field_simp

lemma betaK_norm_x_le {y w : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    ‖(1 - (y : ℂ) ^ 2) * (w : ℂ) ^ 2 / 2‖ ≤ w := by
  have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
  have h0 : (0 : ℝ) ≤ (1 - y ^ 2) * w ^ 2 / 2 := by
    have := mul_nonneg (sub_nonneg.2 hy2) (sq_nonneg w); linarith
  rw [show (1 - (y : ℂ) ^ 2) * (w : ℂ) ^ 2 / 2 = (((1 - y ^ 2) * w ^ 2 / 2 : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_real, Real.norm_of_nonneg h0]
  have : w ^ 2 ≤ w := by nlinarith
  nlinarith [sq_nonneg y, sq_nonneg w]

/-- **The kernel near `w = 0`.** -/
theorem betaKernel_expansion {K : ℂ → ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hK : DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ K q.1 q.2) (ball 0 r ×ˢ ball 0 r)) (N : ℕ) :
    ∃ C w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w ≤ w₀ →
      ‖(∫ y in (0 : ℝ)..1, K ((y : ℂ) * w) ((1 - (y : ℂ) ^ 2) * (w : ℂ) ^ 2 / 2)) -
        ∑ a ∈ range N, ∑ b ∈ range N, taylorCoeff (fun p ↦ taylorCoeff (K p) b) a *
          (betaK a b : ℂ) * (w : ℂ) ^ (a + 2 * b)‖ ≤ C * w ^ N := by
  set R1 := r / 2
  have hR1 : 0 < R1 := by positivity
  have hR1r : R1 < r := by simp only [R1]; linarith
  have hS : IsOpen (ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r) := isOpen_ball.prod isOpen_ball
  have hQ : closedBall (0 : ℂ) R1 ×ˢ closedBall (0 : ℂ) R1 ⊆ ball 0 r ×ˢ ball 0 r :=
    prod_mono (closedBall_subset_ball hR1r) (closedBall_subset_ball hR1r)
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) R1).prod
    (isCompact_closedBall (0 : ℂ) R1)).exists_bound_of_continuousOn (hK.continuousOn.mono hQ)
  -- the Taylor remainder in `x`, uniformly in `p`
  have hx : ∀ p : ℂ, ‖p‖ ≤ R1 → ∀ x : ℂ, ‖x‖ ≤ R1 / 2 →
      ‖K p x - ∑ b ∈ range N, taylorCoeff (K p) b * x ^ b‖ ≤ 2 * B * (‖x‖ / R1) ^ N := by
    intro p hp x hxx
    have hd : DifferentiableOn ℂ (K p) (closedBall 0 R1) := by
      have h1 : DifferentiableOn ℂ (fun x : ℂ ↦ ((p, x) : ℂ × ℂ)) (closedBall 0 R1) := by fun_prop
      refine (hK.comp h1 fun x hx ↦ hQ ⟨mem_closedBall_zero_iff.2 hp, hx⟩).congr fun x _ ↦ rfl
    have h := norm_sub_taylor_le_of_sphere hR1 hd (B := B)
      (fun z hz ↦ hB (p, z) ⟨mem_closedBall_zero_iff.2 hp, sphere_subset_closedBall hz⟩) N hxx
    simpa [taylorCoeff] using h
  -- the Taylor remainders of the coefficients in `p`
  have hc : ∀ b, DifferentiableOn ℂ (fun p ↦ taylorCoeff (K p) b) (ball 0 r) := fun b ↦
    differentiableOn_taylorCoeff_param hS hK (fun a ha ↦ ⟨ha, mem_ball_self hr⟩) b
  have hcb : ∀ b, ∃ Bb : ℝ, 0 ≤ Bb ∧ ∀ p : ℂ, ‖p‖ ≤ R1 / 2 →
      ‖taylorCoeff (K p) b - ∑ a ∈ range N, taylorCoeff (fun p ↦ taylorCoeff (K p) b) a * p ^ a‖
        ≤ 2 * Bb * (‖p‖ / R1) ^ N := by
    intro b
    have hd := (hc b).mono (closedBall_subset_ball hR1r)
    obtain ⟨Bb, hBb⟩ := (isCompact_closedBall (0 : ℂ) R1).exists_bound_of_continuousOn
      hd.continuousOn
    refine ⟨max Bb 0, le_max_right _ _, fun p hp ↦ ?_⟩
    have h := norm_sub_taylor_le_of_sphere hR1 hd (B := max Bb 0)
      (fun z hz ↦ (hBb z (sphere_subset_closedBall hz)).trans (le_max_left _ _)) N hp
    simpa [taylorCoeff] using h
  choose Bb hBb0 hBb using hcb
  set C0 := (2 * max B 0 + ∑ b ∈ range N, 2 * Bb b) / R1 ^ N
  refine ⟨C0, min 1 (R1 / 2), lt_min one_pos (by positivity), fun w hw hw0 ↦ ?_⟩
  have hw1 : w ≤ 1 := hw0.trans (min_le_left _ _)
  have hwR : w ≤ R1 / 2 := hw0.trans (min_le_right _ _)
  set κ : ℕ → ℕ → ℂ := fun a b ↦ taylorCoeff (fun p ↦ taylorCoeff (K p) b) a
  set P : ℝ → ℂ := fun y ↦ ∑ a ∈ range N, ∑ b ∈ range N, κ a b *
    (((y : ℂ) * w) ^ a * ((1 - (y : ℂ) ^ 2) * (w : ℂ) ^ 2 / 2) ^ b)
  set F : ℝ → ℂ := fun y ↦ K ((y : ℂ) * w) ((1 - (y : ℂ) ^ 2) * (w : ℂ) ^ 2 / 2)
  -- pointwise bound
  have hpt : ∀ y ∈ Icc (0 : ℝ) 1, ‖F y - P y‖ ≤ C0 * w ^ N := by
    intro y hy
    have hp : ‖(y : ℂ) * w‖ ≤ w := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hy.1,
        Real.norm_of_nonneg hw.le]
      nlinarith [hy.2]
    have hxw : ‖(1 - (y : ℂ) ^ 2) * (w : ℂ) ^ 2 / 2‖ ≤ w := by
      exact betaK_norm_x_le hy hw.le hw1
    set p := (y : ℂ) * w
    set x := (1 - (y : ℂ) ^ 2) * (w : ℂ) ^ 2 / 2
    have hx1 : ‖x‖ ≤ 1 := hxw.trans hw1
    have e : F y - P y = (K p x - ∑ b ∈ range N, taylorCoeff (K p) b * x ^ b) +
        ∑ b ∈ range N, (taylorCoeff (K p) b - ∑ a ∈ range N, κ a b * p ^ a) * x ^ b := by
      simp only [F, P, κ, p, x]
      rw [Finset.sum_comm]
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      ring_nf
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := hx p (hp.trans (show w ≤ R1 by linarith)) x (hxw.trans hwR)
    have h1' : ‖K p x - ∑ b ∈ range N, taylorCoeff (K p) b * x ^ b‖ ≤
        2 * max B 0 * (w / R1) ^ N := by
      refine h1.trans ?_
      gcongr
      · exact le_max_left _ _
    have h2 : ‖∑ b ∈ range N, (taylorCoeff (K p) b - ∑ a ∈ range N, κ a b * p ^ a) * x ^ b‖ ≤
        ∑ b ∈ range N, 2 * Bb b * (w / R1) ^ N := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
      rw [norm_mul, norm_pow]
      have hb := hBb b p (hp.trans hwR)
      calc _ ≤ 2 * Bb b * (‖p‖ / R1) ^ N * 1 :=
            mul_le_mul hb (pow_le_one₀ (norm_nonneg _) hx1) (by positivity)
              (by have := hBb0 b; positivity)
        _ ≤ 2 * Bb b * (w / R1) ^ N := by
            rw [mul_one]; have := hBb0 b; gcongr
    calc _ ≤ 2 * max B 0 * (w / R1) ^ N +
          ∑ b ∈ range N, 2 * Bb b * (w / R1) ^ N := add_le_add h1' h2
      _ = C0 * w ^ N := by
          simp only [C0]; rw [div_pow, ← Finset.sum_mul]; field_simp
  -- continuity
  have hFc : ContinuousOn F (uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have hm : MapsTo (fun y : ℝ ↦ (((y : ℂ) * w, (1 - (y : ℂ) ^ 2) * (w : ℂ) ^ 2 / 2) : ℂ × ℂ))
        (Icc 0 1) (ball 0 r ×ˢ ball 0 r) := by
      intro y hy
      have hp : ‖(y : ℂ) * w‖ ≤ w := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hy.1,
          Real.norm_of_nonneg hw.le]
        nlinarith [hy.2]
      have hxw : ‖(1 - (y : ℂ) ^ 2) * (w : ℂ) ^ 2 / 2‖ ≤ w := by
        exact betaK_norm_x_le hy hw.le hw1
      exact ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 (by linarith)⟩
    exact hK.continuousOn.comp (by fun_prop) hm
  have hPc : Continuous P := by simp only [P]; fun_prop
  have hint : ∫ y in (0 : ℝ)..1, P y = ∑ a ∈ range N, ∑ b ∈ range N,
      κ a b * (betaK a b : ℂ) * (w : ℂ) ^ (a + 2 * b) := by
    simp only [P]
    rw [intervalIntegral.integral_finsetSum fun a _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun b _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have e : ∀ y : ℝ, κ a b * (((y : ℂ) * w) ^ a * ((1 - (y : ℂ) ^ 2) * (w : ℂ) ^ 2 / 2) ^ b) =
        (κ a b * (w : ℂ) ^ (a + 2 * b)) * ((y ^ a * ((1 - y ^ 2) / 2) ^ b : ℝ) : ℂ) := by
      intro y; push_cast
      rw [show (1 - (y : ℂ) ^ 2) * (w : ℂ) ^ 2 / 2 = ((1 - (y : ℂ) ^ 2) / 2) * (w : ℂ) ^ 2 by ring,
        mul_pow, mul_pow, ← pow_mul, pow_add]
      ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, betaK]
    ring
  rw [← hint, ← intervalIntegral.integral_sub (hFc.intervalIntegrable)
    (hPc.intervalIntegrable 0 1)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun y ↦ F y - P y) (C := C0 * w ^ N) fun y hy ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hy
      exact hpt y ⟨hy.1.le, hy.2⟩
  simpa using h

end

end QSeries.Analytic
