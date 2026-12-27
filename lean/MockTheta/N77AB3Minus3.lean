module

public import MockTheta.N77AB3Minus2
import Mathlib.Tactic

/-!
# The sector at `q = −1` for `g(n)` (v285 Theorem 329): the integral

`n77_ab3_sector_minus`: with `t = t_n`, `J = J(n)`, `Λ = √224`, for large `n`

  `|(t/2π)∫_{−Λ}^{Λ} g_i(τ)e^{nτ}dσ − (2/√3)^{1/2}Σ_{j<J} β_j𝔅_j(A₁, n)| ≤ Ct^{−k}e^{0.1265/t}`,

from the pointwise bounds `n77_ab3_minus_pts` and the model segment `n77_ab3_seg_sum` on
`|σ| ≤ 8` (arc of radius `√65·t`, exponent `V/(2√65) + V/16 ≤ 0.1265`).
-/

@[expose] public section

open Complex Real Set Filter MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.V210 MockTheta.Z7 MockTheta.N71

lemma n77_ab3_arc_expo : Vcl / (2 * √65) + Vcl / 16 ≤ 0.1265 := by
  have h65 : 8.06 ≤ √65 := Real.le_sqrt_of_sq_le (by norm_num)
  have hV := Vcl_le'
  have hV0 := n71_f_Vpos
  have : Vcl / (2 * √65) ≤ Vcl / (2 * 8.06) := by gcongr
  have : Vcl / (2 * 8.06) + Vcl / 16 ≤ 0.1265 := by
    rw [div_add_div _ _ (by norm_num) (by norm_num), div_le_iff₀ (by norm_num)]; nlinarith
  linarith

lemma n77_ab3_continuous_bI_line (A : ℂ) (n : ℝ) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    Continuous fun σ : ℝ ↦ bI A n j (n71_tau t σ) := by
  simp only [bI, n71_tau]
  refine Continuous.mul (Continuous.cexp (Continuous.add ?_ (by fun_prop))) (by fun_prop)
  refine Continuous.div continuous_const (by fun_prop) fun σ h ↦ ?_
  have := congrArg Complex.re h
  simp at this; linarith

lemma n77_ab3_int_le_const {f : ℝ → ℂ} {a b M : ℝ} (hab : a ≤ b)
    (hf : ∀ σ, a ≤ σ → σ ≤ b → ‖f σ‖ ≤ M) : ‖∫ σ in a..b, f σ‖ ≤ M * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M) (f := f)
    (fun x hx ↦ by
      rw [Set.uIoc_of_le hab] at hx
      exact hf x hx.1.le hx.2)
  rwa [abs_of_nonneg (by linarith)] at this

/-- **The sector at `q = −1`** for `g(n)`, the integral of `g_i(τ)e^{nτ}` against the model. -/
theorem n77_ab3_sector_minus : ∃ C : ℝ, ∃ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ‖((n71_f_t n / (2 * π) : ℝ) : ℂ) * (∫ σ in (-√224)..√224,
        gc I (n71_tau (n71_f_t n) σ) * cexp (n * n71_tau (n71_f_t n) σ)) -
      ((√(2 / √3) : ℝ) : ℂ) * ∑ j ∈ Finset.range (n71_f_J n), V190.bP j * z7_bess V211.A1 n j‖ ≤
      C * (1 / n71_f_t n) ^ k * Real.exp (0.1265 / n71_f_t n) := by
  obtain ⟨C, k, ε₀, hε₀, hpt⟩ := n77_ab3_minus_pts
  obtain ⟨K, hK⟩ := n71_z_P271a
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  obtain ⟨N₀, hN₀⟩ := n77_ab3_eventually_t (lt_min hε₀ (by norm_num : (0 : ℝ) < 1 / 2))
  set s := √(2 / √3)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨64 * |C| + s * (√65 * (K * (1 + Real.exp 1))), k + 2, N₀, fun n hn ↦ ?_⟩
  obtain ⟨hn1, htε⟩ := hN₀ n hn
  obtain ⟨p1, p2, p3, p4⟩ := hpt n hn1 (htε.trans (min_le_left _ _))
  set t := n71_f_t n
  set J := n71_f_J n
  have ht := n71_f_t_pos hn1
  have ht1 : t ≤ 1 := by linarith [htε.trans (min_le_right _ _)]
  have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hnt : (n : ℝ) * t = Vcl / (16 * t) := n71_f_nt hn1
  have hV := n71_f_Vpos
  have hΛ8 : 8 ≤ √224 := Real.le_sqrt_of_sq_le (by norm_num)
  have hΛ15 : √224 ≤ 15 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  set Λ := √224
  set G : ℝ → ℂ := fun σ ↦ gc I (n71_tau t σ) * cexp (n * n71_tau t σ)
  set Mo : ℝ → ℂ := fun σ ↦ ((s : ℝ) : ℂ) * ∑ j ∈ Finset.range J,
    V190.bP j * bI V211.A1 n j (n71_tau t σ)
  have hGc : Continuous G := continuous_gc_line (c := I) (by simp) ht n
  have hMc : Continuous Mo := continuous_const.mul (continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (n77_ab3_continuous_bI_line _ _ j ht))
  have hGi : ∀ a b, IntervalIntegrable G volume a b := fun a b ↦ hGc.intervalIntegrable a b
  have hMi : ∀ a b, IntervalIntegrable Mo volume a b := fun a b ↦ hMc.intervalIntegrable a b
  have hDi : ∀ a b, IntervalIntegrable (fun σ ↦ G σ - Mo σ) volume a b := fun a b ↦
    (hGc.sub hMc).intervalIntegrable a b
  -- the model segment
  set M := Real.exp (0.1265 / t) * (K * (1 + Real.exp 1) * (1 / t) ^ 2)
  have hseg := n77_ab3_seg_sum V211.A1 n J V190.bP (μ := 8) (M := M) ht (by norm_num)
    (by norm_num) fun z hz hre ↦ by
      have h65 : √(1 + (8 : ℝ) ^ 2) = √65 := by norm_num
      rw [h65] at hz
      have hz' : ‖z‖ ≤ √65 * t := by rw [hz, mul_comm]
      have hP := n71_f_sum_le_t hK hn1 ht1 hz'
      have e : ∑ j ∈ Finset.range J, V190.bP j * bI V211.A1 n j z =
          cexp (V211.A1 / z + n * z) * ∑ j ∈ Finset.range J, V190.bP j * z ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [bI]; push_cast; ring
      rw [e, norm_mul]
      refine mul_le_mul ?_ hP (norm_nonneg _) (Real.exp_pos _).le
      rw [Complex.norm_exp, add_re]
      refine Real.exp_le_exp.2 ?_
      have hR : 0 < t * √65 := by positivity
      have h1 := n77_ab3_re_div_le V211.A1 hR hz
      have hA : ‖V211.A1‖ = Vcl / 2 := by
        rw [V211.A1, norm_mul, Complex.norm_I, mul_one, Complex.norm_div, Complex.norm_real,
          Complex.norm_ofNat, Real.norm_of_nonneg hV.le]
      have h2 : ((n : ℂ) * z).re ≤ n * t := by
        rw [show ((n : ℂ) * z).re = n * z.re by simp]
        exact mul_le_mul_of_nonneg_left hre (Nat.cast_nonneg n)
      rw [hA] at h1
      have h3 : Vcl / 2 / (t * √65) + Vcl / (16 * t) ≤ 0.1265 / t := by
        rw [show Vcl / 2 / (t * √65) + Vcl / (16 * t) = (Vcl / (2 * √65) + Vcl / 16) / t by
          field_simp]
        exact div_le_div_of_nonneg_right n77_ab3_arc_expo ht.le
      linarith
  have h65 : √(1 + (8 : ℝ) ^ 2) = √65 := by norm_num
  rw [h65] at hseg
  -- the splitting
  have hsplit : (∫ σ in (-Λ)..Λ, G σ) = (∫ σ in (-Λ)..0, G σ) +
      (∫ σ in (0 : ℝ)..8, (G σ - Mo σ)) + (∫ σ in (8 : ℝ)..Λ, G σ) +
      (∫ σ in (-8 : ℝ)..8, Mo σ) - ∫ σ in (-8 : ℝ)..0, Mo σ := by
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hGi (-Λ) 0) (hGi 0 Λ)
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hGi 0 8) (hGi 8 Λ)
    have e3 := intervalIntegral.integral_add_adjacent_intervals (hMi (-8) 0) (hMi 0 8)
    have e4 : (∫ σ in (0 : ℝ)..8, (G σ - Mo σ)) = (∫ σ in (0 : ℝ)..8, G σ) -
        ∫ σ in (0 : ℝ)..8, Mo σ := intervalIntegral.integral_sub (hGi 0 8) (hMi 0 8)
    rw [e4, ← e1, ← e2, ← e3]; ring
  have hMo : (∫ σ in (-8 : ℝ)..8, Mo σ) = ((s : ℝ) : ℂ) * ∫ σ in (-8 : ℝ)..8,
      ∑ j ∈ Finset.range J, V190.bP j * bI V211.A1 n j ((t : ℂ) * (1 + σ * I)) :=
    intervalIntegral.integral_const_mul _ _
  set B := ∑ j ∈ Finset.range J, V190.bP j * z7_bess V211.A1 n j
  set Y := ∫ σ in (-8 : ℝ)..8,
      ∑ j ∈ Finset.range J, V190.bP j * bI V211.A1 n j ((t : ℂ) * (1 + σ * I))
  set T : ℂ := ((t / (2 * π) : ℝ) : ℂ)
  set A1 := ∫ σ in (-Λ)..0, G σ
  set A2 := ∫ σ in (0 : ℝ)..8, (G σ - Mo σ)
  set A3 := ∫ σ in (8 : ℝ)..Λ, G σ
  set A4 := ∫ σ in (-8 : ℝ)..0, Mo σ
  have hid : T * (∫ σ in (-Λ)..Λ, G σ) - ((s : ℝ) : ℂ) * B =
      T * (A1 + A2 + A3 - A4) + ((s : ℝ) : ℂ) * (T * Y - B) := by
    rw [hsplit, hMo]; ring
  change ‖T * (∫ σ in (-Λ)..Λ, G σ) - ((s : ℝ) : ℂ) * B‖ ≤ _
  rw [hid]
  set E := C * (1 / t) ^ k * Real.exp (0.1265 / t)
  have hb1 : ‖A1‖ ≤ E * (0 - -Λ) := n77_ab3_int_le_const (by linarith) fun σ h h' ↦ p1 σ h h'
  have hb2 : ‖A2‖ ≤ E * (8 - 0) := n77_ab3_int_le_const (by norm_num) fun σ h h' ↦ p4 σ h h'
  have hb3 : ‖A3‖ ≤ E * (Λ - 8) := n77_ab3_int_le_const hΛ8 fun σ h h' ↦ p2 σ h h'
  have hb4 : ‖A4‖ ≤ E * (0 - -8) := n77_ab3_int_le_const (by norm_num) fun σ h h' ↦ p3 σ h h'
  have hE : E ≤ |C| * (1 / t) ^ (k + 2) * Real.exp (0.1265 / t) := by
    simp only [E]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc C * (1 / t) ^ k ≤ |C| * (1 / t) ^ k :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C| * (1 / t) ^ (k + 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1t (by omega)) (abs_nonneg _)
  have hT : ‖T‖ ≤ 1 := by
    simp only [T]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hE0 : 0 ≤ |C| * (1 / t) ^ (k + 2) * Real.exp (0.1265 / t) := by positivity
  have hA : ‖A1 + A2 + A3 - A4‖ ≤ 64 * (|C| * (1 / t) ^ (k + 2) * Real.exp (0.1265 / t)) := by
    have hsum : ‖A1 + A2 + A3 - A4‖ ≤ ‖A1‖ + ‖A2‖ + ‖A3‖ + ‖A4‖ :=
      (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
        (add_le_add_left (norm_add_le _ _) _)) _ |>.trans (le_of_eq (by ring)))
    have hE0' : 0 ≤ E := by have := (norm_nonneg A2).trans hb2; linarith
    have hΛ0 : 0 ≤ Λ := by linarith
    have : E * (0 - -Λ) + E * (8 - 0) + E * (Λ - 8) + E * (0 - -8) ≤ 64 * E := by
      nlinarith
    nlinarith
  have hS : ‖((s : ℝ) : ℂ) * (T * Y - B)‖ ≤
      s * (√65 * (K * (1 + Real.exp 1))) * ((1 / t) ^ (k + 2) * Real.exp (0.1265 / t)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hseg.trans ?_) hs0
    have hp : (1 / t) ^ 2 ≤ (1 / t) ^ (k + 2) := pow_le_pow_right₀ h1t (by omega)
    calc t * √65 * M = √65 * (K * (1 + Real.exp 1)) * (t * ((1 / t) ^ 2 *
          Real.exp (0.1265 / t))) := by simp only [M]; ring
      _ ≤ √65 * (K * (1 + Real.exp 1)) * (1 * ((1 / t) ^ (k + 2) *
          Real.exp (0.1265 / t))) := by gcongr
      _ = _ := by ring
  calc ‖T * (A1 + A2 + A3 - A4) + ((s : ℝ) : ℂ) * (T * Y - B)‖
      ≤ ‖T‖ * ‖A1 + A2 + A3 - A4‖ + ‖((s : ℝ) : ℂ) * (T * Y - B)‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul]
    _ ≤ 1 * (64 * (|C| * (1 / t) ^ (k + 2) * Real.exp (0.1265 / t))) +
          s * (√65 * (K * (1 + Real.exp 1))) * ((1 / t) ^ (k + 2) * Real.exp (0.1265 / t)) := by
        gcongr
    _ = _ := by ring

end MockTheta.N77
