module

public import MockTheta.N71FMinusPt
public import MockTheta.N71F3Hankel
import Mathlib.Tactic

/-!
# The sector at `q = −1` of Theorem 231 of v218

`n71_f_minus`: with `t = t_n`, `J = J(n)`, `Λ = √224`,
`|(t/2π)∫_{−Λ}^{Λ} G₃(σ)dσ − √π(2/√3)^{1/2}Σ_{j<J} β_j𝔅^{½}_j(A₁, n)| ≤ Ct^{−k}e^{0.1265/t}`
for large `n`, given Lemma P271 (b), the bound on `β_j`, Lemma P250 and Lemma P267 (b).
The integral is split at `0` and `8`: on `[0, 8]` the integrand is `D₃` plus the model, whose
integral against the Hankel integrals `𝔅_j` is `n71_f3_hankel`.
-/

@[expose] public section

open Complex Real Set MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.N71

open MockTheta.V189 MockTheta.V210 MockTheta.N60

lemma n71_f_int_le {f : ℝ → ℂ} {a b M : ℝ} (hab : a ≤ b) (hf : ∀ σ, a ≤ σ → σ ≤ b → ‖f σ‖ ≤ M) :
    ‖∫ σ in a..b, f σ‖ ≤ M * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M) (f := f)
    (fun x hx ↦ by
      rw [Set.uIoc_of_le hab] at hx
      exact hf x hx.1.le hx.2)
  rwa [abs_of_nonneg (by linarith)] at this

lemma n71_f_eventually_t {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    1 ≤ n ∧ n71_f_t n ≤ ε := by
  refine ⟨max 1 ⌈Vcl / (16 * ε ^ 2)⌉₊, fun n hn ↦ ⟨le_of_max_le_left hn, n71_f_t_le hε ?_⟩⟩
  exact (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)

/-- **The sector at `q = −1`.** -/
theorem n71_f_minus (h271 : n71_f_H271) (h271a : n71_f_H271a) (h250 : n71_f_H250)
    (h1 : n71_f_H267b1) (h2 : n71_f_H267b2) :
    ∃ C : ℝ, ∃ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖((n71_f_t n / (2 * π) : ℝ) : ℂ) * (∫ σ in (-√224)..√224, n60d_G3 (n71_f_t n) n σ) -
        ((√π : ℝ) : ℂ) * (n60d_s : ℂ) *
          ∑ j ∈ Finset.range (n71_f_J n), V190.bP j * n60d_B AV n j‖ ≤
        C * (1 / n71_f_t n) ^ k * Real.exp (0.1265 / n71_f_t n) := by
  obtain ⟨C₁, k₁, ε₁, hε₁, hC₁⟩ := n71_f_G3_neg h2
  obtain ⟨C₃, ε₃, hε₃, hC₃⟩ := n71_f_G3_high h1
  obtain ⟨C₂, k₂, ε₂, hε₂, hC₂⟩ := n71_f_D3_mid h271 h271a h250
  obtain ⟨K, hK⟩ := h271a
  obtain ⟨C₄, k₄, N₄, hC₄⟩ := n71_f3_hankel hK
  obtain ⟨N₀, hN₀⟩ := n71_f_eventually_t (lt_min (lt_min hε₁ hε₂) (lt_min hε₃
    (by norm_num : (0 : ℝ) < 1 / 225)))
  set kk := k₁ + k₂ + k₄ + 1
  set Λ := √224
  have hΛ8 : 8 ≤ Λ := Real.le_sqrt_of_sq_le (by norm_num)
  have hΛ16 : Λ ≤ 16 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine ⟨16 * |C₁| + 8 * |C₂| + 16 * |C₃| + √π * n60d_s * |C₄|, kk, max N₀ N₄,
    fun n hn ↦ ?_⟩
  obtain ⟨hn1, htε⟩ := hN₀ n (le_of_max_le_left hn)
  have hn4 : N₄ ≤ n := le_of_max_le_right hn
  set t := n71_f_t n
  set J := n71_f_J n
  have ht := n71_f_t_pos hn1
  have ht1 : t ≤ ε₁ := htε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : t ≤ ε₂ := htε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht3 : t ≤ ε₃ := htε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht225 : t ≤ 1 / 225 := htε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hnt := n71_f_nt hn1
  have hX0 : 0 ≤ Real.exp (0.1265 / t) := (Real.exp_pos _).le
  have hpow : ∀ k, k ≤ kk → (1 / t) ^ k ≤ (1 / t) ^ kk := fun k hk ↦ pow_le_pow_right₀ h1t hk
  -- integrability
  have hG := n60d_continuous_G3 ht n
  have hii : ∀ a b, IntervalIntegrable (n60d_G3 t n) volume a b := fun a b ↦
    hG.intervalIntegrable a b
  have hgi : ∀ j a b, IntervalIntegrable (fun σ : ℝ ↦ n60d_g AV n j ((t : ℂ) * (1 + σ * I)))
      volume a b := fun j a b ↦ (n60d_continuous_g_line n j ht).intervalIntegrable a b
  -- the splitting
  set c : ℂ := ((√π : ℝ) : ℂ) * (n60d_s : ℂ)
  have hsplit : (∫ σ in (-Λ)..Λ, n60d_G3 t n σ) = (∫ σ in (-Λ)..0, n60d_G3 t n σ) +
      (∫ σ in (0 : ℝ)..8, n60d_D3 J t n σ) + c * ∑ j ∈ Finset.range J, V190.bP j *
        (∫ σ in (0 : ℝ)..8, n60d_g AV n j ((t : ℂ) * (1 + σ * I))) +
      ∫ σ in (8 : ℝ)..Λ, n60d_G3 t n σ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii (-Λ) 0) (hii 0 Λ),
      ← intervalIntegral.integral_add_adjacent_intervals (hii 0 8) (hii 8 Λ)]
    have hG3 : (fun σ ↦ n60d_G3 t n σ) = fun σ ↦ n60d_D3 J t n σ +
        c * ∑ j ∈ Finset.range J, V190.bP j * n60d_g AV n j ((t : ℂ) * (1 + σ * I)) := by
      funext σ; rw [n60d_D3]; ring
    have hsum : (∫ σ in (0 : ℝ)..8, c * ∑ j ∈ Finset.range J, V190.bP j *
        n60d_g AV n j ((t : ℂ) * (1 + σ * I))) = c * ∑ j ∈ Finset.range J, V190.bP j *
          (∫ σ in (0 : ℝ)..8, n60d_g AV n j ((t : ℂ) * (1 + σ * I))) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
        (fun j _ ↦ (hgi j 0 8).const_mul _)]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
    have h08 : (∫ σ in (0 : ℝ)..8, n60d_G3 t n σ) = (∫ σ in (0 : ℝ)..8, n60d_D3 J t n σ) +
        ∫ σ in (0 : ℝ)..8, c * ∑ j ∈ Finset.range J, V190.bP j *
          n60d_g AV n j ((t : ℂ) * (1 + σ * I)) := by
      have hS : IntervalIntegrable (fun σ : ℝ ↦ c * ∑ j ∈ Finset.range J, V190.bP j *
          n60d_g AV n j ((t : ℂ) * (1 + σ * I))) volume 0 8 :=
        Continuous.intervalIntegrable (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
          continuous_const.mul (n60d_continuous_g_line n j ht))) _ _
      rw [← intervalIntegral.integral_add ((n60d_continuous_D3 J ht n).intervalIntegrable _ _)
        hS]
      exact congrArg (fun f ↦ ∫ σ in (0 : ℝ)..8, f σ) hG3
    rw [h08, hsum]
    ring
  -- the four bounds
  have hb1 : ‖∫ σ in (-Λ)..0, n60d_G3 t n σ‖ ≤
      (C₁ * (1 / t) ^ k₁ * Real.exp (0.1265 / t)) * (0 - -Λ) :=
    n71_f_int_le (by linarith) fun σ h h' ↦ hC₁ t n σ ht ht1 hnt h h'
  have hb2 : ‖∫ σ in (0 : ℝ)..8, n60d_D3 J t n σ‖ ≤
      (C₂ * (1 / t) ^ k₂ * Real.exp (0.1265 / t)) * (8 - 0) :=
    n71_f_int_le (by norm_num) fun σ h h' ↦ hC₂ n hn1 ht2 σ h h'
  have hb3 : ‖∫ σ in (8 : ℝ)..Λ, n60d_G3 t n σ‖ ≤
      (C₃ * (1 / t) ^ 1 * Real.exp (0.1265 / t)) * (Λ - 8) :=
    n71_f_int_le hΛ8 fun σ h h' ↦ hC₃ t n σ ht ht3 hnt h h'
  have hb4 := hC₄ n hn4
  have he4 : Real.exp (0.1259 / t) ≤ Real.exp (0.1265 / t) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by norm_num) ht.le)
  have htp : 0 ≤ t / (2 * π) := by positivity
  have htp1 : t / (2 * π) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
  -- assembling
  set A := ∫ σ in (-Λ)..0, n60d_G3 t n σ
  set D := ∫ σ in (0 : ℝ)..8, n60d_D3 J t n σ
  set H := ∫ σ in (8 : ℝ)..Λ, n60d_G3 t n σ
  set Sg := ∑ j ∈ Finset.range J, V190.bP j *
    (∫ σ in (0 : ℝ)..8, n60d_g AV n j ((t : ℂ) * (1 + σ * I)))
  set SB := ∑ j ∈ Finset.range J, V190.bP j * n60d_B AV n j
  have hid : ((t / (2 * π) : ℝ) : ℂ) * (A + D + c * Sg + H) - c * SB =
      ((t / (2 * π) : ℝ) : ℂ) * (A + D + H) + c * (((t / (2 * π) : ℝ) : ℂ) * Sg - SB) := by
    ring
  have hc : ‖c‖ = √π * n60d_s := by
    simp only [c]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_real, Real.norm_of_nonneg n60d_s_pos.le]
  rw [hsplit, hid]
  have hY : ‖((t / (2 * π) : ℝ) : ℂ) * (A + D + H)‖ ≤ ‖A‖ + ‖D‖ + ‖H‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg htp]
    calc t / (2 * π) * ‖A + D + H‖ ≤ 1 * ‖A + D + H‖ := by gcongr
      _ ≤ ‖A‖ + ‖D‖ + ‖H‖ := by
        rw [one_mul]; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  have hA : ‖A‖ ≤ 16 * |C₁| * (1 / t) ^ kk * Real.exp (0.1265 / t) := by
    refine hb1.trans ?_
    have := hpow k₁ (by omega)
    calc C₁ * (1 / t) ^ k₁ * Real.exp (0.1265 / t) * (0 - -Λ)
        ≤ |C₁| * (1 / t) ^ kk * Real.exp (0.1265 / t) * 16 := by
          gcongr <;> first | exact le_abs_self _ | linarith | norm_num | omega
      _ = _ := by ring
  have hD : ‖D‖ ≤ 8 * |C₂| * (1 / t) ^ kk * Real.exp (0.1265 / t) := by
    refine hb2.trans ?_
    have := hpow k₂ (by omega)
    calc C₂ * (1 / t) ^ k₂ * Real.exp (0.1265 / t) * (8 - 0)
        ≤ |C₂| * (1 / t) ^ kk * Real.exp (0.1265 / t) * 8 := by
          gcongr <;> first | exact le_abs_self _ | linarith | norm_num | omega
      _ = _ := by ring
  have hH : ‖H‖ ≤ 16 * |C₃| * (1 / t) ^ kk * Real.exp (0.1265 / t) := by
    refine hb3.trans ?_
    have := hpow 1 (by omega)
    calc C₃ * (1 / t) ^ 1 * Real.exp (0.1265 / t) * (Λ - 8)
        ≤ |C₃| * (1 / t) ^ kk * Real.exp (0.1265 / t) * 16 := by
          gcongr <;> first | exact le_abs_self _ | linarith | norm_num | omega
      _ = _ := by ring
  have hS : ‖c * (((t / (2 * π) : ℝ) : ℂ) * Sg - SB)‖ ≤
      √π * n60d_s * |C₄| * (1 / t) ^ kk * Real.exp (0.1265 / t) := by
    rw [norm_mul, hc]
    have := hpow k₄ (by omega)
    have hs0 : 0 ≤ √π * n60d_s := mul_nonneg (Real.sqrt_nonneg _) n60d_s_pos.le
    calc √π * n60d_s * ‖((t / (2 * π) : ℝ) : ℂ) * Sg - SB‖
        ≤ √π * n60d_s * (C₄ * (1 / t) ^ k₄ * Real.exp (0.1259 / t)) := by gcongr
      _ ≤ √π * n60d_s * (|C₄| * (1 / t) ^ kk * Real.exp (0.1265 / t)) := by
          gcongr; exact le_abs_self C₄
      _ = _ := by ring
  calc ‖((t / (2 * π) : ℝ) : ℂ) * (A + D + H) + c * (((t / (2 * π) : ℝ) : ℂ) * Sg - SB)‖
      ≤ ‖((t / (2 * π) : ℝ) : ℂ) * (A + D + H)‖ +
          ‖c * (((t / (2 * π) : ℝ) : ℂ) * Sg - SB)‖ := norm_add_le _ _
    _ ≤ _ := by nlinarith

end MockTheta.N71
