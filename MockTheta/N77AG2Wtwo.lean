module

public import MockTheta.N77AG2Bess2
import Mathlib.Tactic

/-!
# `W̃_{J(n)}(n)` to two terms, in closed form

`n77_ag2_W_two`: with `C₀ = (V/(6π²))^{1/4}`, `θ = √(Vn) + 3π/8`, `ε = κ_g/√n`,

  `W̃_{J(n)}(n) = C₀n^{−3/4}e^{√(Vn)}[(1 + ε)sin θ − ε cos θ] + O(n^{−7/4}e^{√(Vn)})`.

Proof: `Σ_{j<J} β_j𝔅_j = 𝔅₀ + β₁𝔅₁ + Σ_{2≤j<J}` (`β₀ = 1`), `n77_ag2_B01` and `n77_ag2_tail`; then
`(1 − i)(2/√3)^{1/2}·ae^{iπ/8} = C₀n^{−3/4}e^{−iπ/8}` and
`Re[e^{i(√(Vn) − π/8)}(1 + (1 − i)ε)] = (1 + ε)sin θ − ε cos θ`.
-/

@[expose] public section

open Complex Real Set Filter

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.Z7 MockTheta.N71

/-- `1 − i = √2·e^{−iπ/4}`. -/
lemma n77_ag2_one_sub_I : (1 - I : ℂ) = ((√2 : ℝ) : ℂ) * cexp (((-(π / 4)) : ℝ) * I) := by
  rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  have h : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  linear_combination (-(1 / 2 : ℂ) + I / 2) * h

/-- `Re[A·e^{iφ}(1 + (1 − i)ε)] = A((1 + ε)cos φ + ε sin φ)` for real `A, φ, ε`. -/
lemma n77_ag2_re_form (A φ ε : ℝ) :
    ((A : ℂ) * cexp ((φ : ℂ) * I) * (1 + (1 - I) * (ε : ℂ))).re =
      A * ((1 + ε) * Real.cos φ + ε * Real.sin φ) := by
  rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, one_re, one_im, I_re, I_im,
    ofReal_re, ofReal_im]
  ring

/-- `√2·(2/√3)^{1/2}·a = C₀n^{−3/4}`. -/
lemma n77_ag2_amp {n : ℕ} (hn : 1 ≤ n) :
    √2 * √(2 / √3) * n77_ag2_a n = n77_ag2_C0 * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hV := n71_f_Vpos
  have hπ := Real.pi_pos
  have hρ := n77_ag2_rho_pos hn
  have hρ2 := n77_ag2_rho_sq hn
  have h3 : 0 < √3 := by positivity
  have hl : 0 ≤ √2 * √(2 / √3) * n77_ag2_a n := by unfold n77_ag2_a; positivity
  have hr : 0 ≤ n77_ag2_C0 * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by unfold n77_ag2_C0; positivity
  refine (pow_left_inj₀ hl hr (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
  have e1 : (√2 * √(2 / √3) * n77_ag2_a n) ^ 4 = Vcl / (6 * π ^ 2) / (n : ℝ) ^ 3 := by
    have q2 : √2 ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
    have qc : √(2 / √3) ^ 4 = 4 / 3 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity), div_pow,
        Real.sq_sqrt (by norm_num)]; norm_num
    have qa : n77_ag2_a n ^ 4 = (n77_ag2_rho n / (4 * π * n)) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, n77_ag2_a, Real.sq_sqrt (by positivity)]
    have : n77_ag2_rho n ^ 2 = Vcl / 2 / n := by field_simp; linarith
    rw [mul_pow, mul_pow, q2, qc, qa, div_pow, this]
    field_simp
    ring
  have e2 : (n77_ag2_C0 * (n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 = Vcl / (6 * π ^ 2) / (n : ℝ) ^ 3 := by
    rw [mul_pow, n77_ag2_C0, ← Real.rpow_natCast, ← Real.rpow_natCast ((n : ℝ) ^ _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul h0.le]
    norm_num
    ring
  rw [e1, e2]

/-- `X^{7/2} = (2V)^{−7/4}n^{−7/4}` for `X = (2nρ)^{−1}`. -/
lemma n77_ag2_X72 {n : ℕ} (hn : 1 ≤ n) :
    (2 * n * n77_ag2_rho n)⁻¹ ^ (7 / 2 : ℝ) =
      (2 * Vcl)⁻¹ ^ (7 / 4 : ℝ) * (n : ℝ) ^ (-(7 / 4 : ℝ)) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hV := n71_f_Vpos
  have hρ := n77_ag2_rho_pos hn
  have hρ2 := n77_ag2_rho_sq hn
  set X := (2 * n * n77_ag2_rho n)⁻¹
  have hX : 0 < X := by positivity
  have hX2 : X ^ 2 = (2 * Vcl)⁻¹ * (n : ℝ)⁻¹ := by
    simp only [X]; rw [inv_pow]; field_simp; nlinarith
  have : X ^ (7 / 2 : ℝ) = (X ^ 2) ^ (7 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le]; norm_num
  rw [this, hX2, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow h0.le,
    Real.rpow_neg h0.le]

/-- **`W̃_{J(n)}(n)` to two terms**: `|W̃_{J(n)}(n) − C₀n^{−3/4}e^{√(Vn)}[(1 + ε)sin θ − ε cos θ]|
≤ K·n^{−7/4}e^{√(Vn)}`, `θ = √(Vn) + 3π/8`, `ε = κ_g/√n`. -/
theorem n77_ag2_W_two : ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |n77_ab3_W (n71_f_J n) n - n77_ag2_C0 * (n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (√(Vcl * n)) *
      ((1 + n77_ab2_kappa / √(n : ℝ)) * Real.sin (√(Vcl * n) + 3 * π / 8) -
        n77_ab2_kappa / √(n : ℝ) * Real.cos (√(Vcl * n) + 3 * π / 8))| ≤
      K * ((n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (√(Vcl * n))) := by
  obtain ⟨K1, N1, hK1⟩ := n77_ag2_B01
  obtain ⟨K2, hK2⟩ := n77_ag2_tail
  set c2 : ℝ := √(2 / √3)
  set P : ℂ := (1 - I) * (c2 : ℂ)
  refine ⟨‖P‖ * (K1 + K2) * (2 * Vcl)⁻¹ ^ (7 / 4 : ℝ), max N1 16, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hB⟩ := hK1 n (le_of_max_le_left hn)
  have hn16 : 16 ≤ n := le_of_max_le_right hn
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hJ2 : 2 ≤ n71_f_J n := by
    unfold n71_f_J
    refine Nat.le_floor ?_
    have : (4 : ℝ) ≤ √(n : ℝ) := by
      rw [show (4 : ℝ) = √16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn16)
    push_cast; linarith
  have hT := hK2 n hn1
  set X := (2 * n * n77_ag2_rho n)⁻¹
  set e := Real.exp (√(Vcl * n))
  set ε : ℝ := n77_ab2_kappa / √(n : ℝ)
  set s : ℝ := √(Vcl * n)
  set L : ℂ := (n77_ag2_a n : ℂ) * cexp (((π / 8 : ℝ) : ℂ) * I) * cexp ((s : ℂ) * (1 + I)) *
    (1 + (1 - I) * (ε : ℂ))
  set Tl := ∑ i ∈ Finset.range (n71_f_J n - 2), V190.bP (i + 2) * z7_bess V211.A1 n (i + 2)
  set B := z7_bess V211.A1 n 0 + V190.bP 1 * z7_bess V211.A1 n 1
  have hsum : ∑ j ∈ Finset.range (n71_f_J n), V190.bP j * z7_bess V211.A1 n j = B + Tl := by
    rw [n77_ag2_sum_split _ hJ2, V190.bP_zero, one_mul]
  -- the main term
  have hmain : (P * L).re = n77_ag2_C0 * (n : ℝ) ^ (-(3 / 4 : ℝ)) * e *
      ((1 + ε) * Real.sin (s + 3 * π / 8) - ε * Real.cos (s + 3 * π / 8)) := by
    have hPL : P * L = ((√2 * c2 * n77_ag2_a n * e : ℝ) : ℂ) * cexp (((s - π / 8 : ℝ)) * I) *
        (1 + (1 - I) * (ε : ℂ)) := by
      simp only [P, L]
      rw [n77_ag2_one_sub_I]
      have he : cexp ((s : ℂ) * (1 + I)) = ((e : ℝ) : ℂ) * cexp ((s : ℂ) * I) := by
        simp only [e]; rw [ofReal_exp, ← Complex.exp_add]; congr 1; ring
      rw [he]
      have hx : cexp (((-(π / 4)) : ℝ) * I) * cexp (((π / 8 : ℝ) : ℂ) * I) *
          cexp ((s : ℂ) * I) = cexp (((s - π / 8 : ℝ)) * I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [← hx]; push_cast; ring
    rw [hPL, n77_ag2_re_form, ← n77_ag2_amp hn1]
    rw [show s - π / 8 = (s + 3 * π / 8) - π / 2 by ring, Real.cos_sub_pi_div_two,
      Real.sin_sub_pi_div_two]
    ring
  have hW : n77_ab3_W (n71_f_J n) n = (P * (B + Tl)).re := by
    rw [n77_ab3_W, hsum]
  rw [hW, ← hmain, ← Complex.sub_re, ← mul_sub]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, show B + Tl - L = (B - L) + Tl by ring]
  have h1 : ‖(B - L) + Tl‖ ≤ (K1 + K2) * (X ^ (7 / 2 : ℝ) * e) := by
    refine (norm_add_le _ _).trans ?_
    have : ‖B - L‖ ≤ K1 * (X ^ (7 / 2 : ℝ) * e) := hB
    linarith
  calc ‖P‖ * ‖(B - L) + Tl‖ ≤ ‖P‖ * ((K1 + K2) * (X ^ (7 / 2 : ℝ) * e)) := by gcongr
    _ = _ := by rw [n77_ag2_X72 hn1]; ring

end MockTheta.N77
