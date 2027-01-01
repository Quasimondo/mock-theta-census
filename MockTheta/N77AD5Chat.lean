module

public import MockTheta.N77AD5Mu
public import MockTheta.N77AD4Grow
import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# v288 Corollary 157: the completions `𝒞̂ⱼ` at the cusps `0` and `1/2`

With `τ₀ = it/(2π)`, `τ₁ = 1/2 + it/(2π)` (`q = e^{−t}`, `−e^{−t}`), `0 < t ≤ 1/2`:

* `n77_ad5_E_zero`: `|2E(e^{−t}) − M| ≤ 103·2e²e^{−2π²/(3t)}·M` for the eta quotient
  `E = (−q; q)_∞(q²; q²)_∞³/((q; q)_∞(q⁶; q⁶)_∞)`, `M = √(3π/t)e^{π²/(36t)}` (Dedekind's
  `η`-transformation, as in `n77_ad4_cor157_grow_in`);
* `n77_ad5_Dhat_zero`: `|D̂(τ₀) − M| ≤ 60√(π/t)e^{−π²/(36t)}` (Zwegers' `S`-law
  `n77_ad3_Dhat_S` and `n77_ad5_muhat_two`, `n77_ad5_muhat_one` at `Y = π/t`): the leading
  terms of `D̂` and of `2E` cancel;
* `n77_ad5_C2hat_zero`: `𝒞̂₂(τ₀) = E − D̂/2 = O(t^{−1/2}e^{−π²/(36t)})`;
* `n77_ad5_E_half`, `n77_ad5_Dhat_half`, `n77_ad5_Chat_half`:
  `E(−e^{−t}) = O(t^{−1/2}e^{−2π²/(9t)})`,
  `D̂(τ₁) = O(t^{−1/2}e^{−π²/(9t)})` (the `T`- and `S`-laws `zwMuHat_T`, `zwMuHat_S` at `2iy`,
  and `n77_ad5_muhat_half`), so `𝒞̂₁(τ₁), 𝒞̂₂(τ₁) = O(t^{−1/2}e^{−π²/(9t)})`.
-/

@[expose] public section

open Finset Filter Topology Complex Real QSeries.Analytic QSeries.Modular QSeries.Indefinite
open QSeries.AppellLerch
open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-- `|2E(e^{−t}) − M| ≤ 103·(2e²e^{−2π²/(3t)})·M`, `M = √(3π/t)e^{π²/(36t)}`. -/
theorem n77_ad5_E_zero {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) :
    ‖2 * n77_ad3_E (rexp (-t) : ℂ) - ((√(3 * π / t) * rexp (π ^ 2 / (36 * t)) : ℝ) : ℂ)‖ ≤
      (√(3 * π / t) * rexp (π ^ 2 / (36 * t))) *
        (103 * (2 * Real.exp 2 * rexp (-(2 * π ^ 2 / (3 * t))))) := by
  change ‖2 * n77_ad3_E (n77_ad4_b t) - _‖ ≤ _
  have hπ := Real.pi_pos
  set b := n77_ad4_b t with hbdef
  have hb0 : b ≠ 0 := n77_ad4_b_ne
  have hb := n77_ad4_norm_b_lt ht
  have hneg := qPochhammerInf_mul_neg_sq b hb
  have e1 := n77_ad4_pochE ht 1 one_pos
  have e2 := n77_ad4_pochE ht 2 two_pos
  have e6 := n77_ad4_pochE ht 6 (by norm_num)
  rw [pow_one, ← hbdef] at e1
  rw [← hbdef] at e2 e6
  push_cast at e1 e2 e6
  -- `D` bounds
  set ε := 2 * Real.exp 2 * rexp (-(2 * π ^ 2 / (3 * t))) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hDc : ∀ c : ℝ, 1 ≤ c → c ≤ 6 → ‖etaDual (c * t) - 1‖ ≤ ε := by
    intro c hc1 hc6
    refine (norm_etaDual_sub_one_le (by positivity) (by nlinarith)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hc6 (by positivity : 0 ≤ π ^ 2 * t)]
  have hε8 : ε ≤ 1 / 8 := by
    have h1 : rexp (-(2 * π ^ 2 / (3 * t))) ≤ rexp (-8) := by
      apply Real.exp_le_exp.2
      have : 8 ≤ 2 * π ^ 2 / (3 * t) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
      linarith
    have h2 : 2 * Real.exp 2 * rexp (-8) ≤ 1 / 8 := by
      rw [mul_assoc, ← Real.exp_add]
      have e1 := Real.add_one_le_exp 1
      have h4 : 4 ≤ rexp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      have h6 : rexp (2 + -8) = (rexp 2 ^ 3)⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
      rw [h6, mul_inv_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul h4 h4 (by norm_num) (by positivity)]
    calc ε ≤ 2 * Real.exp 2 * rexp (-8) := by rw [hεdef]; gcongr
      _ ≤ _ := h2
  have hW := n77_ad4_W_le hε0 hε8 (hDc 2 (by norm_num) (by norm_num))
    (hDc 1 le_rfl (by norm_num)) (hDc 6 (by norm_num) le_rfl)
  -- the main identity
  set W := etaDual (2 * t) ^ 4 / (etaDual (1 * t) ^ 2 * etaDual (6 * t)) with hWdef
  set M : ℝ := √(3 * π / t) * rexp (π ^ 2 / (36 * t)) with hMdef
  have hM0 : 0 < M := by positivity
  have hA1 : 0 < n77_ad4_A (1 * t) := by unfold n77_ad4_A; positivity
  have hA6 : 0 < n77_ad4_A (6 * t) := by unfold n77_ad4_A; positivity
  have hD1 : etaDual (1 * t) ≠ 0 := fun h ↦ by
    have := (etaDual_bounds (s := 1 * t) (by positivity) (by linarith)).1
    rw [h, norm_zero] at this; norm_num at this
  have hD6 : etaDual (6 * t) ≠ 0 := fun h ↦ by
    have := (etaDual_bounds (s := 6 * t) (by positivity) (by linarith)).1
    rw [h, norm_zero] at this
    norm_num at this
  have hE1 : (b; b)_∞ ≠ 0 := QSeries.Analytic.qPochhammerInf_self_ne_zero hb
  have hQ : 2 * ((-b; b)_∞ * (b ^ 2; b ^ 2)_∞ ^ 3 / ((b; b)_∞ * (b ^ 6; b ^ 6)_∞)) =
      (M : ℂ) * W := by
    have hm := n77_ad4_main_eq ht
    have hnb : (-b; b)_∞ = (b ^ 2; b ^ 2)_∞ / (b; b)_∞ := by
      rw [eq_div_iff hE1, mul_comm, hneg]
    rw [hnb, e1, e2, e6, hWdef, hMdef, ← hm]
    push_cast
    have hA1c : (n77_ad4_A (1 * t) : ℂ) ≠ 0 := by exact_mod_cast hA1.ne'
    have hA6c : (n77_ad4_A (6 * t) : ℂ) ≠ 0 := by exact_mod_cast hA6.ne'
    field_simp
  rw [n77_ad3_E, hQ, ← mul_sub_one, norm_mul, norm_real, Real.norm_of_nonneg hM0.le]
  exact mul_le_mul_of_nonneg_left hW hM0.le

/-- `ζ₁ = e^{−πi/3} = 1/2 − (√3/2)i`. -/
lemma n77_ad5_zeta1 : cexp (-(π * I / 3)) = 1 / 2 - (√3 / 2 : ℝ) * I := by
  have h : -(π * I / 3) = ((-(π / 3) : ℝ) : ℂ) * I := by push_cast; ring
  rw [h, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

lemma n77_ad5_zeta_sum : cexp (-(2 * π * I / 3)) + cexp (-(π * I / 3)) = -(I * (√3 : ℝ)) := by
  have h2 : cexp (-(2 * π * I / 3)) = cexp (-(π * I / 3)) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h2, n77_ad5_zeta1]
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  push_cast
  linear_combination (I ^ 2 / 4) * h3 + (3 / 4) * I_sq

lemma n77_ad5_norm_cexp_I (x : ℝ) : ‖cexp (-((x : ℂ) * I))‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-- The arguments of the `S`-law at `τ₀ = it/(2π)`, `Y = π/t`. -/
lemma n77_ad5_args0 {t : ℝ} (ht : 0 < t) :
    -1 / (2 * n77_ad5_tau0 t) = I * ((π / t : ℝ) : ℂ) ∧
    1 / (3 * n77_ad5_tau0 t) = -((2 / 3 : ℝ) : ℂ) * (I * ((π / t : ℝ) : ℂ)) ∧
    1 / (6 * n77_ad5_tau0 t) = -((1 / 3 : ℝ) : ℂ) * (I * ((π / t : ℝ) : ℂ)) ∧
    -I * (2 * n77_ad5_tau0 t) = ((t / π : ℝ) : ℂ) ∧
    2 * π * I / (9 * n77_ad5_tau0 t) - 2 * π * I / 3 =
      ((16 * π * (π / t) / 36 : ℝ) : ℂ) + -(2 * π * I / 3) ∧
    π * I / (18 * n77_ad5_tau0 t) - π * I / 3 =
      ((4 * π * (π / t) / 36 : ℝ) : ℂ) + -(π * I / 3) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hI : I ≠ 0 := I_ne_zero
  simp only [n77_ad5_tau0]
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp; ring_nf; simp only [I_sq]; try ring
  · field_simp; ring_nf; simp only [I_sq]; try ring
  · field_simp; ring_nf; simp only [I_sq]; try ring
  · field_simp; ring_nf; simp only [I_sq]; try ring
  · field_simp; ring
  · field_simp; ring

/-- `|D̂(it/(2π)) − √(3π/t)e^{π²/(36t)}| ≤ 60√(π/t)e^{−π²/(36t)}` for `0 < t ≤ 1/2`. -/
theorem n77_ad5_Dhat_zero {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) :
    ‖n77_ad3_Dhat (n77_ad5_tau0 t) - ((√(3 * π / t) * rexp (π ^ 2 / (36 * t)) : ℝ) : ℂ)‖ ≤
      60 * (√(π / t) * rexp (-(π ^ 2 / (36 * t)))) := by
  have hπ := Real.pi_pos
  set Y := π / t with hYdef
  have hY : 1 ≤ Y := by
    rw [hYdef, le_div_iff₀ ht]; linarith [Real.pi_gt_three]
  have hτ : 0 < (n77_ad5_tau0 t).im := by rw [n77_ad5_tau0_im]; positivity
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := n77_ad5_args0 ht
  rw [n77_ad3_Dhat_S hτ, f1, f2, f3, f4, f5, f6, Complex.exp_add, Complex.exp_add, ← ofReal_exp,
    ← ofReal_exp]
  have hs : ((t / π : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√(t / π) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]; push_cast; rfl
  rw [hs]
  set s := √(t / π) with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  set w := rexp (-(π * Y / 36)) with hw
  have h2 := n77_ad5_muhat_two hY
  have h1 := n77_ad5_muhat_one hY
  rw [← hw] at h1 h2
  obtain ⟨hw0, hw1, -⟩ := n77_ad5_w_facts hY
  rw [← hw] at hw0 hw1
  set m2 := zwMuHat (-((2 / 3 : ℝ) : ℂ) * (I * Y)) (1 / 2) (I * Y)
  set m1 := zwMuHat (-((1 / 3 : ℝ) : ℂ) * (I * Y)) (1 / 2) (I * Y)
  set A := rexp (16 * π * Y / 36)
  set B := rexp (4 * π * Y / 36)
  set K := rexp (π ^ 2 / (36 * t)) with hK
  have hKY : K = rexp (π * Y / 36) := by rw [hK, hYdef]; congr 1; field_simp
  have hA : A * w ^ 15 = K := by
    rw [hKY, hw, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hB : B * w ^ 3 = K := by
    rw [hKY, hw, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hKw : K * w = 1 := by
    rw [hKY, hw, ← Real.exp_add]; simp
  have hM : √(3 * π / t) * K = √3 * K / s := by
    rw [hsdef, eq_div_iff hs0.ne', mul_right_comm, ← Real.sqrt_mul (by positivity)]
    congr 2; field_simp
  rw [hM]
  set ζ₂ := cexp (-(2 * π * I / 3))
  set ζ₁ := cexp (-(π * I / 3))
  have hζ := n77_ad5_zeta_sum
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have key : -2 * I / (s : ℂ) * ((A : ℂ) * ζ₂ * m2 - (B : ℂ) * ζ₁ * m1) -
      ((√3 * K / s : ℝ) : ℂ) =
      -2 * I / (s : ℂ) * ((A : ℂ) * ζ₂ * (m2 + 1 / 2 * ((w ^ 15 : ℝ) : ℂ)) -
        (B : ℂ) * ζ₁ * (m1 - 1 / 2 * ((w ^ 3 : ℝ) : ℂ))) := by
    have hA' : (A : ℂ) * (w : ℂ) ^ 15 = K := by exact_mod_cast hA
    have hB' : (B : ℂ) * (w : ℂ) ^ 3 = K := by exact_mod_cast hB
    push_cast
    linear_combination (I / s) * ζ₂ * hA' + (I / s) * ζ₁ * hB' + (I * K / s) * hζ -
      (√3 * K / s : ℂ) * I_sq
  have e1 : -2 * I / (s : ℂ) * (cexp (-(2 * π * I / 3)) * (A : ℂ) * m2 -
      cexp (-(π * I / 3)) * (B : ℂ) * m1) = -2 * I / (s : ℂ) * ((A : ℂ) * ζ₂ * m2 -
        (B : ℂ) * ζ₁ * m1) := by ring
  rw [key]
  have hζ2 : ‖ζ₂‖ = 1 := by
    show ‖cexp (-(2 * π * I / 3))‖ = 1
    rw [Complex.norm_exp]; simp
  have hζ1 : ‖ζ₁‖ = 1 := by
    show ‖cexp (-(π * I / 3))‖ = 1
    rw [Complex.norm_exp]; simp
  rw [norm_mul, norm_div, norm_mul, norm_I, norm_real, Real.norm_of_nonneg hs0.le,
    show ‖(-2 : ℂ)‖ = 2 by norm_num]
  have hsum : ‖(A : ℂ) * ζ₂ * (m2 + 1 / 2 * ((w ^ 15 : ℝ) : ℂ)) -
      (B : ℂ) * ζ₁ * (m1 - 1 / 2 * ((w ^ 3 : ℝ) : ℂ))‖ ≤ 30 * w := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hζ1, hζ2, norm_real, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    have a1 : A * 1 * ‖m2 + 1 / 2 * ((w ^ 15 : ℝ) : ℂ)‖ ≤ A * (15 * w ^ 17) := by
      rw [mul_one]; exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    have a2 : B * 1 * ‖m1 - 1 / 2 * ((w ^ 3 : ℝ) : ℂ)‖ ≤ B * (15 * w ^ 5) := by
      rw [mul_one]; exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    have b1 : A * (15 * w ^ 17) = 15 * w * ((A * w ^ 15) * (K * w)) / K := by
      have hK0 : K ≠ 0 := (Real.exp_pos _).ne'
      field_simp
    have b2 : B * (15 * w ^ 5) = 15 * w * ((B * w ^ 3) * (K * w)) / K := by
      have hK0 : K ≠ 0 := (Real.exp_pos _).ne'
      field_simp
    have hK0 : K ≠ 0 := (Real.exp_pos _).ne'
    rw [hA, hKw, mul_one, mul_div_assoc, div_self hK0, mul_one] at b1
    rw [hB, hKw, mul_one, mul_div_assoc, div_self hK0, mul_one] at b2
    linarith
  have hwe : w = rexp (-(π ^ 2 / (36 * t))) := by rw [hw, hYdef]; congr 1; field_simp
  have hsi : 1 / s = √(π / t) := by
    rw [hsdef, one_div, ← Real.sqrt_inv, inv_div]
  calc 2 * 1 / s * ‖(A : ℂ) * ζ₂ * (m2 + 1 / 2 * ((w ^ 15 : ℝ) : ℂ)) -
        (B : ℂ) * ζ₁ * (m1 - 1 / 2 * ((w ^ 3 : ℝ) : ℂ))‖ ≤ 2 * 1 / s * (30 * w) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 60 * (1 / s * w) := by ring
    _ = _ := by rw [hsi, hwe]

/-- `√(π/t) ≤ 2/t` for `0 < t ≤ 1/2`. -/
lemma n77_ad5_sqrt_le {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) : √(π / t) ≤ 2 * t⁻¹ := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ ht]
  have h4 := Real.pi_lt_four
  have : (2 * t⁻¹) ^ 2 * t = 4 * t⁻¹ := by field_simp; norm_num
  rw [this]
  have : 2 ≤ t⁻¹ := by rw [le_inv_comm₀ (by norm_num) ht]; linarith
  nlinarith

/-- `𝒞̂₂(it/(2π)) = O(t^{−1/2}e^{−π²/(36t)})` on `0 < t ≤ 1/2`. -/
theorem n77_ad5_C2hat_zero : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
    ‖n77_ad3_C2hat (n77_ad5_tau0 t)‖ ≤ C * (√(π / t) * rexp (-(π ^ 2 / (36 * t)))) := by
  refine ⟨103 * Real.exp 2 * √3 + 30, fun t ht ht2 ↦ ?_⟩
  have hπ := Real.pi_pos
  have hτ : 0 < (n77_ad5_tau0 t).im := by rw [n77_ad5_tau0_im]; positivity
  obtain ⟨-, hC2, -⟩ := n77_ad3_lemmaP409_three_consequently hτ
  rw [hC2, n77_ad5_q0]
  have hE := n77_ad5_E_zero ht ht2
  have hD := n77_ad5_Dhat_zero ht ht2
  set M := √(3 * π / t) * rexp (π ^ 2 / (36 * t))
  set w := rexp (-(π ^ 2 / (36 * t))) with hw
  have hsplit : n77_ad3_E (rexp (-t) : ℂ) - n77_ad3_Dhat (n77_ad5_tau0 t) / 2 =
      ((2 * n77_ad3_E (rexp (-t) : ℂ) - (M : ℂ)) - (n77_ad3_Dhat (n77_ad5_tau0 t) - M)) / 2 := by
    ring
  rw [hsplit, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ (by norm_num)]
  refine (norm_sub_le _ _).trans ?_
  have hM : M * rexp (-(2 * π ^ 2 / (3 * t))) ≤ √3 * (√(π / t) * w) := by
    have h3 : √(3 * π / t) = √3 * √(π / t) := by
      rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
    have : rexp (π ^ 2 / (36 * t)) * rexp (-(2 * π ^ 2 / (3 * t))) ≤ w := by
      rw [← Real.exp_add, hw]; apply Real.exp_le_exp.2
      have : 0 < π ^ 2 / t := by positivity
      have e : π ^ 2 / (36 * t) + -(2 * π ^ 2 / (3 * t)) = -(23 / 36) * (π ^ 2 / t) := by
        field_simp; ring
      have e' : -(π ^ 2 / (36 * t)) = -(1 / 36) * (π ^ 2 / t) := by field_simp
      rw [e, e']; linarith
    calc M * rexp (-(2 * π ^ 2 / (3 * t))) =
        √(3 * π / t) * (rexp (π ^ 2 / (36 * t)) * rexp (-(2 * π ^ 2 / (3 * t)))) := by ring
      _ ≤ √(3 * π / t) * w := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
      _ = _ := by rw [h3]; ring
  have hw0 : 0 < w := Real.exp_pos _
  have he : 0 < Real.exp 2 := Real.exp_pos _
  have hs3 : 0 ≤ √3 := Real.sqrt_nonneg _
  have h1 : ‖2 * n77_ad3_E (rexp (-t) : ℂ) - (M : ℂ)‖ ≤ 103 * Real.exp 2 * √3 * 2 *
      (√(π / t) * w) := by
    refine hE.trans ?_
    have := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 103 * (2 * Real.exp 2))
    nlinarith
  have hC0 : 0 ≤ 103 * Real.exp 2 * √3 + 30 := by positivity
  nlinarith

lemma n77_ad5_zwOff_sub_one {T z : ℂ} (h : ZwOff (T + 1) z) : ZwOff T z :=
  fun m n e ↦ h (m - n) n (by push_cast; linear_combination e)

/-- `|E(−e^{−t})| ≤ 320000·√(2π/t)·e^{−2π²/(9t)}` on `0 < t ≤ 1/2`. -/
theorem n77_ad5_E_half {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) :
    ‖n77_ad3_E (-(rexp (-t) : ℂ))‖ ≤ 320000 * √(2 * π / t) * n77_ad4_Y t ^ 16 := by
  have hb := n77_ad4_norm_b_lt ht
  obtain ⟨-, u1⟩ := n77_ad4_E_bnd (k := 1) (m := 12) ht (by norm_num) (by push_cast; linarith)
  obtain ⟨l2, -⟩ := n77_ad4_E_bnd (k := 2) (m := 6) ht (by norm_num) (by push_cast; linarith)
  obtain ⟨-, u4⟩ := n77_ad4_E_bnd (k := 4) (m := 3) ht (by norm_num) (by push_cast; linarith)
  obtain ⟨l6, -⟩ := n77_ad4_E_bnd (k := 6) (m := 2) ht (by norm_num) (by push_cast; linarith)
  rw [pow_one] at u1
  have hA : 0 < √(2 * π / t) := Real.sqrt_pos.2 (by positivity)
  have hY := n77_ad4_Y_pos t
  change ‖n77_ad3_E (-n77_ad4_b t)‖ ≤ _
  set b := n77_ad4_b t
  set A := √(2 * π / t)
  set Y := n77_ad4_Y t
  have iP := qPochhammerInf_neg_base hb
  have iN := qPochhammerInf_neg_neg_base hb
  set P := (b; b)_∞
  set Q := (b ^ 2; b ^ 2)_∞
  set R := (b ^ 4; b ^ 4)_∞
  set S := (b ^ 6; b ^ 6)_∞
  have hQ : 0 < ‖Q‖ := (by positivity : 0 < A / 8 * Y ^ 6).trans_le l2
  have hS : 0 < ‖S‖ := (by positivity : 0 < A / 8 * Y ^ 2).trans_le l6
  have hQ0 : Q ≠ 0 := norm_pos_iff.1 hQ
  have hS0 : S ≠ 0 := norm_pos_iff.1 hS
  have hQ3 : Q ^ 3 ≠ 0 := pow_ne_zero 3 hQ0
  have hV0 : (-b; -b)_∞ ≠ 0 := by
    intro h; rw [h] at iN; simp at iN; exact hQ3 iN.symm
  have hP0 : P ≠ 0 := by intro h; rw [h] at iN; simp at iN; exact hQ3 iN.symm
  have hR0 : R ≠ 0 := by intro h; rw [h] at iN; simp at iN; exact hQ3 iN.symm
  have hEq : n77_ad3_E (-b) = P ^ 2 * R ^ 2 / (Q ^ 2 * S) := by
    rw [n77_ad3_E, neg_neg, show (-b) ^ 2 = b ^ 2 by ring, show (-b) ^ 6 = b ^ 6 by ring]
    show (b; -b)_∞ * Q ^ 3 / ((-b; -b)_∞ * S) = P ^ 2 * R ^ 2 / (Q ^ 2 * S)
    rw [div_eq_div_iff (mul_ne_zero hV0 hS0) (mul_ne_zero (pow_ne_zero 2 hQ0) hS0)]
    linear_combination Q ^ 3 * S * iP - P * R * S * iN
  rw [hEq, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
    div_le_iff₀ (by positivity)]
  have hn1 : ‖P‖ ^ 2 ≤ (5 * A * Y ^ 12) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) u1 2
  have hn4 : ‖R‖ ^ 2 ≤ (5 * A * Y ^ 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) u4 2
  have hl2 : (A / 8 * Y ^ 6) ^ 2 ≤ ‖Q‖ ^ 2 := pow_le_pow_left₀ (by positivity) l2 2
  calc ‖P‖ ^ 2 * ‖R‖ ^ 2 ≤ (5 * A * Y ^ 12) ^ 2 * (5 * A * Y ^ 3) ^ 2 :=
        mul_le_mul hn1 hn4 (by positivity) (by positivity)
    _ = 320000 * A * Y ^ 16 * ((A / 8 * Y ^ 6) ^ 2 * (A / 8 * Y ^ 2)) := by ring
    _ ≤ 320000 * A * Y ^ 16 * (‖Q‖ ^ 2 * ‖S‖) := by gcongr

lemma n77_ad5_norm_exp_re (x y : ℝ) : ‖cexp ((x : ℂ) + (y : ℂ) * I)‖ = rexp x := by
  rw [Complex.norm_exp]; simp

/-- One `μ̂`-term of `D̂` at `τ₁ = 1/2 + it/(2π)`, after `T` and `S` at `T₀ = it/π`. -/
lemma n77_ad5_mu_half_term {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) {r : ℝ} (hr1 : 1 / 3 ≤ r)
    (hr2 : r ≤ 2 / 3) (hroff : ∀ m : ℤ, r ≠ m) (hα : (r - 1 / 2) ^ 2 = 1 / 36) :
    ‖zwMuHat (r : ℂ) (n77_ad5_tau1 t) (I * ((t / π : ℝ) : ℂ))‖ *
        (√(t / π) * (rexp (t / 4) * rexp (-(π * (π / t) / 36)))) ≤
      30 * rexp (-(π * (π / t) / 36)) ^ 5 := by
  have hπ := Real.pi_pos
  have hπc : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  set Y := π / t with hYdef
  have hY : 1 ≤ Y := by
    rw [hYdef, le_div_iff₀ ht]; linarith [Real.pi_gt_three]
  set T := I * ((t / π : ℝ) : ℂ) with hT
  have hτ1 : 0 < (n77_ad5_tau1 t).im := by rw [n77_ad5_tau1_im]; positivity
  have hTim : 0 < T.im := by simp [hT]; positivity
  have h2 : 2 * n77_ad5_tau1 t = T + 1 := by
    rw [n77_ad5_tau1, hT]; push_cast; ring
  have hu : ZwOff T (r : ℂ) := by
    have := n77_ad3_zwOff_real hτ1 hroff
    rw [h2] at this; exact n77_ad5_zwOff_sub_one this
  have hv : ZwOff T (n77_ad5_tau1 t) := by
    have := n77_ad3_zwOff_tau hτ1
    rw [h2] at this; exact n77_ad5_zwOff_sub_one this
  have hS := zwMuHat_S hTim hu hv
  have a1 : (r : ℂ) / T = -(r : ℂ) * (I * (Y : ℂ)) := by
    rw [hT, hYdef]; push_cast; field_simp; ring_nf; (try simp only [I_sq]); (try ring)
  have a2 : n77_ad5_tau1 t / T = 1 / 2 - 1 / 2 * (I * (Y : ℂ)) := by
    rw [hT, hYdef, n77_ad5_tau1]; push_cast; field_simp; ring_nf; (try simp only [I_sq]); (try ring)
  have a3 : -1 / T = I * (Y : ℂ) := by
    rw [hT, hYdef]; push_cast; field_simp; ring_nf; (try simp only [I_sq]); (try ring)
  have a4 : -I * T = ((t / π : ℝ) : ℂ) := by
    rw [hT]; ring_nf; simp only [I_sq]; ring
  have hα' : ((r : ℂ) - 1 / 2) ^ 2 = 1 / 36 := by
    have := congrArg (fun x : ℝ ↦ (x : ℂ)) hα; push_cast at this; exact this
  have hsq : ((r : ℂ) - n77_ad5_tau1 t) ^ 2 =
      1 / 36 - 2 * ((r : ℂ) - 1 / 2) * I * ((t : ℂ) / (2 * π)) - ((t : ℂ) / (2 * π)) ^ 2 := by
    rw [n77_ad5_tau1]; push_cast
    linear_combination hα' + ((t : ℂ) / (2 * π)) ^ 2 * I_sq
  have hTd : ∀ Z : ℂ, π * I * Z / T = π ^ 2 / t * Z := by
    intro Z; rw [hT]; push_cast; field_simp
  have a5 : -(π * I * ((r : ℂ) - n77_ad5_tau1 t) ^ 2 / T) =
      ((t / 4 - π ^ 2 / (36 * t) : ℝ) : ℂ) + ((π * (r - 1 / 2) : ℝ) : ℂ) * I := by
    rw [hTd, hsq]; push_cast; field_simp; ring
  rw [a1, a2, a3, a4, a5] at hS
  have hs : ((t / π : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√(t / π) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]; push_cast; rfl
  rw [hs] at hS
  have hn := congrArg norm hS
  rw [norm_mul, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    n77_ad5_norm_exp_re] at hn
  have hb := n77_ad5_muhat_half hY hr1 hr2
  have e : rexp (t / 4 - π ^ 2 / (36 * t)) = rexp (t / 4) * rexp (-(π * Y / 36)) := by
    rw [← Real.exp_add]; congr 1; rw [hYdef]; field_simp; ring
  rw [e] at hn
  rw [hn] at hb
  calc _ = √(t / π) * (rexp (t / 4) * rexp (-(π * Y / 36))) *
        ‖zwMuHat (r : ℂ) (n77_ad5_tau1 t) T‖ := by ring
    _ ≤ _ := hb

/-- `|D̂(1/2 + it/(2π))| ≤ 120√(π/t)e^{−π²/(9t)}` for `0 < t ≤ 1/2`. -/
theorem n77_ad5_Dhat_half {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) :
    ‖n77_ad3_Dhat (n77_ad5_tau1 t)‖ ≤ 120 * (√(π / t) * rexp (-(π ^ 2 / (9 * t)))) := by
  have hπ := Real.pi_pos
  have hτ1 : 0 < (n77_ad5_tau1 t).im := by rw [n77_ad5_tau1_im]; positivity
  have m2 := n77_ad5_mu_half_term ht ht2 (r := 2 / 3) (by norm_num) le_rfl
    n77_ad3_two_thirds (by norm_num)
  have m1 := n77_ad5_mu_half_term ht ht2 (r := 1 / 3) le_rfl (by norm_num)
    n77_ad3_one_third (by norm_num)
  rw [show ((2 / 3 : ℝ) : ℂ) = 2 / 3 by push_cast; ring] at m2
  rw [show ((1 / 3 : ℝ) : ℂ) = 1 / 3 by push_cast; ring] at m1
  set T := I * ((t / π : ℝ) : ℂ) with hT
  have h2 : 2 * n77_ad5_tau1 t = T + 1 := by
    rw [n77_ad5_tau1, hT]; push_cast; ring
  rw [n77_ad3_Dhat_mu hτ1, h2, zwMuHat_T, zwMuHat_T]
  set w := rexp (-(π * (π / t) / 36)) with hw
  set s := √(t / π)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hw0 : 0 < w := Real.exp_pos _
  set E4 := rexp (t / 4)
  have hE4 : 0 < E4 := Real.exp_pos _
  have hD : 0 < s * (E4 * w) := by positivity
  have hn2 : ‖zwMuHat (2 / 3) (n77_ad5_tau1 t) T‖ ≤ 30 * w ^ 5 / (s * (E4 * w)) := by
    rw [le_div_iff₀ hD]; exact m2
  have hn1 : ‖zwMuHat (1 / 3) (n77_ad5_tau1 t) T‖ ≤ 30 * w ^ 5 / (s * (E4 * w)) := by
    rw [le_div_iff₀ hD]; exact m1
  have he1 : -(π * I * n77_ad5_tau1 t / 2) = ((t / 4 : ℝ) : ℂ) + ((-(π / 4)) : ℝ) * I := by
    rw [n77_ad5_tau1]; push_cast; field_simp; ring_nf; simp only [I_sq]; ring
  have he2 : -(π * I / 4) = ((0 : ℝ) : ℂ) + ((-(π / 4)) : ℝ) * I := by push_cast; ring
  rw [he1, he2, ← mul_sub]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, n77_ad5_norm_exp_re, n77_ad5_norm_exp_re, norm_I,
    Real.exp_zero, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hsub := norm_sub_le (zwMuHat (2 / 3) (n77_ad5_tau1 t) T)
    (zwMuHat (1 / 3) (n77_ad5_tau1 t) T)
  have hw4 : w ^ 4 = rexp (-(π ^ 2 / (9 * t))) := by
    rw [hw, ← Real.exp_nat_mul]; congr 1; field_simp; ring
  have hsi : 1 / s = √(π / t) := by
    rw [one_div, ← Real.sqrt_inv, inv_div]
  rw [← hw4, ← hsi]
  calc 2 * 1 * E4 * (1 * ‖zwMuHat (2 / 3) (n77_ad5_tau1 t) T - zwMuHat (1 / 3) (n77_ad5_tau1 t) T‖)
      ≤ 2 * E4 * (30 * w ^ 5 / (s * (E4 * w)) + 30 * w ^ 5 / (s * (E4 * w))) := by
        rw [one_mul, mul_one]
        exact mul_le_mul_of_nonneg_left (hsub.trans (add_le_add hn2 hn1)) (by positivity)
    _ = 120 * (1 / s * w ^ 4) := by field_simp; ring

/-- `𝒞̂₁(τ₁), 𝒞̂₂(τ₁) = O(t^{−1/2}e^{−π²/(9t)})` at `τ₁ = 1/2 + it/(2π)`, `0 < t ≤ 1/2`. -/
theorem n77_ad5_Chat_half : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
    ‖n77_ad3_C1hat (n77_ad5_tau1 t)‖ ≤ C * (√(π / t) * rexp (-(π ^ 2 / (9 * t)))) ∧
    ‖n77_ad3_C2hat (n77_ad5_tau1 t)‖ ≤ C * (√(π / t) * rexp (-(π ^ 2 / (9 * t)))) := by
  refine ⟨640060, fun t ht ht2 ↦ ?_⟩
  have hπ := Real.pi_pos
  have hτ : 0 < (n77_ad5_tau1 t).im := by rw [n77_ad5_tau1_im]; positivity
  obtain ⟨hC1, hC2, -⟩ := n77_ad3_lemmaP409_three_consequently hτ
  rw [n77_ad5_q1] at hC1 hC2
  have hE := n77_ad5_E_half ht ht2
  have hD := n77_ad5_Dhat_half ht ht2
  set w := rexp (-(π ^ 2 / (9 * t))) with hw
  have hY : n77_ad4_Y t ^ 16 ≤ w := by
    rw [n77_ad4_Y, ← Real.exp_nat_mul, hw]; apply Real.exp_le_exp.2
    have : 0 < π ^ 2 / t := by positivity
    have e : ((16 : ℕ) : ℝ) * -(π ^ 2 / (72 * t)) = -(2 / 9) * (π ^ 2 / t) := by
      push_cast; field_simp; ring
    have e' : -(π ^ 2 / (9 * t)) = -(1 / 9) * (π ^ 2 / t) := by field_simp
    rw [e, e']; linarith
  have h2 : √(2 * π / t) ≤ 2 * √(π / t) := by
    rw [show 2 * π / t = 2 * (π / t) by ring, Real.sqrt_mul (by norm_num)]
    gcongr
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs := Real.sqrt_nonneg (π / t)
  have hw0 : 0 < w := Real.exp_pos _
  have hE' : ‖n77_ad3_E (-(rexp (-t) : ℂ))‖ ≤ 640000 * (√(π / t) * w) := by
    refine hE.trans ?_
    have := mul_le_mul h2 hY (by positivity) (by positivity)
    nlinarith
  have hDn : ‖n77_ad3_Dhat (n77_ad5_tau1 t) / 2‖ ≤ 60 * (√(π / t) * w) := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
  constructor
  · rw [hC1]; refine (norm_add_le _ _).trans ?_; linarith
  · rw [hC2]; refine (norm_sub_le _ _).trans ?_; linarith

end MockTheta.N77
