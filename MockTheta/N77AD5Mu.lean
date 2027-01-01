module

public import MockTheta.N77AD5RD
public import QSeries.AppellLerch.ZwegersMuCusp
import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# v288 Corollary 157: `μ̂(−aτ′, v; τ′)` at `τ′ = iY` for `a = 2/3, 1/3`

With `Y ≥ 1`, `w = e^{−πY/36}` (so `q′ = e^{−2πY} = w⁷²`), from the cusp formulas of
`QSeries.AppellLerch.ZwegersMuCusp`:

* `n77_ad5_muhat_two`: `|μ̂(−2iY/3, 1/2; iY) + w¹⁵/2| ≤ 15w¹⁷` (the `n = 0` terms of `μ` and of
  `(i/2)R` give `w¹⁵/2 − w¹⁵`: the sign of `ν − a` disagrees with `sgn ν` at `ν = 1/2`);
* `n77_ad5_muhat_one`: `|μ̂(−iY/3, 1/2; iY) − w³/2| ≤ 15w⁵`;
* `n77_ad5_muhat_half`: `|μ̂(−aiY, 1/2 − iY/2; iY)| ≤ 30w⁵` for `a = 2/3, 1/3`.

These are the `q′`-expansions of the Appell functions in Zwegers' `S`-image of `D̂` at the cusps
`0` and `1/2`.
-/

@[expose] public section

open Finset Filter Topology Complex Real QSeries.Indefinite QSeries.AppellLerch

noncomputable section

namespace MockTheta.N77

lemma n77_ad5_wexp {Y x : ℝ} (k : ℕ) (h : x = -(k * π * Y / 36)) :
    rexp x = rexp (-(π * Y / 36)) ^ k := by
  rw [← Real.exp_nat_mul, h]; ring_nf

lemma n77_ad5_exp_mul_w {Y x : ℝ} (k : ℕ) (h : x = k * π * Y / 36) :
    rexp x * rexp (-(π * Y / 36)) ^ k = 1 := by
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff, h]; ring

lemma n77_ad5_w_facts {Y : ℝ} (hY : 1 ≤ Y) :
    0 < rexp (-(π * Y / 36)) ∧ rexp (-(π * Y / 36)) ≤ 1 ∧ rexp (-(π * Y / 36)) ^ 36 ≤ 1 / 2 := by
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by nlinarith), ?_⟩
  rw [← n77_ad5_wexp 36 (x := -(π * Y)) (by ring)]
  refine le_trans (Real.exp_le_exp.2 (by nlinarith)) zw_exp_neg_two_le_half

lemma n77_ad5_c0_two {Y : ℝ} (hY : 0 < Y) :
    |zwCuspC (2 / 3) Y 0 - 2| ≤ rexp (-(π * Y / 36)) ^ 2 := by
  set x := (((0 : ℤ) : ℝ) + 1 / 2 - 2 / 3) * √(2 * Y) with hx
  have hs0 : 0 < √(2 * Y) := Real.sqrt_pos.2 (by linarith)
  have hneg : x < 0 := by rw [hx]; push_cast; nlinarith
  have h := abs_erfE_sub_sign_le x
  rw [Real.sign_of_neg hneg] at h
  have hx2 : -π * x ^ 2 = -(2 * π * Y / 36) := by
    rw [hx, mul_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  rw [hx2] at h
  rw [zwCuspC, ← n77_ad5_wexp 2 (x := -(2 * π * Y / 36)) (by push_cast; ring)]
  have : zwSignR 0 = 1 := by simp [zwSignR]
  rw [this, ← hx, show 1 - erfE x - 2 = -(erfE x - -1) by ring, abs_neg]
  exact h

lemma n77_ad5_c0_one {Y : ℝ} (hY : 0 < Y) :
    |zwCuspC (1 / 3) Y 0| ≤ rexp (-(π * Y / 36)) ^ 2 := by
  refine (abs_zwCuspC_le hY (fun _ ↦ by norm_num) (fun h ↦ by omega)).trans (le_of_eq ?_)
  exact n77_ad5_wexp 2 (by push_cast; ring)

/-- `|μ̂(−2iY/3, 1/2; iY) + w¹⁵/2| ≤ 15w¹⁷`, `w = e^{−πY/36}`, `Y ≥ 1`. -/
theorem n77_ad5_muhat_two {Y : ℝ} (hY : 1 ≤ Y) :
    ‖zwMuHat (-((2 / 3 : ℝ) : ℂ) * (I * Y)) (1 / 2) (I * Y) +
      1 / 2 * ((rexp (-(π * Y / 36)) ^ 15 : ℝ) : ℂ)‖ ≤ 15 * rexp (-(π * Y / 36)) ^ 17 := by
  have hπ := Real.pi_pos
  have hY0 : 0 < Y := by linarith
  set w := rexp (-(π * Y / 36)) with hw
  obtain ⟨hw0, hw1, hw36⟩ := n77_ad5_w_facts hY
  rw [← hw] at hw0 hw1 hw36
  obtain ⟨δ, hδ0, hδ1, hth⟩ := zwTheta_cusp_zero hY0
  have hmu := zwMu_cusp_eq Y (2 / 3) 0
  rw [show (1 / 2 : ℂ) - ((0 : ℝ) : ℂ) * (I * Y) = 1 / 2 by simp, hth] at hmu
  obtain ⟨-, hS⟩ := zwCuspS_tail (a := 2 / 3) (β := 0) hY (by norm_num) le_rfl le_rfl
    (by norm_num)
  have hR := zwR_cusp_eq hY0 (2 / 3)
  obtain ⟨-, hRt⟩ := zwCuspRT_tail hY0 (a := 2 / 3) (by norm_num) (by norm_num)
  have hc0 := n77_ad5_c0_two hY0
  rw [← hw] at hc0
  -- powers of `w`
  have e72 : rexp (-(2 * π * Y) * (1 - 0)) = w ^ 72 := n77_ad5_wexp 72 (by ring)
  have e120 : rexp (-(2 * π * Y) * (2 / 3 + 1)) = w ^ 120 := n77_ad5_wexp 120 (by ring)
  have e36 : rexp (-(π * Y)) = w ^ 36 := n77_ad5_wexp 36 (by ring)
  have e81 : rexp (-(9 * π * Y / 4)) = w ^ 81 := n77_ad5_wexp 81 (by ring)
  have e72' : rexp (-(2 * π * Y)) = w ^ 72 := n77_ad5_wexp 72 (by ring)
  have e9 : rexp (-(π * Y / 4)) = w ^ 9 := n77_ad5_wexp 9 (by ring)
  have e41 : rexp (-(2 * π * Y) * (9 / 8 - 3 / 2 * (2 / 3) + (2 / 3) ^ 2)) = w ^ 41 :=
    n77_ad5_wexp 41 (by ring)
  have e65 : rexp (-(2 * π * Y) * (1 / 8 + 2 / 3 / 2 + (2 / 3) ^ 2)) = w ^ 65 :=
    n77_ad5_wexp 65 (by ring)
  have e24 : rexp (π * (2 / 3) * Y) * w ^ 24 = 1 := n77_ad5_exp_mul_w 24 (by ring)
  have e48 : rexp (2 * π * Y * (2 / 3)) * w ^ 48 = 1 := n77_ad5_exp_mul_w 48 (by ring)
  have e15 : zwCuspRT (2 / 3) Y 0 = zwCuspC (2 / 3) Y 0 * w ^ 15 := by
    rw [zwCuspRT]; congr 1; exact n77_ad5_wexp 15 (by push_cast; ring)
  rw [e72, e120, e36] at hS
  rw [e41, e65, e36] at hRt
  rw [e81, e72'] at hδ1
  rw [e9] at hmu
  -- the pieces as real numbers
  set s0 := zwCuspS (2 / 3) 0 Y 0 with hs0def
  set X := rexp (2 * π * Y * (2 / 3)) with hXdef
  have hs0 : s0 = 1 / (1 - X) := by
    rw [hs0def, zwCuspS]; congr 1 <;> simp [hXdef]
  have hw48 : w ^ 48 ≤ 1 / 2 := by
    calc w ^ 48 = w ^ 36 * w ^ 12 := by ring
      _ ≤ 1 / 2 * 1 := mul_le_mul hw36 (pow_le_one₀ hw0.le hw1) (by positivity) (by norm_num)
      _ = 1 / 2 := by ring
  have hs0w : |s0 + w ^ 48| ≤ 2 * w ^ 96 := by
    have h2 : w ^ 48 ≠ 0 := by positivity
    have h1 : w ^ 48 - 1 ≠ 0 := by linarith
    have hX : 1 - X = (w ^ 48 - 1) / w ^ 48 := by
      field_simp; linear_combination -e48
    have hs0' : s0 + w ^ 48 = -(w ^ 96 / (1 - w ^ 48)) := by
      rw [hs0, hX, one_div_div]
      have h3 : 1 - w ^ 48 ≠ 0 := by linarith
      field_simp; ring
    rw [hs0', abs_neg, abs_of_nonneg (by
        have : 0 < 1 - w ^ 48 := by linarith
        positivity), div_le_iff₀ (by linarith)]
    nlinarith [pow_pos hw0 96]
  set S := ∑' n : ℤ, (zwCuspS (2 / 3) 0 Y n : ℂ)
  set SR := ∑' n : ℤ, (zwCuspRT (2 / 3) Y n : ℂ)
  set Θ := 2 * w ^ 9 + δ with hΘ
  have hΘ0 : 2 * w ^ 9 ≤ Θ := by linarith
  have hw9 : 0 < w ^ 9 := pow_pos hw0 9
  have hΘc : (Θ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < Θ).ne'
  have hw24c : ((w ^ 24 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hw0 24).ne'
  have hpre : (rexp (π * (2 / 3) * Y) : ℂ) = 1 / ((w ^ 24 : ℝ) : ℂ) := by
    rw [eq_div_iff hw24c]; exact_mod_cast e24
  -- `μ̂ = μ − SR/2`
  have hhat : zwMuHat (-((2 / 3 : ℝ) : ℂ) * (I * Y)) (1 / 2) (I * Y) =
      -S / (((w ^ 24 : ℝ) : ℂ) * Θ) - SR / 2 := by
    rw [zwMuHat, hmu, show -((2 / 3 : ℝ) : ℂ) * (I * Y) - 1 / 2 =
      -((2 / 3 : ℝ) : ℂ) * (I * Y) - 1 / 2 from rfl, hR, hpre]
    push_cast
    field_simp
    rw [I_sq]
    ring
  -- the main identity
  have hwc : (w : ℂ) ≠ 0 := by exact_mod_cast hw0.ne'
  have hmain : zwMuHat (-((2 / 3 : ℝ) : ℂ) * (I * Y)) (1 / 2) (I * Y) +
      1 / 2 * ((w ^ 15 : ℝ) : ℂ) =
      -(2 * S + ((w ^ 39 * Θ : ℝ) : ℂ)) / (2 * ((w ^ 24 * Θ : ℝ) : ℂ)) -
      (SR - 2 * ((w ^ 15 : ℝ) : ℂ)) / 2 := by
    rw [hhat]
    push_cast
    field_simp
    ring
  have hnumid : 2 * S + ((w ^ 39 * Θ : ℝ) : ℂ) =
      2 * (S - s0) + 2 * ((s0 + w ^ 48 : ℝ) : ℂ) + ((w ^ 39 * δ : ℝ) : ℂ) := by
    rw [hΘ]; push_cast; ring
  have hRid : SR - 2 * ((w ^ 15 : ℝ) : ℂ) =
      (SR - (zwCuspRT (2 / 3) Y 0 : ℂ)) + (((zwCuspC (2 / 3) Y 0 - 2) * w ^ 15 : ℝ) : ℂ) := by
    rw [e15]; push_cast; ring
  rw [hmain, hnumid, hRid]
  refine (norm_sub_le _ _).trans ?_
  have hw24 : 0 < w ^ 24 := pow_pos hw0 24
  have hden : 4 * w ^ 33 ≤ 2 * (w ^ 24 * Θ) := by
    have := mul_le_mul_of_nonneg_left hΘ0 hw24.le
    have e : w ^ 24 * (2 * w ^ 9) = 2 * w ^ 33 := by ring
    linarith
  have hw36' : 1 / 2 ≤ 1 - w ^ 36 := by linarith
  have h72 : w ^ 72 ≤ 1 / 2 := by
    calc w ^ 72 = w ^ 36 * w ^ 36 := by ring
      _ ≤ 1 / 2 * 1 := mul_le_mul hw36 (pow_le_one₀ hw0.le hw1) (by positivity) (by norm_num)
      _ = 1 / 2 := by ring
  have hSb : ‖S - (s0 : ℂ)‖ ≤ 16 * w ^ 72 := by
    refine hS.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : w ^ 120 ≤ w ^ 72 := pow_le_pow_of_le_one hw0.le hw1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hw36' (by positivity : (0 : ℝ) ≤ 16 * w ^ 72)
    linarith
  have hδb : δ ≤ 4 * w ^ 81 := by
    refine hδ1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have h2 := mul_le_mul_of_nonneg_left (by linarith : 1 / 2 ≤ 1 - w ^ 72)
      (by positivity : (0 : ℝ) ≤ 4 * w ^ 81)
    linarith
  have hRb : ‖SR - (zwCuspRT (2 / 3) Y 0 : ℂ)‖ ≤ 8 * w ^ 41 := by
    refine hRt.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : w ^ 65 ≤ w ^ 41 := pow_le_pow_of_le_one hw0.le hw1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hw36' (by positivity : (0 : ℝ) ≤ 8 * w ^ 41)
    linarith
  have hnum : ‖2 * (S - s0) + 2 * ((s0 + w ^ 48 : ℝ) : ℂ) + ((w ^ 39 * δ : ℝ) : ℂ)‖ ≤
      40 * w ^ 72 := by
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add_left (norm_add_le _ _) _).trans ?_
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ w ^ 39 * δ), show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h96 : w ^ 96 ≤ w ^ 72 := pow_le_pow_of_le_one hw0.le hw1 (by norm_num)
    have h120 : w ^ 39 * δ ≤ 4 * w ^ 120 := by
      have := mul_le_mul_of_nonneg_left hδb (pow_pos hw0 39).le
      calc w ^ 39 * δ ≤ w ^ 39 * (4 * w ^ 81) := this
        _ = 4 * w ^ 120 := by ring
    have h120' : w ^ 120 ≤ w ^ 72 := pow_le_pow_of_le_one hw0.le hw1 (by norm_num)
    linarith
  have hfirst : ‖-(2 * (S - s0) + 2 * ((s0 + w ^ 48 : ℝ) : ℂ) + ((w ^ 39 * δ : ℝ) : ℂ)) /
      (2 * ((w ^ 24 * Θ : ℝ) : ℂ))‖ ≤ 10 * w ^ 39 := by
    have hpos : 0 < 2 * (w ^ 24 * Θ) := by linarith [pow_pos hw0 33]
    rw [norm_div, norm_neg, norm_mul, norm_real, Real.norm_of_nonneg (by positivity),
      show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ hpos]
    calc _ ≤ 40 * w ^ 72 := hnum
      _ = 10 * w ^ 39 * (4 * w ^ 33) := by ring
      _ ≤ 10 * w ^ 39 * (2 * (w ^ 24 * Θ)) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
  have hsecond : ‖((SR - (zwCuspRT (2 / 3) Y 0 : ℂ)) +
      (((zwCuspC (2 / 3) Y 0 - 2) * w ^ 15 : ℝ) : ℂ)) / 2‖ ≤ 5 * w ^ 17 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ (by norm_num)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hw0 15)]
    have h1 : |zwCuspC (2 / 3) Y 0 - 2| * w ^ 15 ≤ w ^ 17 := by
      calc _ ≤ w ^ 2 * w ^ 15 := mul_le_mul_of_nonneg_right hc0 (pow_pos hw0 15).le
        _ = w ^ 17 := by ring
    have h41 : w ^ 41 ≤ w ^ 17 := pow_le_pow_of_le_one hw0.le hw1 (by norm_num)
    calc _ ≤ 8 * w ^ 41 + w ^ 17 := add_le_add hRb h1
      _ ≤ 5 * w ^ 17 * 2 := by linarith [pow_pos hw0 17]
  have h39 : w ^ 39 ≤ w ^ 17 := pow_le_pow_of_le_one hw0.le hw1 (by norm_num)
  linarith [pow_pos hw0 17]

lemma n77_ad5_w24 {Y : ℝ} (hY : 1 ≤ Y) : rexp (-(π * Y / 36)) ^ 24 ≤ 1 / 2 := by
  have hπ3 := Real.pi_gt_three
  rw [← n77_ad5_wexp 24 (x := -(2 * π * Y / 3)) (by ring)]
  refine le_trans (Real.exp_le_exp.2 (by nlinarith)) zw_exp_neg_two_le_half

/-- `|μ̂(−iY/3, 1/2; iY) − w³/2| ≤ 15w⁵`, `w = e^{−πY/36}`, `Y ≥ 1`. -/
theorem n77_ad5_muhat_one {Y : ℝ} (hY : 1 ≤ Y) :
    ‖zwMuHat (-((1 / 3 : ℝ) : ℂ) * (I * Y)) (1 / 2) (I * Y) -
      1 / 2 * ((rexp (-(π * Y / 36)) ^ 3 : ℝ) : ℂ)‖ ≤ 15 * rexp (-(π * Y / 36)) ^ 5 := by
  have hπ := Real.pi_pos
  have hY0 : 0 < Y := by linarith
  have h24 := n77_ad5_w24 hY
  set w := rexp (-(π * Y / 36)) with hw
  obtain ⟨hw0, hw1, hw36⟩ := n77_ad5_w_facts hY
  rw [← hw] at hw0 hw1 hw36
  obtain ⟨δ, hδ0, hδ1, hth⟩ := zwTheta_cusp_zero hY0
  have hmu := zwMu_cusp_eq Y (1 / 3) 0
  rw [show (1 / 2 : ℂ) - ((0 : ℝ) : ℂ) * (I * Y) = 1 / 2 by simp, hth] at hmu
  obtain ⟨-, hS⟩ := zwCuspS_tail (a := 1 / 3) (β := 0) hY (by norm_num) (by norm_num) le_rfl
    (by norm_num)
  have hR := zwR_cusp_eq hY0 (1 / 3)
  obtain ⟨-, hRt⟩ := zwCuspRT_tail hY0 (a := 1 / 3) (by norm_num) (by norm_num)
  have hc0 := n77_ad5_c0_one hY0
  rw [← hw] at hc0
  have e72 : rexp (-(2 * π * Y) * (1 - 0)) = w ^ 72 := n77_ad5_wexp 72 (by ring)
  have e96 : rexp (-(2 * π * Y) * (1 / 3 + 1)) = w ^ 96 := n77_ad5_wexp 96 (by ring)
  have e36 : rexp (-(π * Y)) = w ^ 36 := n77_ad5_wexp 36 (by ring)
  have e81 : rexp (-(9 * π * Y / 4)) = w ^ 81 := n77_ad5_wexp 81 (by ring)
  have e72' : rexp (-(2 * π * Y)) = w ^ 72 := n77_ad5_wexp 72 (by ring)
  have e9 : rexp (-(π * Y / 4)) = w ^ 9 := n77_ad5_wexp 9 (by ring)
  have e53 : rexp (-(2 * π * Y) * (9 / 8 - 3 / 2 * (1 / 3) + (1 / 3) ^ 2)) = w ^ 53 :=
    n77_ad5_wexp 53 (by ring)
  have e29 : rexp (-(2 * π * Y) * (1 / 8 + 1 / 3 / 2 + (1 / 3) ^ 2)) = w ^ 29 :=
    n77_ad5_wexp 29 (by ring)
  have e12 : rexp (π * (1 / 3) * Y) * w ^ 12 = 1 := n77_ad5_exp_mul_w 12 (by ring)
  have e24 : rexp (2 * π * Y * (1 / 3)) * w ^ 24 = 1 := n77_ad5_exp_mul_w 24 (by ring)
  have e3 : zwCuspRT (1 / 3) Y 0 = zwCuspC (1 / 3) Y 0 * w ^ 3 := by
    rw [zwCuspRT]; congr 1; exact n77_ad5_wexp 3 (by push_cast; ring)
  rw [e72, e96, e36] at hS
  rw [e53, e29, e36] at hRt
  rw [e81, e72'] at hδ1
  rw [e9] at hmu
  set s0 := zwCuspS (1 / 3) 0 Y 0 with hs0def
  set X := rexp (2 * π * Y * (1 / 3)) with hXdef
  have hs0 : s0 = 1 / (1 - X) := by
    rw [hs0def, zwCuspS]; congr 1 <;> simp [hXdef]
  have hs0w : |s0 + w ^ 24| ≤ 2 * w ^ 48 := by
    have h2 : w ^ 24 ≠ 0 := by positivity
    have h1 : w ^ 24 - 1 ≠ 0 := by linarith
    have hX : 1 - X = (w ^ 24 - 1) / w ^ 24 := by
      field_simp; linear_combination -e24
    have hs0' : s0 + w ^ 24 = -(w ^ 48 / (1 - w ^ 24)) := by
      rw [hs0, hX, one_div_div]
      have h3 : 1 - w ^ 24 ≠ 0 := by linarith
      field_simp; ring
    rw [hs0', abs_neg, abs_of_nonneg (by
        have : 0 < 1 - w ^ 24 := by linarith
        positivity), div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left (by linarith : 1 / 2 ≤ 1 - w ^ 24)
      (by positivity : (0 : ℝ) ≤ 2 * w ^ 48)
    linarith
  set S := ∑' n : ℤ, (zwCuspS (1 / 3) 0 Y n : ℂ)
  set SR := ∑' n : ℤ, (zwCuspRT (1 / 3) Y n : ℂ)
  set Θ := 2 * w ^ 9 + δ with hΘ
  have hΘ0 : 2 * w ^ 9 ≤ Θ := by linarith
  have hΘc : (Θ : ℂ) ≠ 0 := by exact_mod_cast (by linarith [pow_pos hw0 9] : (0 : ℝ) < Θ).ne'
  have hw12c : ((w ^ 12 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hw0 12).ne'
  have hpre : (rexp (π * (1 / 3) * Y) : ℂ) = 1 / ((w ^ 12 : ℝ) : ℂ) := by
    rw [eq_div_iff hw12c]; exact_mod_cast e12
  have hwc : (w : ℂ) ≠ 0 := by exact_mod_cast hw0.ne'
  have hmain : zwMuHat (-((1 / 3 : ℝ) : ℂ) * (I * Y)) (1 / 2) (I * Y) -
      1 / 2 * ((w ^ 3 : ℝ) : ℂ) =
      -(2 * S + ((w ^ 15 * Θ : ℝ) : ℂ)) / (2 * ((w ^ 12 * Θ : ℝ) : ℂ)) - SR / 2 := by
    rw [zwMuHat, hmu, hR, hpre]
    push_cast
    field_simp
    rw [I_sq]
    ring
  have hnumid : 2 * S + ((w ^ 15 * Θ : ℝ) : ℂ) =
      2 * (S - s0) + 2 * ((s0 + w ^ 24 : ℝ) : ℂ) + ((w ^ 15 * δ : ℝ) : ℂ) := by
    rw [hΘ]; push_cast; ring
  have hRid : SR = (SR - (zwCuspRT (1 / 3) Y 0 : ℂ)) + ((zwCuspC (1 / 3) Y 0 * w ^ 3 : ℝ) : ℂ) := by
    rw [e3]; ring
  rw [hmain, hnumid]
  refine (norm_sub_le _ _).trans ?_
  have hw12 : 0 < w ^ 12 := pow_pos hw0 12
  have hden : 4 * w ^ 21 ≤ 2 * (w ^ 12 * Θ) := by
    have := mul_le_mul_of_nonneg_left hΘ0 hw12.le
    have e : w ^ 12 * (2 * w ^ 9) = 2 * w ^ 21 := by ring
    linarith
  have hw36' : 1 / 2 ≤ 1 - w ^ 36 := by linarith
  have h72 : w ^ 72 ≤ 1 / 2 := by
    calc w ^ 72 = w ^ 36 * w ^ 36 := by ring
      _ ≤ 1 / 2 * 1 := mul_le_mul hw36 (pow_le_one₀ hw0.le hw1) (by positivity) (by norm_num)
      _ = 1 / 2 := by ring
  have hSb : ‖S - (s0 : ℂ)‖ ≤ 16 * w ^ 72 := by
    refine hS.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : w ^ 96 ≤ w ^ 72 := pow_le_pow_of_le_one hw0.le hw1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hw36' (by positivity : (0 : ℝ) ≤ 16 * w ^ 72)
    linarith
  have hδb : δ ≤ 4 * w ^ 81 := by
    refine hδ1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have h2 := mul_le_mul_of_nonneg_left (by linarith : 1 / 2 ≤ 1 - w ^ 72)
      (by positivity : (0 : ℝ) ≤ 4 * w ^ 81)
    linarith
  have hRb : ‖SR - (zwCuspRT (1 / 3) Y 0 : ℂ)‖ ≤ 8 * w ^ 29 := by
    refine hRt.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : w ^ 53 ≤ w ^ 29 := pow_le_pow_of_le_one hw0.le hw1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hw36' (by positivity : (0 : ℝ) ≤ 8 * w ^ 29)
    linarith
  have hnum : ‖2 * (S - s0) + 2 * ((s0 + w ^ 24 : ℝ) : ℂ) + ((w ^ 15 * δ : ℝ) : ℂ)‖ ≤
      40 * w ^ 48 := by
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add_left (norm_add_le _ _) _).trans ?_
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ w ^ 15 * δ), show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h1 : w ^ 72 ≤ w ^ 48 := pow_le_pow_of_le_one hw0.le hw1 (by norm_num)
    have h2 : w ^ 15 * δ ≤ 4 * w ^ 96 := by
      have := mul_le_mul_of_nonneg_left hδb (pow_pos hw0 15).le
      calc w ^ 15 * δ ≤ w ^ 15 * (4 * w ^ 81) := this
        _ = 4 * w ^ 96 := by ring
    have h3 : w ^ 96 ≤ w ^ 48 := pow_le_pow_of_le_one hw0.le hw1 (by norm_num)
    linarith
  have hfirst : ‖-(2 * (S - s0) + 2 * ((s0 + w ^ 24 : ℝ) : ℂ) + ((w ^ 15 * δ : ℝ) : ℂ)) /
      (2 * ((w ^ 12 * Θ : ℝ) : ℂ))‖ ≤ 10 * w ^ 27 := by
    have hpos : 0 < 2 * (w ^ 12 * Θ) := by linarith [pow_pos hw0 21]
    rw [norm_div, norm_neg, norm_mul, norm_real, Real.norm_of_nonneg (by positivity),
      show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ hpos]
    calc _ ≤ 40 * w ^ 48 := hnum
      _ = 10 * w ^ 27 * (4 * w ^ 21) := by ring
      _ ≤ 10 * w ^ 27 * (2 * (w ^ 12 * Θ)) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
  have hsecond : ‖SR / 2‖ ≤ 5 * w ^ 5 := by
    rw [hRid, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ (by norm_num)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hw0 3)]
    have h1 : |zwCuspC (1 / 3) Y 0| * w ^ 3 ≤ w ^ 5 := by
      calc _ ≤ w ^ 2 * w ^ 3 := mul_le_mul_of_nonneg_right hc0 (pow_pos hw0 3).le
        _ = w ^ 5 := by ring
    have h29 : w ^ 29 ≤ w ^ 5 := pow_le_pow_of_le_one hw0.le hw1 (by norm_num)
    calc _ ≤ 8 * w ^ 29 + w ^ 5 := add_le_add hRb h1
      _ ≤ 5 * w ^ 5 * 2 := by linarith [pow_pos hw0 5]
  have h27 : w ^ 27 ≤ w ^ 5 := pow_le_pow_of_le_one hw0.le hw1 (by norm_num)
  linarith [pow_pos hw0 5]

/-- `|μ̂(−aiY, 1/2 − iY/2; iY)| ≤ 30w⁵` for `1/3 ≤ a ≤ 2/3`, `w = e^{−πY/36}`, `Y ≥ 1`. -/
theorem n77_ad5_muhat_half {Y a : ℝ} (hY : 1 ≤ Y) (ha0 : 1 / 3 ≤ a) (ha1 : a ≤ 2 / 3) :
    ‖zwMuHat (-(a : ℂ) * (I * Y)) (1 / 2 - 1 / 2 * (I * Y)) (I * Y)‖ ≤
      30 * rexp (-(π * Y / 36)) ^ 5 := by
  have hπ := Real.pi_pos
  have hY0 : 0 < Y := by linarith
  set w := rexp (-(π * Y / 36)) with hw
  obtain ⟨hw0, hw1, hw36⟩ := n77_ad5_w_facts hY
  rw [← hw] at hw0 hw1 hw36
  obtain ⟨G, hG, hth⟩ := zwTheta_cusp_half hY0
  have hmu := zwMu_cusp_eq Y a (1 / 2)
  rw [show (1 / 2 : ℂ) - ((1 / 2 : ℝ) : ℂ) * (I * Y) = 1 / 2 - 1 / 2 * (I * Y) by push_cast; ring,
    hth] at hmu
  obtain ⟨-, hS⟩ := zwCuspS_tail (a := a) (β := 1 / 2) hY (by linarith) ha1 (by norm_num) le_rfl
  have hR := zwR_cusp_eq hY0 (a - 1 / 2)
  obtain ⟨-, hRt⟩ := zwCuspRT_tail hY0 (a := a - 1 / 2) (by linarith) (by linarith)
  have hargs : -(a : ℂ) * (I * Y) - (1 / 2 - 1 / 2 * (I * Y)) =
      -((a - 1 / 2 : ℝ) : ℂ) * (I * Y) - 1 / 2 := by push_cast; ring
  have hG0 : 0 < G := lt_of_lt_of_le (Real.exp_pos _) hG
  have hP : 0 < π * Y := by positivity
  have hπY : 3 ≤ π * Y := by
    nlinarith [mul_nonneg (by linarith [Real.pi_gt_three] : (0 : ℝ) ≤ π - 3)
      (by linarith : (0 : ℝ) ≤ Y - 1), Real.pi_gt_three]
  -- `μ`
  have hmub : ‖zwMu (-(a : ℂ) * (I * Y)) (1 / 2 - 1 / 2 * (I * Y)) (I * Y)‖ ≤ 18 * w ^ 21 := by
    rw [hmu, norm_mul, norm_div, norm_neg, norm_real, norm_real, Real.norm_of_nonneg hG0.le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hs0 : |zwCuspS a (1 / 2) Y 0| ≤ 2 * rexp (-(2 * π * Y * a)) := by
      rw [zwCuspS]
      simp only [Int.cast_zero, mul_zero, sub_zero, zero_pow two_ne_zero, add_zero,
        zero_div, Real.exp_zero]
      have hX : 2 ≤ rexp (2 * π * Y * a) := by
        have := Real.add_one_le_exp (2 * π * Y * a)
        have : 1 ≤ 2 * π * Y * a := by linarith [mul_le_mul_of_nonneg_left ha0 hP.le]
        linarith
      rw [abs_div, abs_one, abs_of_neg (by linarith), div_le_iff₀ (by linarith), Real.exp_neg]
      have h1 : rexp (2 * π * Y * a) * (rexp (2 * π * Y * a))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.exp_pos _).ne'
      have hinv : (rexp (2 * π * Y * a))⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
      have e : 2 * (rexp (2 * π * Y * a))⁻¹ * -(1 - rexp (2 * π * Y * a)) =
          2 * (rexp (2 * π * Y * a) * (rexp (2 * π * Y * a))⁻¹) - 2 * (rexp (2 * π * Y * a))⁻¹ := by
        ring
      rw [e, h1]; linarith
    have hSb : ‖∑' n : ℤ, (zwCuspS a (1 / 2) Y n : ℂ)‖ ≤
        2 * rexp (-(2 * π * Y * a)) + 16 * w ^ 36 := by
      have h := norm_le_norm_add_norm_sub' (∑' n : ℤ, (zwCuspS a (1 / 2) Y n : ℂ))
        (zwCuspS a (1 / 2) Y 0 : ℂ)
      have e1 : rexp (-(2 * π * Y) * (1 - 1 / 2)) = w ^ 36 := n77_ad5_wexp 36 (by ring)
      have e36 : rexp (-(π * Y)) = w ^ 36 := n77_ad5_wexp 36 (by ring)
      rw [e1, e36] at hS
      have h2 : rexp (-(2 * π * Y) * (a + 1)) ≤ w ^ 36 := by
        rw [← e36]; apply Real.exp_le_exp.2
        linarith [mul_nonneg hP.le (by linarith : (0 : ℝ) ≤ a)]
      have h3 : 2 * (2 * w ^ 36 + 2 * rexp (-(2 * π * Y) * (a + 1))) / (1 - w ^ 36) ≤
          16 * w ^ 36 := by
        rw [div_le_iff₀ (by linarith)]
        have := mul_le_mul_of_nonneg_left (by linarith : 1 / 2 ≤ 1 - w ^ 36)
          (by positivity : (0 : ℝ) ≤ 16 * w ^ 36)
        linarith
      rw [norm_real, Real.norm_eq_abs] at h
      linarith
    have key : rexp (π * a * Y) / G * (2 * rexp (-(2 * π * Y * a)) + 16 * w ^ 36) ≤
        18 * w ^ 21 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hG0]
      have e1 : rexp (π * a * Y) * rexp (-(2 * π * Y * a)) ≤ w ^ 12 := by
        rw [← Real.exp_add, ← n77_ad5_wexp 12 (x := -(12 * π * Y / 36)) rfl]
        apply Real.exp_le_exp.2
        linarith [mul_nonneg hP.le (by linarith : (0 : ℝ) ≤ a - 1 / 3)]
      have e2 : rexp (π * a * Y) * w ^ 36 ≤ w ^ 12 := by
        rw [← n77_ad5_wexp 36 (x := -(36 * π * Y / 36)) rfl, ← Real.exp_add,
          ← n77_ad5_wexp 12 (x := -(12 * π * Y / 36)) rfl]
        apply Real.exp_le_exp.2
        linarith [mul_nonneg hP.le (by linarith : (0 : ℝ) ≤ 2 / 3 - a)]
      have e3 : w ^ 12 = w ^ 21 * rexp (π * Y / 4) := by
        rw [← n77_ad5_wexp 21 (x := -(21 * π * Y / 36)) rfl,
          ← n77_ad5_wexp 12 (x := -(12 * π * Y / 36)) rfl, ← Real.exp_add]
        congr 1; ring
      have h4 : 18 * w ^ 21 * rexp (π * Y / 4) ≤ 18 * w ^ 21 * G :=
        mul_le_mul_of_nonneg_left hG (by positivity)
      have e : rexp (π * a * Y) * (2 * rexp (-(2 * π * Y * a)) + 16 * w ^ 36) =
          2 * (rexp (π * a * Y) * rexp (-(2 * π * Y * a))) + 16 * (rexp (π * a * Y) * w ^ 36) := by
        ring
      have e' : 18 * w ^ 21 * rexp (π * Y / 4) = 18 * (w ^ 21 * rexp (π * Y / 4)) := by ring
      rw [e]; rw [e3] at e1 e2; linarith
    calc rexp (π * a * Y) / G * ‖∑' n : ℤ, (zwCuspS a (1 / 2) Y n : ℂ)‖
        ≤ rexp (π * a * Y) / G * (2 * rexp (-(2 * π * Y * a)) + 16 * w ^ 36) :=
          mul_le_mul_of_nonneg_left hSb (by positivity)
      _ ≤ 18 * w ^ 21 := key
  -- `R`
  have hRb : ‖∑' n : ℤ, (zwCuspRT (a - 1 / 2) Y n : ℂ)‖ ≤ 9 * w ^ 5 := by
    have h := norm_le_norm_add_norm_sub' (∑' n : ℤ, (zwCuspRT (a - 1 / 2) Y n : ℂ))
      (zwCuspRT (a - 1 / 2) Y 0 : ℂ)
    have e36 : rexp (-(π * Y)) = w ^ 36 := n77_ad5_wexp 36 (by ring)
    have e5 : rexp (-(2 * π * Y) * (5 / 72)) = w ^ 5 := n77_ad5_wexp 5 (by ring)
    rw [e36] at hRt
    have h0 : |zwCuspRT (a - 1 / 2) Y 0| ≤ w ^ 5 := by
      refine (abs_zwCuspRT_le hY0 (fun _ ↦ by push_cast; linarith) (fun h ↦ by omega)).trans ?_
      rw [← e5]; apply Real.exp_le_exp.2; push_cast
      linarith [mul_nonneg hP.le (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 6 - (a - 1 / 2))
        (by linarith : (0 : ℝ) ≤ 1 / 3 - (a - 1 / 2)))]
    have h1 : rexp (-(2 * π * Y) * (9 / 8 - 3 / 2 * (a - 1 / 2) + (a - 1 / 2) ^ 2)) ≤ w ^ 5 := by
      rw [← e5]; apply Real.exp_le_exp.2
      linarith [mul_nonneg hP.le (sq_nonneg (a - 1 / 2)),
        mul_nonneg hP.le (by linarith : (0 : ℝ) ≤ 1 / 6 - (a - 1 / 2))]
    have h2 : rexp (-(2 * π * Y) * (1 / 8 + (a - 1 / 2) / 2 + (a - 1 / 2) ^ 2)) ≤ w ^ 5 := by
      rw [← e5]; apply Real.exp_le_exp.2
      linarith [mul_nonneg hP.le (mul_nonneg (by linarith : (0 : ℝ) ≤ (a - 1 / 2) + 1 / 6)
        (by linarith : (0 : ℝ) ≤ (a - 1 / 2) + 1 / 3))]
    have h3 : 2 * (rexp (-(2 * π * Y) * (9 / 8 - 3 / 2 * (a - 1 / 2) + (a - 1 / 2) ^ 2)) +
        rexp (-(2 * π * Y) * (1 / 8 + (a - 1 / 2) / 2 + (a - 1 / 2) ^ 2))) / (1 - w ^ 36) ≤
        8 * w ^ 5 := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left (by linarith : 1 / 2 ≤ 1 - w ^ 36)
        (by positivity : (0 : ℝ) ≤ 8 * w ^ 5)
      linarith
    rw [norm_real, Real.norm_eq_abs] at h
    linarith
  rw [zwMuHat, hargs, hR]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_div, norm_I, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have h21 : w ^ 21 ≤ w ^ 5 := pow_le_pow_of_le_one hw0.le hw1 (by norm_num)
  linarith [pow_pos hw0 5]

end MockTheta.N77
