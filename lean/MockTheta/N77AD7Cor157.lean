module

public import MockTheta.N77AD5Cor157
public import MockTheta.N77AD7Psi
public import MockTheta.N77AD5RD
import Mathlib.Tactic

/-!
# v288 Corollary 157 with the sharp outside obstructions

`n77_ad5_cor157_one`, `n77_ad5_cor157_two` bound the outside obstructions
`R·(2 − Ψ₃)`, `R·(3Ψ₄ − 2)` by `O(t^{−1}e^{−c/t})`, using only `Ψ₃, Ψ₄ = O(1/t)`. With
`Ψ₃(±e^{−t}), Ψ₄(−e^{−t}) = O(1)` (`n77_ad7_Psi_bdd`) they are `O(e^{−c/t})`, as in the text.
The theorems here supersede `n77_ad5_cor157_one`, `n77_ad5_cor157_two`, `n77_ad5_cor157`.
-/

@[expose] public section

open Finset Filter Topology Complex Real QSeries.Analytic

noncomputable section

namespace MockTheta.N77

/-! ### The listed `L`-values -/

/-- The Bernoulli numbers `B₀, …, B₇`. -/
lemma n77_ad7_bern (n : ℕ) (hn : n ≤ 7) : bernoulli n =
    [1, -1/2, 1/6, 0, -1/30, 0, 1/42, 0][n]! := by
  have h2 : bernoulli' 2 = 1 / 6 := bernoulli'_two
  have h3 : bernoulli' 3 = 0 := bernoulli'_three
  have h4 : bernoulli' 4 = -1 / 30 := bernoulli'_four
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd ⟨2, rfl⟩ (by norm_num)
  have h7 : bernoulli' 7 = 0 := bernoulli'_eq_zero_of_odd ⟨3, rfl⟩ (by norm_num)
  have h6 : bernoulli' 6 = 1 / 42 := by
    have := sum_bernoulli' 7
    simp [Finset.sum_range_succ, h2, h3, h4, h5, Nat.choose] at this
    linarith
  interval_cases n <;> simp [bernoulli_eq_bernoulli'_of_ne_one, *, bernoulli_one]

/-- `Bₖ(x) = Σ_i C(k, i)Bᵢx^{k−i}`. -/
lemma n77_ad7_bfun (k : ℕ) (x : ℝ) : bernoulliFun k x =
    ∑ i ∈ range (k + 1), ((bernoulli i : ℚ) : ℝ) * (k.choose i) * x ^ (k - i) := by
  simp [bernoulliFun, Polynomial.bernoulli, mul_comm]

/-- `L(−2j, χ₆) = −1, 2, −22, 602` for `j = 0, 1, 2, 3` (Bernoulli formula). -/
lemma n77_ad7_L6 : periodicL n77_ad2_sig 6 0 = -1 ∧ periodicL n77_ad2_sig 6 2 = 2 ∧
    periodicL n77_ad2_sig 6 4 = -22 ∧ periodicL n77_ad2_sig 6 6 = 602 := by
  simp only [periodicL, Finset.sum_range_succ, Finset.sum_range_zero, n77_ad2_sig,
    n77_ad1_chi3, n77_ad7_bfun 1, n77_ad7_bfun 3,
    n77_ad7_bfun 5, n77_ad7_bfun 7]
  simp only [n77_ad7_bern _ (by norm_num : 0 ≤ 7), n77_ad7_bern _ (by norm_num : 1 ≤ 7),
    n77_ad7_bern _ (by norm_num : 2 ≤ 7), n77_ad7_bern _ (by norm_num : 3 ≤ 7),
    n77_ad7_bern _ (by norm_num : 4 ≤ 7), n77_ad7_bern _ (by norm_num : 5 ≤ 7),
    n77_ad7_bern _ (by norm_num : 6 ≤ 7), n77_ad7_bern _ (by norm_num : 7 ≤ 7)]
  norm_num [Nat.choose]

/-- `L(−2j, χ₃) = 1/3, −2/9, 2/3, −14/3` for `j = 0, 1, 2, 3` (Bernoulli formula). -/
lemma n77_ad7_L3 : periodicL n77_ad4_sig3 3 0 = 1 / 3 ∧ periodicL n77_ad4_sig3 3 2 = -2 / 9 ∧
    periodicL n77_ad4_sig3 3 4 = 2 / 3 ∧ periodicL n77_ad4_sig3 3 6 = -14 / 3 := by
  simp only [periodicL, Finset.sum_range_succ, Finset.sum_range_zero, n77_ad4_sig3,
    n77_ad1_chi3, n77_ad7_bfun 1, n77_ad7_bfun 3,
    n77_ad7_bfun 5, n77_ad7_bfun 7]
  simp only [n77_ad7_bern _ (by norm_num : 0 ≤ 7), n77_ad7_bern _ (by norm_num : 1 ≤ 7),
    n77_ad7_bern _ (by norm_num : 2 ≤ 7), n77_ad7_bern _ (by norm_num : 3 ≤ 7),
    n77_ad7_bern _ (by norm_num : 4 ≤ 7), n77_ad7_bern _ (by norm_num : 5 ≤ 7),
    n77_ad7_bern _ (by norm_num : 6 ≤ 7), n77_ad7_bern _ (by norm_num : 7 ≤ 7)]
  norm_num [Nat.choose]

/-! ### The sharp corollary -/

/-- **v288 Corollary 157 (1)**, sharp: `𝒞₂(e^{∓t}) → 3`; outside, the `S₄`-obstruction
`𝒞₂(e^{+t}) − 𝒞₂⋆(e^{+t})` is `O(e^{−π²/(36t)})` and the companion shift
`𝒞₂⁽²⁾(e^{+t}) − 𝒞₂(e^{+t}) = (q²; q²)_∞/(q³; q³)_∞` is `≤ 40e^{−π²/(36t)}`; inside,
`𝒞̂₂(it/(2π)) = O(t^{−1/2}e^{−π²/(36t)})`; to all orders,
`𝒞₂(e^{−t}) ∼ 3/2 − (3/2)Σ L(−2j, χ₆)tʲ/j!` and `𝒞₂(e^{+t}), 𝒞₂⁽²⁾(e^{+t}), 𝒞₂⋆(e^{+t}) ∼
3/2 − (3/2)Σ (−1)ʲL(−2j, χ₆)tʲ/j!`. Supersedes `n77_ad5_cor157_one` (which has an extra
`t^{−1}` in the obstruction bound).

Scope: each `O` with one constant on `0 < t ≤ 1/2`; `L(−k, χ₆)` is defined by its Bernoulli
formula (the values `−1, 2, −22, 602` are `n77_ad7_L6`); `ω` is any root of `ω² + ω + 1 = 0`.
[formalises: v288 Corollary 157 (part 1)] -/
theorem n77_ad7_cor157_one {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) :
    Tendsto (fun t : ℝ ↦ n77_ad1_C2 (rexp (-t) : ℂ)) (𝓝[>] 0) (𝓝 3) ∧
    Tendsto (fun t : ℝ ↦ n77_ad1_C2 ((rexp (-t) : ℂ))⁻¹) (𝓝[>] 0) (𝓝 3) ∧
    (∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      ‖n77_ad1_C2 ((rexp (-t) : ℂ))⁻¹ - n77_ad1_C2star ω ((rexp (-t) : ℂ))⁻¹‖ ≤
        C * rexp (-(π ^ 2 / (36 * t))) ∧
      ‖n77_ad1_C2two ((rexp (-t) : ℂ))⁻¹ - n77_ad1_C2 ((rexp (-t) : ℂ))⁻¹‖ ≤
        40 * rexp (-(π ^ 2 / (36 * t))) ∧
      ‖n77_ad3_C2hat (n77_ad5_tau0 t)‖ ≤ C * (√(π / t) * rexp (-(π ^ 2 / (36 * t))))) ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C2 (rexp (-t) : ℂ)) (3 / 2) (-3 / 2) n77_ad5_c6 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C2 ((rexp (-t) : ℂ))⁻¹) (3 / 2) (-3 / 2) n77_ad4_c6 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C2two ((rexp (-t) : ℂ))⁻¹) (3 / 2) (-3 / 2) n77_ad4_c6 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C2star ω ((rexp (-t) : ℂ))⁻¹) (3 / 2) (-3 / 2) n77_ad4_c6 := by
  obtain ⟨l1, l2, ⟨C, hC⟩, e1, e2, e3, e4⟩ := n77_ad5_cor157_one hω
  obtain ⟨B, hB⟩ := n77_ad7_Psi_bdd
  refine ⟨l1, l2, ⟨max C (20 * (2 + B)), fun t ht ht2 ↦ ?_⟩, e1, e2, e3, e4⟩
  obtain ⟨-, h2, h3⟩ := hC t ht ht2
  obtain ⟨o1, -⟩ := n77_ad5_obs_one hω ht
  have hR := (n77_ad4_prefactors ht ht2).1
  have hP := (hB t ht ht2).1
  have he : 0 ≤ rexp (-(π ^ 2 / (36 * t))) := (Real.exp_pos _).le
  refine ⟨?_, h2, h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  rw [o1, norm_mul, norm_mul, show ‖-(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have h3 : ‖(2 : ℂ) - n77_ad1_Psi3 (rexp (-t) : ℂ)‖ ≤ 2 + B := by
    refine (norm_sub_le _ _).trans ?_
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith
  calc 1 / 2 * (‖n77_ad4_R1 t‖ * ‖(2 : ℂ) - n77_ad1_Psi3 (rexp (-t) : ℂ)‖)
      ≤ 1 / 2 * ((40 * rexp (-(π ^ 2 / (36 * t)))) * (2 + B)) := by gcongr
    _ = 20 * (2 + B) * rexp (-(π ^ 2 / (36 * t))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) he

/-- **v288 Corollary 157 (2)**, sharp: `𝒞₁(−e^{∓t}) → 1`, `𝒞₂(−e^{∓t}) → 1`; outside, the
obstructions `𝒞₁(−e^{+t}) − 𝒞₁⋆(−e^{+t})`, `𝒞₂(−e^{+t}) − 𝒞₂⋆(−e^{+t})` and the companion shifts
are `O(e^{−5π²/(72t)})`; inside, `𝒞̂₁(1/2 + it/(2π))`, `𝒞̂₂(1/2 + it/(2π))` are
`O(t^{−1/2}e^{−π²/(9t)})`; to all orders,
`𝒞₁(−e^{−t}) ∼ 1/2 + (3/2)Σ L(−2j, χ₃)tʲ/j!`, `𝒞₂(−e^{−t}) ∼ 3/2 − (3/2)Σ L(−2j, χ₃)tʲ/j!`,
and `𝒞₁(−e^{+t}), 𝒞₁⁽²⁾(−e^{+t}), 𝒞₁⋆(−e^{+t}) ∼ 1/2 + (3/2)Σ (−1)ʲL(−2j, χ₃)tʲ/j!`, with
`𝒞₂, 𝒞₂⁽²⁾, 𝒞₂⋆` at `−e^{+t}` `∼ 2 −` that. Supersedes `n77_ad5_cor157_two` (which has an
extra `t^{−1}` in the obstruction bounds).

Scope: each `O` with one constant on `0 < t ≤ 1/2`; the obstruction exponent of `𝒞₂` is the
corrected `5π²/(72t)`; `L(−k, χ₃)` is defined by its Bernoulli formula (the values
`1/3, −2/9, 2/3, −14/3` are `n77_ad7_L3`); `ω` is any root of `ω² + ω + 1 = 0`.
[formalises: v288 Corollary 157 (part 2)] -/
theorem n77_ad7_cor157_two {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) :
    (Tendsto (fun t : ℝ ↦ n77_ad1_C1 (-(rexp (-t) : ℂ))) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ n77_ad1_C1 (-(rexp (-t) : ℂ))⁻¹) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ n77_ad1_C2 (-(rexp (-t) : ℂ))) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ n77_ad1_C2 (-(rexp (-t) : ℂ))⁻¹) (𝓝[>] 0) (𝓝 1)) ∧
    (∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      ‖n77_ad1_C1 (-(rexp (-t) : ℂ))⁻¹ - n77_ad1_C1star ω (-(rexp (-t) : ℂ))⁻¹‖ ≤
        C * rexp (-(5 * π ^ 2 / (72 * t))) ∧
      ‖n77_ad1_C1two (-(rexp (-t) : ℂ))⁻¹ - n77_ad1_C1 (-(rexp (-t) : ℂ))⁻¹‖ ≤
        C * rexp (-(5 * π ^ 2 / (72 * t))) ∧
      ‖n77_ad1_C2 (-(rexp (-t) : ℂ))⁻¹ - n77_ad1_C2star ω (-(rexp (-t) : ℂ))⁻¹‖ ≤
        C * rexp (-(5 * π ^ 2 / (72 * t))) ∧
      ‖n77_ad1_C2two (-(rexp (-t) : ℂ))⁻¹ - n77_ad1_C2 (-(rexp (-t) : ℂ))⁻¹‖ ≤
        C * rexp (-(5 * π ^ 2 / (72 * t))) ∧
      ‖n77_ad3_C1hat (n77_ad5_tau1 t)‖ ≤ C * (√(π / t) * rexp (-(π ^ 2 / (9 * t)))) ∧
      ‖n77_ad3_C2hat (n77_ad5_tau1 t)‖ ≤ C * (√(π / t) * rexp (-(π ^ 2 / (9 * t))))) ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C1 (-(rexp (-t) : ℂ))) (1 / 2) (3 / 2) n77_ad5_c3 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C2 (-(rexp (-t) : ℂ))) (3 / 2) (-3 / 2) n77_ad5_c3 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C1star ω (-(rexp (-t) : ℂ))⁻¹) (1 / 2) (3 / 2) n77_ad4_c3 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C1 (-(rexp (-t) : ℂ))⁻¹) (1 / 2) (3 / 2) n77_ad4_c3 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C1two (-(rexp (-t) : ℂ))⁻¹) (1 / 2) (3 / 2) n77_ad4_c3 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C2star ω (-(rexp (-t) : ℂ))⁻¹) (3 / 2) (-3 / 2) n77_ad4_c3 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C2 (-(rexp (-t) : ℂ))⁻¹) (3 / 2) (-3 / 2) n77_ad4_c3 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C2two (-(rexp (-t) : ℂ))⁻¹) (3 / 2) (-3 / 2) n77_ad4_c3 := by
  obtain ⟨lim, ⟨C, hC⟩, rest⟩ := n77_ad5_cor157_two hω
  obtain ⟨B, hB⟩ := n77_ad7_Psi_bdd
  set K : ℝ := 1600 ^ 3 * (3 * B + 2) / 2 + 32000 * (2 + B)
  refine ⟨lim, ⟨max C K, fun t ht ht2 ↦ ?_⟩, rest⟩
  obtain ⟨-, h2, -, h4, h5, h6⟩ := hC t ht ht2
  obtain ⟨o1, -, o3, -⟩ := n77_ad5_obs_two hω ht
  obtain ⟨-, hR2, hR3⟩ := n77_ad4_prefactors ht ht2
  obtain ⟨-, hP3, hP4⟩ := hB t ht ht2
  set w := rexp (-(5 * π ^ 2 / (72 * t)))
  have hw : 0 ≤ w := (Real.exp_pos _).le
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hP3
  have hK1 : 1600 ^ 3 * (3 * B + 2) / 2 ≤ max C K :=
    (by simp only [K]; linarith : 1600 ^ 3 * (3 * B + 2) / 2 ≤ K).trans (le_max_right _ _)
  have hK3 : 32000 * (2 + B) ≤ max C K :=
    (by simp only [K]; nlinarith : 32000 * (2 + B) ≤ K).trans (le_max_right _ _)
  have hCw : C * w ≤ max C K * w := mul_le_mul_of_nonneg_right (le_max_left _ _) hw
  refine ⟨?_, h2.trans hCw, ?_, h4.trans hCw,
    h5.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    h6.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  · rw [o1, norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have h3 : ‖3 * n77_ad1_Psi4 (-(rexp (-t) : ℂ)) - 2‖ ≤ 3 * B + 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num, show ‖(2 : ℂ)‖ = 2 by norm_num]
      linarith
    calc 1 / 2 * (‖n77_ad4_R2 t‖ * ‖3 * n77_ad1_Psi4 (-(rexp (-t) : ℂ)) - 2‖)
        ≤ 1 / 2 * ((1600 ^ 3 * w) * (3 * B + 2)) := by gcongr
      _ = 1600 ^ 3 * (3 * B + 2) / 2 * w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK1 hw
  · rw [o3, norm_mul, norm_mul, show ‖-(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have h3 : ‖(2 : ℂ) - n77_ad1_Psi3 (-(rexp (-t) : ℂ))‖ ≤ 2 + B := by
      refine (norm_sub_le _ _).trans ?_
      rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
      linarith
    calc 1 / 2 * (‖n77_ad4_R3 t‖ * ‖(2 : ℂ) - n77_ad1_Psi3 (-(rexp (-t) : ℂ))‖)
        ≤ 1 / 2 * ((64000 * w) * (2 + B)) := by gcongr
      _ = 32000 * (2 + B) * w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK3 hw

/-- **v288 Corollary 157**, whole, with the sharp outside obstructions: parts (1), (2), (3).
Supersedes `n77_ad5_cor157`.

Scope: as in `n77_ad7_cor157_one`, `n77_ad7_cor157_two` and `n77_ad4_cor157_three`.
[formalises: v288 Corollary 157] -/
theorem n77_ad7_cor157 {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) :
    (Tendsto (fun t : ℝ ↦ n77_ad1_C2 (rexp (-t) : ℂ)) (𝓝[>] 0) (𝓝 3) ∧
      Tendsto (fun t : ℝ ↦ n77_ad1_C2 ((rexp (-t) : ℂ))⁻¹) (𝓝[>] 0) (𝓝 3) ∧
      (∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
        ‖n77_ad1_C2 ((rexp (-t) : ℂ))⁻¹ - n77_ad1_C2star ω ((rexp (-t) : ℂ))⁻¹‖ ≤
          C * rexp (-(π ^ 2 / (36 * t))) ∧
        ‖n77_ad1_C2two ((rexp (-t) : ℂ))⁻¹ - n77_ad1_C2 ((rexp (-t) : ℂ))⁻¹‖ ≤
          40 * rexp (-(π ^ 2 / (36 * t))) ∧
        ‖n77_ad3_C2hat (n77_ad5_tau0 t)‖ ≤ C * (√(π / t) * rexp (-(π ^ 2 / (36 * t))))) ∧
      n77_ad4_Exp (fun t ↦ n77_ad1_C2 (rexp (-t) : ℂ)) (3 / 2) (-3 / 2) n77_ad5_c6 ∧
      n77_ad4_Exp (fun t ↦ n77_ad1_C2 ((rexp (-t) : ℂ))⁻¹) (3 / 2) (-3 / 2) n77_ad4_c6 ∧
      n77_ad4_Exp (fun t ↦ n77_ad1_C2two ((rexp (-t) : ℂ))⁻¹) (3 / 2) (-3 / 2) n77_ad4_c6 ∧
      n77_ad4_Exp (fun t ↦ n77_ad1_C2star ω ((rexp (-t) : ℂ))⁻¹) (3 / 2) (-3 / 2)
        n77_ad4_c6) ∧
    ((Tendsto (fun t : ℝ ↦ n77_ad1_C1 (-(rexp (-t) : ℂ))) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ n77_ad1_C1 (-(rexp (-t) : ℂ))⁻¹) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ n77_ad1_C2 (-(rexp (-t) : ℂ))) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ n77_ad1_C2 (-(rexp (-t) : ℂ))⁻¹) (𝓝[>] 0) (𝓝 1)) ∧
    (∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      ‖n77_ad1_C1 (-(rexp (-t) : ℂ))⁻¹ - n77_ad1_C1star ω (-(rexp (-t) : ℂ))⁻¹‖ ≤
        C * rexp (-(5 * π ^ 2 / (72 * t))) ∧
      ‖n77_ad1_C1two (-(rexp (-t) : ℂ))⁻¹ - n77_ad1_C1 (-(rexp (-t) : ℂ))⁻¹‖ ≤
        C * rexp (-(5 * π ^ 2 / (72 * t))) ∧
      ‖n77_ad1_C2 (-(rexp (-t) : ℂ))⁻¹ - n77_ad1_C2star ω (-(rexp (-t) : ℂ))⁻¹‖ ≤
        C * rexp (-(5 * π ^ 2 / (72 * t))) ∧
      ‖n77_ad1_C2two (-(rexp (-t) : ℂ))⁻¹ - n77_ad1_C2 (-(rexp (-t) : ℂ))⁻¹‖ ≤
        C * rexp (-(5 * π ^ 2 / (72 * t))) ∧
      ‖n77_ad3_C1hat (n77_ad5_tau1 t)‖ ≤ C * (√(π / t) * rexp (-(π ^ 2 / (9 * t)))) ∧
      ‖n77_ad3_C2hat (n77_ad5_tau1 t)‖ ≤ C * (√(π / t) * rexp (-(π ^ 2 / (9 * t))))) ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C1 (-(rexp (-t) : ℂ))) (1 / 2) (3 / 2) n77_ad5_c3 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C2 (-(rexp (-t) : ℂ))) (3 / 2) (-3 / 2) n77_ad5_c3 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C1star ω (-(rexp (-t) : ℂ))⁻¹) (1 / 2) (3 / 2) n77_ad4_c3 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C1 (-(rexp (-t) : ℂ))⁻¹) (1 / 2) (3 / 2) n77_ad4_c3 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C1two (-(rexp (-t) : ℂ))⁻¹) (1 / 2) (3 / 2) n77_ad4_c3 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C2star ω (-(rexp (-t) : ℂ))⁻¹) (3 / 2) (-3 / 2) n77_ad4_c3 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C2 (-(rexp (-t) : ℂ))⁻¹) (3 / 2) (-3 / 2) n77_ad4_c3 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C2two (-(rexp (-t) : ℂ))⁻¹) (3 / 2) (-3 / 2)
      n77_ad4_c3) ∧
    ((∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      ‖n77_ad1_C1 (rexp (-t) : ℂ) / ((√(3 * π / t) * rexp (π ^ 2 / (36 * t)) : ℝ) : ℂ) - 1‖ ≤
        C * (√t * rexp (-(π ^ 2 / (36 * t))))) ∧
    (∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      ‖n77_ad1_C1 ((rexp (-t) : ℂ))⁻¹ / (n77_ad4_N t : ℂ) - 1‖ ≤ C * t ∧
      ‖n77_ad1_C1two ((rexp (-t) : ℂ))⁻¹ / (3 * (n77_ad4_N t : ℂ)) - 1‖ ≤ C * t) ∧
    Tendsto (fun t : ℝ ↦ n77_ad1_C1star ω ((rexp (-t) : ℂ))⁻¹) (𝓝[>] 0) (𝓝 (-1))) :=
  ⟨n77_ad7_cor157_one hω, n77_ad7_cor157_two hω, n77_ad4_cor157_three hω⟩

end MockTheta.N77
