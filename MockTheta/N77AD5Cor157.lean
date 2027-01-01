module

public import MockTheta.N77AD5Inside
public import MockTheta.N77AD4Cor157c
public import MockTheta.N77AD4Neg
public import MockTheta.N77AD3Cor157a
import Mathlib.Tactic

/-!
# v288 Corollary 157, whole

Parts (1) and (2) collect the radial limits (`n77_ad2_cor157_limits`, `n77_ad3_cor157_C2_out`,
`n77_ad4_cor157_neg`), the outside obstructions (`n77_ad4_prefactors`), the completions inside
(`n77_ad5_C2hat_zero`, `n77_ad5_Chat_half`), the inside expansions (`n77_ad5_in_C2_zero`,
`n77_ad5_in_C1_half`, `n77_ad5_in_C2_half`) and the outside expansions
(`n77_ad4_cor157_out_one`, `n77_ad4_cor157_out_two`); part (3) is `n77_ad4_cor157_three`.
-/

@[expose] public section

open Filter Topology Complex Real

noncomputable section

namespace MockTheta.N77

lemma n77_ad5_obs_one {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) {t : ℝ} (ht : 0 < t) :
    n77_ad1_C2 ((rexp (-t) : ℂ))⁻¹ - n77_ad1_C2star ω ((rexp (-t) : ℂ))⁻¹ =
      -(1 / 2) * (n77_ad4_R1 t * (2 - n77_ad1_Psi3 (rexp (-t) : ℂ))) ∧
    n77_ad1_C2two ((rexp (-t) : ℂ))⁻¹ - n77_ad1_C2 ((rexp (-t) : ℂ))⁻¹ = n77_ad4_R1 t := by
  have hq0 : (rexp (-t) : ℂ) ≠ 0 := n77_ad4_b_ne
  have hq := n77_ad4_norm_b_lt ht
  obtain ⟨-, -, -, hs⟩ := n77_ad2_thm336_two hq0 hq hω
  obtain ⟨-, ⟨-, h2⟩, -, -, -, -, -, h4⟩ := n77_ad2_thm335_two hq0 hq hω
  obtain ⟨-, hc⟩ := n77_ad1_C_inv hq0 hq hω
  constructor
  · rw [hs, hc, h2, n77_ad4_R1, n77_ad4_b]; ring
  · rw [h4, hc, n77_ad4_R1, n77_ad4_b]; ring

lemma n77_ad5_obs_two {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) {t : ℝ} (ht : 0 < t) :
    n77_ad1_C1 (-(rexp (-t) : ℂ))⁻¹ - n77_ad1_C1star ω (-(rexp (-t) : ℂ))⁻¹ =
      1 / 2 * (n77_ad4_R2 t * (3 * n77_ad1_Psi4 (-(rexp (-t) : ℂ)) - 2)) ∧
    n77_ad1_C1two (-(rexp (-t) : ℂ))⁻¹ - n77_ad1_C1 (-(rexp (-t) : ℂ))⁻¹ = n77_ad4_R2 t ∧
    n77_ad1_C2 (-(rexp (-t) : ℂ))⁻¹ - n77_ad1_C2star ω (-(rexp (-t) : ℂ))⁻¹ =
      -(1 / 2) * (n77_ad4_R3 t * (2 - n77_ad1_Psi3 (-(rexp (-t) : ℂ)))) ∧
    n77_ad1_C2two (-(rexp (-t) : ℂ))⁻¹ - n77_ad1_C2 (-(rexp (-t) : ℂ))⁻¹ = n77_ad4_R3 t := by
  have hq0 : -(rexp (-t) : ℂ) ≠ 0 := neg_ne_zero.2 n77_ad4_b_ne
  have hq : ‖-(rexp (-t) : ℂ)‖ < 1 := by rw [norm_neg]; exact n77_ad4_norm_b_lt ht
  obtain ⟨-, -, s3, s4⟩ := n77_ad2_thm336_two hq0 hq hω
  obtain ⟨⟨-, a1⟩, ⟨-, a2⟩, -, -, -, -, a3, a4⟩ := n77_ad2_thm335_two hq0 hq hω
  obtain ⟨c1, c2⟩ := n77_ad1_C_inv hq0 hq hω
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [s3, c1, a1, n77_ad4_R2, n77_ad4_b]; ring
  · rw [a3, c1, n77_ad4_R2, n77_ad4_b]; ring
  · rw [s4, c2, a2, n77_ad4_R3, n77_ad4_b]; ring
  · rw [a4, c2, n77_ad4_R3, n77_ad4_b]; ring

/-- **v288 Corollary 157 (1)**: `𝒞₂(e^{∓t}) → 3`; outside, the `S₄`-obstruction
`𝒞₂(e^{+t}) − 𝒞₂⋆(e^{+t})` is `O(t^{−1}e^{−π²/(36t)})` and the companion shift
`𝒞₂⁽²⁾(e^{+t}) − 𝒞₂(e^{+t}) = (q²; q²)_∞/(q³; q³)_∞` is `≤ 40e^{−π²/(36t)}`; inside,
`𝒞̂₂(it/(2π)) = O(t^{−1/2}e^{−π²/(36t)})`; to all orders,
`𝒞₂(e^{−t}) ∼ 3/2 − (3/2)Σ L(−2j, χ₆)tʲ/j!` and `𝒞₂(e^{+t}), 𝒞₂⁽²⁾(e^{+t}), 𝒞₂⋆(e^{+t}) ∼
3/2 − (3/2)Σ (−1)ʲL(−2j, χ₆)tʲ/j!`.

Scope: each `O` with one constant on `0 < t ≤ 1/2`; `L(−k, χ₆)` is defined by its Bernoulli
formula (`L(0, χ₆) = −1` is `n77_ad2_F_tendsto`; the values `2, −22, 602` are not computed);
the `S₄`-obstruction carries an extra `t^{−1}` (only `Ψ₃ = O(1/t)` is used, not `Ψ₃ = O(1)`),
which does not affect the expansions; `ω` is any root of `ω² + ω + 1 = 0`.
[formalises: v288 Corollary 157 (part 1)] -/
theorem n77_ad5_cor157_one {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) :
    Tendsto (fun t : ℝ ↦ n77_ad1_C2 (rexp (-t) : ℂ)) (𝓝[>] 0) (𝓝 3) ∧
    Tendsto (fun t : ℝ ↦ n77_ad1_C2 ((rexp (-t) : ℂ))⁻¹) (𝓝[>] 0) (𝓝 3) ∧
    (∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      ‖n77_ad1_C2 ((rexp (-t) : ℂ))⁻¹ - n77_ad1_C2star ω ((rexp (-t) : ℂ))⁻¹‖ ≤
        C * (t⁻¹ * rexp (-(π ^ 2 / (36 * t)))) ∧
      ‖n77_ad1_C2two ((rexp (-t) : ℂ))⁻¹ - n77_ad1_C2 ((rexp (-t) : ℂ))⁻¹‖ ≤
        40 * rexp (-(π ^ 2 / (36 * t))) ∧
      ‖n77_ad3_C2hat (n77_ad5_tau0 t)‖ ≤ C * (√(π / t) * rexp (-(π ^ 2 / (36 * t))))) ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C2 (rexp (-t) : ℂ)) (3 / 2) (-3 / 2) n77_ad5_c6 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C2 ((rexp (-t) : ℂ))⁻¹) (3 / 2) (-3 / 2) n77_ad4_c6 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C2two ((rexp (-t) : ℂ))⁻¹) (3 / 2) (-3 / 2) n77_ad4_c6 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C2star ω ((rexp (-t) : ℂ))⁻¹) (3 / 2) (-3 / 2) n77_ad4_c6 := by
  obtain ⟨hs, hc, hc2⟩ := n77_ad4_cor157_out_one hω
  obtain ⟨C, hC⟩ := n77_ad5_C2hat_zero
  refine ⟨(n77_ad2_cor157_limits hω).1, n77_ad3_cor157_C2_out, ⟨max C 140, fun t ht ht2 ↦ ?_⟩,
    n77_ad5_in_C2_zero, hc, hc2, hs⟩
  obtain ⟨o1, o2⟩ := n77_ad5_obs_one hω ht
  have hR := (n77_ad4_prefactors ht ht2).1
  have hP := (n77_ad4_Psi_bnd_t ht ht2 (n77_ad4_norm_b t)).1
  unfold n77_ad4_b at hP
  have hi := n77_ad4_two_le ht ht2
  have he : 0 ≤ rexp (-(π ^ 2 / (36 * t))) := (Real.exp_pos _).le
  refine ⟨?_, by rw [o2]; exact hR, (hC t ht ht2).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (by positivity))⟩
  rw [o1, norm_mul, norm_mul, show ‖-(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have h3 : ‖(2 : ℂ) - n77_ad1_Psi3 (rexp (-t) : ℂ)‖ ≤ 7 * t⁻¹ := by
    refine (norm_sub_le _ _).trans ?_
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
    rw [show (6 : ℝ) / t = 6 * t⁻¹ by ring] at hP
    linarith
  calc 1 / 2 * (‖n77_ad4_R1 t‖ * ‖(2 : ℂ) - n77_ad1_Psi3 (rexp (-t) : ℂ)‖)
      ≤ 1 / 2 * ((40 * rexp (-(π ^ 2 / (36 * t)))) * (7 * t⁻¹)) := by gcongr
    _ = 140 * (t⁻¹ * rexp (-(π ^ 2 / (36 * t)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **v288 Corollary 157 (2)**: `𝒞₁(−e^{∓t}) → 1`, `𝒞₂(−e^{∓t}) → 1`; outside, the
obstructions `𝒞₁(−e^{+t}) − 𝒞₁⋆(−e^{+t})`, `𝒞₂(−e^{+t}) − 𝒞₂⋆(−e^{+t})` are
`O(t^{−1}e^{−5π²/(72t)})` and the companion shifts `O(e^{−5π²/(72t)})`; inside,
`𝒞̂₁(1/2 + it/(2π))`, `𝒞̂₂(1/2 + it/(2π))` are `O(t^{−1/2}e^{−π²/(9t)})`; to all orders,
`𝒞₁(−e^{−t}) ∼ 1/2 + (3/2)Σ L(−2j, χ₃)tʲ/j!`, `𝒞₂(−e^{−t}) ∼ 3/2 − (3/2)Σ L(−2j, χ₃)tʲ/j!`,
and `𝒞₁(−e^{+t}), 𝒞₁⁽²⁾(−e^{+t}), 𝒞₁⋆(−e^{+t}) ∼ 1/2 + (3/2)Σ (−1)ʲL(−2j, χ₃)tʲ/j!`, with
`𝒞₂, 𝒞₂⁽²⁾, 𝒞₂⋆` at `−e^{+t}` `∼ 2 −` that.

Scope: each `O` with one constant on `0 < t ≤ 1/2`; the obstruction exponent of `𝒞₂` is the
corrected `5π²/(72t)`; the obstructions carry an extra `t^{−1}` (only `Ψ₃, Ψ₄ = O(1/t)` are
used); `L(−k, χ₃)` is defined by its Bernoulli formula (the values `1/3, −2/9, 2/3, −14/3` are
not computed); `ω` is any root of `ω² + ω + 1 = 0`.
[formalises: v288 Corollary 157 (part 2)] -/
theorem n77_ad5_cor157_two {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) :
    (Tendsto (fun t : ℝ ↦ n77_ad1_C1 (-(rexp (-t) : ℂ))) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ n77_ad1_C1 (-(rexp (-t) : ℂ))⁻¹) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ n77_ad1_C2 (-(rexp (-t) : ℂ))) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ n77_ad1_C2 (-(rexp (-t) : ℂ))⁻¹) (𝓝[>] 0) (𝓝 1)) ∧
    (∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      ‖n77_ad1_C1 (-(rexp (-t) : ℂ))⁻¹ - n77_ad1_C1star ω (-(rexp (-t) : ℂ))⁻¹‖ ≤
        C * (t⁻¹ * rexp (-(5 * π ^ 2 / (72 * t)))) ∧
      ‖n77_ad1_C1two (-(rexp (-t) : ℂ))⁻¹ - n77_ad1_C1 (-(rexp (-t) : ℂ))⁻¹‖ ≤
        C * rexp (-(5 * π ^ 2 / (72 * t))) ∧
      ‖n77_ad1_C2 (-(rexp (-t) : ℂ))⁻¹ - n77_ad1_C2star ω (-(rexp (-t) : ℂ))⁻¹‖ ≤
        C * (t⁻¹ * rexp (-(5 * π ^ 2 / (72 * t)))) ∧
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
  obtain ⟨C, hC⟩ := n77_ad5_Chat_half
  refine ⟨n77_ad4_cor157_neg, ⟨max C (10 * 1600 ^ 3), fun t ht ht2 ↦ ?_⟩,
    n77_ad5_in_C1_half, n77_ad5_in_C2_half, n77_ad4_cor157_out_two hω⟩
  obtain ⟨o1, o2, o3, o4⟩ := n77_ad5_obs_two hω ht
  obtain ⟨-, hR2, hR3⟩ := n77_ad4_prefactors ht ht2
  have hnorm : ‖-(rexp (-t) : ℂ)‖ = rexp (-t) := by rw [norm_neg]; exact n77_ad4_norm_b t
  obtain ⟨hP3, hP4⟩ := n77_ad4_Psi_bnd_t ht ht2 hnorm
  rw [show (6 : ℝ) / t = 6 * t⁻¹ by ring] at hP3 hP4
  have hi := n77_ad4_two_le ht ht2
  set w := rexp (-(5 * π ^ 2 / (72 * t)))
  have hw : 0 ≤ w := (Real.exp_pos _).le
  set D := max C (10 * 1600 ^ 3)
  have hD : 10 * 1600 ^ 3 ≤ D := le_max_right _ _
  have hD' : C ≤ D := le_max_left _ _
  have hiw : 0 ≤ t⁻¹ * w := by positivity
  have hw2 : 2 * w ≤ t⁻¹ * w := mul_le_mul_of_nonneg_right hi hw
  have hDw : (10 * 1600 ^ 3) * (t⁻¹ * w) ≤ D * (t⁻¹ * w) := mul_le_mul_of_nonneg_right hD hiw
  have hDw' : (10 * 1600 ^ 3) * w ≤ D * w := mul_le_mul_of_nonneg_right hD hw
  refine ⟨?_, ?_, ?_, ?_, (hC t ht ht2).1.trans (mul_le_mul_of_nonneg_right hD' (by positivity)),
    (hC t ht ht2).2.trans (mul_le_mul_of_nonneg_right hD' (by positivity))⟩
  · rw [o1, norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have h3 : ‖3 * n77_ad1_Psi4 (-(rexp (-t) : ℂ)) - 2‖ ≤ 20 * t⁻¹ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num, show ‖(2 : ℂ)‖ = 2 by norm_num]
      linarith
    calc 1 / 2 * (‖n77_ad4_R2 t‖ * ‖3 * n77_ad1_Psi4 (-(rexp (-t) : ℂ)) - 2‖)
        ≤ 1 / 2 * ((1600 ^ 3 * w) * (20 * t⁻¹)) := by gcongr
      _ = 10 * 1600 ^ 3 * (t⁻¹ * w) := by ring
      _ ≤ _ := hDw
  · rw [o2]; linarith
  · rw [o3, norm_mul, norm_mul, show ‖-(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have h3 : ‖(2 : ℂ) - n77_ad1_Psi3 (-(rexp (-t) : ℂ))‖ ≤ 8 * t⁻¹ := by
      refine (norm_sub_le _ _).trans ?_
      rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
      linarith
    calc 1 / 2 * (‖n77_ad4_R3 t‖ * ‖(2 : ℂ) - n77_ad1_Psi3 (-(rexp (-t) : ℂ))‖)
        ≤ 1 / 2 * ((64000 * w) * (8 * t⁻¹)) := by gcongr
      _ = 256000 * (t⁻¹ * w) := by ring
      _ ≤ _ := by linarith
  · rw [o4]; linarith

/-- **v288 Corollary 157**, whole: parts (1), (2) and (3).

Scope: as in `n77_ad5_cor157_one`, `n77_ad5_cor157_two` and `n77_ad4_cor157_three`.
[formalises: v288 Corollary 157] -/
theorem n77_ad5_cor157 {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) :
    (Tendsto (fun t : ℝ ↦ n77_ad1_C2 (rexp (-t) : ℂ)) (𝓝[>] 0) (𝓝 3) ∧
      Tendsto (fun t : ℝ ↦ n77_ad1_C2 ((rexp (-t) : ℂ))⁻¹) (𝓝[>] 0) (𝓝 3) ∧
      (∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
        ‖n77_ad1_C2 ((rexp (-t) : ℂ))⁻¹ - n77_ad1_C2star ω ((rexp (-t) : ℂ))⁻¹‖ ≤
          C * (t⁻¹ * rexp (-(π ^ 2 / (36 * t)))) ∧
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
        C * (t⁻¹ * rexp (-(5 * π ^ 2 / (72 * t)))) ∧
      ‖n77_ad1_C1two (-(rexp (-t) : ℂ))⁻¹ - n77_ad1_C1 (-(rexp (-t) : ℂ))⁻¹‖ ≤
        C * rexp (-(5 * π ^ 2 / (72 * t))) ∧
      ‖n77_ad1_C2 (-(rexp (-t) : ℂ))⁻¹ - n77_ad1_C2star ω (-(rexp (-t) : ℂ))⁻¹‖ ≤
        C * (t⁻¹ * rexp (-(5 * π ^ 2 / (72 * t)))) ∧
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
  ⟨n77_ad5_cor157_one hω, n77_ad5_cor157_two hω, n77_ad4_cor157_three hω⟩

end MockTheta.N77
