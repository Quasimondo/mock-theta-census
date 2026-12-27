module

public import MockTheta.N77AD3P409
public import MockTheta.N77AD4Out
public import QSeries.Analytic.PeriodicErfcExpansion
import Mathlib.Tactic

/-!
# v288 Corollary 157: all-orders expansion of `𝓡_D − 1` at the cusps `0` and `1/2`

With `τ₀(t) = it/(2π)` (`q = e^{−t}`) and `τ₁(t) = 1/2 + it/(2π)` (`q = −e^{−t}`):
by Lemma P409 (3) in erfc form (`n77_ad2_RD_erfc`),
`(1 − 𝓡_D(τ₀))/3 = Σ_{n≥1} χ₆(n)e^{n²t}erfc(n√(2t))` and
`(1 − 𝓡_D(τ₁))/3 = Σ_{n≥1} χ₃(n)e^{n²t}erfc(n√(2t))`, with `χ₆(n) = (−1)ⁿ(n/3)`,
`χ₃(n) = (n/3)`, both odd. `QSeries.Analytic.periodic_erfc_expansion` gives

* `𝓡_D(τ₀(t)) = 1 − 3Σ_{j<K} L(−2j, χ₆)tʲ/j! + O(t^K)` (`n77_ad5_RD_exp_zero`);
* `𝓡_D(τ₁(t)) = 1 − 3Σ_{j<K} L(−2j, χ₃)tʲ/j! + O(t^K)` (`n77_ad5_RD_exp_half`).

This is the Eichler-integral/Mellin expansion of the text (the proof of Corollary 157) in its
erfc form: the expansion comes from the even part `e^{z²}` of `e^{z²}erfc(√2 z)` and the
vanishing of `L(−(2j+1), χ)` for odd `χ`. The text's intermediate claim
`𝓡_D(1/2 + iy) − 1 ∼ +3Σ L(−2k, χ₃)tᵏ/k!` has the wrong sign (as `g(1/2 + is) = +Σχ₃(n)ne^{−2πn²s}`,
not `−Σ…`); its final expansion of `𝒞₁(−e^{−t})` is right.
-/

@[expose] public section

open Finset Filter Topology Complex Real QSeries.Analytic QSeries.Indefinite
open scoped QTheory Nat

noncomputable section

namespace MockTheta.N77

/-- `τ₀(t) = it/(2π)`, so that `e^{2πiτ₀} = e^{−t}`. -/
def n77_ad5_tau0 (t : ℝ) : ℂ := I * ((t / (2 * π) : ℝ) : ℂ)

/-- `τ₁(t) = 1/2 + it/(2π)`, so that `e^{2πiτ₁} = −e^{−t}`. -/
def n77_ad5_tau1 (t : ℝ) : ℂ := 1 / 2 + I * ((t / (2 * π) : ℝ) : ℂ)

/-- `L(−2j, χ₆)/j!` (`χ₆(n) = (−1)ⁿ(n/3)`): the inside coefficients at `q → 1`. -/
def n77_ad5_c6 (j : ℕ) : ℂ := periodicL n77_ad2_sig 6 (2 * j) / (j ! : ℂ)

/-- `L(−2j, χ₃)/j!` (`χ₃(n) = (n/3)`): the inside coefficients at `q → −1`. -/
def n77_ad5_c3 (j : ℕ) : ℂ := periodicL n77_ad4_sig3 3 (2 * j) / (j ! : ℂ)

lemma n77_ad5_tau0_im (t : ℝ) : (n77_ad5_tau0 t).im = t / (2 * π) := by
  simp only [n77_ad5_tau0, mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring

lemma n77_ad5_tau1_im (t : ℝ) : (n77_ad5_tau1 t).im = t / (2 * π) := by
  rw [n77_ad5_tau1, add_im, ← n77_ad5_tau0, n77_ad5_tau0_im]; simp

lemma n77_ad5_q0 (t : ℝ) : cexp (2 * π * I * n77_ad5_tau0 t) = (rexp (-t) : ℂ) := by
  rw [n77_ad5_tau0, ofReal_exp]
  congr 1
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  rw [I_sq]; ring

lemma n77_ad5_q1 (t : ℝ) : cexp (2 * π * I * n77_ad5_tau1 t) = -(rexp (-t) : ℂ) := by
  have h : 2 * π * I * n77_ad5_tau1 t = π * I + 2 * π * I * n77_ad5_tau0 t := by
    rw [n77_ad5_tau1, n77_ad5_tau0]; ring
  rw [h, Complex.exp_add, n77_ad5_q0, exp_pi_mul_I]; ring

/-- The erfc argument: `1 − E(2m√(t/(2π))) = erfcC(√(2t/π)·m)`. -/
lemma n77_ad5_erfc_arg {t : ℝ} (ht : 0 < t) (m : ℕ) :
    (1 - (erfE (2 * m * √(t / (2 * π))) : ℂ)) =
      erfcC (((√(2 * t / π) : ℝ) : ℂ) * (m : ℂ)) := by
  have hπ := Real.pi_pos
  have hs : √(2 * t / π) = 2 * √(t / (2 * π)) := by
    rw [show 2 * t / π = 2 ^ 2 * (t / (2 * π)) by field_simp, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [show ((√(2 * t / π) : ℝ) : ℂ) * (m : ℂ) = ((2 * m * √(t / (2 * π)) : ℝ) : ℂ) by
    rw [hs]; push_cast; ring, erfcC_ofReal]

lemma n77_ad5_exp_arg0 (t : ℝ) (m : ℕ) :
    cexp (-(2 * π * I * (m : ℂ) ^ 2 * n77_ad5_tau0 t)) = cexp (t * (m : ℂ) ^ 2) := by
  congr 1
  rw [n77_ad5_tau0]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  rw [I_sq]; ring

lemma n77_ad5_neg_one_sq (m : ℕ) : (-1 : ℂ) ^ (m ^ 2) = (-1) ^ m := by
  rw [sq, pow_mul]
  rcases Nat.even_or_odd m with h | h <;> simp [h.neg_one_pow]

lemma n77_ad5_exp_arg1 (t : ℝ) (m : ℕ) :
    cexp (-(2 * π * I * (m : ℂ) ^ 2 * n77_ad5_tau1 t)) = (-1) ^ m * cexp (t * (m : ℂ) ^ 2) := by
  have h : -(2 * π * I * (m : ℂ) ^ 2 * n77_ad5_tau1 t) =
      ((m ^ 2 : ℕ) : ℂ) * (-(π * I)) + -(2 * π * I * (m : ℂ) ^ 2 * n77_ad5_tau0 t) := by
    rw [n77_ad5_tau1, n77_ad5_tau0]; push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_nat_mul, n77_ad5_exp_arg0, Complex.exp_neg, exp_pi_mul_I,
    show ((-1 : ℂ))⁻¹ = -1 by norm_num, n77_ad5_neg_one_sq]

lemma n77_ad5_RD_sum0 {t : ℝ} (ht : 0 < t) :
    (1 - n77_ad2_RD (n77_ad5_tau0 t)) / 3 = ∑' k : ℕ, n77_ad2_sig k *
      (cexp (t * ((k : ℂ) + 1) ^ 2) * erfcC (((√(2 * t / π) : ℝ) : ℂ) * ((k : ℂ) + 1))) := by
  have hτ : 0 < (n77_ad5_tau0 t).im := by rw [n77_ad5_tau0_im]; positivity
  rw [← (n77_ad2_RD_erfc hτ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [n77_ad5_tau0_im, n77_ad5_erfc_arg ht, n77_ad5_exp_arg0, n77_ad2_sig]
  push_cast
  ring

lemma n77_ad5_RD_sum1 {t : ℝ} (ht : 0 < t) :
    (1 - n77_ad2_RD (n77_ad5_tau1 t)) / 3 = ∑' k : ℕ, n77_ad4_sig3 k *
      (cexp (t * ((k : ℂ) + 1) ^ 2) * erfcC (((√(2 * t / π) : ℝ) : ℂ) * ((k : ℂ) + 1))) := by
  have hτ : 0 < (n77_ad5_tau1 t).im := by rw [n77_ad5_tau1_im]; positivity
  rw [← (n77_ad2_RD_erfc hτ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [n77_ad5_tau1_im, n77_ad5_erfc_arg ht, n77_ad5_exp_arg1, n77_ad4_sig3]
  have h2 : ((-1 : ℂ)) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by
    rw [← mul_pow]; norm_num
  push_cast
  linear_combination (n77_ad1_chi3 (n + 1) *
    (erfcC (((√(2 * t / π) : ℝ) : ℂ) * ((n : ℂ) + 1)) * cexp (t * ((n : ℂ) + 1) ^ 2))) * h2

/-- From an expansion of `(1 − G)/3` to one of `G`. -/
lemma n77_ad5_exp_of_sum {G S : ℝ → ℂ} {c : ℕ → ℂ} (hG : ∀ t, 0 < t → (1 - G t) / 3 = S t)
    (hS : ∀ K : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖S t - ∑ j ∈ range K, c j * (t : ℂ) ^ j‖ ≤ C * t ^ K) :
    n77_ad4_Exp G 1 (-3) c := by
  intro K
  obtain ⟨C, hC⟩ := hS K
  refine ⟨3 * C, fun t ht ht2 ↦ ?_⟩
  have e : G t - (1 + -3 * ∑ j ∈ range K, c j * (t : ℂ) ^ j) =
      -3 * (S t - ∑ j ∈ range K, c j * (t : ℂ) ^ j) := by
    rw [← hG t ht]; ring
  rw [e, norm_mul, show ‖(-3 : ℂ)‖ = 3 by norm_num, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC t ht (by linarith)) (by norm_num)

/-- `𝓡_D(it/(2π)) = 1 − 3Σ_{j<K} L(−2j, χ₆)tʲ/j! + O(t^K)` for every `K`. -/
theorem n77_ad5_RD_exp_zero :
    n77_ad4_Exp (fun t ↦ n77_ad2_RD (n77_ad5_tau0 t)) 1 (-3) n77_ad5_c6 := by
  refine n77_ad5_exp_of_sum (fun t ht ↦ n77_ad5_RD_sum0 ht) fun K ↦ ?_
  obtain ⟨C, hC⟩ := periodic_erfc_expansion (σ := n77_ad2_sig) (P := 6) (by norm_num)
    n77_ad2_sig_per (by simp [n77_ad2_sig, n77_ad1_chi3])
    (fun r hr ↦ by
      interval_cases r <;> simp [n77_ad2_sig, n77_ad1_chi3] <;> norm_num) K
  exact ⟨C, fun t ht ht1 ↦ by simpa [n77_ad5_c6] using hC t ht ht1⟩

/-- `𝓡_D(1/2 + it/(2π)) = 1 − 3Σ_{j<K} L(−2j, χ₃)tʲ/j! + O(t^K)` for every `K`. -/
theorem n77_ad5_RD_exp_half :
    n77_ad4_Exp (fun t ↦ n77_ad2_RD (n77_ad5_tau1 t)) 1 (-3) n77_ad5_c3 := by
  refine n77_ad5_exp_of_sum (fun t ht ↦ n77_ad5_RD_sum1 ht) fun K ↦ ?_
  obtain ⟨C, hC⟩ := periodic_erfc_expansion (σ := n77_ad4_sig3) (P := 3) (by norm_num)
    (fun k ↦ by rw [n77_ad4_sig3, n77_ad4_sig3, show k + 3 + 1 = k + 1 + 3 by ring,
      n77_ad2_chi3_add3])
    (by simp [n77_ad4_sig3, n77_ad1_chi3])
    (fun r hr ↦ by
      interval_cases r <;> simp [n77_ad4_sig3, n77_ad1_chi3]) K
  exact ⟨C, fun t ht ht1 ↦ by simpa [n77_ad5_c3] using hC t ht ht1⟩

end MockTheta.N77
