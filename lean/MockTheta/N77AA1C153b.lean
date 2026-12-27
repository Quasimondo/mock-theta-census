module

public import MockTheta.Z2Cyclic
import Mathlib.Tactic

/-!
# v284 Corollary 153 (b), the cyclotomic part: `A₊(1/3; e^{iπ/3}) = 0`, `A₋ ≠ 0`

With `ω = e^{iπ/9}`, `ζ = e^{2πi/3} = ω⁶`, `z = e^{iπ/3} = ω³`, `y₊ = e^{−2πi/9}`, `y₋ = e^{2πi/9}`:
`A_±(1/3; z) = Σ_{r<3} ζ^{r(r+1)/2}(zy_±)^r Π_{k=1}^{r}(1 + ζ^k y_±)` (`zf_Wc 3 ζ z y_± 0`);
`A₊ = 0` and `A₋ = −ω⁵ + ω³ − ω² + 1 ≠ 0`, both by reduction modulo `Φ₁₈(ω) = ω⁶ − ω³ + 1 = 0`.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z2

/-- `ω = e^{iπ/9}`. -/
def n77_aa1_om : ℂ := cexp (π * I / 9)

lemma n77_aa1_om_pow (k : ℕ) : n77_aa1_om ^ k = cexp (k * π * I / 9) := by
  rw [n77_aa1_om, ← Complex.exp_nat_mul]; congr 1; ring

lemma n77_aa1_om9 : n77_aa1_om ^ 9 = -1 := by
  rw [n77_aa1_om_pow, show ((9 : ℕ) : ℂ) * π * I / 9 = π * I by push_cast; ring,
    Complex.exp_pi_mul_I]

lemma n77_aa1_om3_ne : n77_aa1_om ^ 3 ≠ -1 := by
  rw [n77_aa1_om_pow, show ((3 : ℕ) : ℂ) * π * I / 9 = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring]
  intro h
  have := congrArg Complex.re h
  rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three] at this
  norm_num at this

/-- `Φ₁₈(ω) = ω⁶ − ω³ + 1 = 0`. -/
lemma n77_aa1_phi18 : n77_aa1_om ^ 6 - n77_aa1_om ^ 3 + 1 = 0 := by
  have h9 := n77_aa1_om9
  have h3 := n77_aa1_om3_ne
  have hf : (n77_aa1_om ^ 3 + 1) * (n77_aa1_om ^ 6 - n77_aa1_om ^ 3 + 1) = 0 := by
    linear_combination h9
  rcases mul_eq_zero.1 hf with h | h
  · exact absurd (by linear_combination h) h3
  · exact h

lemma n77_aa1_zeta_eq : cexp (2 * π * I * ((1 : ℕ) / (3 : ℕ) : ℂ)) = n77_aa1_om ^ 6 := by
  rw [n77_aa1_om_pow]; congr 1; push_cast; ring

lemma n77_aa1_z_eq : cexp (π * I / 3) = n77_aa1_om ^ 3 := by
  rw [n77_aa1_om_pow]; congr 1; push_cast; ring

lemma n77_aa1_yp_eq : cexp (-(2 * π * I / 9)) = -n77_aa1_om ^ 7 := by
  have h9 := n77_aa1_om9
  have e : cexp (-(2 * π * I / 9)) * n77_aa1_om ^ 2 = 1 := by
    rw [n77_aa1_om_pow, ← Complex.exp_add]; push_cast; ring_nf; exact Complex.exp_zero
  have : n77_aa1_om ^ 2 ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have e2 : (-n77_aa1_om ^ 7) * n77_aa1_om ^ 2 = 1 := by linear_combination -h9
  exact mul_right_cancel₀ this (e.trans e2.symm)

lemma n77_aa1_ym_eq : cexp (2 * π * I / 9) = n77_aa1_om ^ 2 := by
  rw [n77_aa1_om_pow]; congr 1

/-- `A₊(1/3; e^{iπ/3}) = 0`. -/
theorem n77_aa1_Aplus_zero :
    zf_Wc 3 (cexp (2 * π * I * ((1 : ℕ) / (3 : ℕ) : ℂ))) (cexp (π * I / 3))
      (cexp (-(2 * π * I / 9))) 0 = 0 := by
  rw [n77_aa1_zeta_eq, n77_aa1_z_eq, n77_aa1_yp_eq]
  simp only [zf_Wc, sum_range_succ, range_zero, sum_empty, zf_cc, zero_mul,
    zpow_zero, mul_one, zero_add]
  set w := n77_aa1_om
  have h := n77_aa1_phi18
  linear_combination (w ^ 64 + w ^ 61 - w ^ 55 - w ^ 52 - w ^ 51 - w ^ 48 + w ^ 46 - w ^ 45 +
    w ^ 43 + w ^ 39 - w ^ 37 + w ^ 36 - w ^ 34 + w ^ 32 - w ^ 30 + w ^ 29 + w ^ 28 - w ^ 27 +
    w ^ 25 + w ^ 21 - w ^ 19 + w ^ 18 - w ^ 16 - w ^ 12 - w ^ 9 + w ^ 3 + 1) * h

/-- `A₋(1/3; e^{iπ/3}) = −ω⁵ + ω³ − ω² + 1`. -/
theorem n77_aa1_Aminus_eq :
    zf_Wc 3 (cexp (2 * π * I * ((1 : ℕ) / (3 : ℕ) : ℂ))) (cexp (π * I / 3))
      (cexp (2 * π * I / 9)) 0 =
      -n77_aa1_om ^ 5 + n77_aa1_om ^ 3 - n77_aa1_om ^ 2 + 1 := by
  rw [n77_aa1_zeta_eq, n77_aa1_z_eq, n77_aa1_ym_eq]
  simp only [zf_Wc, sum_range_succ, range_zero, sum_empty, zf_cc, zero_mul,
    zpow_zero, mul_one, zero_add]
  set w := n77_aa1_om
  have h := n77_aa1_phi18
  linear_combination (w ^ 44 + w ^ 41 + w ^ 36 - w ^ 35 + w ^ 33 - w ^ 32 + w ^ 30 + w ^ 26 -
    w ^ 24 + w ^ 23 + w ^ 22 - w ^ 21 + w ^ 19 - w ^ 17 + w ^ 15 - w ^ 14 + w ^ 12 + w ^ 8 -
    w ^ 6 + 2 * w ^ 5 - w ^ 3 + w ^ 2) * h

/-- `−ω⁵ + ω³ − ω² + 1 ≠ 0`: its real part `−cos(5π/9) + ½ − cos(2π/9) + 1` is `> ½`. -/
theorem n77_aa1_Aminus_ne : -n77_aa1_om ^ 5 + n77_aa1_om ^ 3 - n77_aa1_om ^ 2 + 1 ≠ 0 := by
  have hπ := Real.pi_pos
  have hre : ∀ k : ℕ, (n77_aa1_om ^ k).re = Real.cos (k * π / 9) := fun k ↦ by
    rw [n77_aa1_om_pow, show (k : ℂ) * π * I / 9 = ((k * π / 9 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  intro h
  have h1 := congrArg Complex.re h
  simp only [add_re, sub_re, neg_re, one_re, zero_re, hre] at h1
  push_cast at h1
  have c5 : Real.cos (5 * π / 9) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
  have c3 : Real.cos (3 * π / 9) = 1 / 2 := by
    rw [show 3 * π / 9 = π / 3 by ring, Real.cos_pi_div_three]
  have c2 : Real.cos (2 * π / 9) ≤ 1 := Real.cos_le_one _
  linarith

/-- **Corollary 153 (b)**, the cyclotomic identities at `(m, h, z) = (3, 1, e^{iπ/3})`:
`A₊(1/3; e^{iπ/3}) = 0`, `A₋(1/3; e^{iπ/3}) = −ω⁵ + ω³ − ω² + 1 ≠ 0`, `ω = e^{iπ/9}`,
`Φ₁₈(ω) = 0`. -/
theorem n77_aa1_C153b_alg :
    n77_aa1_om ^ 6 - n77_aa1_om ^ 3 + 1 = 0 ∧
    zf_Wc 3 (cexp (2 * π * I * ((1 : ℕ) / (3 : ℕ) : ℂ))) (cexp (π * I / 3))
      (cexp (-(2 * π * I / 9))) 0 = 0 ∧
    zf_Wc 3 (cexp (2 * π * I * ((1 : ℕ) / (3 : ℕ) : ℂ))) (cexp (π * I / 3))
      (cexp (2 * π * I / 9)) 0 = -n77_aa1_om ^ 5 + n77_aa1_om ^ 3 - n77_aa1_om ^ 2 + 1 ∧
    -n77_aa1_om ^ 5 + n77_aa1_om ^ 3 - n77_aa1_om ^ 2 + 1 ≠ 0 :=
  ⟨n77_aa1_phi18, n77_aa1_Aplus_zero, n77_aa1_Aminus_eq, n77_aa1_Aminus_ne⟩

end MockTheta.N77
