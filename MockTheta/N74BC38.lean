module

public import MockTheta.N74BP165
import Mathlib.Tactic

/-!
# v171 Corollary 38: the constants `Ξ_{d,e}(−1)` of the class of d1151

`Ξ_{d,e}(ζ) = Σ_{c₁,c₂<N} ζ^{c₁²−c₁c₂+c₂²+(dc₁+ec₂)/2}x°^{c₁+c₂}/((−ζx°; ζ)_{c₁}(−ζx°; ζ)_{c₂})`,
`x° = 2^{−1/N}`, `d = 2k`, `e = 2l`. At `ζ = −1` (`N = 2`): `x° = 1/√2`, `x°/(1 − x°) = 1 + √2 = r`,
and the four terms give `Ξ = 1 − (ε_d + ε_e)r − ε_dε_e r²` with `ε_d = (−1)^{d/2}`.
-/

@[expose] public section

open Finset Complex Real

noncomputable section

namespace MockTheta.N74

/-- `x° = 2^{−1/N}`. -/
def n74_b_xo (N : ℕ) : ℝ := Real.exp (-n74_b_uo N)

/-- `Ξ_{d,e}(ζ)` with `d = 2k`, `e = 2l`. -/
def n74_b_Xi (N : ℕ) (ζ : ℂ) (k l : ℕ) : ℂ :=
  ∑ c₁ ∈ range N, ∑ c₂ ∈ range N,
    ζ ^ ((c₁ : ℤ) ^ 2 - c₁ * c₂ + (c₂ : ℤ) ^ 2 + k * c₁ + l * c₂) *
      (n74_b_xo N : ℂ) ^ (c₁ + c₂) /
      (qPochhammer (-(ζ * n74_b_xo N)) ζ c₁ * qPochhammer (-(ζ * n74_b_xo N)) ζ c₂)

lemma n74_b_xo_two : n74_b_xo 2 = (√2)⁻¹ := by
  rw [n74_b_xo, n74_b_uo, Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num),
    Real.rpow_def_of_pos (by norm_num)]
  congr 1; push_cast; ring

lemma n74_b_r_two : (√2)⁻¹ / (1 - (√2)⁻¹) = 1 + √2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √2 := by positivity
  have h1 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hne : 1 - (√2)⁻¹ ≠ 0 := by
    have : (√2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    linarith
  field_simp
  nlinarith

/-- `Ξ_{d,e}(−1) = 1 − (ε_d + ε_e)r − ε_dε_e r²`, `r = 1 + √2`, `ε_d = (−1)^{d/2}`. -/
lemma n74_b_Xi_neg_one (k l : ℕ) :
    n74_b_Xi 2 (-1) k l = 1 - (((-1) ^ k + (-1) ^ l : ℂ)) * ((1 + √2 : ℝ) : ℂ) -
      (-1) ^ k * (-1) ^ l * ((1 + √2 : ℝ) : ℂ) ^ 2 := by
  have hr := n74_b_r_two
  have hx : (n74_b_xo 2 : ℂ) / (1 - n74_b_xo 2) = ((1 + √2 : ℝ) : ℂ) := by
    rw [n74_b_xo_two, ← hr]; push_cast; rfl
  have hne : (1 : ℂ) - n74_b_xo 2 ≠ 0 := by
    intro h
    have : (1 : ℂ) - n74_b_xo 2 = ((1 - n74_b_xo 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_eq_zero, n74_b_xo_two] at h
    have h1 : (1 : ℝ) < √2 := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have : (√2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    linarith
  unfold n74_b_Xi
  simp only [show range 2 = {0, 1} from rfl, sum_insert (show (0 : ℕ) ∉ ({1} : Finset ℕ) by simp),
    sum_singleton, qPochhammer, prod_range_zero, prod_range_one, pow_zero, mul_one]
  rw [← hx]
  push_cast
  simp only [zpow_add₀ (show (-1 : ℂ) ≠ 0 by norm_num)]
  field_simp
  ring_nf
  simp only [zpow_natCast]
  norm_num
  ring_nf

end MockTheta.N74
