module

public import MockTheta.N19Line
import Mathlib.Tactic

/-!
# The Mordell part and the final algebra of the fifth-order laws (v24 Theorems 16, 17)

* `n19_P_f0`, `n19_P_f1`: the two Mordell sums `Σ_{k<3} ϑ_k·𝔐₀(2u₁ ∓ 5u₂ + 10kτ + m; 30τ)` of
  the `S`-law of the indefinite theta series at `u = (x/2, ½)`, resp. `(3x/2, ½)`, with
  `(m₁, m₂) = (2, −3)`: together they are `(q; q)_∞·e(x/60)·M₀(x)`, resp.
  `(q; q)_∞·e(−11x/60)·M₁(x)`, with the Mordell integrals `M₀`, `M₁` of Theorem 17 of v24;
* `n19_core`: the algebra that turns the specialised `S`-law into the law of `f₀`, `f₁` (the
  transformation of `η` and the square roots).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N19

open N16 QSeries.Analytic QSeries.Modular QSeries.AppellLerch

lemma n19_P_f0 {x : ℂ} (hx : 0 < x.im) :
    n19_P x (x / 2) (1 / 2) 2 + n19_P x (x / 2) (-(1 / 2)) (-3) =
      (qOf x; qOf x)_∞ * cexp (2 * π * I * (x / 60)) * n16_M x 1 := by
  obtain ⟨a0, a1, a2⟩ := n19_line_f0 hx (s := 1 / 2) (Or.inl rfl)
  obtain ⟨b0, b1, b2⟩ := n19_line_f0 hx (s := -(1 / 2)) (Or.inr (by norm_num))
  have m0 := n19_mordellM_eq hx 1
  have m1 := n19_mordellM_eq hx 11
  have z00 : (2 : ℂ) * (x / 2) - 5 * (1 / 2) + 10 * 0 * x + 2 = 1 * x - 1 / 2 := by ring
  have z01 : (2 : ℂ) * (x / 2) - 5 * (1 / 2) + 10 * 1 * x + 2 = 11 * x - 1 / 2 := by ring
  have z10 : (2 : ℂ) * (x / 2) - 5 * -(1 / 2) + 10 * 0 * x + -3 = 1 * x - 1 / 2 := by ring
  have z11 : (2 : ℂ) * (x / 2) - 5 * -(1 / 2) + 10 * 1 * x + -3 = 11 * x - 1 / 2 := by ring
  have e1 : cexp (2 * π * I * ((1 : ℂ) ^ 2 * x / 60)) = cexp (2 * π * I * (x / 60)) := by
    congr 1; ring
  have e2 : cexp (2 * π * I * (-2 * x)) * cexp (2 * π * I * ((11 : ℂ) ^ 2 * x / 60)) =
      cexp (2 * π * I * (x / 60)) := by
    rw [← Complex.exp_add]; congr 1; ring
  simp only [n19_P, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
  rw [z00, z01, z10, z11, a0, a1, a2, b0, b1, b2, m0, m1, n19_M0_eq hx, e1,
    show ((1 : ℂ) - 15) / 30 = -7 / 15 by norm_num,
    show ((11 : ℂ) - 15) / 30 = -2 / 15 by norm_num]
  linear_combination ((qOf x; qOf x)_∞ * (1 / (-I * (30 * x)) ^ (1 / 2 : ℂ)) *
    mordellH (-2 / 15) (-1 / (30 * x))) * e2

lemma n19_P_f1 {x : ℂ} (hx : 0 < x.im) :
    n19_P x (3 * x / 2) (1 / 2) 2 + n19_P x (3 * x / 2) (-(1 / 2)) (-3) =
      (qOf x; qOf x)_∞ * cexp (2 * π * I * (-11 * x / 60)) * n16_M x 0 := by
  obtain ⟨a0, a1, a2⟩ := n19_line_f1 hx (s := 1 / 2) (Or.inl rfl)
  obtain ⟨b0, b1, b2⟩ := n19_line_f1 hx (s := -(1 / 2)) (Or.inr (by norm_num))
  have m1 := n19_mordellM_eq hx 13
  have m2 := n19_mordellM_eq hx 23
  have z01 : (2 : ℂ) * (3 * x / 2) - 5 * (1 / 2) + 10 * 1 * x + 2 = 13 * x - 1 / 2 := by ring
  have z02 : (2 : ℂ) * (3 * x / 2) - 5 * (1 / 2) + 10 * 2 * x + 2 = 23 * x - 1 / 2 := by ring
  have z11 : (2 : ℂ) * (3 * x / 2) - 5 * -(1 / 2) + 10 * 1 * x + -3 = 13 * x - 1 / 2 := by ring
  have z12 : (2 : ℂ) * (3 * x / 2) - 5 * -(1 / 2) + 10 * 2 * x + -3 = 23 * x - 1 / 2 := by ring
  have e1 : cexp (2 * π * I * (-3 * x)) * cexp (2 * π * I * ((13 : ℂ) ^ 2 * x / 60)) =
      cexp (2 * π * I * (-11 * x / 60)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : cexp (2 * π * I * (-9 * x)) * cexp (2 * π * I * ((23 : ℂ) ^ 2 * x / 60)) =
      cexp (2 * π * I * (-11 * x / 60)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have n1 : mordellH (-1 / 15) (-1 / (30 * x)) = mordellH (1 / 15) (-1 / (30 * x)) := by
    rw [← mordellH_neg]; congr 1; ring
  have n2 : mordellH (4 / 15) (-1 / (30 * x)) = mordellH (-4 / 15) (-1 / (30 * x)) := by
    rw [← mordellH_neg]; congr 1; ring
  simp only [n19_P, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
  rw [z01, z02, z11, z12, a0, a1, a2, b0, b1, b2, m1, m2, n19_M1_eq hx,
    show ((13 : ℂ) - 15) / 30 = -1 / 15 by norm_num,
    show ((23 : ℂ) - 15) / 30 = 4 / 15 by norm_num, n1, n2]
  linear_combination ((qOf x; qOf x)_∞ * (1 / (-I * (30 * x)) ^ (1 / 2 : ℂ)) *
    mordellH (1 / 15) (-1 / (30 * x))) * e1 + ((qOf x; qOf x)_∞ *
    (1 / (-I * (30 * x)) ^ (1 / 2 : ℂ)) * mordellH (-4 / 15) (-1 / (30 * x))) * e2

/-! ### The final algebra -/

lemma n19_w_sq (x : ℂ) : (-I * x) ^ (1 / 2 : ℂ) * (-I * x) ^ (1 / 2 : ℂ) = -I * x := by
  rw [← sq, one_div, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num]
  exact Complex.cpow_nat_inv_pow _ two_ne_zero

lemma n19_w_ne {x : ℂ} (hx : 0 < x.im) : (-I * x) ^ (1 / 2 : ℂ) ≠ 0 := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  intro h
  have := n19_w_sq x
  rw [h, mul_zero] at this
  exact (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hx0) this.symm

lemma n19_sqrt10_ne : ((√10 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 10)).ne'

/-- The algebra behind the laws of `f₀`, `f₁`: the specialised `S`-law of the indefinite theta
series, divided by `(q; q)_∞`, with the transformation of `η`. -/
lemma n19_core {x : ℂ} (hx : 0 < x.im) {f F0 F1 M A B y₁ y₂ : ℂ} (hc : y₂ + x / 24 = y₁)
    (H : (qOf x; qOf x)_∞ * f = (qOf x; qOf x)_∞ * cexp (2 * π * I * y₁) * M +
      1 / (√10 * x) * (2 * I * cexp (2 * π * I * y₂) * cexp (2 * π * I * (1 / (16 * x))) *
        (A * cexp (2 * π * I * (-1 / (10 * x))) *
            ((qOf (-1 / x); qOf (-1 / x))_∞ * F0 - (qOf (-1 / x); qOf (-1 / x))_∞) +
          B * cexp (2 * π * I * (-4 / (10 * x))) * ((qOf (-1 / x); qOf (-1 / x))_∞ * F1)))) :
    cexp (2 * π * I * (-y₁)) * f = M + 2 / (√10 * (-I * x) ^ (1 / 2 : ℂ)) *
      (A * (cexp (2 * π * I * (1 / (240 * x))) * (F0 - 1)) +
        B * (cexp (2 * π * I * (-71 / (240 * x))) * F1)) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hw2 := n19_w_sq x
  have hw0 := n19_w_ne hx
  have hr := n19_sqrt10_ne
  have hQ : (qOf x; qOf x)_∞ ≠ 0 :=
    QSeries.Analytic.qPochhammerInf_self_ne_zero (norm_qOf_lt_one hx)
  have heta := n19_eta hx
  have e0 : cexp (2 * π * I * (1 / (24 * x))) * cexp (2 * π * I * (-1 / x) / 24) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; field_simp; ring
  have hPP : (qOf (-1 / x); qOf (-1 / x))_∞ = (-I * x) ^ (1 / 2 : ℂ) *
      cexp (2 * π * I * x / 24) * (qOf x; qOf x)_∞ * cexp (2 * π * I * (1 / (24 * x))) := by
    linear_combination (cexp (2 * π * I * (1 / (24 * x)))) * heta -
      (qOf (-1 / x); qOf (-1 / x))_∞ * e0
  have E1 : cexp (2 * π * I * y₂) * cexp (2 * π * I * x / 24) =
      cexp (2 * π * I * y₁) := by
    rw [← Complex.exp_add, ← hc]; congr 1; ring
  have E2 : cexp (2 * π * I * (1 / (16 * x))) * cexp (2 * π * I * (1 / (24 * x))) *
      cexp (2 * π * I * (-1 / (10 * x))) = cexp (2 * π * I * (1 / (240 * x))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; field_simp; ring
  have E3 : cexp (2 * π * I * (1 / (16 * x))) * cexp (2 * π * I * (1 / (24 * x))) *
      cexp (2 * π * I * (-4 / (10 * x))) = cexp (2 * π * I * (-71 / (240 * x))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; field_simp; ring
  have E4 : cexp (2 * π * I * (-y₁)) * cexp (2 * π * I * y₁) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  have key : 1 / (√10 * x) * (2 * I * (-I * x) ^ (1 / 2 : ℂ)) =
      2 / (√10 * (-I * x) ^ (1 / 2 : ℂ)) := by
    rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (mul_ne_zero hr hx0) (mul_ne_zero hr hw0)]
    linear_combination (2 * I * √10) * hw2 - (2 * x * √10) * I_sq
  rw [hPP] at H
  apply mul_left_cancel₀ hQ
  rw [show (qOf x; qOf x)_∞ * (cexp (2 * π * I * (-y₁)) * f) =
    cexp (2 * π * I * (-y₁)) * ((qOf x; qOf x)_∞ * f) by ring, H]
  generalize (qOf x; qOf x)_∞ = Q at *
  generalize (-I * x) ^ (1 / 2 : ℂ) = w at *
  generalize cexp (2 * π * I * (-y₁)) = n at *
  generalize cexp (2 * π * I * y₁) = a₁ at *
  generalize cexp (2 * π * I * y₂) = a₂ at *
  generalize cexp (2 * π * I * x / 24) = a₃ at *
  generalize cexp (2 * π * I * (1 / (16 * x))) = b₁ at *
  generalize cexp (2 * π * I * (1 / (24 * x))) = b₂ at *
  generalize cexp (2 * π * I * (-1 / (10 * x))) = b₃ at *
  generalize cexp (2 * π * I * (-4 / (10 * x))) = b₄ at *
  generalize cexp (2 * π * I * (1 / (240 * x))) = d₁ at *
  generalize cexp (2 * π * I * (-71 / (240 * x))) = d₂ at *
  linear_combination (n * (1 / (√10 * x) * (2 * I * w) * Q) * b₁ * b₂ *
      (A * b₃ * (F0 - 1) + B * b₄ * F1)) * E1 +
    (n * a₁ * (1 / (√10 * x) * (2 * I * w) * Q) * A * (F0 - 1)) * E2 +
    (n * a₁ * (1 / (√10 * x) * (2 * I * w) * Q) * B * F1) * E3 +
    (Q * M + 1 / (√10 * x) * (2 * I * w) * Q * (A * d₁ * (F0 - 1) + B * d₂ * F1)) * E4 +
    (Q * (A * d₁ * (F0 - 1) + B * d₂ * F1)) * key

/-- `2c₋ = (2/(√10(−ix)^{1/2}))·2sin(π/5)` and `2c₊ = (2/(√10(−ix)^{1/2}))·2sin(2π/5)`. -/
lemma n19_consts {x : ℂ} (hx : 0 < x.im) :
    2 * n16_cM x = 2 / (√10 * (-I * x) ^ (1 / 2 : ℂ)) * (2 * Real.sin (π / 5)) ∧
    2 * n16_cP x = 2 / (√10 * (-I * x) ^ (1 / 2 : ℂ)) * (2 * Real.sin (2 * π / 5)) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hw0 := n19_w_ne hx
  have h0 : -I * x ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hx0
  have h2 : (-I * (2 * x)) ^ (1 / 2 : ℂ) = (√2 : ℂ) * (-I * x) ^ (1 / 2 : ℂ) := by
    rw [show -I * (2 * x) = ((2 : ℝ) : ℂ) * (-I * x) by push_cast; ring,
      n16_sqrt_real_mul (by norm_num) h0]
  have h10 : ((√10 : ℝ) : ℂ) = (√5 : ℂ) * (√2 : ℂ) := by
    rw [show (10 : ℝ) = 5 * 2 by norm_num, Real.sqrt_mul (by norm_num)]; push_cast; rfl
  have h5 : ((√5 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)).ne'
  have hs2 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have hroot := n16_root_inv hx
  rw [h2] at hroot
  rw [n16_cM_eq hx, n16_cP_eq hx, ← hroot, rrCosB_eq, rrCosA_eq, h10]
  push_cast
  constructor <;> field_simp

end MockTheta.N19
