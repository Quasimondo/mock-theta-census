module

public import MockTheta.N27Mu
import Mathlib.Tactic

/-!
# The iterated rules (M1), (M2) of the Mordell integral (v55 §3, proof of Theorem 37)

For `Im x < 0`, with `μ = n27_mu x`, `γ = n27_gam x`, `Q^α = n27_Qp x α`:

* `n27_mu_add_nat_mul_x` ("the shift by jx", (M2) iterated):
  `μ(c + jx) = Q^{j²/2}·e^{−2πijc}·μ(c) + ε_j(c)`,
  `ε_j(c) = i·Q^{3/8}·e^{−πic}·Σ_{m<j} e^{−2πimc}·Q^{(2jm+j−1−m−m²)/2}`;
* `n27_mu_sub_nat` ("the shift by k", (M1) iterated):
  `μ(c − k) = (−1)ᵏ·μ(c) + Σ_{i=1}^{k} (−1)^{k+i}·γ(c − i)`.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N27

variable {x : ℂ}

/-- iterated (M2): `μ(c + jx) = Q^{j²/2}·e^{−2πijc}·μ(c) + ε_j(c)` -/
theorem n27_mu_add_nat_mul_x {x : ℂ} (hx : x.im < 0) (c : ℂ) (j : ℕ) :
    n27_mu x (c + j * x) = n27_Qp x (j ^ 2 / 2) * cexp (-(2 * π * I * j * c)) * n27_mu x c +
      I * n27_Qp x (3 / 8) * cexp (-(π * I * c)) * ∑ m ∈ Finset.range j,
        cexp (-(2 * π * I * m * c)) * n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2) := by
  induction j with
  | zero => simp [n27_Qp]
  | succ j ih =>
    have e : c + ((j + 1 : ℕ) : ℂ) * x = (c + j * x) + x := by push_cast; ring
    rw [e, n27_mu_add_x hx, ih, Finset.sum_range_succ']
    set K := n27_Qp x (1 / 2) * cexp (-(2 * π * I * (c + j * x))) with hK
    have f1 : K * (n27_Qp x (j ^ 2 / 2) * cexp (-(2 * π * I * j * c))) =
        n27_Qp x (((j + 1 : ℕ) : ℂ) ^ 2 / 2) * cexp (-(2 * π * I * ((j + 1 : ℕ) : ℂ) * c)) := by
      simp only [hK, n27_Qp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have f2 : ∀ m ∈ Finset.range j, cexp (-(2 * π * I * ((m + 1 : ℕ) : ℂ) * c)) *
        n27_Qp x ((2 * ((j + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) + ((j + 1 : ℕ) : ℂ) - 1 -
          ((m + 1 : ℕ) : ℂ) - ((m + 1 : ℕ) : ℂ) ^ 2) / 2) =
        K * (cexp (-(2 * π * I * m * c)) * n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2)) := by
      intro m _
      simp only [hK, n27_Qp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have f3 : cexp (-(π * I * (c + j * x))) = cexp (-(π * I * c)) *
        (cexp (-(2 * π * I * ((0 : ℕ) : ℂ) * c)) *
          n27_Qp x ((2 * ((j + 1 : ℕ) : ℂ) * ((0 : ℕ) : ℂ) + ((j + 1 : ℕ) : ℂ) - 1 -
            ((0 : ℕ) : ℂ) - ((0 : ℕ) : ℂ) ^ 2) / 2)) := by
      simp only [n27_Qp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl f2, ← Finset.mul_sum, ← f1, f3]
    ring

/-- iterated (M1): `μ(c − k) = (−1)ᵏ·μ(c) + Σ_{i=1}^{k} (−1)^{k−i}·γ(c − i)` -/
theorem n27_mu_sub_nat {x : ℂ} (hx : x.im < 0) (c : ℂ) (k : ℕ) :
    n27_mu x (c - k) = (-1) ^ k * n27_mu x c +
      ∑ i ∈ Finset.Icc 1 k, (-1) ^ (k + i) * n27_gam x (c - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := n27_mu_add_one hx (c - ((k + 1 : ℕ) : ℂ))
    have e : c - ((k + 1 : ℕ) : ℂ) + 1 = c - k := by push_cast; ring
    rw [e, ih] at h
    rw [Finset.sum_Icc_succ_top (by omega)]
    have s : ∑ i ∈ Finset.Icc 1 k, (-1 : ℂ) ^ (k + 1 + i) * n27_gam x (c - i) =
        -∑ i ∈ Finset.Icc 1 k, (-1 : ℂ) ^ (k + i) * n27_gam x (c - i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show k + 1 + i = (k + i) + 1 by ring, pow_succ]
      ring
    rw [s, show k + 1 + (k + 1) = 2 * (k + 1) by ring, pow_mul]
    norm_num
    push_cast at h ⊢
    linear_combination h

end MockTheta.N27
