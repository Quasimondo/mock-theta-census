module

public import MockTheta.N77AJ2Base
import Mathlib.Tactic

/-!
# The eight level-`20` theta identities of Andrews–Garvan's reduction

For `q ∈ ℂ`, `0 < |q| < 1`, the eight identities `T₁, …, T₈` of `n77_aj1_Theta` (Andrews–Garvan's
reduction, `MockTheta.N77AJ1AGRed`), with the products `X₀ = θ₄(q⁵)G(q)`, `X₁ = θ₄(q⁵)H(q)`,
`Y₁, …, Y₆`, `Z₀, Z₁`, `θ₄G`, `θ₄H` of that file:

* `n77_aj2_T1`, `n77_aj2_T2`, `n77_aj2_T3r`, `n77_aj2_T4`, `n77_aj2_T5r`, `n77_aj2_T6`: three-term
  identities (`T₃r: θ₄G − X₀(−q) = −2q²Y₁(q²)`, `T₅r: X₁(−q) − θ₄H = 2qY₂(q²)`), each an
  instance of Weierstrass' three-term relation `n77_aj2_rel` with nome `q¹⁰` and parameters
  `±qᵏ`;
* `n77_aj2_T7`, `n77_aj2_T8` (the Rogers–Ramanujan modular equations of degree `2`,
  `G(q)²H(q²) ∓ G(q²)H(q)² = 2qH(q)H(q²)²ρ, 2G(q)G(q²)²ρ`, `ρ = (−q⁵; q⁵)²_∞`): the same with
  nome `q⁵`;
* `n77_aj2_Theta`: all eight (`T₃ = T₃r + 2T₁`-type combinations);
* `n77_aj2_AG_of`, `n77_aj2_cor155_in_of`: `n77_aj1_AG_of`, `n77_aj1_cor155_in_of` without the
  theta hypotheses.

Each proof instantiates the relation, reduces `j(±qᵐ; q^N)` to `0 ≤ m < N`, writes every
`q`-Pochhammer symbol in the atoms `(qʳ; q^{2N})_∞` (`n77_aj2_split`, `n77_aj2_negsplit`,
`n77_aj2_dis`) and closes with `linear_combination` against the relation (the multiplier found by
a script, `tmp/t357/AJ2/gen.py`).
-/

@[expose] public section

open Complex Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Analytic

variable {q : ℂ}

set_option linter.unusedSimpArgs false

/-- `(−q; q)_∞ = (q²; q²)_∞/(q; q)_∞`. -/
lemma n77_aj2_negq (hq : ‖q‖ < 1) : (-q; q)_∞ = (q ^ 2; q ^ 2)_∞ / (q; q)_∞ := by
  rw [eq_div_iff (QSeries.AppellLerch.qPochhammerInf_self_ne_zero hq), mul_comm,
      qPochhammerInf_mul_neg_an q hq]

theorem n77_aj2_T7 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    2 * q * n77_aj1_Y1 q + n77_aj1_Y3 q = n77_aj1_Z0 q := by
  have h := n77_aj2_rel hq0 hq (N := 5) (by norm_num) (sx := -1) (s₀ := -1)
    (s₁ := -1) (s₂ := -1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 1 2 3
    (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
    (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
    (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.reduceAdd, Int.reduceSub,
      Int.reduceAdd,
    Int.reduceNeg, mul_neg, neg_mul, one_mul, mul_one, neg_neg] at h
  rw [n77_aj2_J_add hq0 hq (N := 5) (by norm_num) (s := -1) (by norm_num) (m := 5) 0
      (by norm_num)] at h
  rw [n77_aj2_J_neg hq0 hq (N := 5) (by norm_num) (s := 1) (by norm_num) (m := -2) 2
      (by norm_num)] at h
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at h
  rw [n77_aj2_J_m1 hq (N := 5) (by norm_num) (m := 0) rfl] at h
  rw [n77_aj2_J_negs hq0 (N := 5) (m := 1) 1 4 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 5) (m := 2) 2 3 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 5) (m := 3) 3 2 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 5) (m := 4) 4 1 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 5) (m := 1) 1 4 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 5) (m := 2) 2 3 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 5) (m := 3) 3 2 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_negsplit hq (N := 5) (by norm_num) (r := 1) (by norm_num) 10 2 6 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 5) (by norm_num) (r := 2) (by norm_num) 10 4 7 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 5) (by norm_num) (r := 3) (by norm_num) 10 6 8 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 5) (by norm_num) (r := 4) (by norm_num) 10 8 9 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 5) (by norm_num) (r := 5) (by norm_num) 10 10 10 rfl rfl rfl]
    at h
  rw [n77_aj2_split hq (N := 5) (by norm_num) 10 1 6 rfl rfl] at h
  rw [n77_aj2_split hq (N := 5) (by norm_num) 10 2 7 rfl rfl] at h
  rw [n77_aj2_split hq (N := 5) (by norm_num) 10 3 8 rfl rfl] at h
  rw [n77_aj2_split hq (N := 5) (by norm_num) 10 4 9 rfl rfl] at h
  rw [n77_aj2_split hq (N := 5) (by norm_num) 10 5 10 rfl rfl] at h
  simp only [n77_aj1_Y1, n77_aj1_Y3, n77_aj1_Z0]
  rw [show (q; q ^ 5)_∞ = (q ^ 1; q ^ 5)_∞ by rw [pow_one]]
  rw [n77_aj2_split hq (N := 5) (by norm_num) 10 1 6 rfl rfl]
  rw [n77_aj2_split hq (N := 5) (by norm_num) 10 2 7 rfl rfl]
  rw [n77_aj2_split hq (N := 5) (by norm_num) 10 3 8 rfl rfl]
  rw [n77_aj2_split hq (N := 5) (by norm_num) 10 4 9 rfl rfl]
  rw [n77_aj2_split hq (N := 5) (by norm_num) 10 5 10 rfl rfl]
  have ha1 := n77_aj2_atom_ne hq (r := 1) (M := 10) (by norm_num) (by norm_num)
  have ha2 := n77_aj2_atom_ne hq (r := 2) (M := 10) (by norm_num) (by norm_num)
  have ha3 := n77_aj2_atom_ne hq (r := 3) (M := 10) (by norm_num) (by norm_num)
  have ha4 := n77_aj2_atom_ne hq (r := 4) (M := 10) (by norm_num) (by norm_num)
  have ha5 := n77_aj2_atom_ne hq (r := 5) (M := 10) (by norm_num) (by norm_num)
  have ha6 := n77_aj2_atom_ne hq (r := 6) (M := 10) (by norm_num) (by norm_num)
  have ha7 := n77_aj2_atom_ne hq (r := 7) (M := 10) (by norm_num) (by norm_num)
  have ha8 := n77_aj2_atom_ne hq (r := 8) (M := 10) (by norm_num) (by norm_num)
  have ha9 := n77_aj2_atom_ne hq (r := 9) (M := 10) (by norm_num) (by norm_num)
  have ha10 := n77_aj2_atom_ne hq (r := 10) (M := 10) (by norm_num) (by norm_num)
  generalize (q ^ 1; q ^ 10)_∞ = a1 at h ha1 ⊢
  generalize (q ^ 2; q ^ 10)_∞ = a2 at h ha2 ⊢
  generalize (q ^ 3; q ^ 10)_∞ = a3 at h ha3 ⊢
  generalize (q ^ 4; q ^ 10)_∞ = a4 at h ha4 ⊢
  generalize (q ^ 5; q ^ 10)_∞ = a5 at h ha5 ⊢
  generalize (q ^ 6; q ^ 10)_∞ = a6 at h ha6 ⊢
  generalize (q ^ 7; q ^ 10)_∞ = a7 at h ha7 ⊢
  generalize (q ^ 8; q ^ 10)_∞ = a8 at h ha8 ⊢
  generalize (q ^ 9; q ^ 10)_∞ = a9 at h ha9 ⊢
  generalize (q ^ 10; q ^ 10)_∞ = a10 at h ha10 ⊢
  linear_combination (norm := skip)
      (-1 : ℂ) / (q ^ 1 * a1 * a2 * a4 ^ 2 * a5 ^ 3 * a6 ^ 2 * a8 * a9 * a10 ^ 3) * h
  field_simp
  ring

theorem n77_aj2_T8 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    2 * n77_aj1_Y2 q - n77_aj1_Y4 q = n77_aj1_Z1 q := by
  have h := n77_aj2_rel hq0 hq (N := 5) (by norm_num) (sx := -1) (s₀ := -1)
    (s₁ := -1) (s₂ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 1 2 1
    (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
    (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
    (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.reduceAdd, Int.reduceSub,
      Int.reduceAdd,
    Int.reduceNeg, mul_neg, neg_mul, one_mul, mul_one, neg_neg] at h
  rw [n77_aj2_J_neg hq0 hq (N := 5) (by norm_num) (s := -1) (by norm_num) (m := -1) 1
      (by norm_num)] at h
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at h
  rw [n77_aj2_J_m1 hq (N := 5) (by norm_num) (m := 0) rfl] at h
  rw [n77_aj2_J_negs hq0 (N := 5) (m := 1) 1 4 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 5) (m := 2) 2 3 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 5) (m := 3) 3 2 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 5) (m := 1) 1 4 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 5) (m := 2) 2 3 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 5) (m := 3) 3 2 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_negsplit hq (N := 5) (by norm_num) (r := 1) (by norm_num) 10 2 6 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 5) (by norm_num) (r := 2) (by norm_num) 10 4 7 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 5) (by norm_num) (r := 3) (by norm_num) 10 6 8 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 5) (by norm_num) (r := 4) (by norm_num) 10 8 9 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 5) (by norm_num) (r := 5) (by norm_num) 10 10 10 rfl rfl rfl]
    at h
  rw [n77_aj2_split hq (N := 5) (by norm_num) 10 1 6 rfl rfl] at h
  rw [n77_aj2_split hq (N := 5) (by norm_num) 10 2 7 rfl rfl] at h
  rw [n77_aj2_split hq (N := 5) (by norm_num) 10 3 8 rfl rfl] at h
  rw [n77_aj2_split hq (N := 5) (by norm_num) 10 4 9 rfl rfl] at h
  rw [n77_aj2_split hq (N := 5) (by norm_num) 10 5 10 rfl rfl] at h
  simp only [n77_aj1_Y2, n77_aj1_Y4, n77_aj1_Z1]
  rw [show (q; q ^ 5)_∞ = (q ^ 1; q ^ 5)_∞ by rw [pow_one]]
  rw [n77_aj2_split hq (N := 5) (by norm_num) 10 1 6 rfl rfl]
  rw [n77_aj2_split hq (N := 5) (by norm_num) 10 2 7 rfl rfl]
  rw [n77_aj2_split hq (N := 5) (by norm_num) 10 3 8 rfl rfl]
  rw [n77_aj2_split hq (N := 5) (by norm_num) 10 4 9 rfl rfl]
  rw [n77_aj2_split hq (N := 5) (by norm_num) 10 5 10 rfl rfl]
  have ha1 := n77_aj2_atom_ne hq (r := 1) (M := 10) (by norm_num) (by norm_num)
  have ha2 := n77_aj2_atom_ne hq (r := 2) (M := 10) (by norm_num) (by norm_num)
  have ha3 := n77_aj2_atom_ne hq (r := 3) (M := 10) (by norm_num) (by norm_num)
  have ha4 := n77_aj2_atom_ne hq (r := 4) (M := 10) (by norm_num) (by norm_num)
  have ha5 := n77_aj2_atom_ne hq (r := 5) (M := 10) (by norm_num) (by norm_num)
  have ha6 := n77_aj2_atom_ne hq (r := 6) (M := 10) (by norm_num) (by norm_num)
  have ha7 := n77_aj2_atom_ne hq (r := 7) (M := 10) (by norm_num) (by norm_num)
  have ha8 := n77_aj2_atom_ne hq (r := 8) (M := 10) (by norm_num) (by norm_num)
  have ha9 := n77_aj2_atom_ne hq (r := 9) (M := 10) (by norm_num) (by norm_num)
  have ha10 := n77_aj2_atom_ne hq (r := 10) (M := 10) (by norm_num) (by norm_num)
  generalize (q ^ 1; q ^ 10)_∞ = a1 at h ha1 ⊢
  generalize (q ^ 2; q ^ 10)_∞ = a2 at h ha2 ⊢
  generalize (q ^ 3; q ^ 10)_∞ = a3 at h ha3 ⊢
  generalize (q ^ 4; q ^ 10)_∞ = a4 at h ha4 ⊢
  generalize (q ^ 5; q ^ 10)_∞ = a5 at h ha5 ⊢
  generalize (q ^ 6; q ^ 10)_∞ = a6 at h ha6 ⊢
  generalize (q ^ 7; q ^ 10)_∞ = a7 at h ha7 ⊢
  generalize (q ^ 8; q ^ 10)_∞ = a8 at h ha8 ⊢
  generalize (q ^ 9; q ^ 10)_∞ = a9 at h ha9 ⊢
  generalize (q ^ 10; q ^ 10)_∞ = a10 at h ha10 ⊢
  linear_combination (norm := skip)
      (1 : ℂ) / (q ^ 1 * a2 ^ 2 * a3 * a4 * a5 ^ 3 * a6 * a7 * a8 ^ 2 * a10 ^ 3) * h
  field_simp
  ring

theorem n77_aj2_T1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (n77_aj1_X0 q + n77_aj1_TG q) / 2 = n77_aj1_Y3 (q ^ 2) := by
  have h := n77_aj2_rel hq0 hq (N := 10) (by norm_num) (sx := 1) (s₀ := -1)
    (s₁ := -1) (s₂ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 1 4 1
    (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
    (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
    (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.reduceAdd, Int.reduceSub,
      Int.reduceAdd,
    Int.reduceNeg, mul_neg, neg_mul, one_mul, mul_one, neg_neg] at h
  rw [n77_aj2_J_neg hq0 hq (N := 10) (by norm_num) (s := -1) (by norm_num) (m := -3) 3
      (by norm_num)] at h
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at h
  rw [n77_aj2_J_m1 hq (N := 10) (by norm_num) (m := 0) rfl] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 1) 1 9 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 2) 2 8 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 3) 3 7 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 4) 4 6 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 5) 5 5 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 6) 6 4 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 1) 1 9 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 2) 2 8 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 3) 3 7 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 6) 6 4 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 1) (by norm_num) 20 2 11 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 2) (by norm_num) 20 4 12 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 3) (by norm_num) 20 6 13 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 4) (by norm_num) 20 8 14 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 5) (by norm_num) 20 10 15 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 6) (by norm_num) 20 12 16 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 7) (by norm_num) 20 14 17 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 8) (by norm_num) 20 16 18 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 9) (by norm_num) 20 18 19 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 10) (by norm_num) 20 20 20 rfl rfl rfl]
    at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 1 11 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 2 12 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 3 13 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 4 14 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 6 16 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 7 17 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 8 18 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 9 19 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 10 20 rfl rfl] at h
  simp only [n77_aj1_X0, n77_aj1_TG, n77_aj1_Y3]
  simp only [← pow_mul, Nat.reduceMul]
  rw [n77_aj2_negq hq, n77_aj2_dis hq (m := 2) (by norm_num) 2 10 20 (by norm_num) rfl,
    show (q; q)_∞ = (q ^ 1; q ^ 1)_∞ by rw [pow_one],
    n77_aj2_dis hq (m := 1) (by norm_num) 1 20 20 (by norm_num) rfl]
  rw [show (q; q ^ 5)_∞ = (q ^ 1; q ^ 5)_∞ by rw [pow_one]]
  rw [n77_aj2_dis hq (m := 5) (by norm_num) 1 4 20 (by norm_num) rfl]
  rw [n77_aj2_dis hq (m := 5) (by norm_num) 4 4 20 (by norm_num) rfl]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul, Nat.reduceAdd]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 1 11 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 4 14 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 5 15 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 6 16 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 9 19 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 10 20 rfl rfl]
  have ha1 := n77_aj2_atom_ne hq (r := 1) (M := 20) (by norm_num) (by norm_num)
  have ha2 := n77_aj2_atom_ne hq (r := 2) (M := 20) (by norm_num) (by norm_num)
  have ha3 := n77_aj2_atom_ne hq (r := 3) (M := 20) (by norm_num) (by norm_num)
  have ha4 := n77_aj2_atom_ne hq (r := 4) (M := 20) (by norm_num) (by norm_num)
  have ha5 := n77_aj2_atom_ne hq (r := 5) (M := 20) (by norm_num) (by norm_num)
  have ha6 := n77_aj2_atom_ne hq (r := 6) (M := 20) (by norm_num) (by norm_num)
  have ha7 := n77_aj2_atom_ne hq (r := 7) (M := 20) (by norm_num) (by norm_num)
  have ha8 := n77_aj2_atom_ne hq (r := 8) (M := 20) (by norm_num) (by norm_num)
  have ha9 := n77_aj2_atom_ne hq (r := 9) (M := 20) (by norm_num) (by norm_num)
  have ha10 := n77_aj2_atom_ne hq (r := 10) (M := 20) (by norm_num) (by norm_num)
  have ha11 := n77_aj2_atom_ne hq (r := 11) (M := 20) (by norm_num) (by norm_num)
  have ha12 := n77_aj2_atom_ne hq (r := 12) (M := 20) (by norm_num) (by norm_num)
  have ha13 := n77_aj2_atom_ne hq (r := 13) (M := 20) (by norm_num) (by norm_num)
  have ha14 := n77_aj2_atom_ne hq (r := 14) (M := 20) (by norm_num) (by norm_num)
  have ha15 := n77_aj2_atom_ne hq (r := 15) (M := 20) (by norm_num) (by norm_num)
  have ha16 := n77_aj2_atom_ne hq (r := 16) (M := 20) (by norm_num) (by norm_num)
  have ha17 := n77_aj2_atom_ne hq (r := 17) (M := 20) (by norm_num) (by norm_num)
  have ha18 := n77_aj2_atom_ne hq (r := 18) (M := 20) (by norm_num) (by norm_num)
  have ha19 := n77_aj2_atom_ne hq (r := 19) (M := 20) (by norm_num) (by norm_num)
  have ha20 := n77_aj2_atom_ne hq (r := 20) (M := 20) (by norm_num) (by norm_num)
  generalize (q ^ 1; q ^ 20)_∞ = a1 at h ha1 ⊢
  generalize (q ^ 2; q ^ 20)_∞ = a2 at h ha2 ⊢
  generalize (q ^ 3; q ^ 20)_∞ = a3 at h ha3 ⊢
  generalize (q ^ 4; q ^ 20)_∞ = a4 at h ha4 ⊢
  generalize (q ^ 5; q ^ 20)_∞ = a5 at h ha5 ⊢
  generalize (q ^ 6; q ^ 20)_∞ = a6 at h ha6 ⊢
  generalize (q ^ 7; q ^ 20)_∞ = a7 at h ha7 ⊢
  generalize (q ^ 8; q ^ 20)_∞ = a8 at h ha8 ⊢
  generalize (q ^ 9; q ^ 20)_∞ = a9 at h ha9 ⊢
  generalize (q ^ 10; q ^ 20)_∞ = a10 at h ha10 ⊢
  generalize (q ^ 11; q ^ 20)_∞ = a11 at h ha11 ⊢
  generalize (q ^ 12; q ^ 20)_∞ = a12 at h ha12 ⊢
  generalize (q ^ 13; q ^ 20)_∞ = a13 at h ha13 ⊢
  generalize (q ^ 14; q ^ 20)_∞ = a14 at h ha14 ⊢
  generalize (q ^ 15; q ^ 20)_∞ = a15 at h ha15 ⊢
  generalize (q ^ 16; q ^ 20)_∞ = a16 at h ha16 ⊢
  generalize (q ^ 17; q ^ 20)_∞ = a17 at h ha17 ⊢
  generalize (q ^ 18; q ^ 20)_∞ = a18 at h ha18 ⊢
  generalize (q ^ 19; q ^ 20)_∞ = a19 at h ha19 ⊢
  generalize (q ^ 20; q ^ 20)_∞ = a20 at h ha20 ⊢
  linear_combination (norm := skip)
      ((-1 : ℂ) / 2) * (a3 * a5 ^ 2 * a7 * a13 * a15 ^ 2 * a17) / (q ^ 1 * a4 * a6 * a10 ^ 3 * a14
          * a16 * a20 ^ 3) * h
  field_simp
  ring

theorem n77_aj2_T2 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    q * (n77_aj1_TH q - n77_aj1_X1 q) / 2 = -(q ^ 2 * n77_aj1_Y4 (q ^ 2)) := by
  have h := n77_aj2_rel hq0 hq (N := 10) (by norm_num) (sx := 1) (s₀ := -1)
    (s₁ := -1) (s₂ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 0 1 3
    (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
    (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
    (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.reduceAdd, Int.reduceSub,
      Int.reduceAdd,
    Int.reduceNeg, mul_neg, neg_mul, one_mul, mul_one, neg_neg] at h
  rw [n77_aj2_J_neg hq0 hq (N := 10) (by norm_num) (s := -1) (by norm_num) (m := -3) 3
      (by norm_num)] at h
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at h
  rw [n77_aj2_J_m1 hq (N := 10) (by norm_num) (m := 0) rfl] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 1) 1 9 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 2) 2 8 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 3) 3 7 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 4) 4 6 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 5) 5 5 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 1) 1 9 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 2) 2 8 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 3) 3 7 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 4) 4 6 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 1) (by norm_num) 20 2 11 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 2) (by norm_num) 20 4 12 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 3) (by norm_num) 20 6 13 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 4) (by norm_num) 20 8 14 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 5) (by norm_num) 20 10 15 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 6) (by norm_num) 20 12 16 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 7) (by norm_num) 20 14 17 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 8) (by norm_num) 20 16 18 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 9) (by norm_num) 20 18 19 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 10) (by norm_num) 20 20 20 rfl rfl rfl]
    at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 1 11 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 2 12 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 3 13 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 4 14 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 6 16 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 7 17 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 8 18 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 9 19 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 10 20 rfl rfl] at h
  simp only [n77_aj1_TH, n77_aj1_X1, n77_aj1_Y4]
  simp only [← pow_mul, Nat.reduceMul]
  rw [n77_aj2_negq hq, n77_aj2_dis hq (m := 2) (by norm_num) 2 10 20 (by norm_num) rfl,
    show (q; q)_∞ = (q ^ 1; q ^ 1)_∞ by rw [pow_one],
    n77_aj2_dis hq (m := 1) (by norm_num) 1 20 20 (by norm_num) rfl]
  rw [n77_aj2_dis hq (m := 5) (by norm_num) 2 4 20 (by norm_num) rfl]
  rw [n77_aj2_dis hq (m := 5) (by norm_num) 3 4 20 (by norm_num) rfl]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul, Nat.reduceAdd]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 2 12 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 3 13 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 5 15 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 7 17 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 8 18 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 10 20 rfl rfl]
  have ha1 := n77_aj2_atom_ne hq (r := 1) (M := 20) (by norm_num) (by norm_num)
  have ha2 := n77_aj2_atom_ne hq (r := 2) (M := 20) (by norm_num) (by norm_num)
  have ha3 := n77_aj2_atom_ne hq (r := 3) (M := 20) (by norm_num) (by norm_num)
  have ha4 := n77_aj2_atom_ne hq (r := 4) (M := 20) (by norm_num) (by norm_num)
  have ha5 := n77_aj2_atom_ne hq (r := 5) (M := 20) (by norm_num) (by norm_num)
  have ha6 := n77_aj2_atom_ne hq (r := 6) (M := 20) (by norm_num) (by norm_num)
  have ha7 := n77_aj2_atom_ne hq (r := 7) (M := 20) (by norm_num) (by norm_num)
  have ha8 := n77_aj2_atom_ne hq (r := 8) (M := 20) (by norm_num) (by norm_num)
  have ha9 := n77_aj2_atom_ne hq (r := 9) (M := 20) (by norm_num) (by norm_num)
  have ha10 := n77_aj2_atom_ne hq (r := 10) (M := 20) (by norm_num) (by norm_num)
  have ha11 := n77_aj2_atom_ne hq (r := 11) (M := 20) (by norm_num) (by norm_num)
  have ha12 := n77_aj2_atom_ne hq (r := 12) (M := 20) (by norm_num) (by norm_num)
  have ha13 := n77_aj2_atom_ne hq (r := 13) (M := 20) (by norm_num) (by norm_num)
  have ha14 := n77_aj2_atom_ne hq (r := 14) (M := 20) (by norm_num) (by norm_num)
  have ha15 := n77_aj2_atom_ne hq (r := 15) (M := 20) (by norm_num) (by norm_num)
  have ha16 := n77_aj2_atom_ne hq (r := 16) (M := 20) (by norm_num) (by norm_num)
  have ha17 := n77_aj2_atom_ne hq (r := 17) (M := 20) (by norm_num) (by norm_num)
  have ha18 := n77_aj2_atom_ne hq (r := 18) (M := 20) (by norm_num) (by norm_num)
  have ha19 := n77_aj2_atom_ne hq (r := 19) (M := 20) (by norm_num) (by norm_num)
  have ha20 := n77_aj2_atom_ne hq (r := 20) (M := 20) (by norm_num) (by norm_num)
  generalize (q ^ 1; q ^ 20)_∞ = a1 at h ha1 ⊢
  generalize (q ^ 2; q ^ 20)_∞ = a2 at h ha2 ⊢
  generalize (q ^ 3; q ^ 20)_∞ = a3 at h ha3 ⊢
  generalize (q ^ 4; q ^ 20)_∞ = a4 at h ha4 ⊢
  generalize (q ^ 5; q ^ 20)_∞ = a5 at h ha5 ⊢
  generalize (q ^ 6; q ^ 20)_∞ = a6 at h ha6 ⊢
  generalize (q ^ 7; q ^ 20)_∞ = a7 at h ha7 ⊢
  generalize (q ^ 8; q ^ 20)_∞ = a8 at h ha8 ⊢
  generalize (q ^ 9; q ^ 20)_∞ = a9 at h ha9 ⊢
  generalize (q ^ 10; q ^ 20)_∞ = a10 at h ha10 ⊢
  generalize (q ^ 11; q ^ 20)_∞ = a11 at h ha11 ⊢
  generalize (q ^ 12; q ^ 20)_∞ = a12 at h ha12 ⊢
  generalize (q ^ 13; q ^ 20)_∞ = a13 at h ha13 ⊢
  generalize (q ^ 14; q ^ 20)_∞ = a14 at h ha14 ⊢
  generalize (q ^ 15; q ^ 20)_∞ = a15 at h ha15 ⊢
  generalize (q ^ 16; q ^ 20)_∞ = a16 at h ha16 ⊢
  generalize (q ^ 17; q ^ 20)_∞ = a17 at h ha17 ⊢
  generalize (q ^ 18; q ^ 20)_∞ = a18 at h ha18 ⊢
  generalize (q ^ 19; q ^ 20)_∞ = a19 at h ha19 ⊢
  generalize (q ^ 20; q ^ 20)_∞ = a20 at h ha20 ⊢
  linear_combination (norm := skip)
      ((-1 : ℂ) / 2) * (q ^ 1 * a1 * a5 ^ 2 * a9 * a11 * a15 ^ 2 * a19) / (a2 * a8 * a10 ^ 3 * a12
          * a18 * a20 ^ 3) * h
  field_simp
  ring

theorem n77_aj2_T3r (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_aj1_TG q - n77_aj1_X0 (-q) = -(2 * (q ^ 2 * n77_aj1_Y1 (q ^ 2))) := by
  have h := n77_aj2_rel hq0 hq (N := 10) (by norm_num) (sx := 1) (s₀ := -1)
    (s₁ := -1) (s₂ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 0 2 4
    (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
    (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
    (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.reduceAdd, Int.reduceSub,
      Int.reduceAdd,
    Int.reduceNeg, mul_neg, neg_mul, one_mul, mul_one, neg_neg] at h
  rw [n77_aj2_J_neg hq0 hq (N := 10) (by norm_num) (s := -1) (by norm_num) (m := -4) 4
      (by norm_num)] at h
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at h
  rw [n77_aj2_J_m1 hq (N := 10) (by norm_num) (m := 0) rfl] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 1) 1 9 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 2) 2 8 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 3) 3 7 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 4) 4 6 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 5) 5 5 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 7) 7 3 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 2) 2 8 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 3) 3 7 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 4) 4 6 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 5) 5 5 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 1) (by norm_num) 20 2 11 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 2) (by norm_num) 20 4 12 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 3) (by norm_num) 20 6 13 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 4) (by norm_num) 20 8 14 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 5) (by norm_num) 20 10 15 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 6) (by norm_num) 20 12 16 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 7) (by norm_num) 20 14 17 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 8) (by norm_num) 20 16 18 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 9) (by norm_num) 20 18 19 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 10) (by norm_num) 20 20 20 rfl rfl rfl]
    at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 2 12 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 3 13 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 4 14 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 5 15 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 6 16 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 7 17 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 8 18 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 10 20 rfl rfl] at h
  simp only [n77_aj1_TG, n77_aj1_X0, n77_aj1_Y1]
  simp only [show (-q) ^ 10 = q ^ 10 by ring, show (-q) ^ 5 = -q ^ 5 by ring,
    show (-q) ^ 1 = -q ^ 1 by ring, show (-q) ^ 9 = -q ^ 9 by ring, show (-q) ^ 4 = q ^ 4 by ring,
    show (-q) ^ 6 = q ^ 6 by ring, show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 3 = -q ^ 3 by ring,
    show (-q) ^ 7 = -q ^ 7 by ring, show (-q) ^ 8 = q ^ 8 by ring]
  simp only [← pow_mul, Nat.reduceMul]
  rw [n77_aj2_negq hq, n77_aj2_dis hq (m := 2) (by norm_num) 2 10 20 (by norm_num) rfl,
    show (q; q)_∞ = (q ^ 1; q ^ 1)_∞ by rw [pow_one],
    n77_aj2_dis hq (m := 1) (by norm_num) 1 20 20 (by norm_num) rfl]
  rw [show (q; q ^ 5)_∞ = (q ^ 1; q ^ 5)_∞ by rw [pow_one]]
  rw [n77_aj2_dis hq (m := 5) (by norm_num) 1 4 20 (by norm_num) rfl]
  rw [n77_aj2_dis hq (m := 5) (by norm_num) 4 4 20 (by norm_num) rfl]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul, Nat.reduceAdd]
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 1) (by norm_num) 20 2 11 rfl rfl rfl]
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 5) (by norm_num) 20 10 15 rfl rfl rfl]
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 9) (by norm_num) 20 18 19 rfl rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 4 14 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 6 16 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 10 20 rfl rfl]
  have ha1 := n77_aj2_atom_ne hq (r := 1) (M := 20) (by norm_num) (by norm_num)
  have ha2 := n77_aj2_atom_ne hq (r := 2) (M := 20) (by norm_num) (by norm_num)
  have ha3 := n77_aj2_atom_ne hq (r := 3) (M := 20) (by norm_num) (by norm_num)
  have ha4 := n77_aj2_atom_ne hq (r := 4) (M := 20) (by norm_num) (by norm_num)
  have ha5 := n77_aj2_atom_ne hq (r := 5) (M := 20) (by norm_num) (by norm_num)
  have ha6 := n77_aj2_atom_ne hq (r := 6) (M := 20) (by norm_num) (by norm_num)
  have ha7 := n77_aj2_atom_ne hq (r := 7) (M := 20) (by norm_num) (by norm_num)
  have ha8 := n77_aj2_atom_ne hq (r := 8) (M := 20) (by norm_num) (by norm_num)
  have ha9 := n77_aj2_atom_ne hq (r := 9) (M := 20) (by norm_num) (by norm_num)
  have ha10 := n77_aj2_atom_ne hq (r := 10) (M := 20) (by norm_num) (by norm_num)
  have ha11 := n77_aj2_atom_ne hq (r := 11) (M := 20) (by norm_num) (by norm_num)
  have ha12 := n77_aj2_atom_ne hq (r := 12) (M := 20) (by norm_num) (by norm_num)
  have ha13 := n77_aj2_atom_ne hq (r := 13) (M := 20) (by norm_num) (by norm_num)
  have ha14 := n77_aj2_atom_ne hq (r := 14) (M := 20) (by norm_num) (by norm_num)
  have ha15 := n77_aj2_atom_ne hq (r := 15) (M := 20) (by norm_num) (by norm_num)
  have ha16 := n77_aj2_atom_ne hq (r := 16) (M := 20) (by norm_num) (by norm_num)
  have ha17 := n77_aj2_atom_ne hq (r := 17) (M := 20) (by norm_num) (by norm_num)
  have ha18 := n77_aj2_atom_ne hq (r := 18) (M := 20) (by norm_num) (by norm_num)
  have ha19 := n77_aj2_atom_ne hq (r := 19) (M := 20) (by norm_num) (by norm_num)
  have ha20 := n77_aj2_atom_ne hq (r := 20) (M := 20) (by norm_num) (by norm_num)
  generalize (q ^ 1; q ^ 20)_∞ = a1 at h ha1 ⊢
  generalize (q ^ 2; q ^ 20)_∞ = a2 at h ha2 ⊢
  generalize (q ^ 3; q ^ 20)_∞ = a3 at h ha3 ⊢
  generalize (q ^ 4; q ^ 20)_∞ = a4 at h ha4 ⊢
  generalize (q ^ 5; q ^ 20)_∞ = a5 at h ha5 ⊢
  generalize (q ^ 6; q ^ 20)_∞ = a6 at h ha6 ⊢
  generalize (q ^ 7; q ^ 20)_∞ = a7 at h ha7 ⊢
  generalize (q ^ 8; q ^ 20)_∞ = a8 at h ha8 ⊢
  generalize (q ^ 9; q ^ 20)_∞ = a9 at h ha9 ⊢
  generalize (q ^ 10; q ^ 20)_∞ = a10 at h ha10 ⊢
  generalize (q ^ 11; q ^ 20)_∞ = a11 at h ha11 ⊢
  generalize (q ^ 12; q ^ 20)_∞ = a12 at h ha12 ⊢
  generalize (q ^ 13; q ^ 20)_∞ = a13 at h ha13 ⊢
  generalize (q ^ 14; q ^ 20)_∞ = a14 at h ha14 ⊢
  generalize (q ^ 15; q ^ 20)_∞ = a15 at h ha15 ⊢
  generalize (q ^ 16; q ^ 20)_∞ = a16 at h ha16 ⊢
  generalize (q ^ 17; q ^ 20)_∞ = a17 at h ha17 ⊢
  generalize (q ^ 18; q ^ 20)_∞ = a18 at h ha18 ⊢
  generalize (q ^ 19; q ^ 20)_∞ = a19 at h ha19 ⊢
  generalize (q ^ 20; q ^ 20)_∞ = a20 at h ha20 ⊢
  linear_combination (norm := skip)
      (-1 : ℂ) * (a1 * a3 * a7 * a9 * a11 * a13 * a17 * a19) / (a4 * a6 * a10 ^ 3 * a14 * a16 *
          a20 ^ 3) * h
  field_simp
  ring

theorem n77_aj2_T4 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_aj1_Y3 (q ^ 2) - n77_aj1_X0 (-q) = q * n77_aj1_Y5 q := by
  have h := n77_aj2_rel hq0 hq (N := 10) (by norm_num) (sx := -1) (s₀ := -1)
    (s₁ := 1) (s₂ := -1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 1 2 4
    (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
    (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
    (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.reduceAdd, Int.reduceSub,
      Int.reduceAdd,
    Int.reduceNeg, mul_neg, neg_mul, one_mul, mul_one, neg_neg] at h
  rw [n77_aj2_J_neg hq0 hq (N := 10) (by norm_num) (s := 1) (by norm_num) (m := -3) 3
      (by norm_num)] at h
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 1) 1 9 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 2) 2 8 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 4) 4 6 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 5) 5 5 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 1) 1 9 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 2) 2 8 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 3) 3 7 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 4) 4 6 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 6) 6 4 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 1) (by norm_num) 20 2 11 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 2) (by norm_num) 20 4 12 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 4) (by norm_num) 20 8 14 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 5) (by norm_num) 20 10 15 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 6) (by norm_num) 20 12 16 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 8) (by norm_num) 20 16 18 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 9) (by norm_num) 20 18 19 rfl rfl rfl]
    at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 1 11 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 2 12 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 3 13 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 4 14 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 6 16 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 7 17 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 8 18 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 9 19 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 10 20 rfl rfl] at h
  simp only [n77_aj1_Y3, n77_aj1_X0, n77_aj1_Y5]
  simp only [show (-q) ^ 10 = q ^ 10 by ring, show (-q) ^ 5 = -q ^ 5 by ring,
    show (-q) ^ 1 = -q ^ 1 by ring, show (-q) ^ 9 = -q ^ 9 by ring, show (-q) ^ 4 = q ^ 4 by ring,
    show (-q) ^ 6 = q ^ 6 by ring, show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 3 = -q ^ 3 by ring,
    show (-q) ^ 7 = -q ^ 7 by ring, show (-q) ^ 8 = q ^ 8 by ring]
  simp only [← pow_mul, Nat.reduceMul]
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 1) (by norm_num) 20 2 11 rfl rfl rfl]
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 5) (by norm_num) 20 10 15 rfl rfl rfl]
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 9) (by norm_num) 20 18 19 rfl rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 1 11 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 2 12 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 3 13 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 4 14 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 6 16 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 7 17 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 8 18 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 9 19 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 10 20 rfl rfl]
  have ha1 := n77_aj2_atom_ne hq (r := 1) (M := 20) (by norm_num) (by norm_num)
  have ha2 := n77_aj2_atom_ne hq (r := 2) (M := 20) (by norm_num) (by norm_num)
  have ha3 := n77_aj2_atom_ne hq (r := 3) (M := 20) (by norm_num) (by norm_num)
  have ha4 := n77_aj2_atom_ne hq (r := 4) (M := 20) (by norm_num) (by norm_num)
  have ha5 := n77_aj2_atom_ne hq (r := 5) (M := 20) (by norm_num) (by norm_num)
  have ha6 := n77_aj2_atom_ne hq (r := 6) (M := 20) (by norm_num) (by norm_num)
  have ha7 := n77_aj2_atom_ne hq (r := 7) (M := 20) (by norm_num) (by norm_num)
  have ha8 := n77_aj2_atom_ne hq (r := 8) (M := 20) (by norm_num) (by norm_num)
  have ha9 := n77_aj2_atom_ne hq (r := 9) (M := 20) (by norm_num) (by norm_num)
  have ha10 := n77_aj2_atom_ne hq (r := 10) (M := 20) (by norm_num) (by norm_num)
  have ha11 := n77_aj2_atom_ne hq (r := 11) (M := 20) (by norm_num) (by norm_num)
  have ha12 := n77_aj2_atom_ne hq (r := 12) (M := 20) (by norm_num) (by norm_num)
  have ha13 := n77_aj2_atom_ne hq (r := 13) (M := 20) (by norm_num) (by norm_num)
  have ha14 := n77_aj2_atom_ne hq (r := 14) (M := 20) (by norm_num) (by norm_num)
  have ha15 := n77_aj2_atom_ne hq (r := 15) (M := 20) (by norm_num) (by norm_num)
  have ha16 := n77_aj2_atom_ne hq (r := 16) (M := 20) (by norm_num) (by norm_num)
  have ha17 := n77_aj2_atom_ne hq (r := 17) (M := 20) (by norm_num) (by norm_num)
  have ha18 := n77_aj2_atom_ne hq (r := 18) (M := 20) (by norm_num) (by norm_num)
  have ha19 := n77_aj2_atom_ne hq (r := 19) (M := 20) (by norm_num) (by norm_num)
  have ha20 := n77_aj2_atom_ne hq (r := 20) (M := 20) (by norm_num) (by norm_num)
  generalize (q ^ 1; q ^ 20)_∞ = a1 at h ha1 ⊢
  generalize (q ^ 2; q ^ 20)_∞ = a2 at h ha2 ⊢
  generalize (q ^ 3; q ^ 20)_∞ = a3 at h ha3 ⊢
  generalize (q ^ 4; q ^ 20)_∞ = a4 at h ha4 ⊢
  generalize (q ^ 5; q ^ 20)_∞ = a5 at h ha5 ⊢
  generalize (q ^ 6; q ^ 20)_∞ = a6 at h ha6 ⊢
  generalize (q ^ 7; q ^ 20)_∞ = a7 at h ha7 ⊢
  generalize (q ^ 8; q ^ 20)_∞ = a8 at h ha8 ⊢
  generalize (q ^ 9; q ^ 20)_∞ = a9 at h ha9 ⊢
  generalize (q ^ 10; q ^ 20)_∞ = a10 at h ha10 ⊢
  generalize (q ^ 11; q ^ 20)_∞ = a11 at h ha11 ⊢
  generalize (q ^ 12; q ^ 20)_∞ = a12 at h ha12 ⊢
  generalize (q ^ 13; q ^ 20)_∞ = a13 at h ha13 ⊢
  generalize (q ^ 14; q ^ 20)_∞ = a14 at h ha14 ⊢
  generalize (q ^ 15; q ^ 20)_∞ = a15 at h ha15 ⊢
  generalize (q ^ 16; q ^ 20)_∞ = a16 at h ha16 ⊢
  generalize (q ^ 17; q ^ 20)_∞ = a17 at h ha17 ⊢
  generalize (q ^ 18; q ^ 20)_∞ = a18 at h ha18 ⊢
  generalize (q ^ 19; q ^ 20)_∞ = a19 at h ha19 ⊢
  generalize (q ^ 20; q ^ 20)_∞ = a20 at h ha20 ⊢
  linear_combination (norm := skip)
      (-1 : ℂ) * (a1 * a9 * a11 * a19) / (q ^ 1 * a2 * a3 * a4 ^ 2 * a6 * a7 * a10 ^ 3 * a13 * a14
          * a16 ^ 2 * a17 * a18 * a20 ^ 3) * h
  field_simp
  ring

theorem n77_aj2_T5r (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_aj1_X1 (-q) - n77_aj1_TH q = 2 * q * n77_aj1_Y2 (q ^ 2) := by
  have h := n77_aj2_rel hq0 hq (N := 10) (by norm_num) (sx := 1) (s₀ := -1)
    (s₁ := -1) (s₂ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 0 1 4
    (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
    (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
    (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.reduceAdd, Int.reduceSub,
      Int.reduceAdd,
    Int.reduceNeg, mul_neg, neg_mul, one_mul, mul_one, neg_neg] at h
  rw [n77_aj2_J_neg hq0 hq (N := 10) (by norm_num) (s := -1) (by norm_num) (m := -4) 4
      (by norm_num)] at h
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at h
  rw [n77_aj2_J_m1 hq (N := 10) (by norm_num) (m := 0) rfl] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 1) 1 9 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 2) 2 8 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 3) 3 7 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 4) 4 6 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 5) 5 5 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 6) 6 4 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 1) 1 9 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 2) 2 8 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 4) 4 6 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 5) 5 5 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 1) (by norm_num) 20 2 11 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 2) (by norm_num) 20 4 12 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 3) (by norm_num) 20 6 13 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 4) (by norm_num) 20 8 14 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 5) (by norm_num) 20 10 15 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 6) (by norm_num) 20 12 16 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 7) (by norm_num) 20 14 17 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 8) (by norm_num) 20 16 18 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 9) (by norm_num) 20 18 19 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 10) (by norm_num) 20 20 20 rfl rfl rfl]
    at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 1 11 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 2 12 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 4 14 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 5 15 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 6 16 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 8 18 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 9 19 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 10 20 rfl rfl] at h
  simp only [n77_aj1_X1, n77_aj1_TH, n77_aj1_Y2]
  simp only [show (-q) ^ 10 = q ^ 10 by ring, show (-q) ^ 5 = -q ^ 5 by ring,
    show (-q) ^ 1 = -q ^ 1 by ring, show (-q) ^ 9 = -q ^ 9 by ring, show (-q) ^ 4 = q ^ 4 by ring,
    show (-q) ^ 6 = q ^ 6 by ring, show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 3 = -q ^ 3 by ring,
    show (-q) ^ 7 = -q ^ 7 by ring, show (-q) ^ 8 = q ^ 8 by ring]
  simp only [← pow_mul, Nat.reduceMul]
  rw [n77_aj2_negq hq, n77_aj2_dis hq (m := 2) (by norm_num) 2 10 20 (by norm_num) rfl,
    show (q; q)_∞ = (q ^ 1; q ^ 1)_∞ by rw [pow_one],
    n77_aj2_dis hq (m := 1) (by norm_num) 1 20 20 (by norm_num) rfl]
  rw [n77_aj2_dis hq (m := 5) (by norm_num) 2 4 20 (by norm_num) rfl]
  rw [n77_aj2_dis hq (m := 5) (by norm_num) 3 4 20 (by norm_num) rfl]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul, Nat.reduceAdd]
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 3) (by norm_num) 20 6 13 rfl rfl rfl]
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 5) (by norm_num) 20 10 15 rfl rfl rfl]
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 7) (by norm_num) 20 14 17 rfl rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 2 12 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 8 18 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 10 20 rfl rfl]
  have ha1 := n77_aj2_atom_ne hq (r := 1) (M := 20) (by norm_num) (by norm_num)
  have ha2 := n77_aj2_atom_ne hq (r := 2) (M := 20) (by norm_num) (by norm_num)
  have ha3 := n77_aj2_atom_ne hq (r := 3) (M := 20) (by norm_num) (by norm_num)
  have ha4 := n77_aj2_atom_ne hq (r := 4) (M := 20) (by norm_num) (by norm_num)
  have ha5 := n77_aj2_atom_ne hq (r := 5) (M := 20) (by norm_num) (by norm_num)
  have ha6 := n77_aj2_atom_ne hq (r := 6) (M := 20) (by norm_num) (by norm_num)
  have ha7 := n77_aj2_atom_ne hq (r := 7) (M := 20) (by norm_num) (by norm_num)
  have ha8 := n77_aj2_atom_ne hq (r := 8) (M := 20) (by norm_num) (by norm_num)
  have ha9 := n77_aj2_atom_ne hq (r := 9) (M := 20) (by norm_num) (by norm_num)
  have ha10 := n77_aj2_atom_ne hq (r := 10) (M := 20) (by norm_num) (by norm_num)
  have ha11 := n77_aj2_atom_ne hq (r := 11) (M := 20) (by norm_num) (by norm_num)
  have ha12 := n77_aj2_atom_ne hq (r := 12) (M := 20) (by norm_num) (by norm_num)
  have ha13 := n77_aj2_atom_ne hq (r := 13) (M := 20) (by norm_num) (by norm_num)
  have ha14 := n77_aj2_atom_ne hq (r := 14) (M := 20) (by norm_num) (by norm_num)
  have ha15 := n77_aj2_atom_ne hq (r := 15) (M := 20) (by norm_num) (by norm_num)
  have ha16 := n77_aj2_atom_ne hq (r := 16) (M := 20) (by norm_num) (by norm_num)
  have ha17 := n77_aj2_atom_ne hq (r := 17) (M := 20) (by norm_num) (by norm_num)
  have ha18 := n77_aj2_atom_ne hq (r := 18) (M := 20) (by norm_num) (by norm_num)
  have ha19 := n77_aj2_atom_ne hq (r := 19) (M := 20) (by norm_num) (by norm_num)
  have ha20 := n77_aj2_atom_ne hq (r := 20) (M := 20) (by norm_num) (by norm_num)
  generalize (q ^ 1; q ^ 20)_∞ = a1 at h ha1 ⊢
  generalize (q ^ 2; q ^ 20)_∞ = a2 at h ha2 ⊢
  generalize (q ^ 3; q ^ 20)_∞ = a3 at h ha3 ⊢
  generalize (q ^ 4; q ^ 20)_∞ = a4 at h ha4 ⊢
  generalize (q ^ 5; q ^ 20)_∞ = a5 at h ha5 ⊢
  generalize (q ^ 6; q ^ 20)_∞ = a6 at h ha6 ⊢
  generalize (q ^ 7; q ^ 20)_∞ = a7 at h ha7 ⊢
  generalize (q ^ 8; q ^ 20)_∞ = a8 at h ha8 ⊢
  generalize (q ^ 9; q ^ 20)_∞ = a9 at h ha9 ⊢
  generalize (q ^ 10; q ^ 20)_∞ = a10 at h ha10 ⊢
  generalize (q ^ 11; q ^ 20)_∞ = a11 at h ha11 ⊢
  generalize (q ^ 12; q ^ 20)_∞ = a12 at h ha12 ⊢
  generalize (q ^ 13; q ^ 20)_∞ = a13 at h ha13 ⊢
  generalize (q ^ 14; q ^ 20)_∞ = a14 at h ha14 ⊢
  generalize (q ^ 15; q ^ 20)_∞ = a15 at h ha15 ⊢
  generalize (q ^ 16; q ^ 20)_∞ = a16 at h ha16 ⊢
  generalize (q ^ 17; q ^ 20)_∞ = a17 at h ha17 ⊢
  generalize (q ^ 18; q ^ 20)_∞ = a18 at h ha18 ⊢
  generalize (q ^ 19; q ^ 20)_∞ = a19 at h ha19 ⊢
  generalize (q ^ 20; q ^ 20)_∞ = a20 at h ha20 ⊢
  linear_combination (norm := skip)
      (1 : ℂ) * (a1 * a3 * a7 * a9 * a11 * a13 * a17 * a19) / (a2 * a8 * a10 ^ 3 * a12 * a18 * a20
          ^ 3) * h
  field_simp
  ring

theorem n77_aj2_T6 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_aj1_X1 (-q) + q * n77_aj1_Y4 (q ^ 2) = n77_aj1_Y6 q := by
  have h := n77_aj2_rel hq0 hq (N := 10) (by norm_num) (sx := -1) (s₀ := -1)
    (s₁ := 1) (s₂ := -1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 1 2 4
    (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
    (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
    (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.reduceAdd, Int.reduceSub,
      Int.reduceAdd,
    Int.reduceNeg, mul_neg, neg_mul, one_mul, mul_one, neg_neg] at h
  rw [n77_aj2_J_neg hq0 hq (N := 10) (by norm_num) (s := 1) (by norm_num) (m := -3) 3
      (by norm_num)] at h
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 1) 1 9 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 2) 2 8 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 4) 4 6 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_negs hq0 (N := 10) (m := 5) 5 5 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 1) 1 9 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 2) 2 8 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 3) 3 7 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 4) 4 6 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_J_pos hq0 (N := 10) (m := 6) 6 4 (by norm_num) (by norm_num)] at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 1) (by norm_num) 20 2 11 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 2) (by norm_num) 20 4 12 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 4) (by norm_num) 20 8 14 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 5) (by norm_num) 20 10 15 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 6) (by norm_num) 20 12 16 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 8) (by norm_num) 20 16 18 rfl rfl rfl]
    at h
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 9) (by norm_num) 20 18 19 rfl rfl rfl]
    at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 1 11 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 2 12 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 3 13 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 4 14 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 6 16 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 7 17 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 8 18 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 9 19 rfl rfl] at h
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 10 20 rfl rfl] at h
  simp only [n77_aj1_X1, n77_aj1_Y4, n77_aj1_Y6]
  simp only [show (-q) ^ 10 = q ^ 10 by ring, show (-q) ^ 5 = -q ^ 5 by ring,
    show (-q) ^ 1 = -q ^ 1 by ring, show (-q) ^ 9 = -q ^ 9 by ring, show (-q) ^ 4 = q ^ 4 by ring,
    show (-q) ^ 6 = q ^ 6 by ring, show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 3 = -q ^ 3 by ring,
    show (-q) ^ 7 = -q ^ 7 by ring, show (-q) ^ 8 = q ^ 8 by ring]
  simp only [← pow_mul, Nat.reduceMul]
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 3) (by norm_num) 20 6 13 rfl rfl rfl]
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 5) (by norm_num) 20 10 15 rfl rfl rfl]
  rw [n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 7) (by norm_num) 20 14 17 rfl rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 1 11 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 2 12 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 3 13 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 4 14 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 6 16 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 7 17 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 8 18 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 9 19 rfl rfl]
  rw [n77_aj2_split hq (N := 10) (by norm_num) 20 10 20 rfl rfl]
  have ha1 := n77_aj2_atom_ne hq (r := 1) (M := 20) (by norm_num) (by norm_num)
  have ha2 := n77_aj2_atom_ne hq (r := 2) (M := 20) (by norm_num) (by norm_num)
  have ha3 := n77_aj2_atom_ne hq (r := 3) (M := 20) (by norm_num) (by norm_num)
  have ha4 := n77_aj2_atom_ne hq (r := 4) (M := 20) (by norm_num) (by norm_num)
  have ha5 := n77_aj2_atom_ne hq (r := 5) (M := 20) (by norm_num) (by norm_num)
  have ha6 := n77_aj2_atom_ne hq (r := 6) (M := 20) (by norm_num) (by norm_num)
  have ha7 := n77_aj2_atom_ne hq (r := 7) (M := 20) (by norm_num) (by norm_num)
  have ha8 := n77_aj2_atom_ne hq (r := 8) (M := 20) (by norm_num) (by norm_num)
  have ha9 := n77_aj2_atom_ne hq (r := 9) (M := 20) (by norm_num) (by norm_num)
  have ha10 := n77_aj2_atom_ne hq (r := 10) (M := 20) (by norm_num) (by norm_num)
  have ha11 := n77_aj2_atom_ne hq (r := 11) (M := 20) (by norm_num) (by norm_num)
  have ha12 := n77_aj2_atom_ne hq (r := 12) (M := 20) (by norm_num) (by norm_num)
  have ha13 := n77_aj2_atom_ne hq (r := 13) (M := 20) (by norm_num) (by norm_num)
  have ha14 := n77_aj2_atom_ne hq (r := 14) (M := 20) (by norm_num) (by norm_num)
  have ha15 := n77_aj2_atom_ne hq (r := 15) (M := 20) (by norm_num) (by norm_num)
  have ha16 := n77_aj2_atom_ne hq (r := 16) (M := 20) (by norm_num) (by norm_num)
  have ha17 := n77_aj2_atom_ne hq (r := 17) (M := 20) (by norm_num) (by norm_num)
  have ha18 := n77_aj2_atom_ne hq (r := 18) (M := 20) (by norm_num) (by norm_num)
  have ha19 := n77_aj2_atom_ne hq (r := 19) (M := 20) (by norm_num) (by norm_num)
  have ha20 := n77_aj2_atom_ne hq (r := 20) (M := 20) (by norm_num) (by norm_num)
  generalize (q ^ 1; q ^ 20)_∞ = a1 at h ha1 ⊢
  generalize (q ^ 2; q ^ 20)_∞ = a2 at h ha2 ⊢
  generalize (q ^ 3; q ^ 20)_∞ = a3 at h ha3 ⊢
  generalize (q ^ 4; q ^ 20)_∞ = a4 at h ha4 ⊢
  generalize (q ^ 5; q ^ 20)_∞ = a5 at h ha5 ⊢
  generalize (q ^ 6; q ^ 20)_∞ = a6 at h ha6 ⊢
  generalize (q ^ 7; q ^ 20)_∞ = a7 at h ha7 ⊢
  generalize (q ^ 8; q ^ 20)_∞ = a8 at h ha8 ⊢
  generalize (q ^ 9; q ^ 20)_∞ = a9 at h ha9 ⊢
  generalize (q ^ 10; q ^ 20)_∞ = a10 at h ha10 ⊢
  generalize (q ^ 11; q ^ 20)_∞ = a11 at h ha11 ⊢
  generalize (q ^ 12; q ^ 20)_∞ = a12 at h ha12 ⊢
  generalize (q ^ 13; q ^ 20)_∞ = a13 at h ha13 ⊢
  generalize (q ^ 14; q ^ 20)_∞ = a14 at h ha14 ⊢
  generalize (q ^ 15; q ^ 20)_∞ = a15 at h ha15 ⊢
  generalize (q ^ 16; q ^ 20)_∞ = a16 at h ha16 ⊢
  generalize (q ^ 17; q ^ 20)_∞ = a17 at h ha17 ⊢
  generalize (q ^ 18; q ^ 20)_∞ = a18 at h ha18 ⊢
  generalize (q ^ 19; q ^ 20)_∞ = a19 at h ha19 ⊢
  generalize (q ^ 20; q ^ 20)_∞ = a20 at h ha20 ⊢
  linear_combination (norm := skip)
      (1 : ℂ) / (q ^ 1 * a2 * a4 * a6 * a8 * a10 ^ 3 * a12 * a14 * a16 * a18 * a20 ^ 3) * h
  field_simp
  ring

/-- **The eight theta identities** `T₁, …, T₈` of `n77_aj1_Theta` at every `0 < ‖q‖ < 1`, each
an instance of Weierstrass' three-term relation (nome `q¹⁰` for `T₁`–`T₆`, `q⁵` for `T₇`, `T₈`;
`T₃`, `T₅` through `T₁`, `T₂`). -/
theorem n77_aj2_Theta (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : n77_aj1_Theta q := by
  have t1 := n77_aj2_T1 hq0 hq
  have t2 := n77_aj2_T2 hq0 hq
  have t3 := n77_aj2_T3r hq0 hq
  have t5 := n77_aj2_T5r hq0 hq
  have e : n77_aj1_TH q - n77_aj1_X1 q = -(2 * q * n77_aj1_Y4 (q ^ 2)) :=
    mul_left_cancel₀ hq0 (by linear_combination 2 * t2)
  refine ⟨t1, t2, by linear_combination t3 - 2 * t1, n77_aj2_T4 hq0 hq,
    by linear_combination t5 + e, n77_aj2_T6 hq0 hq, n77_aj2_T7 hq0 hq, n77_aj2_T8 hq0 hq⟩

/-- Andrews–Garvan's reduction (`n77_aj1_AG_of`) without the theta hypotheses: the mock theta
conjectures and Watson's relations for `χ₀`, `χ₁` on the punctured disc give the ten identities
`n77_ac2_AG0`, `n77_ac2_AG1`, `n77_ac2_AG8` at every `0 < ‖Q‖ < 1`. -/
theorem n77_aj2_AG_of (hM : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → n77_aj1_MTC q)
    (hW : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → n77_aj1_WatsonChi q) {Q : ℂ} (hQ0 : Q ≠ 0)
    (hQ : ‖Q‖ < 1) : n77_ac2_AG0 Q ∧ n77_ac2_AG1 Q ∧ n77_ac2_AG8 Q :=
  n77_aj1_AG_of hM n77_aj2_Theta hW hQ0 hQ

/-- `n77_aj1_cor155_in_of` without the theta hypotheses (not tagged: the mock theta conjectures
and Watson's relations for `χ₀`, `χ₁` are still hypotheses). -/
theorem n77_aj2_cor155_in_of (hM : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → n77_aj1_MTC q)
    (hW : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → n77_aj1_WatsonChi q) {q : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) :
    n77_ac2_chi0S q = n77_ac1_chi0 q ∧ n77_ac2_chi1S q = n77_ac1_chi1 q ∧
      ∀ i : Fin 8, n77_ac2_starVec q i = n77_ac2_funVec q i :=
  n77_aj1_cor155_in_of hM n77_aj2_Theta hW hq0 hq

end MockTheta.N77
