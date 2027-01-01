module

public import MockTheta.N77AJ7Base
import Mathlib.Tactic

/-!
# Product identities for the last step of the mock theta conjectures

For `q ∈ ℂ`, `0 < |q| < 1`, `J(N, s, m) = j(s qᵐ; q^N)` (`n77_aj2_J`), `J_N = (q^N; q^N)_∞`:

* `n77_aja_i0`, `n77_aja_i1`: `2J₁₀²/J_{2,10} = J₅J̄_{0,10}J̄_{5,20}/(J_{2,20}J_{8,20})` and
  `2J₁₀²/J_{4,10} = J₅J̄_{0,10}J̄_{5,20}/(J_{6,20}J_{4,20})`;
* `n77_aja_ii0`, `n77_aja_ii1`: `J₅J̄_{0,10}J̄_{1,5}/(J_{2,20}J_{8,20}) = 2X₀` and
  `J₅J̄_{0,10}J̄_{2,5}/(J_{6,20}J_{4,20}) = 2X₁` (`X₀`, `X₁` the products of the mock theta
  conjectures).

Proofs by reduction to the atoms `(qʳ; q⁴⁰)_∞` (generator `tmp/t357/AJA/mkProd.py`, with
`tmp/t357/AJ7/tg.py`).
-/

@[expose] public section

open Complex Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Analytic QSeries.Identities

variable {q : ℂ}

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem n77_aja_i0 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    2 * (q ^ 10; q ^ 10)_∞ ^ 2 / n77_aj2_J q 10 1 2 = (q ^ 5; q ^ 5)_∞ * n77_aj2_J q 10 (-1) 0 *
        n77_aj2_J q 20 (-1) 5 / (n77_aj2_J q 20 1 2 * n77_aj2_J q 20 1 8) := by
  simp only [n77_aj2_J_m1 hq (N := 10) (by norm_num) (m := 0) rfl,
    n77_aj2_J_pos hq0 (N := 10) (m := 2) 2 8 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 20) (m := 5) 5 15 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 2) 2 18 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 8) 8 12 (by norm_num) (by norm_num)] at *
  simp only [n77_aj2_negsplit hq (N := 20) (by norm_num) (r := 5) (by norm_num) 40 10 25 rfl rfl
      rfl,
    n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 10) (by norm_num) 20 20 20 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 20) (by norm_num) (r := 15) (by norm_num) 40 30 35 rfl rfl rfl] at *
  simp only [n77_aj2_dis hq (m := 10) (by norm_num) 2 4 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 2 2 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 5) (by norm_num) 5 8 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 8 4 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 8 2 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 10 4 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 10 2 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 12 2 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 18 2 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 20 2 40 (by norm_num) rfl] at *
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul, Nat.reduceAdd]
      at *
  have ha2 := n77_aj2_atom_ne hq (r := 2) (M := 40) (by norm_num) (by norm_num)
  have ha5 := n77_aj2_atom_ne hq (r := 5) (M := 40) (by norm_num) (by norm_num)
  have ha8 := n77_aj2_atom_ne hq (r := 8) (M := 40) (by norm_num) (by norm_num)
  have ha10 := n77_aj2_atom_ne hq (r := 10) (M := 40) (by norm_num) (by norm_num)
  have ha12 := n77_aj2_atom_ne hq (r := 12) (M := 40) (by norm_num) (by norm_num)
  have ha15 := n77_aj2_atom_ne hq (r := 15) (M := 40) (by norm_num) (by norm_num)
  have ha18 := n77_aj2_atom_ne hq (r := 18) (M := 40) (by norm_num) (by norm_num)
  have ha20 := n77_aj2_atom_ne hq (r := 20) (M := 40) (by norm_num) (by norm_num)
  have ha22 := n77_aj2_atom_ne hq (r := 22) (M := 40) (by norm_num) (by norm_num)
  have ha25 := n77_aj2_atom_ne hq (r := 25) (M := 40) (by norm_num) (by norm_num)
  have ha28 := n77_aj2_atom_ne hq (r := 28) (M := 40) (by norm_num) (by norm_num)
  have ha30 := n77_aj2_atom_ne hq (r := 30) (M := 40) (by norm_num) (by norm_num)
  have ha32 := n77_aj2_atom_ne hq (r := 32) (M := 40) (by norm_num) (by norm_num)
  have ha35 := n77_aj2_atom_ne hq (r := 35) (M := 40) (by norm_num) (by norm_num)
  have ha38 := n77_aj2_atom_ne hq (r := 38) (M := 40) (by norm_num) (by norm_num)
  have ha40 := n77_aj2_atom_ne hq (r := 40) (M := 40) (by norm_num) (by norm_num)
  generalize (q ^ 2; q ^ 40)_∞ = a2 at  ha2 ⊢
  generalize (q ^ 5; q ^ 40)_∞ = a5 at  ha5 ⊢
  generalize (q ^ 8; q ^ 40)_∞ = a8 at  ha8 ⊢
  generalize (q ^ 10; q ^ 40)_∞ = a10 at  ha10 ⊢
  generalize (q ^ 12; q ^ 40)_∞ = a12 at  ha12 ⊢
  generalize (q ^ 15; q ^ 40)_∞ = a15 at  ha15 ⊢
  generalize (q ^ 18; q ^ 40)_∞ = a18 at  ha18 ⊢
  generalize (q ^ 20; q ^ 40)_∞ = a20 at  ha20 ⊢
  generalize (q ^ 22; q ^ 40)_∞ = a22 at  ha22 ⊢
  generalize (q ^ 25; q ^ 40)_∞ = a25 at  ha25 ⊢
  generalize (q ^ 28; q ^ 40)_∞ = a28 at  ha28 ⊢
  generalize (q ^ 30; q ^ 40)_∞ = a30 at  ha30 ⊢
  generalize (q ^ 32; q ^ 40)_∞ = a32 at  ha32 ⊢
  generalize (q ^ 35; q ^ 40)_∞ = a35 at  ha35 ⊢
  generalize (q ^ 38; q ^ 40)_∞ = a38 at  ha38 ⊢
  generalize (q ^ 40; q ^ 40)_∞ = a40 at  ha40 ⊢
  field_simp

theorem n77_aja_ii0 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (q ^ 5; q ^ 5)_∞ * n77_aj2_J q 10 (-1) 0 * n77_aj2_J q 5 (-1) 1 / (n77_aj2_J q 20 1 2 *
        n77_aj2_J q 20 1 8) = 2 * (q ^ 5; q ^ 10)_∞ ^ 2 * (q ^ 10; q ^ 10)_∞ / ((q ^ 1; q ^ 10)_∞ *
        (q ^ 4; q ^ 10)_∞ * (q ^ 6; q ^ 10)_∞ * (q ^ 9; q ^ 10)_∞) := by
  simp only [n77_aj2_J_negs hq0 (N := 5) (m := 1) 1 4 (by norm_num) (by norm_num),
    n77_aj2_J_m1 hq (N := 10) (by norm_num) (m := 0) rfl,
    n77_aj2_J_pos hq0 (N := 20) (m := 2) 2 18 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 8) 8 12 (by norm_num) (by norm_num)] at *
  simp only [n77_aj2_negsplit hq (N := 5) (by norm_num) (r := 1) (by norm_num) 10 2 6 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 5) (by norm_num) (r := 4) (by norm_num) 10 8 9 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 10) (by norm_num) 20 20 20 rfl rfl rfl] at *
  simp only [n77_aj2_dis hq (m := 10) (by norm_num) 1 4 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 2 4 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 2 2 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 4 4 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 5) (by norm_num) 5 8 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 5 4 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 6 4 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 8 4 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 8 2 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 9 4 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 10 4 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 10 2 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 12 2 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 18 2 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 20 2 40 (by norm_num) rfl] at *
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul, Nat.reduceAdd]
      at *
  have ha1 := n77_aj2_atom_ne hq (r := 1) (M := 40) (by norm_num) (by norm_num)
  have ha2 := n77_aj2_atom_ne hq (r := 2) (M := 40) (by norm_num) (by norm_num)
  have ha4 := n77_aj2_atom_ne hq (r := 4) (M := 40) (by norm_num) (by norm_num)
  have ha5 := n77_aj2_atom_ne hq (r := 5) (M := 40) (by norm_num) (by norm_num)
  have ha6 := n77_aj2_atom_ne hq (r := 6) (M := 40) (by norm_num) (by norm_num)
  have ha8 := n77_aj2_atom_ne hq (r := 8) (M := 40) (by norm_num) (by norm_num)
  have ha9 := n77_aj2_atom_ne hq (r := 9) (M := 40) (by norm_num) (by norm_num)
  have ha10 := n77_aj2_atom_ne hq (r := 10) (M := 40) (by norm_num) (by norm_num)
  have ha11 := n77_aj2_atom_ne hq (r := 11) (M := 40) (by norm_num) (by norm_num)
  have ha12 := n77_aj2_atom_ne hq (r := 12) (M := 40) (by norm_num) (by norm_num)
  have ha14 := n77_aj2_atom_ne hq (r := 14) (M := 40) (by norm_num) (by norm_num)
  have ha15 := n77_aj2_atom_ne hq (r := 15) (M := 40) (by norm_num) (by norm_num)
  have ha16 := n77_aj2_atom_ne hq (r := 16) (M := 40) (by norm_num) (by norm_num)
  have ha18 := n77_aj2_atom_ne hq (r := 18) (M := 40) (by norm_num) (by norm_num)
  have ha19 := n77_aj2_atom_ne hq (r := 19) (M := 40) (by norm_num) (by norm_num)
  have ha20 := n77_aj2_atom_ne hq (r := 20) (M := 40) (by norm_num) (by norm_num)
  have ha21 := n77_aj2_atom_ne hq (r := 21) (M := 40) (by norm_num) (by norm_num)
  have ha22 := n77_aj2_atom_ne hq (r := 22) (M := 40) (by norm_num) (by norm_num)
  have ha24 := n77_aj2_atom_ne hq (r := 24) (M := 40) (by norm_num) (by norm_num)
  have ha25 := n77_aj2_atom_ne hq (r := 25) (M := 40) (by norm_num) (by norm_num)
  have ha26 := n77_aj2_atom_ne hq (r := 26) (M := 40) (by norm_num) (by norm_num)
  have ha28 := n77_aj2_atom_ne hq (r := 28) (M := 40) (by norm_num) (by norm_num)
  have ha29 := n77_aj2_atom_ne hq (r := 29) (M := 40) (by norm_num) (by norm_num)
  have ha30 := n77_aj2_atom_ne hq (r := 30) (M := 40) (by norm_num) (by norm_num)
  have ha31 := n77_aj2_atom_ne hq (r := 31) (M := 40) (by norm_num) (by norm_num)
  have ha32 := n77_aj2_atom_ne hq (r := 32) (M := 40) (by norm_num) (by norm_num)
  have ha34 := n77_aj2_atom_ne hq (r := 34) (M := 40) (by norm_num) (by norm_num)
  have ha35 := n77_aj2_atom_ne hq (r := 35) (M := 40) (by norm_num) (by norm_num)
  have ha36 := n77_aj2_atom_ne hq (r := 36) (M := 40) (by norm_num) (by norm_num)
  have ha38 := n77_aj2_atom_ne hq (r := 38) (M := 40) (by norm_num) (by norm_num)
  have ha39 := n77_aj2_atom_ne hq (r := 39) (M := 40) (by norm_num) (by norm_num)
  have ha40 := n77_aj2_atom_ne hq (r := 40) (M := 40) (by norm_num) (by norm_num)
  generalize (q ^ 1; q ^ 40)_∞ = a1 at  ha1 ⊢
  generalize (q ^ 2; q ^ 40)_∞ = a2 at  ha2 ⊢
  generalize (q ^ 4; q ^ 40)_∞ = a4 at  ha4 ⊢
  generalize (q ^ 5; q ^ 40)_∞ = a5 at  ha5 ⊢
  generalize (q ^ 6; q ^ 40)_∞ = a6 at  ha6 ⊢
  generalize (q ^ 8; q ^ 40)_∞ = a8 at  ha8 ⊢
  generalize (q ^ 9; q ^ 40)_∞ = a9 at  ha9 ⊢
  generalize (q ^ 10; q ^ 40)_∞ = a10 at  ha10 ⊢
  generalize (q ^ 11; q ^ 40)_∞ = a11 at  ha11 ⊢
  generalize (q ^ 12; q ^ 40)_∞ = a12 at  ha12 ⊢
  generalize (q ^ 14; q ^ 40)_∞ = a14 at  ha14 ⊢
  generalize (q ^ 15; q ^ 40)_∞ = a15 at  ha15 ⊢
  generalize (q ^ 16; q ^ 40)_∞ = a16 at  ha16 ⊢
  generalize (q ^ 18; q ^ 40)_∞ = a18 at  ha18 ⊢
  generalize (q ^ 19; q ^ 40)_∞ = a19 at  ha19 ⊢
  generalize (q ^ 20; q ^ 40)_∞ = a20 at  ha20 ⊢
  generalize (q ^ 21; q ^ 40)_∞ = a21 at  ha21 ⊢
  generalize (q ^ 22; q ^ 40)_∞ = a22 at  ha22 ⊢
  generalize (q ^ 24; q ^ 40)_∞ = a24 at  ha24 ⊢
  generalize (q ^ 25; q ^ 40)_∞ = a25 at  ha25 ⊢
  generalize (q ^ 26; q ^ 40)_∞ = a26 at  ha26 ⊢
  generalize (q ^ 28; q ^ 40)_∞ = a28 at  ha28 ⊢
  generalize (q ^ 29; q ^ 40)_∞ = a29 at  ha29 ⊢
  generalize (q ^ 30; q ^ 40)_∞ = a30 at  ha30 ⊢
  generalize (q ^ 31; q ^ 40)_∞ = a31 at  ha31 ⊢
  generalize (q ^ 32; q ^ 40)_∞ = a32 at  ha32 ⊢
  generalize (q ^ 34; q ^ 40)_∞ = a34 at  ha34 ⊢
  generalize (q ^ 35; q ^ 40)_∞ = a35 at  ha35 ⊢
  generalize (q ^ 36; q ^ 40)_∞ = a36 at  ha36 ⊢
  generalize (q ^ 38; q ^ 40)_∞ = a38 at  ha38 ⊢
  generalize (q ^ 39; q ^ 40)_∞ = a39 at  ha39 ⊢
  generalize (q ^ 40; q ^ 40)_∞ = a40 at  ha40 ⊢
  field_simp

theorem n77_aja_i1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    2 * (q ^ 10; q ^ 10)_∞ ^ 2 / n77_aj2_J q 10 1 4 = (q ^ 5; q ^ 5)_∞ * n77_aj2_J q 10 (-1) 0 *
        n77_aj2_J q 20 (-1) 5 / (n77_aj2_J q 20 1 6 * n77_aj2_J q 20 1 4) := by
  simp only [n77_aj2_J_m1 hq (N := 10) (by norm_num) (m := 0) rfl,
    n77_aj2_J_pos hq0 (N := 10) (m := 4) 4 6 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 20) (m := 5) 5 15 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 4) 4 16 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 6) 6 14 (by norm_num) (by norm_num)] at *
  simp only [n77_aj2_negsplit hq (N := 20) (by norm_num) (r := 5) (by norm_num) 40 10 25 rfl rfl
      rfl,
    n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 10) (by norm_num) 20 20 20 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 20) (by norm_num) (r := 15) (by norm_num) 40 30 35 rfl rfl rfl] at *
  simp only [n77_aj2_dis hq (m := 10) (by norm_num) 4 4 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 4 2 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 5) (by norm_num) 5 8 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 6 4 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 6 2 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 10 4 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 10 2 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 14 2 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 16 2 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 20 2 40 (by norm_num) rfl] at *
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul, Nat.reduceAdd]
      at *
  have ha4 := n77_aj2_atom_ne hq (r := 4) (M := 40) (by norm_num) (by norm_num)
  have ha5 := n77_aj2_atom_ne hq (r := 5) (M := 40) (by norm_num) (by norm_num)
  have ha6 := n77_aj2_atom_ne hq (r := 6) (M := 40) (by norm_num) (by norm_num)
  have ha10 := n77_aj2_atom_ne hq (r := 10) (M := 40) (by norm_num) (by norm_num)
  have ha14 := n77_aj2_atom_ne hq (r := 14) (M := 40) (by norm_num) (by norm_num)
  have ha15 := n77_aj2_atom_ne hq (r := 15) (M := 40) (by norm_num) (by norm_num)
  have ha16 := n77_aj2_atom_ne hq (r := 16) (M := 40) (by norm_num) (by norm_num)
  have ha20 := n77_aj2_atom_ne hq (r := 20) (M := 40) (by norm_num) (by norm_num)
  have ha24 := n77_aj2_atom_ne hq (r := 24) (M := 40) (by norm_num) (by norm_num)
  have ha25 := n77_aj2_atom_ne hq (r := 25) (M := 40) (by norm_num) (by norm_num)
  have ha26 := n77_aj2_atom_ne hq (r := 26) (M := 40) (by norm_num) (by norm_num)
  have ha30 := n77_aj2_atom_ne hq (r := 30) (M := 40) (by norm_num) (by norm_num)
  have ha34 := n77_aj2_atom_ne hq (r := 34) (M := 40) (by norm_num) (by norm_num)
  have ha35 := n77_aj2_atom_ne hq (r := 35) (M := 40) (by norm_num) (by norm_num)
  have ha36 := n77_aj2_atom_ne hq (r := 36) (M := 40) (by norm_num) (by norm_num)
  have ha40 := n77_aj2_atom_ne hq (r := 40) (M := 40) (by norm_num) (by norm_num)
  generalize (q ^ 4; q ^ 40)_∞ = a4 at  ha4 ⊢
  generalize (q ^ 5; q ^ 40)_∞ = a5 at  ha5 ⊢
  generalize (q ^ 6; q ^ 40)_∞ = a6 at  ha6 ⊢
  generalize (q ^ 10; q ^ 40)_∞ = a10 at  ha10 ⊢
  generalize (q ^ 14; q ^ 40)_∞ = a14 at  ha14 ⊢
  generalize (q ^ 15; q ^ 40)_∞ = a15 at  ha15 ⊢
  generalize (q ^ 16; q ^ 40)_∞ = a16 at  ha16 ⊢
  generalize (q ^ 20; q ^ 40)_∞ = a20 at  ha20 ⊢
  generalize (q ^ 24; q ^ 40)_∞ = a24 at  ha24 ⊢
  generalize (q ^ 25; q ^ 40)_∞ = a25 at  ha25 ⊢
  generalize (q ^ 26; q ^ 40)_∞ = a26 at  ha26 ⊢
  generalize (q ^ 30; q ^ 40)_∞ = a30 at  ha30 ⊢
  generalize (q ^ 34; q ^ 40)_∞ = a34 at  ha34 ⊢
  generalize (q ^ 35; q ^ 40)_∞ = a35 at  ha35 ⊢
  generalize (q ^ 36; q ^ 40)_∞ = a36 at  ha36 ⊢
  generalize (q ^ 40; q ^ 40)_∞ = a40 at  ha40 ⊢
  field_simp

theorem n77_aja_ii1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (q ^ 5; q ^ 5)_∞ * n77_aj2_J q 10 (-1) 0 * n77_aj2_J q 5 (-1) 2 / (n77_aj2_J q 20 1 6 *
        n77_aj2_J q 20 1 4) = 2 * (q ^ 5; q ^ 10)_∞ ^ 2 * (q ^ 10; q ^ 10)_∞ / ((q ^ 2; q ^ 10)_∞ *
        (q ^ 3; q ^ 10)_∞ * (q ^ 7; q ^ 10)_∞ * (q ^ 8; q ^ 10)_∞) := by
  simp only [n77_aj2_J_negs hq0 (N := 5) (m := 2) 2 3 (by norm_num) (by norm_num),
    n77_aj2_J_m1 hq (N := 10) (by norm_num) (m := 0) rfl,
    n77_aj2_J_pos hq0 (N := 20) (m := 4) 4 16 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 6) 6 14 (by norm_num) (by norm_num)] at *
  simp only [n77_aj2_negsplit hq (N := 5) (by norm_num) (r := 2) (by norm_num) 10 4 7 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 5) (by norm_num) (r := 3) (by norm_num) 10 6 8 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 10) (by norm_num) 20 20 20 rfl rfl rfl] at *
  simp only [n77_aj2_dis hq (m := 10) (by norm_num) 2 4 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 3 4 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 4 4 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 4 2 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 5) (by norm_num) 5 8 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 5 4 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 6 4 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 6 2 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 7 4 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 8 4 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 10 4 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 10 2 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 14 2 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 16 2 40 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 20 2 40 (by norm_num) rfl] at *
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul, Nat.reduceAdd]
      at *
  have ha2 := n77_aj2_atom_ne hq (r := 2) (M := 40) (by norm_num) (by norm_num)
  have ha3 := n77_aj2_atom_ne hq (r := 3) (M := 40) (by norm_num) (by norm_num)
  have ha4 := n77_aj2_atom_ne hq (r := 4) (M := 40) (by norm_num) (by norm_num)
  have ha5 := n77_aj2_atom_ne hq (r := 5) (M := 40) (by norm_num) (by norm_num)
  have ha6 := n77_aj2_atom_ne hq (r := 6) (M := 40) (by norm_num) (by norm_num)
  have ha7 := n77_aj2_atom_ne hq (r := 7) (M := 40) (by norm_num) (by norm_num)
  have ha8 := n77_aj2_atom_ne hq (r := 8) (M := 40) (by norm_num) (by norm_num)
  have ha10 := n77_aj2_atom_ne hq (r := 10) (M := 40) (by norm_num) (by norm_num)
  have ha12 := n77_aj2_atom_ne hq (r := 12) (M := 40) (by norm_num) (by norm_num)
  have ha13 := n77_aj2_atom_ne hq (r := 13) (M := 40) (by norm_num) (by norm_num)
  have ha14 := n77_aj2_atom_ne hq (r := 14) (M := 40) (by norm_num) (by norm_num)
  have ha15 := n77_aj2_atom_ne hq (r := 15) (M := 40) (by norm_num) (by norm_num)
  have ha16 := n77_aj2_atom_ne hq (r := 16) (M := 40) (by norm_num) (by norm_num)
  have ha17 := n77_aj2_atom_ne hq (r := 17) (M := 40) (by norm_num) (by norm_num)
  have ha18 := n77_aj2_atom_ne hq (r := 18) (M := 40) (by norm_num) (by norm_num)
  have ha20 := n77_aj2_atom_ne hq (r := 20) (M := 40) (by norm_num) (by norm_num)
  have ha22 := n77_aj2_atom_ne hq (r := 22) (M := 40) (by norm_num) (by norm_num)
  have ha23 := n77_aj2_atom_ne hq (r := 23) (M := 40) (by norm_num) (by norm_num)
  have ha24 := n77_aj2_atom_ne hq (r := 24) (M := 40) (by norm_num) (by norm_num)
  have ha25 := n77_aj2_atom_ne hq (r := 25) (M := 40) (by norm_num) (by norm_num)
  have ha26 := n77_aj2_atom_ne hq (r := 26) (M := 40) (by norm_num) (by norm_num)
  have ha27 := n77_aj2_atom_ne hq (r := 27) (M := 40) (by norm_num) (by norm_num)
  have ha28 := n77_aj2_atom_ne hq (r := 28) (M := 40) (by norm_num) (by norm_num)
  have ha30 := n77_aj2_atom_ne hq (r := 30) (M := 40) (by norm_num) (by norm_num)
  have ha32 := n77_aj2_atom_ne hq (r := 32) (M := 40) (by norm_num) (by norm_num)
  have ha33 := n77_aj2_atom_ne hq (r := 33) (M := 40) (by norm_num) (by norm_num)
  have ha34 := n77_aj2_atom_ne hq (r := 34) (M := 40) (by norm_num) (by norm_num)
  have ha35 := n77_aj2_atom_ne hq (r := 35) (M := 40) (by norm_num) (by norm_num)
  have ha36 := n77_aj2_atom_ne hq (r := 36) (M := 40) (by norm_num) (by norm_num)
  have ha37 := n77_aj2_atom_ne hq (r := 37) (M := 40) (by norm_num) (by norm_num)
  have ha38 := n77_aj2_atom_ne hq (r := 38) (M := 40) (by norm_num) (by norm_num)
  have ha40 := n77_aj2_atom_ne hq (r := 40) (M := 40) (by norm_num) (by norm_num)
  generalize (q ^ 2; q ^ 40)_∞ = a2 at  ha2 ⊢
  generalize (q ^ 3; q ^ 40)_∞ = a3 at  ha3 ⊢
  generalize (q ^ 4; q ^ 40)_∞ = a4 at  ha4 ⊢
  generalize (q ^ 5; q ^ 40)_∞ = a5 at  ha5 ⊢
  generalize (q ^ 6; q ^ 40)_∞ = a6 at  ha6 ⊢
  generalize (q ^ 7; q ^ 40)_∞ = a7 at  ha7 ⊢
  generalize (q ^ 8; q ^ 40)_∞ = a8 at  ha8 ⊢
  generalize (q ^ 10; q ^ 40)_∞ = a10 at  ha10 ⊢
  generalize (q ^ 12; q ^ 40)_∞ = a12 at  ha12 ⊢
  generalize (q ^ 13; q ^ 40)_∞ = a13 at  ha13 ⊢
  generalize (q ^ 14; q ^ 40)_∞ = a14 at  ha14 ⊢
  generalize (q ^ 15; q ^ 40)_∞ = a15 at  ha15 ⊢
  generalize (q ^ 16; q ^ 40)_∞ = a16 at  ha16 ⊢
  generalize (q ^ 17; q ^ 40)_∞ = a17 at  ha17 ⊢
  generalize (q ^ 18; q ^ 40)_∞ = a18 at  ha18 ⊢
  generalize (q ^ 20; q ^ 40)_∞ = a20 at  ha20 ⊢
  generalize (q ^ 22; q ^ 40)_∞ = a22 at  ha22 ⊢
  generalize (q ^ 23; q ^ 40)_∞ = a23 at  ha23 ⊢
  generalize (q ^ 24; q ^ 40)_∞ = a24 at  ha24 ⊢
  generalize (q ^ 25; q ^ 40)_∞ = a25 at  ha25 ⊢
  generalize (q ^ 26; q ^ 40)_∞ = a26 at  ha26 ⊢
  generalize (q ^ 27; q ^ 40)_∞ = a27 at  ha27 ⊢
  generalize (q ^ 28; q ^ 40)_∞ = a28 at  ha28 ⊢
  generalize (q ^ 30; q ^ 40)_∞ = a30 at  ha30 ⊢
  generalize (q ^ 32; q ^ 40)_∞ = a32 at  ha32 ⊢
  generalize (q ^ 33; q ^ 40)_∞ = a33 at  ha33 ⊢
  generalize (q ^ 34; q ^ 40)_∞ = a34 at  ha34 ⊢
  generalize (q ^ 35; q ^ 40)_∞ = a35 at  ha35 ⊢
  generalize (q ^ 36; q ^ 40)_∞ = a36 at  ha36 ⊢
  generalize (q ^ 37; q ^ 40)_∞ = a37 at  ha37 ⊢
  generalize (q ^ 38; q ^ 40)_∞ = a38 at  ha38 ⊢
  generalize (q ^ 40; q ^ 40)_∞ = a40 at  ha40 ⊢
  field_simp

end MockTheta.N77
