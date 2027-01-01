module

public import MockTheta.N77AJ7Base
import Mathlib.Tactic

/-!
# The theta identity (A) at the points of `f₀` and `f₁`

For `q ∈ ℂ`, `0 < |q| < 1`, `J(N, s, m) = j(s qᵐ; q^N)` (`n77_aj2_J`), `J_N = (q^N; q^N)_∞`:

* `n77_aj7_I0a`, `n77_aj7_I0b`, `n77_aj7_I1a`, `n77_aj7_I1b`: two-term identities of nome `q⁴⁰`
  (instances of Weierstrass' three-term relation);
* `n77_aj7_E0`, `n77_aj7_E1`: `J_{9,20}J_{2,40} − q⁻²J_{1,20}J_{18,40} = −q⁻²J₄₀J₁J₁₀/J_{4,10}` and
  `J_{7,20}J_{6,40} − q⁻¹J_{3,20}J_{14,40} = −q⁻¹J₄₀J₁J₁₀/J_{2,10}` (product formula
  `jTheta_mul_jTheta_sq`, `2`-dissection and the quintuple product identity);
* `n77_aj7_A0`, `n77_aj7_A1`: the four-term theta quotients of nome `q⁴⁰` arising from
  Hickerson–Mortenson's `θ_{3,4}` at `f₀`, `f₁` in product form.

Every proof writes the theta functions in the atoms `(qʳ; q^L)_∞` and closes with
`linear_combination` (multipliers from `tmp/t357/AJ7/tg.py`).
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


theorem n77_aj7_I0a (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_aj2_J q 40 (-1) 4 * n77_aj2_J q 40 (-1) 14 / q ^ 1 - n77_aj2_J q 40 (-1) 6 * n77_aj2_J q 40
        (-1) 16 / q ^ 2 = -n77_aj2_J q 20 1 1 * n77_aj2_J q 20 1 5 / q ^ 2 := by
  have h0 := n77_aj2_rel hq0 hq (N := 40) (by norm_num) (sx := 1) (s₀ := 1) (s₁ := -1) (s₂ := -1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 19 5 4 (n77_aj2_nd hq0 hq (by
      norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0
      hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.reduceAdd, Int.reduceSub,
      Int.reduceAdd, Int.reduceNeg, mul_neg, neg_mul, one_mul, mul_one, neg_neg] at h0
  simp only [n77_aj7_redN hq0 hq (N := 40) (by norm_num) (s := -1) (by norm_num) (-1) 26 (m :=
      (-14)) (by norm_num) 1 (by norm_num) 14 (by norm_num [zChoose2]),
    n77_aj7_redN hq0 hq (N := 40) (by norm_num) (s := 1) (by norm_num) (-1) 39 (m := (-1)) (by
        norm_num) (-1) (by norm_num) 1 (by norm_num [zChoose2])] at *
  simp only [n77_aj2_J_pos hq0 (N := 20) (m := 1) 1 19 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 5) 5 15 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 4) 4 36 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 5) 5 35 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 6) 6 34 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 14) 14 26 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 15) 15 25 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 16) 16 24 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 24) 24 16 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 25) 25 15 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 26) 26 14 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 40) (m := 10) 10 30 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 40) (m := 19) 19 21 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 40) (m := 20) 20 20 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 40) (m := 39) 39 1 (by norm_num) (by norm_num)] at *
  simp only [n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 4) (by norm_num) 80 8 44 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 5) (by norm_num) 80 10 45 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 6) (by norm_num) 80 12 46 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 14) (by norm_num) 80 28 54 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 15) (by norm_num) 80 30 55 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 16) (by norm_num) 80 32 56 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 24) (by norm_num) 80 48 64 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 25) (by norm_num) 80 50 65 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 26) (by norm_num) 80 52 66 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 34) (by norm_num) 80 68 74 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 35) (by norm_num) 80 70 75 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 36) (by norm_num) 80 72 76 rfl rfl rfl] at *
  simp only [n77_aj2_dis hq (m := 20) (by norm_num) 1 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 1 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 5 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 10 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 15 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 19 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 19 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 20 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 20 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 21 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 30 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 39 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 40 2 80 (by norm_num) rfl] at *
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul, Nat.reduceAdd]
      at *
  have ha1 := n77_aj2_atom_ne hq (r := 1) (M := 80) (by norm_num) (by norm_num)
  have ha4 := n77_aj2_atom_ne hq (r := 4) (M := 80) (by norm_num) (by norm_num)
  have ha5 := n77_aj2_atom_ne hq (r := 5) (M := 80) (by norm_num) (by norm_num)
  have ha6 := n77_aj2_atom_ne hq (r := 6) (M := 80) (by norm_num) (by norm_num)
  have ha8 := n77_aj2_atom_ne hq (r := 8) (M := 80) (by norm_num) (by norm_num)
  have ha10 := n77_aj2_atom_ne hq (r := 10) (M := 80) (by norm_num) (by norm_num)
  have ha12 := n77_aj2_atom_ne hq (r := 12) (M := 80) (by norm_num) (by norm_num)
  have ha14 := n77_aj2_atom_ne hq (r := 14) (M := 80) (by norm_num) (by norm_num)
  have ha15 := n77_aj2_atom_ne hq (r := 15) (M := 80) (by norm_num) (by norm_num)
  have ha16 := n77_aj2_atom_ne hq (r := 16) (M := 80) (by norm_num) (by norm_num)
  have ha19 := n77_aj2_atom_ne hq (r := 19) (M := 80) (by norm_num) (by norm_num)
  have ha20 := n77_aj2_atom_ne hq (r := 20) (M := 80) (by norm_num) (by norm_num)
  have ha21 := n77_aj2_atom_ne hq (r := 21) (M := 80) (by norm_num) (by norm_num)
  have ha24 := n77_aj2_atom_ne hq (r := 24) (M := 80) (by norm_num) (by norm_num)
  have ha25 := n77_aj2_atom_ne hq (r := 25) (M := 80) (by norm_num) (by norm_num)
  have ha26 := n77_aj2_atom_ne hq (r := 26) (M := 80) (by norm_num) (by norm_num)
  have ha28 := n77_aj2_atom_ne hq (r := 28) (M := 80) (by norm_num) (by norm_num)
  have ha30 := n77_aj2_atom_ne hq (r := 30) (M := 80) (by norm_num) (by norm_num)
  have ha32 := n77_aj2_atom_ne hq (r := 32) (M := 80) (by norm_num) (by norm_num)
  have ha34 := n77_aj2_atom_ne hq (r := 34) (M := 80) (by norm_num) (by norm_num)
  have ha35 := n77_aj2_atom_ne hq (r := 35) (M := 80) (by norm_num) (by norm_num)
  have ha36 := n77_aj2_atom_ne hq (r := 36) (M := 80) (by norm_num) (by norm_num)
  have ha39 := n77_aj2_atom_ne hq (r := 39) (M := 80) (by norm_num) (by norm_num)
  have ha40 := n77_aj2_atom_ne hq (r := 40) (M := 80) (by norm_num) (by norm_num)
  have ha41 := n77_aj2_atom_ne hq (r := 41) (M := 80) (by norm_num) (by norm_num)
  have ha44 := n77_aj2_atom_ne hq (r := 44) (M := 80) (by norm_num) (by norm_num)
  have ha45 := n77_aj2_atom_ne hq (r := 45) (M := 80) (by norm_num) (by norm_num)
  have ha46 := n77_aj2_atom_ne hq (r := 46) (M := 80) (by norm_num) (by norm_num)
  have ha48 := n77_aj2_atom_ne hq (r := 48) (M := 80) (by norm_num) (by norm_num)
  have ha50 := n77_aj2_atom_ne hq (r := 50) (M := 80) (by norm_num) (by norm_num)
  have ha52 := n77_aj2_atom_ne hq (r := 52) (M := 80) (by norm_num) (by norm_num)
  have ha54 := n77_aj2_atom_ne hq (r := 54) (M := 80) (by norm_num) (by norm_num)
  have ha55 := n77_aj2_atom_ne hq (r := 55) (M := 80) (by norm_num) (by norm_num)
  have ha56 := n77_aj2_atom_ne hq (r := 56) (M := 80) (by norm_num) (by norm_num)
  have ha59 := n77_aj2_atom_ne hq (r := 59) (M := 80) (by norm_num) (by norm_num)
  have ha60 := n77_aj2_atom_ne hq (r := 60) (M := 80) (by norm_num) (by norm_num)
  have ha61 := n77_aj2_atom_ne hq (r := 61) (M := 80) (by norm_num) (by norm_num)
  have ha64 := n77_aj2_atom_ne hq (r := 64) (M := 80) (by norm_num) (by norm_num)
  have ha65 := n77_aj2_atom_ne hq (r := 65) (M := 80) (by norm_num) (by norm_num)
  have ha66 := n77_aj2_atom_ne hq (r := 66) (M := 80) (by norm_num) (by norm_num)
  have ha68 := n77_aj2_atom_ne hq (r := 68) (M := 80) (by norm_num) (by norm_num)
  have ha70 := n77_aj2_atom_ne hq (r := 70) (M := 80) (by norm_num) (by norm_num)
  have ha72 := n77_aj2_atom_ne hq (r := 72) (M := 80) (by norm_num) (by norm_num)
  have ha74 := n77_aj2_atom_ne hq (r := 74) (M := 80) (by norm_num) (by norm_num)
  have ha75 := n77_aj2_atom_ne hq (r := 75) (M := 80) (by norm_num) (by norm_num)
  have ha76 := n77_aj2_atom_ne hq (r := 76) (M := 80) (by norm_num) (by norm_num)
  have ha79 := n77_aj2_atom_ne hq (r := 79) (M := 80) (by norm_num) (by norm_num)
  have ha80 := n77_aj2_atom_ne hq (r := 80) (M := 80) (by norm_num) (by norm_num)
  generalize (q ^ 1; q ^ 80)_∞ = a1 at h0 ha1 ⊢
  generalize (q ^ 4; q ^ 80)_∞ = a4 at h0 ha4 ⊢
  generalize (q ^ 5; q ^ 80)_∞ = a5 at h0 ha5 ⊢
  generalize (q ^ 6; q ^ 80)_∞ = a6 at h0 ha6 ⊢
  generalize (q ^ 8; q ^ 80)_∞ = a8 at h0 ha8 ⊢
  generalize (q ^ 10; q ^ 80)_∞ = a10 at h0 ha10 ⊢
  generalize (q ^ 12; q ^ 80)_∞ = a12 at h0 ha12 ⊢
  generalize (q ^ 14; q ^ 80)_∞ = a14 at h0 ha14 ⊢
  generalize (q ^ 15; q ^ 80)_∞ = a15 at h0 ha15 ⊢
  generalize (q ^ 16; q ^ 80)_∞ = a16 at h0 ha16 ⊢
  generalize (q ^ 19; q ^ 80)_∞ = a19 at h0 ha19 ⊢
  generalize (q ^ 20; q ^ 80)_∞ = a20 at h0 ha20 ⊢
  generalize (q ^ 21; q ^ 80)_∞ = a21 at h0 ha21 ⊢
  generalize (q ^ 24; q ^ 80)_∞ = a24 at h0 ha24 ⊢
  generalize (q ^ 25; q ^ 80)_∞ = a25 at h0 ha25 ⊢
  generalize (q ^ 26; q ^ 80)_∞ = a26 at h0 ha26 ⊢
  generalize (q ^ 28; q ^ 80)_∞ = a28 at h0 ha28 ⊢
  generalize (q ^ 30; q ^ 80)_∞ = a30 at h0 ha30 ⊢
  generalize (q ^ 32; q ^ 80)_∞ = a32 at h0 ha32 ⊢
  generalize (q ^ 34; q ^ 80)_∞ = a34 at h0 ha34 ⊢
  generalize (q ^ 35; q ^ 80)_∞ = a35 at h0 ha35 ⊢
  generalize (q ^ 36; q ^ 80)_∞ = a36 at h0 ha36 ⊢
  generalize (q ^ 39; q ^ 80)_∞ = a39 at h0 ha39 ⊢
  generalize (q ^ 40; q ^ 80)_∞ = a40 at h0 ha40 ⊢
  generalize (q ^ 41; q ^ 80)_∞ = a41 at h0 ha41 ⊢
  generalize (q ^ 44; q ^ 80)_∞ = a44 at h0 ha44 ⊢
  generalize (q ^ 45; q ^ 80)_∞ = a45 at h0 ha45 ⊢
  generalize (q ^ 46; q ^ 80)_∞ = a46 at h0 ha46 ⊢
  generalize (q ^ 48; q ^ 80)_∞ = a48 at h0 ha48 ⊢
  generalize (q ^ 50; q ^ 80)_∞ = a50 at h0 ha50 ⊢
  generalize (q ^ 52; q ^ 80)_∞ = a52 at h0 ha52 ⊢
  generalize (q ^ 54; q ^ 80)_∞ = a54 at h0 ha54 ⊢
  generalize (q ^ 55; q ^ 80)_∞ = a55 at h0 ha55 ⊢
  generalize (q ^ 56; q ^ 80)_∞ = a56 at h0 ha56 ⊢
  generalize (q ^ 59; q ^ 80)_∞ = a59 at h0 ha59 ⊢
  generalize (q ^ 60; q ^ 80)_∞ = a60 at h0 ha60 ⊢
  generalize (q ^ 61; q ^ 80)_∞ = a61 at h0 ha61 ⊢
  generalize (q ^ 64; q ^ 80)_∞ = a64 at h0 ha64 ⊢
  generalize (q ^ 65; q ^ 80)_∞ = a65 at h0 ha65 ⊢
  generalize (q ^ 66; q ^ 80)_∞ = a66 at h0 ha66 ⊢
  generalize (q ^ 68; q ^ 80)_∞ = a68 at h0 ha68 ⊢
  generalize (q ^ 70; q ^ 80)_∞ = a70 at h0 ha70 ⊢
  generalize (q ^ 72; q ^ 80)_∞ = a72 at h0 ha72 ⊢
  generalize (q ^ 74; q ^ 80)_∞ = a74 at h0 ha74 ⊢
  generalize (q ^ 75; q ^ 80)_∞ = a75 at h0 ha75 ⊢
  generalize (q ^ 76; q ^ 80)_∞ = a76 at h0 ha76 ⊢
  generalize (q ^ 79; q ^ 80)_∞ = a79 at h0 ha79 ⊢
  generalize (q ^ 80; q ^ 80)_∞ = a80 at h0 ha80 ⊢
  linear_combination (norm := skip) (1 : ℂ) * (a5 * a15 * a25 * a35 * a45 * a55 * a65 * a75) / (q ^
      6 * a10 * a30 * a40 ^ 2 * a50 * a70 * a80 ^ 2) * h0
  field_simp
  ring
theorem n77_aj7_I0b (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_aj2_J q 40 (-1) 14 * n77_aj2_J q 40 (-1) 16 - q ^ 5 * n77_aj2_J q 40 (-1) 6 * n77_aj2_J q 40
        (-1) 4 = n77_aj2_J q 20 1 5 * n77_aj2_J q 20 1 9 := by
  have h0 := n77_aj2_rel hq0 hq (N := 40) (by norm_num) (sx := 1) (s₀ := 1) (s₁ := -1) (s₂ := -1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 9 15 4 (n77_aj2_nd hq0 hq (by
      norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0
      hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.reduceAdd, Int.reduceSub,
      Int.reduceAdd, Int.reduceNeg, mul_neg, neg_mul, one_mul, mul_one, neg_neg] at h0
  simp only [n77_aj7_redN hq0 hq (N := 40) (by norm_num) (s := 1) (by norm_num) (-1) 29 (m := (-11))
      (by norm_num) (-1) (by norm_num) 11 (by norm_num [zChoose2])] at *
  simp only [n77_aj2_J_pos hq0 (N := 20) (m := 5) 5 15 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 9) 9 11 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 4) 4 36 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 5) 5 35 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 6) 6 34 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 14) 14 26 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 15) 15 25 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 16) 16 24 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 25) 25 15 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 40) (m := 9) 9 31 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 40) (m := 10) 10 30 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 40) (m := 20) 20 20 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 40) (m := 29) 29 11 (by norm_num) (by norm_num)] at *
  simp only [n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 4) (by norm_num) 80 8 44 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 5) (by norm_num) 80 10 45 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 6) (by norm_num) 80 12 46 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 14) (by norm_num) 80 28 54 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 15) (by norm_num) 80 30 55 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 16) (by norm_num) 80 32 56 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 24) (by norm_num) 80 48 64 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 25) (by norm_num) 80 50 65 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 26) (by norm_num) 80 52 66 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 34) (by norm_num) 80 68 74 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 35) (by norm_num) 80 70 75 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 36) (by norm_num) 80 72 76 rfl rfl rfl] at *
  simp only [n77_aj2_dis hq (m := 20) (by norm_num) 5 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 9 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 9 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 10 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 11 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 11 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 15 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 20 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 20 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 29 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 30 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 31 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 40 2 80 (by norm_num) rfl] at *
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul, Nat.reduceAdd]
      at *
  have ha4 := n77_aj2_atom_ne hq (r := 4) (M := 80) (by norm_num) (by norm_num)
  have ha5 := n77_aj2_atom_ne hq (r := 5) (M := 80) (by norm_num) (by norm_num)
  have ha6 := n77_aj2_atom_ne hq (r := 6) (M := 80) (by norm_num) (by norm_num)
  have ha8 := n77_aj2_atom_ne hq (r := 8) (M := 80) (by norm_num) (by norm_num)
  have ha9 := n77_aj2_atom_ne hq (r := 9) (M := 80) (by norm_num) (by norm_num)
  have ha10 := n77_aj2_atom_ne hq (r := 10) (M := 80) (by norm_num) (by norm_num)
  have ha11 := n77_aj2_atom_ne hq (r := 11) (M := 80) (by norm_num) (by norm_num)
  have ha12 := n77_aj2_atom_ne hq (r := 12) (M := 80) (by norm_num) (by norm_num)
  have ha14 := n77_aj2_atom_ne hq (r := 14) (M := 80) (by norm_num) (by norm_num)
  have ha15 := n77_aj2_atom_ne hq (r := 15) (M := 80) (by norm_num) (by norm_num)
  have ha16 := n77_aj2_atom_ne hq (r := 16) (M := 80) (by norm_num) (by norm_num)
  have ha20 := n77_aj2_atom_ne hq (r := 20) (M := 80) (by norm_num) (by norm_num)
  have ha24 := n77_aj2_atom_ne hq (r := 24) (M := 80) (by norm_num) (by norm_num)
  have ha25 := n77_aj2_atom_ne hq (r := 25) (M := 80) (by norm_num) (by norm_num)
  have ha26 := n77_aj2_atom_ne hq (r := 26) (M := 80) (by norm_num) (by norm_num)
  have ha28 := n77_aj2_atom_ne hq (r := 28) (M := 80) (by norm_num) (by norm_num)
  have ha29 := n77_aj2_atom_ne hq (r := 29) (M := 80) (by norm_num) (by norm_num)
  have ha30 := n77_aj2_atom_ne hq (r := 30) (M := 80) (by norm_num) (by norm_num)
  have ha31 := n77_aj2_atom_ne hq (r := 31) (M := 80) (by norm_num) (by norm_num)
  have ha32 := n77_aj2_atom_ne hq (r := 32) (M := 80) (by norm_num) (by norm_num)
  have ha34 := n77_aj2_atom_ne hq (r := 34) (M := 80) (by norm_num) (by norm_num)
  have ha35 := n77_aj2_atom_ne hq (r := 35) (M := 80) (by norm_num) (by norm_num)
  have ha36 := n77_aj2_atom_ne hq (r := 36) (M := 80) (by norm_num) (by norm_num)
  have ha40 := n77_aj2_atom_ne hq (r := 40) (M := 80) (by norm_num) (by norm_num)
  have ha44 := n77_aj2_atom_ne hq (r := 44) (M := 80) (by norm_num) (by norm_num)
  have ha45 := n77_aj2_atom_ne hq (r := 45) (M := 80) (by norm_num) (by norm_num)
  have ha46 := n77_aj2_atom_ne hq (r := 46) (M := 80) (by norm_num) (by norm_num)
  have ha48 := n77_aj2_atom_ne hq (r := 48) (M := 80) (by norm_num) (by norm_num)
  have ha49 := n77_aj2_atom_ne hq (r := 49) (M := 80) (by norm_num) (by norm_num)
  have ha50 := n77_aj2_atom_ne hq (r := 50) (M := 80) (by norm_num) (by norm_num)
  have ha51 := n77_aj2_atom_ne hq (r := 51) (M := 80) (by norm_num) (by norm_num)
  have ha52 := n77_aj2_atom_ne hq (r := 52) (M := 80) (by norm_num) (by norm_num)
  have ha54 := n77_aj2_atom_ne hq (r := 54) (M := 80) (by norm_num) (by norm_num)
  have ha55 := n77_aj2_atom_ne hq (r := 55) (M := 80) (by norm_num) (by norm_num)
  have ha56 := n77_aj2_atom_ne hq (r := 56) (M := 80) (by norm_num) (by norm_num)
  have ha60 := n77_aj2_atom_ne hq (r := 60) (M := 80) (by norm_num) (by norm_num)
  have ha64 := n77_aj2_atom_ne hq (r := 64) (M := 80) (by norm_num) (by norm_num)
  have ha65 := n77_aj2_atom_ne hq (r := 65) (M := 80) (by norm_num) (by norm_num)
  have ha66 := n77_aj2_atom_ne hq (r := 66) (M := 80) (by norm_num) (by norm_num)
  have ha68 := n77_aj2_atom_ne hq (r := 68) (M := 80) (by norm_num) (by norm_num)
  have ha69 := n77_aj2_atom_ne hq (r := 69) (M := 80) (by norm_num) (by norm_num)
  have ha70 := n77_aj2_atom_ne hq (r := 70) (M := 80) (by norm_num) (by norm_num)
  have ha71 := n77_aj2_atom_ne hq (r := 71) (M := 80) (by norm_num) (by norm_num)
  have ha72 := n77_aj2_atom_ne hq (r := 72) (M := 80) (by norm_num) (by norm_num)
  have ha74 := n77_aj2_atom_ne hq (r := 74) (M := 80) (by norm_num) (by norm_num)
  have ha75 := n77_aj2_atom_ne hq (r := 75) (M := 80) (by norm_num) (by norm_num)
  have ha76 := n77_aj2_atom_ne hq (r := 76) (M := 80) (by norm_num) (by norm_num)
  have ha80 := n77_aj2_atom_ne hq (r := 80) (M := 80) (by norm_num) (by norm_num)
  generalize (q ^ 4; q ^ 80)_∞ = a4 at h0 ha4 ⊢
  generalize (q ^ 5; q ^ 80)_∞ = a5 at h0 ha5 ⊢
  generalize (q ^ 6; q ^ 80)_∞ = a6 at h0 ha6 ⊢
  generalize (q ^ 8; q ^ 80)_∞ = a8 at h0 ha8 ⊢
  generalize (q ^ 9; q ^ 80)_∞ = a9 at h0 ha9 ⊢
  generalize (q ^ 10; q ^ 80)_∞ = a10 at h0 ha10 ⊢
  generalize (q ^ 11; q ^ 80)_∞ = a11 at h0 ha11 ⊢
  generalize (q ^ 12; q ^ 80)_∞ = a12 at h0 ha12 ⊢
  generalize (q ^ 14; q ^ 80)_∞ = a14 at h0 ha14 ⊢
  generalize (q ^ 15; q ^ 80)_∞ = a15 at h0 ha15 ⊢
  generalize (q ^ 16; q ^ 80)_∞ = a16 at h0 ha16 ⊢
  generalize (q ^ 20; q ^ 80)_∞ = a20 at h0 ha20 ⊢
  generalize (q ^ 24; q ^ 80)_∞ = a24 at h0 ha24 ⊢
  generalize (q ^ 25; q ^ 80)_∞ = a25 at h0 ha25 ⊢
  generalize (q ^ 26; q ^ 80)_∞ = a26 at h0 ha26 ⊢
  generalize (q ^ 28; q ^ 80)_∞ = a28 at h0 ha28 ⊢
  generalize (q ^ 29; q ^ 80)_∞ = a29 at h0 ha29 ⊢
  generalize (q ^ 30; q ^ 80)_∞ = a30 at h0 ha30 ⊢
  generalize (q ^ 31; q ^ 80)_∞ = a31 at h0 ha31 ⊢
  generalize (q ^ 32; q ^ 80)_∞ = a32 at h0 ha32 ⊢
  generalize (q ^ 34; q ^ 80)_∞ = a34 at h0 ha34 ⊢
  generalize (q ^ 35; q ^ 80)_∞ = a35 at h0 ha35 ⊢
  generalize (q ^ 36; q ^ 80)_∞ = a36 at h0 ha36 ⊢
  generalize (q ^ 40; q ^ 80)_∞ = a40 at h0 ha40 ⊢
  generalize (q ^ 44; q ^ 80)_∞ = a44 at h0 ha44 ⊢
  generalize (q ^ 45; q ^ 80)_∞ = a45 at h0 ha45 ⊢
  generalize (q ^ 46; q ^ 80)_∞ = a46 at h0 ha46 ⊢
  generalize (q ^ 48; q ^ 80)_∞ = a48 at h0 ha48 ⊢
  generalize (q ^ 49; q ^ 80)_∞ = a49 at h0 ha49 ⊢
  generalize (q ^ 50; q ^ 80)_∞ = a50 at h0 ha50 ⊢
  generalize (q ^ 51; q ^ 80)_∞ = a51 at h0 ha51 ⊢
  generalize (q ^ 52; q ^ 80)_∞ = a52 at h0 ha52 ⊢
  generalize (q ^ 54; q ^ 80)_∞ = a54 at h0 ha54 ⊢
  generalize (q ^ 55; q ^ 80)_∞ = a55 at h0 ha55 ⊢
  generalize (q ^ 56; q ^ 80)_∞ = a56 at h0 ha56 ⊢
  generalize (q ^ 60; q ^ 80)_∞ = a60 at h0 ha60 ⊢
  generalize (q ^ 64; q ^ 80)_∞ = a64 at h0 ha64 ⊢
  generalize (q ^ 65; q ^ 80)_∞ = a65 at h0 ha65 ⊢
  generalize (q ^ 66; q ^ 80)_∞ = a66 at h0 ha66 ⊢
  generalize (q ^ 68; q ^ 80)_∞ = a68 at h0 ha68 ⊢
  generalize (q ^ 69; q ^ 80)_∞ = a69 at h0 ha69 ⊢
  generalize (q ^ 70; q ^ 80)_∞ = a70 at h0 ha70 ⊢
  generalize (q ^ 71; q ^ 80)_∞ = a71 at h0 ha71 ⊢
  generalize (q ^ 72; q ^ 80)_∞ = a72 at h0 ha72 ⊢
  generalize (q ^ 74; q ^ 80)_∞ = a74 at h0 ha74 ⊢
  generalize (q ^ 75; q ^ 80)_∞ = a75 at h0 ha75 ⊢
  generalize (q ^ 76; q ^ 80)_∞ = a76 at h0 ha76 ⊢
  generalize (q ^ 80; q ^ 80)_∞ = a80 at h0 ha80 ⊢
  linear_combination (norm := skip) (-1 : ℂ) * (a5 * a15 * a25 * a35 * a45 * a55 * a65 * a75) / (q ^
      4 * a10 * a30 * a40 ^ 2 * a50 * a70 * a80 ^ 2) * h0
  field_simp
  ring
theorem n77_aj7_I1a (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_aj2_J q 40 (-1) 12 * n77_aj2_J q 40 (-1) 2 - n77_aj2_J q 40 (-1) 8 * n77_aj2_J q 40 (-1) 18
        / q ^ 3 = -n77_aj2_J q 20 1 3 * n77_aj2_J q 20 1 5 / q ^ 3 := by
  have h0 := n77_aj2_rel hq0 hq (N := 40) (by norm_num) (sx := 1) (s₀ := 1) (s₁ := -1) (s₂ := -1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 5 17 2 (n77_aj2_nd hq0 hq (by
      norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0
      hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.reduceAdd, Int.reduceSub,
      Int.reduceAdd, Int.reduceNeg, mul_neg, neg_mul, one_mul, mul_one, neg_neg] at h0
  simp only [n77_aj7_redN hq0 hq (N := 40) (by norm_num) (s := 1) (by norm_num) (-1) 25 (m := (-15))
      (by norm_num) (-1) (by norm_num) 15 (by norm_num [zChoose2])] at *
  simp only [n77_aj2_J_pos hq0 (N := 20) (m := 3) 3 17 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 5) 5 15 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 2) 2 38 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 3) 3 37 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 8) 8 32 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 12) 12 28 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 17) 17 23 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 18) 18 22 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 23) 23 17 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 40) (m := 5) 5 35 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 40) (m := 6) 6 34 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 40) (m := 20) 20 20 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 40) (m := 25) 25 15 (by norm_num) (by norm_num)] at *
  simp only [n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 2) (by norm_num) 80 4 42 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 3) (by norm_num) 80 6 43 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 8) (by norm_num) 80 16 48 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 12) (by norm_num) 80 24 52 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 17) (by norm_num) 80 34 57 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 18) (by norm_num) 80 36 58 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 22) (by norm_num) 80 44 62 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 23) (by norm_num) 80 46 63 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 28) (by norm_num) 80 56 68 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 32) (by norm_num) 80 64 72 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 37) (by norm_num) 80 74 77 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 38) (by norm_num) 80 76 78 rfl rfl rfl] at *
  simp only [n77_aj2_dis hq (m := 20) (by norm_num) 3 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 5 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 5 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 6 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 15 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 15 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 17 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 20 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 20 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 25 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 34 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 35 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 40 2 80 (by norm_num) rfl] at *
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul, Nat.reduceAdd]
      at *
  have ha2 := n77_aj2_atom_ne hq (r := 2) (M := 80) (by norm_num) (by norm_num)
  have ha3 := n77_aj2_atom_ne hq (r := 3) (M := 80) (by norm_num) (by norm_num)
  have ha4 := n77_aj2_atom_ne hq (r := 4) (M := 80) (by norm_num) (by norm_num)
  have ha5 := n77_aj2_atom_ne hq (r := 5) (M := 80) (by norm_num) (by norm_num)
  have ha6 := n77_aj2_atom_ne hq (r := 6) (M := 80) (by norm_num) (by norm_num)
  have ha8 := n77_aj2_atom_ne hq (r := 8) (M := 80) (by norm_num) (by norm_num)
  have ha12 := n77_aj2_atom_ne hq (r := 12) (M := 80) (by norm_num) (by norm_num)
  have ha15 := n77_aj2_atom_ne hq (r := 15) (M := 80) (by norm_num) (by norm_num)
  have ha16 := n77_aj2_atom_ne hq (r := 16) (M := 80) (by norm_num) (by norm_num)
  have ha17 := n77_aj2_atom_ne hq (r := 17) (M := 80) (by norm_num) (by norm_num)
  have ha18 := n77_aj2_atom_ne hq (r := 18) (M := 80) (by norm_num) (by norm_num)
  have ha20 := n77_aj2_atom_ne hq (r := 20) (M := 80) (by norm_num) (by norm_num)
  have ha22 := n77_aj2_atom_ne hq (r := 22) (M := 80) (by norm_num) (by norm_num)
  have ha23 := n77_aj2_atom_ne hq (r := 23) (M := 80) (by norm_num) (by norm_num)
  have ha24 := n77_aj2_atom_ne hq (r := 24) (M := 80) (by norm_num) (by norm_num)
  have ha25 := n77_aj2_atom_ne hq (r := 25) (M := 80) (by norm_num) (by norm_num)
  have ha28 := n77_aj2_atom_ne hq (r := 28) (M := 80) (by norm_num) (by norm_num)
  have ha32 := n77_aj2_atom_ne hq (r := 32) (M := 80) (by norm_num) (by norm_num)
  have ha34 := n77_aj2_atom_ne hq (r := 34) (M := 80) (by norm_num) (by norm_num)
  have ha35 := n77_aj2_atom_ne hq (r := 35) (M := 80) (by norm_num) (by norm_num)
  have ha36 := n77_aj2_atom_ne hq (r := 36) (M := 80) (by norm_num) (by norm_num)
  have ha37 := n77_aj2_atom_ne hq (r := 37) (M := 80) (by norm_num) (by norm_num)
  have ha38 := n77_aj2_atom_ne hq (r := 38) (M := 80) (by norm_num) (by norm_num)
  have ha40 := n77_aj2_atom_ne hq (r := 40) (M := 80) (by norm_num) (by norm_num)
  have ha42 := n77_aj2_atom_ne hq (r := 42) (M := 80) (by norm_num) (by norm_num)
  have ha43 := n77_aj2_atom_ne hq (r := 43) (M := 80) (by norm_num) (by norm_num)
  have ha44 := n77_aj2_atom_ne hq (r := 44) (M := 80) (by norm_num) (by norm_num)
  have ha45 := n77_aj2_atom_ne hq (r := 45) (M := 80) (by norm_num) (by norm_num)
  have ha46 := n77_aj2_atom_ne hq (r := 46) (M := 80) (by norm_num) (by norm_num)
  have ha48 := n77_aj2_atom_ne hq (r := 48) (M := 80) (by norm_num) (by norm_num)
  have ha52 := n77_aj2_atom_ne hq (r := 52) (M := 80) (by norm_num) (by norm_num)
  have ha55 := n77_aj2_atom_ne hq (r := 55) (M := 80) (by norm_num) (by norm_num)
  have ha56 := n77_aj2_atom_ne hq (r := 56) (M := 80) (by norm_num) (by norm_num)
  have ha57 := n77_aj2_atom_ne hq (r := 57) (M := 80) (by norm_num) (by norm_num)
  have ha58 := n77_aj2_atom_ne hq (r := 58) (M := 80) (by norm_num) (by norm_num)
  have ha60 := n77_aj2_atom_ne hq (r := 60) (M := 80) (by norm_num) (by norm_num)
  have ha62 := n77_aj2_atom_ne hq (r := 62) (M := 80) (by norm_num) (by norm_num)
  have ha63 := n77_aj2_atom_ne hq (r := 63) (M := 80) (by norm_num) (by norm_num)
  have ha64 := n77_aj2_atom_ne hq (r := 64) (M := 80) (by norm_num) (by norm_num)
  have ha65 := n77_aj2_atom_ne hq (r := 65) (M := 80) (by norm_num) (by norm_num)
  have ha68 := n77_aj2_atom_ne hq (r := 68) (M := 80) (by norm_num) (by norm_num)
  have ha72 := n77_aj2_atom_ne hq (r := 72) (M := 80) (by norm_num) (by norm_num)
  have ha74 := n77_aj2_atom_ne hq (r := 74) (M := 80) (by norm_num) (by norm_num)
  have ha75 := n77_aj2_atom_ne hq (r := 75) (M := 80) (by norm_num) (by norm_num)
  have ha76 := n77_aj2_atom_ne hq (r := 76) (M := 80) (by norm_num) (by norm_num)
  have ha77 := n77_aj2_atom_ne hq (r := 77) (M := 80) (by norm_num) (by norm_num)
  have ha78 := n77_aj2_atom_ne hq (r := 78) (M := 80) (by norm_num) (by norm_num)
  have ha80 := n77_aj2_atom_ne hq (r := 80) (M := 80) (by norm_num) (by norm_num)
  generalize (q ^ 2; q ^ 80)_∞ = a2 at h0 ha2 ⊢
  generalize (q ^ 3; q ^ 80)_∞ = a3 at h0 ha3 ⊢
  generalize (q ^ 4; q ^ 80)_∞ = a4 at h0 ha4 ⊢
  generalize (q ^ 5; q ^ 80)_∞ = a5 at h0 ha5 ⊢
  generalize (q ^ 6; q ^ 80)_∞ = a6 at h0 ha6 ⊢
  generalize (q ^ 8; q ^ 80)_∞ = a8 at h0 ha8 ⊢
  generalize (q ^ 12; q ^ 80)_∞ = a12 at h0 ha12 ⊢
  generalize (q ^ 15; q ^ 80)_∞ = a15 at h0 ha15 ⊢
  generalize (q ^ 16; q ^ 80)_∞ = a16 at h0 ha16 ⊢
  generalize (q ^ 17; q ^ 80)_∞ = a17 at h0 ha17 ⊢
  generalize (q ^ 18; q ^ 80)_∞ = a18 at h0 ha18 ⊢
  generalize (q ^ 20; q ^ 80)_∞ = a20 at h0 ha20 ⊢
  generalize (q ^ 22; q ^ 80)_∞ = a22 at h0 ha22 ⊢
  generalize (q ^ 23; q ^ 80)_∞ = a23 at h0 ha23 ⊢
  generalize (q ^ 24; q ^ 80)_∞ = a24 at h0 ha24 ⊢
  generalize (q ^ 25; q ^ 80)_∞ = a25 at h0 ha25 ⊢
  generalize (q ^ 28; q ^ 80)_∞ = a28 at h0 ha28 ⊢
  generalize (q ^ 32; q ^ 80)_∞ = a32 at h0 ha32 ⊢
  generalize (q ^ 34; q ^ 80)_∞ = a34 at h0 ha34 ⊢
  generalize (q ^ 35; q ^ 80)_∞ = a35 at h0 ha35 ⊢
  generalize (q ^ 36; q ^ 80)_∞ = a36 at h0 ha36 ⊢
  generalize (q ^ 37; q ^ 80)_∞ = a37 at h0 ha37 ⊢
  generalize (q ^ 38; q ^ 80)_∞ = a38 at h0 ha38 ⊢
  generalize (q ^ 40; q ^ 80)_∞ = a40 at h0 ha40 ⊢
  generalize (q ^ 42; q ^ 80)_∞ = a42 at h0 ha42 ⊢
  generalize (q ^ 43; q ^ 80)_∞ = a43 at h0 ha43 ⊢
  generalize (q ^ 44; q ^ 80)_∞ = a44 at h0 ha44 ⊢
  generalize (q ^ 45; q ^ 80)_∞ = a45 at h0 ha45 ⊢
  generalize (q ^ 46; q ^ 80)_∞ = a46 at h0 ha46 ⊢
  generalize (q ^ 48; q ^ 80)_∞ = a48 at h0 ha48 ⊢
  generalize (q ^ 52; q ^ 80)_∞ = a52 at h0 ha52 ⊢
  generalize (q ^ 55; q ^ 80)_∞ = a55 at h0 ha55 ⊢
  generalize (q ^ 56; q ^ 80)_∞ = a56 at h0 ha56 ⊢
  generalize (q ^ 57; q ^ 80)_∞ = a57 at h0 ha57 ⊢
  generalize (q ^ 58; q ^ 80)_∞ = a58 at h0 ha58 ⊢
  generalize (q ^ 60; q ^ 80)_∞ = a60 at h0 ha60 ⊢
  generalize (q ^ 62; q ^ 80)_∞ = a62 at h0 ha62 ⊢
  generalize (q ^ 63; q ^ 80)_∞ = a63 at h0 ha63 ⊢
  generalize (q ^ 64; q ^ 80)_∞ = a64 at h0 ha64 ⊢
  generalize (q ^ 65; q ^ 80)_∞ = a65 at h0 ha65 ⊢
  generalize (q ^ 68; q ^ 80)_∞ = a68 at h0 ha68 ⊢
  generalize (q ^ 72; q ^ 80)_∞ = a72 at h0 ha72 ⊢
  generalize (q ^ 74; q ^ 80)_∞ = a74 at h0 ha74 ⊢
  generalize (q ^ 75; q ^ 80)_∞ = a75 at h0 ha75 ⊢
  generalize (q ^ 76; q ^ 80)_∞ = a76 at h0 ha76 ⊢
  generalize (q ^ 77; q ^ 80)_∞ = a77 at h0 ha77 ⊢
  generalize (q ^ 78; q ^ 80)_∞ = a78 at h0 ha78 ⊢
  generalize (q ^ 80; q ^ 80)_∞ = a80 at h0 ha80 ⊢
  linear_combination (norm := skip) (1 : ℂ) * (a3 * a17 * a23 * a37 * a43 * a57 * a63 * a77) / (q ^
      5 * a6 * a34 * a40 ^ 2 * a46 * a74 * a80 ^ 2) * h0
  field_simp
  ring
theorem n77_aj7_I1b (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_aj2_J q 40 (-1) 12 * n77_aj2_J q 40 (-1) 18 / q ^ 2 - q ^ 3 * n77_aj2_J q 40 (-1) 8 *
        n77_aj2_J q 40 (-1) 2 = n77_aj2_J q 20 1 5 * n77_aj2_J q 20 1 7 / q ^ 2 := by
  have h0 := n77_aj2_rel hq0 hq (N := 40) (by norm_num) (sx := 1) (s₀ := 1) (s₁ := -1) (s₂ := -1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 14 12 7 (n77_aj2_nd hq0 hq (by
      norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0
      hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.reduceAdd, Int.reduceSub,
      Int.reduceAdd, Int.reduceNeg, mul_neg, neg_mul, one_mul, mul_one, neg_neg] at h0
  simp only [n77_aj7_redN hq0 hq (N := 40) (by norm_num) (s := -1) (by norm_num) (-1) 38 (m := (-2))
      (by norm_num) 1 (by norm_num) 2 (by norm_num [zChoose2]),
    n77_aj7_redN hq0 hq (N := 40) (by norm_num) (s := 1) (by norm_num) (-1) 35 (m := (-5)) (by
        norm_num) (-1) (by norm_num) 5 (by norm_num [zChoose2])] at *
  simp only [n77_aj2_J_pos hq0 (N := 20) (m := 5) 5 15 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 7) 7 13 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 2) 2 38 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 7) 7 33 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 8) 8 32 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 12) 12 28 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 13) 13 27 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 18) 18 22 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 22) 22 18 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 27) 27 13 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 38) 38 2 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 40) (m := 14) 14 26 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 40) (m := 15) 15 25 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 40) (m := 20) 20 20 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 40) (m := 35) 35 5 (by norm_num) (by norm_num)] at *
  simp only [n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 2) (by norm_num) 80 4 42 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 7) (by norm_num) 80 14 47 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 8) (by norm_num) 80 16 48 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 12) (by norm_num) 80 24 52 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 13) (by norm_num) 80 26 53 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 18) (by norm_num) 80 36 58 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 22) (by norm_num) 80 44 62 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 27) (by norm_num) 80 54 67 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 28) (by norm_num) 80 56 68 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 32) (by norm_num) 80 64 72 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 33) (by norm_num) 80 66 73 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 38) (by norm_num) 80 76 78 rfl rfl rfl] at *
  simp only [n77_aj2_dis hq (m := 20) (by norm_num) 5 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 5 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 7 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 13 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 14 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 15 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 15 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 20 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 20 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 25 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 26 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 35 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 40 2 80 (by norm_num) rfl] at *
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul, Nat.reduceAdd]
      at *
  have ha2 := n77_aj2_atom_ne hq (r := 2) (M := 80) (by norm_num) (by norm_num)
  have ha4 := n77_aj2_atom_ne hq (r := 4) (M := 80) (by norm_num) (by norm_num)
  have ha5 := n77_aj2_atom_ne hq (r := 5) (M := 80) (by norm_num) (by norm_num)
  have ha7 := n77_aj2_atom_ne hq (r := 7) (M := 80) (by norm_num) (by norm_num)
  have ha8 := n77_aj2_atom_ne hq (r := 8) (M := 80) (by norm_num) (by norm_num)
  have ha12 := n77_aj2_atom_ne hq (r := 12) (M := 80) (by norm_num) (by norm_num)
  have ha13 := n77_aj2_atom_ne hq (r := 13) (M := 80) (by norm_num) (by norm_num)
  have ha14 := n77_aj2_atom_ne hq (r := 14) (M := 80) (by norm_num) (by norm_num)
  have ha15 := n77_aj2_atom_ne hq (r := 15) (M := 80) (by norm_num) (by norm_num)
  have ha16 := n77_aj2_atom_ne hq (r := 16) (M := 80) (by norm_num) (by norm_num)
  have ha18 := n77_aj2_atom_ne hq (r := 18) (M := 80) (by norm_num) (by norm_num)
  have ha20 := n77_aj2_atom_ne hq (r := 20) (M := 80) (by norm_num) (by norm_num)
  have ha22 := n77_aj2_atom_ne hq (r := 22) (M := 80) (by norm_num) (by norm_num)
  have ha24 := n77_aj2_atom_ne hq (r := 24) (M := 80) (by norm_num) (by norm_num)
  have ha25 := n77_aj2_atom_ne hq (r := 25) (M := 80) (by norm_num) (by norm_num)
  have ha26 := n77_aj2_atom_ne hq (r := 26) (M := 80) (by norm_num) (by norm_num)
  have ha27 := n77_aj2_atom_ne hq (r := 27) (M := 80) (by norm_num) (by norm_num)
  have ha28 := n77_aj2_atom_ne hq (r := 28) (M := 80) (by norm_num) (by norm_num)
  have ha32 := n77_aj2_atom_ne hq (r := 32) (M := 80) (by norm_num) (by norm_num)
  have ha33 := n77_aj2_atom_ne hq (r := 33) (M := 80) (by norm_num) (by norm_num)
  have ha35 := n77_aj2_atom_ne hq (r := 35) (M := 80) (by norm_num) (by norm_num)
  have ha36 := n77_aj2_atom_ne hq (r := 36) (M := 80) (by norm_num) (by norm_num)
  have ha38 := n77_aj2_atom_ne hq (r := 38) (M := 80) (by norm_num) (by norm_num)
  have ha40 := n77_aj2_atom_ne hq (r := 40) (M := 80) (by norm_num) (by norm_num)
  have ha42 := n77_aj2_atom_ne hq (r := 42) (M := 80) (by norm_num) (by norm_num)
  have ha44 := n77_aj2_atom_ne hq (r := 44) (M := 80) (by norm_num) (by norm_num)
  have ha45 := n77_aj2_atom_ne hq (r := 45) (M := 80) (by norm_num) (by norm_num)
  have ha47 := n77_aj2_atom_ne hq (r := 47) (M := 80) (by norm_num) (by norm_num)
  have ha48 := n77_aj2_atom_ne hq (r := 48) (M := 80) (by norm_num) (by norm_num)
  have ha52 := n77_aj2_atom_ne hq (r := 52) (M := 80) (by norm_num) (by norm_num)
  have ha53 := n77_aj2_atom_ne hq (r := 53) (M := 80) (by norm_num) (by norm_num)
  have ha54 := n77_aj2_atom_ne hq (r := 54) (M := 80) (by norm_num) (by norm_num)
  have ha55 := n77_aj2_atom_ne hq (r := 55) (M := 80) (by norm_num) (by norm_num)
  have ha56 := n77_aj2_atom_ne hq (r := 56) (M := 80) (by norm_num) (by norm_num)
  have ha58 := n77_aj2_atom_ne hq (r := 58) (M := 80) (by norm_num) (by norm_num)
  have ha60 := n77_aj2_atom_ne hq (r := 60) (M := 80) (by norm_num) (by norm_num)
  have ha62 := n77_aj2_atom_ne hq (r := 62) (M := 80) (by norm_num) (by norm_num)
  have ha64 := n77_aj2_atom_ne hq (r := 64) (M := 80) (by norm_num) (by norm_num)
  have ha65 := n77_aj2_atom_ne hq (r := 65) (M := 80) (by norm_num) (by norm_num)
  have ha66 := n77_aj2_atom_ne hq (r := 66) (M := 80) (by norm_num) (by norm_num)
  have ha67 := n77_aj2_atom_ne hq (r := 67) (M := 80) (by norm_num) (by norm_num)
  have ha68 := n77_aj2_atom_ne hq (r := 68) (M := 80) (by norm_num) (by norm_num)
  have ha72 := n77_aj2_atom_ne hq (r := 72) (M := 80) (by norm_num) (by norm_num)
  have ha73 := n77_aj2_atom_ne hq (r := 73) (M := 80) (by norm_num) (by norm_num)
  have ha75 := n77_aj2_atom_ne hq (r := 75) (M := 80) (by norm_num) (by norm_num)
  have ha76 := n77_aj2_atom_ne hq (r := 76) (M := 80) (by norm_num) (by norm_num)
  have ha78 := n77_aj2_atom_ne hq (r := 78) (M := 80) (by norm_num) (by norm_num)
  have ha80 := n77_aj2_atom_ne hq (r := 80) (M := 80) (by norm_num) (by norm_num)
  generalize (q ^ 2; q ^ 80)_∞ = a2 at h0 ha2 ⊢
  generalize (q ^ 4; q ^ 80)_∞ = a4 at h0 ha4 ⊢
  generalize (q ^ 5; q ^ 80)_∞ = a5 at h0 ha5 ⊢
  generalize (q ^ 7; q ^ 80)_∞ = a7 at h0 ha7 ⊢
  generalize (q ^ 8; q ^ 80)_∞ = a8 at h0 ha8 ⊢
  generalize (q ^ 12; q ^ 80)_∞ = a12 at h0 ha12 ⊢
  generalize (q ^ 13; q ^ 80)_∞ = a13 at h0 ha13 ⊢
  generalize (q ^ 14; q ^ 80)_∞ = a14 at h0 ha14 ⊢
  generalize (q ^ 15; q ^ 80)_∞ = a15 at h0 ha15 ⊢
  generalize (q ^ 16; q ^ 80)_∞ = a16 at h0 ha16 ⊢
  generalize (q ^ 18; q ^ 80)_∞ = a18 at h0 ha18 ⊢
  generalize (q ^ 20; q ^ 80)_∞ = a20 at h0 ha20 ⊢
  generalize (q ^ 22; q ^ 80)_∞ = a22 at h0 ha22 ⊢
  generalize (q ^ 24; q ^ 80)_∞ = a24 at h0 ha24 ⊢
  generalize (q ^ 25; q ^ 80)_∞ = a25 at h0 ha25 ⊢
  generalize (q ^ 26; q ^ 80)_∞ = a26 at h0 ha26 ⊢
  generalize (q ^ 27; q ^ 80)_∞ = a27 at h0 ha27 ⊢
  generalize (q ^ 28; q ^ 80)_∞ = a28 at h0 ha28 ⊢
  generalize (q ^ 32; q ^ 80)_∞ = a32 at h0 ha32 ⊢
  generalize (q ^ 33; q ^ 80)_∞ = a33 at h0 ha33 ⊢
  generalize (q ^ 35; q ^ 80)_∞ = a35 at h0 ha35 ⊢
  generalize (q ^ 36; q ^ 80)_∞ = a36 at h0 ha36 ⊢
  generalize (q ^ 38; q ^ 80)_∞ = a38 at h0 ha38 ⊢
  generalize (q ^ 40; q ^ 80)_∞ = a40 at h0 ha40 ⊢
  generalize (q ^ 42; q ^ 80)_∞ = a42 at h0 ha42 ⊢
  generalize (q ^ 44; q ^ 80)_∞ = a44 at h0 ha44 ⊢
  generalize (q ^ 45; q ^ 80)_∞ = a45 at h0 ha45 ⊢
  generalize (q ^ 47; q ^ 80)_∞ = a47 at h0 ha47 ⊢
  generalize (q ^ 48; q ^ 80)_∞ = a48 at h0 ha48 ⊢
  generalize (q ^ 52; q ^ 80)_∞ = a52 at h0 ha52 ⊢
  generalize (q ^ 53; q ^ 80)_∞ = a53 at h0 ha53 ⊢
  generalize (q ^ 54; q ^ 80)_∞ = a54 at h0 ha54 ⊢
  generalize (q ^ 55; q ^ 80)_∞ = a55 at h0 ha55 ⊢
  generalize (q ^ 56; q ^ 80)_∞ = a56 at h0 ha56 ⊢
  generalize (q ^ 58; q ^ 80)_∞ = a58 at h0 ha58 ⊢
  generalize (q ^ 60; q ^ 80)_∞ = a60 at h0 ha60 ⊢
  generalize (q ^ 62; q ^ 80)_∞ = a62 at h0 ha62 ⊢
  generalize (q ^ 64; q ^ 80)_∞ = a64 at h0 ha64 ⊢
  generalize (q ^ 65; q ^ 80)_∞ = a65 at h0 ha65 ⊢
  generalize (q ^ 66; q ^ 80)_∞ = a66 at h0 ha66 ⊢
  generalize (q ^ 67; q ^ 80)_∞ = a67 at h0 ha67 ⊢
  generalize (q ^ 68; q ^ 80)_∞ = a68 at h0 ha68 ⊢
  generalize (q ^ 72; q ^ 80)_∞ = a72 at h0 ha72 ⊢
  generalize (q ^ 73; q ^ 80)_∞ = a73 at h0 ha73 ⊢
  generalize (q ^ 75; q ^ 80)_∞ = a75 at h0 ha75 ⊢
  generalize (q ^ 76; q ^ 80)_∞ = a76 at h0 ha76 ⊢
  generalize (q ^ 78; q ^ 80)_∞ = a78 at h0 ha78 ⊢
  generalize (q ^ 80; q ^ 80)_∞ = a80 at h0 ha80 ⊢
  linear_combination (norm := skip) (-1 : ℂ) * (a7 * a13 * a27 * a33 * a47 * a53 * a67 * a73) / (q ^
      9 * a14 * a26 * a40 ^ 2 * a54 * a66 * a80 ^ 2) * h0
  field_simp
  ring
theorem n77_aj7_E0 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_aj2_J q 20 1 9 * n77_aj2_J q 40 1 2 - n77_aj2_J q 20 1 1 * n77_aj2_J q 40 1 18 / q ^ 2 = -(q
        ^ 40; q ^ 40)_∞ * (q ^ 1; q ^ 1)_∞ * (q ^ 10; q ^ 10)_∞ / (q ^ 2 * n77_aj2_J q 10 1 4) := by
  have h0 := n77_aj7_prodSq hq0 hq (N := 20) (by norm_num) (s := 1) (t := 1) (by norm_num) (by
      norm_num) 11 2
  simp only [Nat.reduceMul, Nat.cast_ofNat, Int.reduceMul, Int.reduceAdd, Int.reduceSub,
      Int.reduceNeg, mul_one, one_mul, neg_mul, mul_neg, neg_neg, zpow_ofNat, zpow_one, n77_aj7_J0
      (N := 120) hq (by norm_num), mul_zero, zero_mul, sub_zero, add_zero] at h0
  have h1 := n77_aj7_prodSq hq0 hq (N := 20) (by norm_num) (s := 1) (t := 1) (by norm_num) (by
      norm_num) 19 18
  simp only [Nat.reduceMul, Nat.cast_ofNat, Int.reduceMul, Int.reduceAdd, Int.reduceSub,
      Int.reduceNeg, mul_one, one_mul, neg_mul, mul_neg, neg_neg, zpow_ofNat, zpow_one, n77_aj7_J0
      (N := 120) hq (by norm_num), mul_zero, zero_mul, sub_zero, add_zero] at h1
  have h2 := n77_aj7_dis2 hq0 hq (N := 15) (by norm_num) (s := -1) (by norm_num) 1
  simp only [Nat.reduceMul, Nat.cast_ofNat, Int.reduceMul, Int.reduceAdd, Int.reduceSub,
      Int.reduceNeg, mul_one, one_mul, neg_mul, mul_neg, neg_neg, zpow_ofNat, zpow_one, mul_zero,
      zero_mul, sub_zero, add_zero] at h2
  have h3 := n77_aj7_dis2 hq0 hq (N := 15) (by norm_num) (s := -1) (by norm_num) 4
  simp only [Nat.reduceMul, Nat.cast_ofNat, Int.reduceMul, Int.reduceAdd, Int.reduceSub,
      Int.reduceNeg, mul_one, one_mul, neg_mul, mul_neg, neg_neg, zpow_ofNat, zpow_one, mul_zero,
      zero_mul, sub_zero, add_zero] at h3
  have h4 := n77_aj7_quint hq0 hq (N := 5) (by norm_num) 2
  simp only [Nat.reduceMul, Nat.cast_ofNat, Int.reduceMul, Int.reduceAdd, Int.reduceSub,
      Int.reduceNeg, mul_one, one_mul, neg_mul, mul_neg, neg_neg, zpow_ofNat, zpow_one, mul_zero,
      zero_mul, sub_zero, add_zero] at h4
  simp only [n77_aj7_redN hq0 hq (N := 15) (by norm_num) (s := -1) (by norm_num) 1 1 (m := 16) (by
      norm_num) 1 (by norm_num) 1 (by norm_num [zChoose2]),
    n77_aj7_redN hq0 hq (N := 60) (by norm_num) (s := -1) (by norm_num) 1 17 (m := 77) (by norm_num)
        1 (by norm_num) 17 (by norm_num [zChoose2]),
    n77_aj7_redN hq0 hq (N := 120) (by norm_num) (s := 1) (by norm_num) (-1) 80 (m := (-40)) (by
        norm_num) (-1) (by norm_num) 40 (by norm_num [zChoose2])] at *
  simp only [n77_aj2_J_pos hq0 (N := 10) (m := 4) 4 6 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 15) (m := 1) 1 14 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 15) (m := 4) 4 11 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 1) 1 19 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 9) 9 11 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 11) 11 9 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 19) 19 1 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 40) (m := 2) 2 38 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 40) (m := 18) 18 22 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 13) 13 47 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 17) 17 43 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 23) 23 37 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 37) 37 23 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 47) 47 13 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 53) 53 7 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 120) (m := 40) 40 80 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 120) (m := 80) 80 40 (by norm_num) (by norm_num)] at *
  simp only [n77_aj2_negsplit hq (N := 15) (by norm_num) (r := 1) (by norm_num) 30 2 16 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 15) (by norm_num) (r := 4) (by norm_num) 30 8 19 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 7) (by norm_num) 120 14 67 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 15) (by norm_num) (r := 11) (by norm_num) 30 22 26 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 13) (by norm_num) 120 26 73 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 15) (by norm_num) (r := 14) (by norm_num) 30 28 29 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 17) (by norm_num) 120 34 77 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 23) (by norm_num) 120 46 83 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 37) (by norm_num) 120 74 97 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 43) (by norm_num) 120 86 103 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 47) (by norm_num) 120 94 107 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 53) (by norm_num) 120 106 113 rfl rfl rfl] at
        *
  simp only [n77_aj2_dis hq (m := 1) (by norm_num) 1 120 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 1 12 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 1 6 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 1 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 5) (by norm_num) 2 24 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 2 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 2 3 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 5) (by norm_num) 3 24 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 4 12 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 4 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 5) (by norm_num) 5 24 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 6 12 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 8 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 9 12 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 9 6 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 10 12 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 11 6 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 11 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 14 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 15) (by norm_num) 15 8 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 16 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 18 3 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 19 6 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 19 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 20 6 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 22 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 22 3 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 26 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 28 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 29 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 38 3 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 40 3 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 60 2 120 (by norm_num) rfl] at *
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul, Nat.reduceAdd]
      at *
  have ha1 := n77_aj2_atom_ne hq (r := 1) (M := 120) (by norm_num) (by norm_num)
  have ha2 := n77_aj2_atom_ne hq (r := 2) (M := 120) (by norm_num) (by norm_num)
  have ha3 := n77_aj2_atom_ne hq (r := 3) (M := 120) (by norm_num) (by norm_num)
  have ha4 := n77_aj2_atom_ne hq (r := 4) (M := 120) (by norm_num) (by norm_num)
  have ha5 := n77_aj2_atom_ne hq (r := 5) (M := 120) (by norm_num) (by norm_num)
  have ha6 := n77_aj2_atom_ne hq (r := 6) (M := 120) (by norm_num) (by norm_num)
  have ha7 := n77_aj2_atom_ne hq (r := 7) (M := 120) (by norm_num) (by norm_num)
  have ha8 := n77_aj2_atom_ne hq (r := 8) (M := 120) (by norm_num) (by norm_num)
  have ha9 := n77_aj2_atom_ne hq (r := 9) (M := 120) (by norm_num) (by norm_num)
  have ha10 := n77_aj2_atom_ne hq (r := 10) (M := 120) (by norm_num) (by norm_num)
  have ha11 := n77_aj2_atom_ne hq (r := 11) (M := 120) (by norm_num) (by norm_num)
  have ha12 := n77_aj2_atom_ne hq (r := 12) (M := 120) (by norm_num) (by norm_num)
  have ha13 := n77_aj2_atom_ne hq (r := 13) (M := 120) (by norm_num) (by norm_num)
  have ha14 := n77_aj2_atom_ne hq (r := 14) (M := 120) (by norm_num) (by norm_num)
  have ha15 := n77_aj2_atom_ne hq (r := 15) (M := 120) (by norm_num) (by norm_num)
  have ha16 := n77_aj2_atom_ne hq (r := 16) (M := 120) (by norm_num) (by norm_num)
  have ha17 := n77_aj2_atom_ne hq (r := 17) (M := 120) (by norm_num) (by norm_num)
  have ha18 := n77_aj2_atom_ne hq (r := 18) (M := 120) (by norm_num) (by norm_num)
  have ha19 := n77_aj2_atom_ne hq (r := 19) (M := 120) (by norm_num) (by norm_num)
  have ha20 := n77_aj2_atom_ne hq (r := 20) (M := 120) (by norm_num) (by norm_num)
  have ha21 := n77_aj2_atom_ne hq (r := 21) (M := 120) (by norm_num) (by norm_num)
  have ha22 := n77_aj2_atom_ne hq (r := 22) (M := 120) (by norm_num) (by norm_num)
  have ha23 := n77_aj2_atom_ne hq (r := 23) (M := 120) (by norm_num) (by norm_num)
  have ha24 := n77_aj2_atom_ne hq (r := 24) (M := 120) (by norm_num) (by norm_num)
  have ha25 := n77_aj2_atom_ne hq (r := 25) (M := 120) (by norm_num) (by norm_num)
  have ha26 := n77_aj2_atom_ne hq (r := 26) (M := 120) (by norm_num) (by norm_num)
  have ha27 := n77_aj2_atom_ne hq (r := 27) (M := 120) (by norm_num) (by norm_num)
  have ha28 := n77_aj2_atom_ne hq (r := 28) (M := 120) (by norm_num) (by norm_num)
  have ha29 := n77_aj2_atom_ne hq (r := 29) (M := 120) (by norm_num) (by norm_num)
  have ha30 := n77_aj2_atom_ne hq (r := 30) (M := 120) (by norm_num) (by norm_num)
  have ha31 := n77_aj2_atom_ne hq (r := 31) (M := 120) (by norm_num) (by norm_num)
  have ha32 := n77_aj2_atom_ne hq (r := 32) (M := 120) (by norm_num) (by norm_num)
  have ha33 := n77_aj2_atom_ne hq (r := 33) (M := 120) (by norm_num) (by norm_num)
  have ha34 := n77_aj2_atom_ne hq (r := 34) (M := 120) (by norm_num) (by norm_num)
  have ha35 := n77_aj2_atom_ne hq (r := 35) (M := 120) (by norm_num) (by norm_num)
  have ha36 := n77_aj2_atom_ne hq (r := 36) (M := 120) (by norm_num) (by norm_num)
  have ha37 := n77_aj2_atom_ne hq (r := 37) (M := 120) (by norm_num) (by norm_num)
  have ha38 := n77_aj2_atom_ne hq (r := 38) (M := 120) (by norm_num) (by norm_num)
  have ha39 := n77_aj2_atom_ne hq (r := 39) (M := 120) (by norm_num) (by norm_num)
  have ha40 := n77_aj2_atom_ne hq (r := 40) (M := 120) (by norm_num) (by norm_num)
  have ha41 := n77_aj2_atom_ne hq (r := 41) (M := 120) (by norm_num) (by norm_num)
  have ha42 := n77_aj2_atom_ne hq (r := 42) (M := 120) (by norm_num) (by norm_num)
  have ha43 := n77_aj2_atom_ne hq (r := 43) (M := 120) (by norm_num) (by norm_num)
  have ha44 := n77_aj2_atom_ne hq (r := 44) (M := 120) (by norm_num) (by norm_num)
  have ha45 := n77_aj2_atom_ne hq (r := 45) (M := 120) (by norm_num) (by norm_num)
  have ha46 := n77_aj2_atom_ne hq (r := 46) (M := 120) (by norm_num) (by norm_num)
  have ha47 := n77_aj2_atom_ne hq (r := 47) (M := 120) (by norm_num) (by norm_num)
  have ha48 := n77_aj2_atom_ne hq (r := 48) (M := 120) (by norm_num) (by norm_num)
  have ha49 := n77_aj2_atom_ne hq (r := 49) (M := 120) (by norm_num) (by norm_num)
  have ha50 := n77_aj2_atom_ne hq (r := 50) (M := 120) (by norm_num) (by norm_num)
  have ha51 := n77_aj2_atom_ne hq (r := 51) (M := 120) (by norm_num) (by norm_num)
  have ha52 := n77_aj2_atom_ne hq (r := 52) (M := 120) (by norm_num) (by norm_num)
  have ha53 := n77_aj2_atom_ne hq (r := 53) (M := 120) (by norm_num) (by norm_num)
  have ha54 := n77_aj2_atom_ne hq (r := 54) (M := 120) (by norm_num) (by norm_num)
  have ha55 := n77_aj2_atom_ne hq (r := 55) (M := 120) (by norm_num) (by norm_num)
  have ha56 := n77_aj2_atom_ne hq (r := 56) (M := 120) (by norm_num) (by norm_num)
  have ha57 := n77_aj2_atom_ne hq (r := 57) (M := 120) (by norm_num) (by norm_num)
  have ha58 := n77_aj2_atom_ne hq (r := 58) (M := 120) (by norm_num) (by norm_num)
  have ha59 := n77_aj2_atom_ne hq (r := 59) (M := 120) (by norm_num) (by norm_num)
  have ha60 := n77_aj2_atom_ne hq (r := 60) (M := 120) (by norm_num) (by norm_num)
  have ha61 := n77_aj2_atom_ne hq (r := 61) (M := 120) (by norm_num) (by norm_num)
  have ha62 := n77_aj2_atom_ne hq (r := 62) (M := 120) (by norm_num) (by norm_num)
  have ha63 := n77_aj2_atom_ne hq (r := 63) (M := 120) (by norm_num) (by norm_num)
  have ha64 := n77_aj2_atom_ne hq (r := 64) (M := 120) (by norm_num) (by norm_num)
  have ha65 := n77_aj2_atom_ne hq (r := 65) (M := 120) (by norm_num) (by norm_num)
  have ha66 := n77_aj2_atom_ne hq (r := 66) (M := 120) (by norm_num) (by norm_num)
  have ha67 := n77_aj2_atom_ne hq (r := 67) (M := 120) (by norm_num) (by norm_num)
  have ha68 := n77_aj2_atom_ne hq (r := 68) (M := 120) (by norm_num) (by norm_num)
  have ha69 := n77_aj2_atom_ne hq (r := 69) (M := 120) (by norm_num) (by norm_num)
  have ha70 := n77_aj2_atom_ne hq (r := 70) (M := 120) (by norm_num) (by norm_num)
  have ha71 := n77_aj2_atom_ne hq (r := 71) (M := 120) (by norm_num) (by norm_num)
  have ha72 := n77_aj2_atom_ne hq (r := 72) (M := 120) (by norm_num) (by norm_num)
  have ha73 := n77_aj2_atom_ne hq (r := 73) (M := 120) (by norm_num) (by norm_num)
  have ha74 := n77_aj2_atom_ne hq (r := 74) (M := 120) (by norm_num) (by norm_num)
  have ha75 := n77_aj2_atom_ne hq (r := 75) (M := 120) (by norm_num) (by norm_num)
  have ha76 := n77_aj2_atom_ne hq (r := 76) (M := 120) (by norm_num) (by norm_num)
  have ha77 := n77_aj2_atom_ne hq (r := 77) (M := 120) (by norm_num) (by norm_num)
  have ha78 := n77_aj2_atom_ne hq (r := 78) (M := 120) (by norm_num) (by norm_num)
  have ha79 := n77_aj2_atom_ne hq (r := 79) (M := 120) (by norm_num) (by norm_num)
  have ha80 := n77_aj2_atom_ne hq (r := 80) (M := 120) (by norm_num) (by norm_num)
  have ha81 := n77_aj2_atom_ne hq (r := 81) (M := 120) (by norm_num) (by norm_num)
  have ha82 := n77_aj2_atom_ne hq (r := 82) (M := 120) (by norm_num) (by norm_num)
  have ha83 := n77_aj2_atom_ne hq (r := 83) (M := 120) (by norm_num) (by norm_num)
  have ha84 := n77_aj2_atom_ne hq (r := 84) (M := 120) (by norm_num) (by norm_num)
  have ha85 := n77_aj2_atom_ne hq (r := 85) (M := 120) (by norm_num) (by norm_num)
  have ha86 := n77_aj2_atom_ne hq (r := 86) (M := 120) (by norm_num) (by norm_num)
  have ha87 := n77_aj2_atom_ne hq (r := 87) (M := 120) (by norm_num) (by norm_num)
  have ha88 := n77_aj2_atom_ne hq (r := 88) (M := 120) (by norm_num) (by norm_num)
  have ha89 := n77_aj2_atom_ne hq (r := 89) (M := 120) (by norm_num) (by norm_num)
  have ha90 := n77_aj2_atom_ne hq (r := 90) (M := 120) (by norm_num) (by norm_num)
  have ha91 := n77_aj2_atom_ne hq (r := 91) (M := 120) (by norm_num) (by norm_num)
  have ha92 := n77_aj2_atom_ne hq (r := 92) (M := 120) (by norm_num) (by norm_num)
  have ha93 := n77_aj2_atom_ne hq (r := 93) (M := 120) (by norm_num) (by norm_num)
  have ha94 := n77_aj2_atom_ne hq (r := 94) (M := 120) (by norm_num) (by norm_num)
  have ha95 := n77_aj2_atom_ne hq (r := 95) (M := 120) (by norm_num) (by norm_num)
  have ha96 := n77_aj2_atom_ne hq (r := 96) (M := 120) (by norm_num) (by norm_num)
  have ha97 := n77_aj2_atom_ne hq (r := 97) (M := 120) (by norm_num) (by norm_num)
  have ha98 := n77_aj2_atom_ne hq (r := 98) (M := 120) (by norm_num) (by norm_num)
  have ha99 := n77_aj2_atom_ne hq (r := 99) (M := 120) (by norm_num) (by norm_num)
  have ha100 := n77_aj2_atom_ne hq (r := 100) (M := 120) (by norm_num) (by norm_num)
  have ha101 := n77_aj2_atom_ne hq (r := 101) (M := 120) (by norm_num) (by norm_num)
  have ha102 := n77_aj2_atom_ne hq (r := 102) (M := 120) (by norm_num) (by norm_num)
  have ha103 := n77_aj2_atom_ne hq (r := 103) (M := 120) (by norm_num) (by norm_num)
  have ha104 := n77_aj2_atom_ne hq (r := 104) (M := 120) (by norm_num) (by norm_num)
  have ha105 := n77_aj2_atom_ne hq (r := 105) (M := 120) (by norm_num) (by norm_num)
  have ha106 := n77_aj2_atom_ne hq (r := 106) (M := 120) (by norm_num) (by norm_num)
  have ha107 := n77_aj2_atom_ne hq (r := 107) (M := 120) (by norm_num) (by norm_num)
  have ha108 := n77_aj2_atom_ne hq (r := 108) (M := 120) (by norm_num) (by norm_num)
  have ha109 := n77_aj2_atom_ne hq (r := 109) (M := 120) (by norm_num) (by norm_num)
  have ha110 := n77_aj2_atom_ne hq (r := 110) (M := 120) (by norm_num) (by norm_num)
  have ha111 := n77_aj2_atom_ne hq (r := 111) (M := 120) (by norm_num) (by norm_num)
  have ha112 := n77_aj2_atom_ne hq (r := 112) (M := 120) (by norm_num) (by norm_num)
  have ha113 := n77_aj2_atom_ne hq (r := 113) (M := 120) (by norm_num) (by norm_num)
  have ha114 := n77_aj2_atom_ne hq (r := 114) (M := 120) (by norm_num) (by norm_num)
  have ha115 := n77_aj2_atom_ne hq (r := 115) (M := 120) (by norm_num) (by norm_num)
  have ha116 := n77_aj2_atom_ne hq (r := 116) (M := 120) (by norm_num) (by norm_num)
  have ha117 := n77_aj2_atom_ne hq (r := 117) (M := 120) (by norm_num) (by norm_num)
  have ha118 := n77_aj2_atom_ne hq (r := 118) (M := 120) (by norm_num) (by norm_num)
  have ha119 := n77_aj2_atom_ne hq (r := 119) (M := 120) (by norm_num) (by norm_num)
  have ha120 := n77_aj2_atom_ne hq (r := 120) (M := 120) (by norm_num) (by norm_num)
  generalize (q ^ 1; q ^ 120)_∞ = a1 at h0 h1 h2 h3 h4 ha1 ⊢
  generalize (q ^ 2; q ^ 120)_∞ = a2 at h0 h1 h2 h3 h4 ha2 ⊢
  generalize (q ^ 3; q ^ 120)_∞ = a3 at h0 h1 h2 h3 h4 ha3 ⊢
  generalize (q ^ 4; q ^ 120)_∞ = a4 at h0 h1 h2 h3 h4 ha4 ⊢
  generalize (q ^ 5; q ^ 120)_∞ = a5 at h0 h1 h2 h3 h4 ha5 ⊢
  generalize (q ^ 6; q ^ 120)_∞ = a6 at h0 h1 h2 h3 h4 ha6 ⊢
  generalize (q ^ 7; q ^ 120)_∞ = a7 at h0 h1 h2 h3 h4 ha7 ⊢
  generalize (q ^ 8; q ^ 120)_∞ = a8 at h0 h1 h2 h3 h4 ha8 ⊢
  generalize (q ^ 9; q ^ 120)_∞ = a9 at h0 h1 h2 h3 h4 ha9 ⊢
  generalize (q ^ 10; q ^ 120)_∞ = a10 at h0 h1 h2 h3 h4 ha10 ⊢
  generalize (q ^ 11; q ^ 120)_∞ = a11 at h0 h1 h2 h3 h4 ha11 ⊢
  generalize (q ^ 12; q ^ 120)_∞ = a12 at h0 h1 h2 h3 h4 ha12 ⊢
  generalize (q ^ 13; q ^ 120)_∞ = a13 at h0 h1 h2 h3 h4 ha13 ⊢
  generalize (q ^ 14; q ^ 120)_∞ = a14 at h0 h1 h2 h3 h4 ha14 ⊢
  generalize (q ^ 15; q ^ 120)_∞ = a15 at h0 h1 h2 h3 h4 ha15 ⊢
  generalize (q ^ 16; q ^ 120)_∞ = a16 at h0 h1 h2 h3 h4 ha16 ⊢
  generalize (q ^ 17; q ^ 120)_∞ = a17 at h0 h1 h2 h3 h4 ha17 ⊢
  generalize (q ^ 18; q ^ 120)_∞ = a18 at h0 h1 h2 h3 h4 ha18 ⊢
  generalize (q ^ 19; q ^ 120)_∞ = a19 at h0 h1 h2 h3 h4 ha19 ⊢
  generalize (q ^ 20; q ^ 120)_∞ = a20 at h0 h1 h2 h3 h4 ha20 ⊢
  generalize (q ^ 21; q ^ 120)_∞ = a21 at h0 h1 h2 h3 h4 ha21 ⊢
  generalize (q ^ 22; q ^ 120)_∞ = a22 at h0 h1 h2 h3 h4 ha22 ⊢
  generalize (q ^ 23; q ^ 120)_∞ = a23 at h0 h1 h2 h3 h4 ha23 ⊢
  generalize (q ^ 24; q ^ 120)_∞ = a24 at h0 h1 h2 h3 h4 ha24 ⊢
  generalize (q ^ 25; q ^ 120)_∞ = a25 at h0 h1 h2 h3 h4 ha25 ⊢
  generalize (q ^ 26; q ^ 120)_∞ = a26 at h0 h1 h2 h3 h4 ha26 ⊢
  generalize (q ^ 27; q ^ 120)_∞ = a27 at h0 h1 h2 h3 h4 ha27 ⊢
  generalize (q ^ 28; q ^ 120)_∞ = a28 at h0 h1 h2 h3 h4 ha28 ⊢
  generalize (q ^ 29; q ^ 120)_∞ = a29 at h0 h1 h2 h3 h4 ha29 ⊢
  generalize (q ^ 30; q ^ 120)_∞ = a30 at h0 h1 h2 h3 h4 ha30 ⊢
  generalize (q ^ 31; q ^ 120)_∞ = a31 at h0 h1 h2 h3 h4 ha31 ⊢
  generalize (q ^ 32; q ^ 120)_∞ = a32 at h0 h1 h2 h3 h4 ha32 ⊢
  generalize (q ^ 33; q ^ 120)_∞ = a33 at h0 h1 h2 h3 h4 ha33 ⊢
  generalize (q ^ 34; q ^ 120)_∞ = a34 at h0 h1 h2 h3 h4 ha34 ⊢
  generalize (q ^ 35; q ^ 120)_∞ = a35 at h0 h1 h2 h3 h4 ha35 ⊢
  generalize (q ^ 36; q ^ 120)_∞ = a36 at h0 h1 h2 h3 h4 ha36 ⊢
  generalize (q ^ 37; q ^ 120)_∞ = a37 at h0 h1 h2 h3 h4 ha37 ⊢
  generalize (q ^ 38; q ^ 120)_∞ = a38 at h0 h1 h2 h3 h4 ha38 ⊢
  generalize (q ^ 39; q ^ 120)_∞ = a39 at h0 h1 h2 h3 h4 ha39 ⊢
  generalize (q ^ 40; q ^ 120)_∞ = a40 at h0 h1 h2 h3 h4 ha40 ⊢
  generalize (q ^ 41; q ^ 120)_∞ = a41 at h0 h1 h2 h3 h4 ha41 ⊢
  generalize (q ^ 42; q ^ 120)_∞ = a42 at h0 h1 h2 h3 h4 ha42 ⊢
  generalize (q ^ 43; q ^ 120)_∞ = a43 at h0 h1 h2 h3 h4 ha43 ⊢
  generalize (q ^ 44; q ^ 120)_∞ = a44 at h0 h1 h2 h3 h4 ha44 ⊢
  generalize (q ^ 45; q ^ 120)_∞ = a45 at h0 h1 h2 h3 h4 ha45 ⊢
  generalize (q ^ 46; q ^ 120)_∞ = a46 at h0 h1 h2 h3 h4 ha46 ⊢
  generalize (q ^ 47; q ^ 120)_∞ = a47 at h0 h1 h2 h3 h4 ha47 ⊢
  generalize (q ^ 48; q ^ 120)_∞ = a48 at h0 h1 h2 h3 h4 ha48 ⊢
  generalize (q ^ 49; q ^ 120)_∞ = a49 at h0 h1 h2 h3 h4 ha49 ⊢
  generalize (q ^ 50; q ^ 120)_∞ = a50 at h0 h1 h2 h3 h4 ha50 ⊢
  generalize (q ^ 51; q ^ 120)_∞ = a51 at h0 h1 h2 h3 h4 ha51 ⊢
  generalize (q ^ 52; q ^ 120)_∞ = a52 at h0 h1 h2 h3 h4 ha52 ⊢
  generalize (q ^ 53; q ^ 120)_∞ = a53 at h0 h1 h2 h3 h4 ha53 ⊢
  generalize (q ^ 54; q ^ 120)_∞ = a54 at h0 h1 h2 h3 h4 ha54 ⊢
  generalize (q ^ 55; q ^ 120)_∞ = a55 at h0 h1 h2 h3 h4 ha55 ⊢
  generalize (q ^ 56; q ^ 120)_∞ = a56 at h0 h1 h2 h3 h4 ha56 ⊢
  generalize (q ^ 57; q ^ 120)_∞ = a57 at h0 h1 h2 h3 h4 ha57 ⊢
  generalize (q ^ 58; q ^ 120)_∞ = a58 at h0 h1 h2 h3 h4 ha58 ⊢
  generalize (q ^ 59; q ^ 120)_∞ = a59 at h0 h1 h2 h3 h4 ha59 ⊢
  generalize (q ^ 60; q ^ 120)_∞ = a60 at h0 h1 h2 h3 h4 ha60 ⊢
  generalize (q ^ 61; q ^ 120)_∞ = a61 at h0 h1 h2 h3 h4 ha61 ⊢
  generalize (q ^ 62; q ^ 120)_∞ = a62 at h0 h1 h2 h3 h4 ha62 ⊢
  generalize (q ^ 63; q ^ 120)_∞ = a63 at h0 h1 h2 h3 h4 ha63 ⊢
  generalize (q ^ 64; q ^ 120)_∞ = a64 at h0 h1 h2 h3 h4 ha64 ⊢
  generalize (q ^ 65; q ^ 120)_∞ = a65 at h0 h1 h2 h3 h4 ha65 ⊢
  generalize (q ^ 66; q ^ 120)_∞ = a66 at h0 h1 h2 h3 h4 ha66 ⊢
  generalize (q ^ 67; q ^ 120)_∞ = a67 at h0 h1 h2 h3 h4 ha67 ⊢
  generalize (q ^ 68; q ^ 120)_∞ = a68 at h0 h1 h2 h3 h4 ha68 ⊢
  generalize (q ^ 69; q ^ 120)_∞ = a69 at h0 h1 h2 h3 h4 ha69 ⊢
  generalize (q ^ 70; q ^ 120)_∞ = a70 at h0 h1 h2 h3 h4 ha70 ⊢
  generalize (q ^ 71; q ^ 120)_∞ = a71 at h0 h1 h2 h3 h4 ha71 ⊢
  generalize (q ^ 72; q ^ 120)_∞ = a72 at h0 h1 h2 h3 h4 ha72 ⊢
  generalize (q ^ 73; q ^ 120)_∞ = a73 at h0 h1 h2 h3 h4 ha73 ⊢
  generalize (q ^ 74; q ^ 120)_∞ = a74 at h0 h1 h2 h3 h4 ha74 ⊢
  generalize (q ^ 75; q ^ 120)_∞ = a75 at h0 h1 h2 h3 h4 ha75 ⊢
  generalize (q ^ 76; q ^ 120)_∞ = a76 at h0 h1 h2 h3 h4 ha76 ⊢
  generalize (q ^ 77; q ^ 120)_∞ = a77 at h0 h1 h2 h3 h4 ha77 ⊢
  generalize (q ^ 78; q ^ 120)_∞ = a78 at h0 h1 h2 h3 h4 ha78 ⊢
  generalize (q ^ 79; q ^ 120)_∞ = a79 at h0 h1 h2 h3 h4 ha79 ⊢
  generalize (q ^ 80; q ^ 120)_∞ = a80 at h0 h1 h2 h3 h4 ha80 ⊢
  generalize (q ^ 81; q ^ 120)_∞ = a81 at h0 h1 h2 h3 h4 ha81 ⊢
  generalize (q ^ 82; q ^ 120)_∞ = a82 at h0 h1 h2 h3 h4 ha82 ⊢
  generalize (q ^ 83; q ^ 120)_∞ = a83 at h0 h1 h2 h3 h4 ha83 ⊢
  generalize (q ^ 84; q ^ 120)_∞ = a84 at h0 h1 h2 h3 h4 ha84 ⊢
  generalize (q ^ 85; q ^ 120)_∞ = a85 at h0 h1 h2 h3 h4 ha85 ⊢
  generalize (q ^ 86; q ^ 120)_∞ = a86 at h0 h1 h2 h3 h4 ha86 ⊢
  generalize (q ^ 87; q ^ 120)_∞ = a87 at h0 h1 h2 h3 h4 ha87 ⊢
  generalize (q ^ 88; q ^ 120)_∞ = a88 at h0 h1 h2 h3 h4 ha88 ⊢
  generalize (q ^ 89; q ^ 120)_∞ = a89 at h0 h1 h2 h3 h4 ha89 ⊢
  generalize (q ^ 90; q ^ 120)_∞ = a90 at h0 h1 h2 h3 h4 ha90 ⊢
  generalize (q ^ 91; q ^ 120)_∞ = a91 at h0 h1 h2 h3 h4 ha91 ⊢
  generalize (q ^ 92; q ^ 120)_∞ = a92 at h0 h1 h2 h3 h4 ha92 ⊢
  generalize (q ^ 93; q ^ 120)_∞ = a93 at h0 h1 h2 h3 h4 ha93 ⊢
  generalize (q ^ 94; q ^ 120)_∞ = a94 at h0 h1 h2 h3 h4 ha94 ⊢
  generalize (q ^ 95; q ^ 120)_∞ = a95 at h0 h1 h2 h3 h4 ha95 ⊢
  generalize (q ^ 96; q ^ 120)_∞ = a96 at h0 h1 h2 h3 h4 ha96 ⊢
  generalize (q ^ 97; q ^ 120)_∞ = a97 at h0 h1 h2 h3 h4 ha97 ⊢
  generalize (q ^ 98; q ^ 120)_∞ = a98 at h0 h1 h2 h3 h4 ha98 ⊢
  generalize (q ^ 99; q ^ 120)_∞ = a99 at h0 h1 h2 h3 h4 ha99 ⊢
  generalize (q ^ 100; q ^ 120)_∞ = a100 at h0 h1 h2 h3 h4 ha100 ⊢
  generalize (q ^ 101; q ^ 120)_∞ = a101 at h0 h1 h2 h3 h4 ha101 ⊢
  generalize (q ^ 102; q ^ 120)_∞ = a102 at h0 h1 h2 h3 h4 ha102 ⊢
  generalize (q ^ 103; q ^ 120)_∞ = a103 at h0 h1 h2 h3 h4 ha103 ⊢
  generalize (q ^ 104; q ^ 120)_∞ = a104 at h0 h1 h2 h3 h4 ha104 ⊢
  generalize (q ^ 105; q ^ 120)_∞ = a105 at h0 h1 h2 h3 h4 ha105 ⊢
  generalize (q ^ 106; q ^ 120)_∞ = a106 at h0 h1 h2 h3 h4 ha106 ⊢
  generalize (q ^ 107; q ^ 120)_∞ = a107 at h0 h1 h2 h3 h4 ha107 ⊢
  generalize (q ^ 108; q ^ 120)_∞ = a108 at h0 h1 h2 h3 h4 ha108 ⊢
  generalize (q ^ 109; q ^ 120)_∞ = a109 at h0 h1 h2 h3 h4 ha109 ⊢
  generalize (q ^ 110; q ^ 120)_∞ = a110 at h0 h1 h2 h3 h4 ha110 ⊢
  generalize (q ^ 111; q ^ 120)_∞ = a111 at h0 h1 h2 h3 h4 ha111 ⊢
  generalize (q ^ 112; q ^ 120)_∞ = a112 at h0 h1 h2 h3 h4 ha112 ⊢
  generalize (q ^ 113; q ^ 120)_∞ = a113 at h0 h1 h2 h3 h4 ha113 ⊢
  generalize (q ^ 114; q ^ 120)_∞ = a114 at h0 h1 h2 h3 h4 ha114 ⊢
  generalize (q ^ 115; q ^ 120)_∞ = a115 at h0 h1 h2 h3 h4 ha115 ⊢
  generalize (q ^ 116; q ^ 120)_∞ = a116 at h0 h1 h2 h3 h4 ha116 ⊢
  generalize (q ^ 117; q ^ 120)_∞ = a117 at h0 h1 h2 h3 h4 ha117 ⊢
  generalize (q ^ 118; q ^ 120)_∞ = a118 at h0 h1 h2 h3 h4 ha118 ⊢
  generalize (q ^ 119; q ^ 120)_∞ = a119 at h0 h1 h2 h3 h4 ha119 ⊢
  generalize (q ^ 120; q ^ 120)_∞ = a120 at h0 h1 h2 h3 h4 ha120 ⊢
  linear_combination (norm := skip) (1 : ℂ) * h0 + (-1 : ℂ) / (q ^ 2) * h1 + (-1 : ℂ) * (a40 * a80 *
      a120) / (q ^ 1) * h2 + (1 : ℂ) * (a40 * a80 * a120) / (q ^ 2) * h3 + (-1 : ℂ) * (a40 * a80 *
      a120) / (q ^ 2) * h4
  field_simp
  ring
theorem n77_aj7_E1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_aj2_J q 20 1 7 * n77_aj2_J q 40 1 6 - n77_aj2_J q 20 1 3 * n77_aj2_J q 40 1 14 / q ^ 1 = -(q
        ^ 40; q ^ 40)_∞ * (q ^ 1; q ^ 1)_∞ * (q ^ 10; q ^ 10)_∞ / (q ^ 1 * n77_aj2_J q 10 1 2) := by
  have h0 := n77_aj7_prodSq hq0 hq (N := 20) (by norm_num) (s := 1) (t := 1) (by norm_num) (by
      norm_num) 13 6
  simp only [Nat.reduceMul, Nat.cast_ofNat, Int.reduceMul, Int.reduceAdd, Int.reduceSub,
      Int.reduceNeg, mul_one, one_mul, neg_mul, mul_neg, neg_neg, zpow_ofNat, zpow_one, n77_aj7_J0
      (N := 120) hq (by norm_num), mul_zero, zero_mul, sub_zero, add_zero] at h0
  have h1 := n77_aj7_prodSq hq0 hq (N := 20) (by norm_num) (s := 1) (t := 1) (by norm_num) (by
      norm_num) 17 14
  simp only [Nat.reduceMul, Nat.cast_ofNat, Int.reduceMul, Int.reduceAdd, Int.reduceSub,
      Int.reduceNeg, mul_one, one_mul, neg_mul, mul_neg, neg_neg, zpow_ofNat, zpow_one, n77_aj7_J0
      (N := 120) hq (by norm_num), mul_zero, zero_mul, sub_zero, add_zero] at h1
  have h2 := n77_aj7_dis2 hq0 hq (N := 15) (by norm_num) (s := -1) (by norm_num) 2
  simp only [Nat.reduceMul, Nat.cast_ofNat, Int.reduceMul, Int.reduceAdd, Int.reduceSub,
      Int.reduceNeg, mul_one, one_mul, neg_mul, mul_neg, neg_neg, zpow_ofNat, zpow_one, mul_zero,
      zero_mul, sub_zero, add_zero] at h2
  have h3 := n77_aj7_dis2 hq0 hq (N := 15) (by norm_num) (s := -1) (by norm_num) 7
  simp only [Nat.reduceMul, Nat.cast_ofNat, Int.reduceMul, Int.reduceAdd, Int.reduceSub,
      Int.reduceNeg, mul_one, one_mul, neg_mul, mul_neg, neg_neg, zpow_ofNat, zpow_one, mul_zero,
      zero_mul, sub_zero, add_zero] at h3
  have h4 := n77_aj7_quint hq0 hq (N := 5) (by norm_num) 1
  simp only [Nat.reduceMul, Nat.cast_ofNat, Int.reduceMul, Int.reduceAdd, Int.reduceSub,
      Int.reduceNeg, mul_one, one_mul, neg_mul, mul_neg, neg_neg, zpow_ofNat, zpow_one, mul_zero,
      zero_mul, sub_zero, add_zero] at h4
  simp only [n77_aj7_redN hq0 hq (N := 60) (by norm_num) (s := -1) (by norm_num) 1 11 (m := 71) (by
      norm_num) 1 (by norm_num) 11 (by norm_num [zChoose2]),
    n77_aj7_redN hq0 hq (N := 120) (by norm_num) (s := 1) (by norm_num) (-1) 80 (m := (-40)) (by
        norm_num) (-1) (by norm_num) 40 (by norm_num [zChoose2])] at *
  simp only [n77_aj2_J_pos hq0 (N := 10) (m := 2) 2 8 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 15) (m := 2) 2 13 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 15) (m := 7) 7 8 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 15) (m := 13) 13 2 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 3) 3 17 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 7) 7 13 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 13) 13 7 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 17) 17 3 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 40) (m := 6) 6 34 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 40) (m := 14) 14 26 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 11) 11 49 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 19) 19 41 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 29) 29 31 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 31) 31 29 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 49) 49 11 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 59) 59 1 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 120) (m := 40) 40 80 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 120) (m := 80) 80 40 (by norm_num) (by norm_num)] at *
  simp only [n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 1) (by norm_num) 120 2 61 rfl rfl
      rfl,
    n77_aj2_negsplit hq (N := 15) (by norm_num) (r := 2) (by norm_num) 30 4 17 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 15) (by norm_num) (r := 7) (by norm_num) 30 14 22 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 15) (by norm_num) (r := 8) (by norm_num) 30 16 23 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 11) (by norm_num) 120 22 71 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 15) (by norm_num) (r := 13) (by norm_num) 30 26 28 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 19) (by norm_num) 120 38 79 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 29) (by norm_num) 120 58 89 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 31) (by norm_num) 120 62 91 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 41) (by norm_num) 120 82 101 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 49) (by norm_num) 120 98 109 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 59) (by norm_num) 120 118 119 rfl rfl rfl] at
        *
  simp only [n77_aj2_dis hq (m := 1) (by norm_num) 1 120 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 5) (by norm_num) 1 24 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 2 12 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 2 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 3 12 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 3 6 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 5) (by norm_num) 4 24 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 4 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 5) (by norm_num) 5 24 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 6 3 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 7 12 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 7 6 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 7 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 8 12 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 8 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 10 12 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 13 6 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 13 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 14 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 14 3 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 15) (by norm_num) 15 8 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 16 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 17 6 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 17 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 20 6 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 22 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 23 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 26 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 26 3 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 28 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 34 3 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 40 3 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 60 2 120 (by norm_num) rfl] at *
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul, Nat.reduceAdd]
      at *
  have ha1 := n77_aj2_atom_ne hq (r := 1) (M := 120) (by norm_num) (by norm_num)
  have ha2 := n77_aj2_atom_ne hq (r := 2) (M := 120) (by norm_num) (by norm_num)
  have ha3 := n77_aj2_atom_ne hq (r := 3) (M := 120) (by norm_num) (by norm_num)
  have ha4 := n77_aj2_atom_ne hq (r := 4) (M := 120) (by norm_num) (by norm_num)
  have ha5 := n77_aj2_atom_ne hq (r := 5) (M := 120) (by norm_num) (by norm_num)
  have ha6 := n77_aj2_atom_ne hq (r := 6) (M := 120) (by norm_num) (by norm_num)
  have ha7 := n77_aj2_atom_ne hq (r := 7) (M := 120) (by norm_num) (by norm_num)
  have ha8 := n77_aj2_atom_ne hq (r := 8) (M := 120) (by norm_num) (by norm_num)
  have ha9 := n77_aj2_atom_ne hq (r := 9) (M := 120) (by norm_num) (by norm_num)
  have ha10 := n77_aj2_atom_ne hq (r := 10) (M := 120) (by norm_num) (by norm_num)
  have ha11 := n77_aj2_atom_ne hq (r := 11) (M := 120) (by norm_num) (by norm_num)
  have ha12 := n77_aj2_atom_ne hq (r := 12) (M := 120) (by norm_num) (by norm_num)
  have ha13 := n77_aj2_atom_ne hq (r := 13) (M := 120) (by norm_num) (by norm_num)
  have ha14 := n77_aj2_atom_ne hq (r := 14) (M := 120) (by norm_num) (by norm_num)
  have ha15 := n77_aj2_atom_ne hq (r := 15) (M := 120) (by norm_num) (by norm_num)
  have ha16 := n77_aj2_atom_ne hq (r := 16) (M := 120) (by norm_num) (by norm_num)
  have ha17 := n77_aj2_atom_ne hq (r := 17) (M := 120) (by norm_num) (by norm_num)
  have ha18 := n77_aj2_atom_ne hq (r := 18) (M := 120) (by norm_num) (by norm_num)
  have ha19 := n77_aj2_atom_ne hq (r := 19) (M := 120) (by norm_num) (by norm_num)
  have ha20 := n77_aj2_atom_ne hq (r := 20) (M := 120) (by norm_num) (by norm_num)
  have ha21 := n77_aj2_atom_ne hq (r := 21) (M := 120) (by norm_num) (by norm_num)
  have ha22 := n77_aj2_atom_ne hq (r := 22) (M := 120) (by norm_num) (by norm_num)
  have ha23 := n77_aj2_atom_ne hq (r := 23) (M := 120) (by norm_num) (by norm_num)
  have ha24 := n77_aj2_atom_ne hq (r := 24) (M := 120) (by norm_num) (by norm_num)
  have ha25 := n77_aj2_atom_ne hq (r := 25) (M := 120) (by norm_num) (by norm_num)
  have ha26 := n77_aj2_atom_ne hq (r := 26) (M := 120) (by norm_num) (by norm_num)
  have ha27 := n77_aj2_atom_ne hq (r := 27) (M := 120) (by norm_num) (by norm_num)
  have ha28 := n77_aj2_atom_ne hq (r := 28) (M := 120) (by norm_num) (by norm_num)
  have ha29 := n77_aj2_atom_ne hq (r := 29) (M := 120) (by norm_num) (by norm_num)
  have ha30 := n77_aj2_atom_ne hq (r := 30) (M := 120) (by norm_num) (by norm_num)
  have ha31 := n77_aj2_atom_ne hq (r := 31) (M := 120) (by norm_num) (by norm_num)
  have ha32 := n77_aj2_atom_ne hq (r := 32) (M := 120) (by norm_num) (by norm_num)
  have ha33 := n77_aj2_atom_ne hq (r := 33) (M := 120) (by norm_num) (by norm_num)
  have ha34 := n77_aj2_atom_ne hq (r := 34) (M := 120) (by norm_num) (by norm_num)
  have ha35 := n77_aj2_atom_ne hq (r := 35) (M := 120) (by norm_num) (by norm_num)
  have ha36 := n77_aj2_atom_ne hq (r := 36) (M := 120) (by norm_num) (by norm_num)
  have ha37 := n77_aj2_atom_ne hq (r := 37) (M := 120) (by norm_num) (by norm_num)
  have ha38 := n77_aj2_atom_ne hq (r := 38) (M := 120) (by norm_num) (by norm_num)
  have ha39 := n77_aj2_atom_ne hq (r := 39) (M := 120) (by norm_num) (by norm_num)
  have ha40 := n77_aj2_atom_ne hq (r := 40) (M := 120) (by norm_num) (by norm_num)
  have ha41 := n77_aj2_atom_ne hq (r := 41) (M := 120) (by norm_num) (by norm_num)
  have ha42 := n77_aj2_atom_ne hq (r := 42) (M := 120) (by norm_num) (by norm_num)
  have ha43 := n77_aj2_atom_ne hq (r := 43) (M := 120) (by norm_num) (by norm_num)
  have ha44 := n77_aj2_atom_ne hq (r := 44) (M := 120) (by norm_num) (by norm_num)
  have ha45 := n77_aj2_atom_ne hq (r := 45) (M := 120) (by norm_num) (by norm_num)
  have ha46 := n77_aj2_atom_ne hq (r := 46) (M := 120) (by norm_num) (by norm_num)
  have ha47 := n77_aj2_atom_ne hq (r := 47) (M := 120) (by norm_num) (by norm_num)
  have ha48 := n77_aj2_atom_ne hq (r := 48) (M := 120) (by norm_num) (by norm_num)
  have ha49 := n77_aj2_atom_ne hq (r := 49) (M := 120) (by norm_num) (by norm_num)
  have ha50 := n77_aj2_atom_ne hq (r := 50) (M := 120) (by norm_num) (by norm_num)
  have ha51 := n77_aj2_atom_ne hq (r := 51) (M := 120) (by norm_num) (by norm_num)
  have ha52 := n77_aj2_atom_ne hq (r := 52) (M := 120) (by norm_num) (by norm_num)
  have ha53 := n77_aj2_atom_ne hq (r := 53) (M := 120) (by norm_num) (by norm_num)
  have ha54 := n77_aj2_atom_ne hq (r := 54) (M := 120) (by norm_num) (by norm_num)
  have ha55 := n77_aj2_atom_ne hq (r := 55) (M := 120) (by norm_num) (by norm_num)
  have ha56 := n77_aj2_atom_ne hq (r := 56) (M := 120) (by norm_num) (by norm_num)
  have ha57 := n77_aj2_atom_ne hq (r := 57) (M := 120) (by norm_num) (by norm_num)
  have ha58 := n77_aj2_atom_ne hq (r := 58) (M := 120) (by norm_num) (by norm_num)
  have ha59 := n77_aj2_atom_ne hq (r := 59) (M := 120) (by norm_num) (by norm_num)
  have ha60 := n77_aj2_atom_ne hq (r := 60) (M := 120) (by norm_num) (by norm_num)
  have ha61 := n77_aj2_atom_ne hq (r := 61) (M := 120) (by norm_num) (by norm_num)
  have ha62 := n77_aj2_atom_ne hq (r := 62) (M := 120) (by norm_num) (by norm_num)
  have ha63 := n77_aj2_atom_ne hq (r := 63) (M := 120) (by norm_num) (by norm_num)
  have ha64 := n77_aj2_atom_ne hq (r := 64) (M := 120) (by norm_num) (by norm_num)
  have ha65 := n77_aj2_atom_ne hq (r := 65) (M := 120) (by norm_num) (by norm_num)
  have ha66 := n77_aj2_atom_ne hq (r := 66) (M := 120) (by norm_num) (by norm_num)
  have ha67 := n77_aj2_atom_ne hq (r := 67) (M := 120) (by norm_num) (by norm_num)
  have ha68 := n77_aj2_atom_ne hq (r := 68) (M := 120) (by norm_num) (by norm_num)
  have ha69 := n77_aj2_atom_ne hq (r := 69) (M := 120) (by norm_num) (by norm_num)
  have ha70 := n77_aj2_atom_ne hq (r := 70) (M := 120) (by norm_num) (by norm_num)
  have ha71 := n77_aj2_atom_ne hq (r := 71) (M := 120) (by norm_num) (by norm_num)
  have ha72 := n77_aj2_atom_ne hq (r := 72) (M := 120) (by norm_num) (by norm_num)
  have ha73 := n77_aj2_atom_ne hq (r := 73) (M := 120) (by norm_num) (by norm_num)
  have ha74 := n77_aj2_atom_ne hq (r := 74) (M := 120) (by norm_num) (by norm_num)
  have ha75 := n77_aj2_atom_ne hq (r := 75) (M := 120) (by norm_num) (by norm_num)
  have ha76 := n77_aj2_atom_ne hq (r := 76) (M := 120) (by norm_num) (by norm_num)
  have ha77 := n77_aj2_atom_ne hq (r := 77) (M := 120) (by norm_num) (by norm_num)
  have ha78 := n77_aj2_atom_ne hq (r := 78) (M := 120) (by norm_num) (by norm_num)
  have ha79 := n77_aj2_atom_ne hq (r := 79) (M := 120) (by norm_num) (by norm_num)
  have ha80 := n77_aj2_atom_ne hq (r := 80) (M := 120) (by norm_num) (by norm_num)
  have ha81 := n77_aj2_atom_ne hq (r := 81) (M := 120) (by norm_num) (by norm_num)
  have ha82 := n77_aj2_atom_ne hq (r := 82) (M := 120) (by norm_num) (by norm_num)
  have ha83 := n77_aj2_atom_ne hq (r := 83) (M := 120) (by norm_num) (by norm_num)
  have ha84 := n77_aj2_atom_ne hq (r := 84) (M := 120) (by norm_num) (by norm_num)
  have ha85 := n77_aj2_atom_ne hq (r := 85) (M := 120) (by norm_num) (by norm_num)
  have ha86 := n77_aj2_atom_ne hq (r := 86) (M := 120) (by norm_num) (by norm_num)
  have ha87 := n77_aj2_atom_ne hq (r := 87) (M := 120) (by norm_num) (by norm_num)
  have ha88 := n77_aj2_atom_ne hq (r := 88) (M := 120) (by norm_num) (by norm_num)
  have ha89 := n77_aj2_atom_ne hq (r := 89) (M := 120) (by norm_num) (by norm_num)
  have ha90 := n77_aj2_atom_ne hq (r := 90) (M := 120) (by norm_num) (by norm_num)
  have ha91 := n77_aj2_atom_ne hq (r := 91) (M := 120) (by norm_num) (by norm_num)
  have ha92 := n77_aj2_atom_ne hq (r := 92) (M := 120) (by norm_num) (by norm_num)
  have ha93 := n77_aj2_atom_ne hq (r := 93) (M := 120) (by norm_num) (by norm_num)
  have ha94 := n77_aj2_atom_ne hq (r := 94) (M := 120) (by norm_num) (by norm_num)
  have ha95 := n77_aj2_atom_ne hq (r := 95) (M := 120) (by norm_num) (by norm_num)
  have ha96 := n77_aj2_atom_ne hq (r := 96) (M := 120) (by norm_num) (by norm_num)
  have ha97 := n77_aj2_atom_ne hq (r := 97) (M := 120) (by norm_num) (by norm_num)
  have ha98 := n77_aj2_atom_ne hq (r := 98) (M := 120) (by norm_num) (by norm_num)
  have ha99 := n77_aj2_atom_ne hq (r := 99) (M := 120) (by norm_num) (by norm_num)
  have ha100 := n77_aj2_atom_ne hq (r := 100) (M := 120) (by norm_num) (by norm_num)
  have ha101 := n77_aj2_atom_ne hq (r := 101) (M := 120) (by norm_num) (by norm_num)
  have ha102 := n77_aj2_atom_ne hq (r := 102) (M := 120) (by norm_num) (by norm_num)
  have ha103 := n77_aj2_atom_ne hq (r := 103) (M := 120) (by norm_num) (by norm_num)
  have ha104 := n77_aj2_atom_ne hq (r := 104) (M := 120) (by norm_num) (by norm_num)
  have ha105 := n77_aj2_atom_ne hq (r := 105) (M := 120) (by norm_num) (by norm_num)
  have ha106 := n77_aj2_atom_ne hq (r := 106) (M := 120) (by norm_num) (by norm_num)
  have ha107 := n77_aj2_atom_ne hq (r := 107) (M := 120) (by norm_num) (by norm_num)
  have ha108 := n77_aj2_atom_ne hq (r := 108) (M := 120) (by norm_num) (by norm_num)
  have ha109 := n77_aj2_atom_ne hq (r := 109) (M := 120) (by norm_num) (by norm_num)
  have ha110 := n77_aj2_atom_ne hq (r := 110) (M := 120) (by norm_num) (by norm_num)
  have ha111 := n77_aj2_atom_ne hq (r := 111) (M := 120) (by norm_num) (by norm_num)
  have ha112 := n77_aj2_atom_ne hq (r := 112) (M := 120) (by norm_num) (by norm_num)
  have ha113 := n77_aj2_atom_ne hq (r := 113) (M := 120) (by norm_num) (by norm_num)
  have ha114 := n77_aj2_atom_ne hq (r := 114) (M := 120) (by norm_num) (by norm_num)
  have ha115 := n77_aj2_atom_ne hq (r := 115) (M := 120) (by norm_num) (by norm_num)
  have ha116 := n77_aj2_atom_ne hq (r := 116) (M := 120) (by norm_num) (by norm_num)
  have ha117 := n77_aj2_atom_ne hq (r := 117) (M := 120) (by norm_num) (by norm_num)
  have ha118 := n77_aj2_atom_ne hq (r := 118) (M := 120) (by norm_num) (by norm_num)
  have ha119 := n77_aj2_atom_ne hq (r := 119) (M := 120) (by norm_num) (by norm_num)
  have ha120 := n77_aj2_atom_ne hq (r := 120) (M := 120) (by norm_num) (by norm_num)
  generalize (q ^ 1; q ^ 120)_∞ = a1 at h0 h1 h2 h3 h4 ha1 ⊢
  generalize (q ^ 2; q ^ 120)_∞ = a2 at h0 h1 h2 h3 h4 ha2 ⊢
  generalize (q ^ 3; q ^ 120)_∞ = a3 at h0 h1 h2 h3 h4 ha3 ⊢
  generalize (q ^ 4; q ^ 120)_∞ = a4 at h0 h1 h2 h3 h4 ha4 ⊢
  generalize (q ^ 5; q ^ 120)_∞ = a5 at h0 h1 h2 h3 h4 ha5 ⊢
  generalize (q ^ 6; q ^ 120)_∞ = a6 at h0 h1 h2 h3 h4 ha6 ⊢
  generalize (q ^ 7; q ^ 120)_∞ = a7 at h0 h1 h2 h3 h4 ha7 ⊢
  generalize (q ^ 8; q ^ 120)_∞ = a8 at h0 h1 h2 h3 h4 ha8 ⊢
  generalize (q ^ 9; q ^ 120)_∞ = a9 at h0 h1 h2 h3 h4 ha9 ⊢
  generalize (q ^ 10; q ^ 120)_∞ = a10 at h0 h1 h2 h3 h4 ha10 ⊢
  generalize (q ^ 11; q ^ 120)_∞ = a11 at h0 h1 h2 h3 h4 ha11 ⊢
  generalize (q ^ 12; q ^ 120)_∞ = a12 at h0 h1 h2 h3 h4 ha12 ⊢
  generalize (q ^ 13; q ^ 120)_∞ = a13 at h0 h1 h2 h3 h4 ha13 ⊢
  generalize (q ^ 14; q ^ 120)_∞ = a14 at h0 h1 h2 h3 h4 ha14 ⊢
  generalize (q ^ 15; q ^ 120)_∞ = a15 at h0 h1 h2 h3 h4 ha15 ⊢
  generalize (q ^ 16; q ^ 120)_∞ = a16 at h0 h1 h2 h3 h4 ha16 ⊢
  generalize (q ^ 17; q ^ 120)_∞ = a17 at h0 h1 h2 h3 h4 ha17 ⊢
  generalize (q ^ 18; q ^ 120)_∞ = a18 at h0 h1 h2 h3 h4 ha18 ⊢
  generalize (q ^ 19; q ^ 120)_∞ = a19 at h0 h1 h2 h3 h4 ha19 ⊢
  generalize (q ^ 20; q ^ 120)_∞ = a20 at h0 h1 h2 h3 h4 ha20 ⊢
  generalize (q ^ 21; q ^ 120)_∞ = a21 at h0 h1 h2 h3 h4 ha21 ⊢
  generalize (q ^ 22; q ^ 120)_∞ = a22 at h0 h1 h2 h3 h4 ha22 ⊢
  generalize (q ^ 23; q ^ 120)_∞ = a23 at h0 h1 h2 h3 h4 ha23 ⊢
  generalize (q ^ 24; q ^ 120)_∞ = a24 at h0 h1 h2 h3 h4 ha24 ⊢
  generalize (q ^ 25; q ^ 120)_∞ = a25 at h0 h1 h2 h3 h4 ha25 ⊢
  generalize (q ^ 26; q ^ 120)_∞ = a26 at h0 h1 h2 h3 h4 ha26 ⊢
  generalize (q ^ 27; q ^ 120)_∞ = a27 at h0 h1 h2 h3 h4 ha27 ⊢
  generalize (q ^ 28; q ^ 120)_∞ = a28 at h0 h1 h2 h3 h4 ha28 ⊢
  generalize (q ^ 29; q ^ 120)_∞ = a29 at h0 h1 h2 h3 h4 ha29 ⊢
  generalize (q ^ 30; q ^ 120)_∞ = a30 at h0 h1 h2 h3 h4 ha30 ⊢
  generalize (q ^ 31; q ^ 120)_∞ = a31 at h0 h1 h2 h3 h4 ha31 ⊢
  generalize (q ^ 32; q ^ 120)_∞ = a32 at h0 h1 h2 h3 h4 ha32 ⊢
  generalize (q ^ 33; q ^ 120)_∞ = a33 at h0 h1 h2 h3 h4 ha33 ⊢
  generalize (q ^ 34; q ^ 120)_∞ = a34 at h0 h1 h2 h3 h4 ha34 ⊢
  generalize (q ^ 35; q ^ 120)_∞ = a35 at h0 h1 h2 h3 h4 ha35 ⊢
  generalize (q ^ 36; q ^ 120)_∞ = a36 at h0 h1 h2 h3 h4 ha36 ⊢
  generalize (q ^ 37; q ^ 120)_∞ = a37 at h0 h1 h2 h3 h4 ha37 ⊢
  generalize (q ^ 38; q ^ 120)_∞ = a38 at h0 h1 h2 h3 h4 ha38 ⊢
  generalize (q ^ 39; q ^ 120)_∞ = a39 at h0 h1 h2 h3 h4 ha39 ⊢
  generalize (q ^ 40; q ^ 120)_∞ = a40 at h0 h1 h2 h3 h4 ha40 ⊢
  generalize (q ^ 41; q ^ 120)_∞ = a41 at h0 h1 h2 h3 h4 ha41 ⊢
  generalize (q ^ 42; q ^ 120)_∞ = a42 at h0 h1 h2 h3 h4 ha42 ⊢
  generalize (q ^ 43; q ^ 120)_∞ = a43 at h0 h1 h2 h3 h4 ha43 ⊢
  generalize (q ^ 44; q ^ 120)_∞ = a44 at h0 h1 h2 h3 h4 ha44 ⊢
  generalize (q ^ 45; q ^ 120)_∞ = a45 at h0 h1 h2 h3 h4 ha45 ⊢
  generalize (q ^ 46; q ^ 120)_∞ = a46 at h0 h1 h2 h3 h4 ha46 ⊢
  generalize (q ^ 47; q ^ 120)_∞ = a47 at h0 h1 h2 h3 h4 ha47 ⊢
  generalize (q ^ 48; q ^ 120)_∞ = a48 at h0 h1 h2 h3 h4 ha48 ⊢
  generalize (q ^ 49; q ^ 120)_∞ = a49 at h0 h1 h2 h3 h4 ha49 ⊢
  generalize (q ^ 50; q ^ 120)_∞ = a50 at h0 h1 h2 h3 h4 ha50 ⊢
  generalize (q ^ 51; q ^ 120)_∞ = a51 at h0 h1 h2 h3 h4 ha51 ⊢
  generalize (q ^ 52; q ^ 120)_∞ = a52 at h0 h1 h2 h3 h4 ha52 ⊢
  generalize (q ^ 53; q ^ 120)_∞ = a53 at h0 h1 h2 h3 h4 ha53 ⊢
  generalize (q ^ 54; q ^ 120)_∞ = a54 at h0 h1 h2 h3 h4 ha54 ⊢
  generalize (q ^ 55; q ^ 120)_∞ = a55 at h0 h1 h2 h3 h4 ha55 ⊢
  generalize (q ^ 56; q ^ 120)_∞ = a56 at h0 h1 h2 h3 h4 ha56 ⊢
  generalize (q ^ 57; q ^ 120)_∞ = a57 at h0 h1 h2 h3 h4 ha57 ⊢
  generalize (q ^ 58; q ^ 120)_∞ = a58 at h0 h1 h2 h3 h4 ha58 ⊢
  generalize (q ^ 59; q ^ 120)_∞ = a59 at h0 h1 h2 h3 h4 ha59 ⊢
  generalize (q ^ 60; q ^ 120)_∞ = a60 at h0 h1 h2 h3 h4 ha60 ⊢
  generalize (q ^ 61; q ^ 120)_∞ = a61 at h0 h1 h2 h3 h4 ha61 ⊢
  generalize (q ^ 62; q ^ 120)_∞ = a62 at h0 h1 h2 h3 h4 ha62 ⊢
  generalize (q ^ 63; q ^ 120)_∞ = a63 at h0 h1 h2 h3 h4 ha63 ⊢
  generalize (q ^ 64; q ^ 120)_∞ = a64 at h0 h1 h2 h3 h4 ha64 ⊢
  generalize (q ^ 65; q ^ 120)_∞ = a65 at h0 h1 h2 h3 h4 ha65 ⊢
  generalize (q ^ 66; q ^ 120)_∞ = a66 at h0 h1 h2 h3 h4 ha66 ⊢
  generalize (q ^ 67; q ^ 120)_∞ = a67 at h0 h1 h2 h3 h4 ha67 ⊢
  generalize (q ^ 68; q ^ 120)_∞ = a68 at h0 h1 h2 h3 h4 ha68 ⊢
  generalize (q ^ 69; q ^ 120)_∞ = a69 at h0 h1 h2 h3 h4 ha69 ⊢
  generalize (q ^ 70; q ^ 120)_∞ = a70 at h0 h1 h2 h3 h4 ha70 ⊢
  generalize (q ^ 71; q ^ 120)_∞ = a71 at h0 h1 h2 h3 h4 ha71 ⊢
  generalize (q ^ 72; q ^ 120)_∞ = a72 at h0 h1 h2 h3 h4 ha72 ⊢
  generalize (q ^ 73; q ^ 120)_∞ = a73 at h0 h1 h2 h3 h4 ha73 ⊢
  generalize (q ^ 74; q ^ 120)_∞ = a74 at h0 h1 h2 h3 h4 ha74 ⊢
  generalize (q ^ 75; q ^ 120)_∞ = a75 at h0 h1 h2 h3 h4 ha75 ⊢
  generalize (q ^ 76; q ^ 120)_∞ = a76 at h0 h1 h2 h3 h4 ha76 ⊢
  generalize (q ^ 77; q ^ 120)_∞ = a77 at h0 h1 h2 h3 h4 ha77 ⊢
  generalize (q ^ 78; q ^ 120)_∞ = a78 at h0 h1 h2 h3 h4 ha78 ⊢
  generalize (q ^ 79; q ^ 120)_∞ = a79 at h0 h1 h2 h3 h4 ha79 ⊢
  generalize (q ^ 80; q ^ 120)_∞ = a80 at h0 h1 h2 h3 h4 ha80 ⊢
  generalize (q ^ 81; q ^ 120)_∞ = a81 at h0 h1 h2 h3 h4 ha81 ⊢
  generalize (q ^ 82; q ^ 120)_∞ = a82 at h0 h1 h2 h3 h4 ha82 ⊢
  generalize (q ^ 83; q ^ 120)_∞ = a83 at h0 h1 h2 h3 h4 ha83 ⊢
  generalize (q ^ 84; q ^ 120)_∞ = a84 at h0 h1 h2 h3 h4 ha84 ⊢
  generalize (q ^ 85; q ^ 120)_∞ = a85 at h0 h1 h2 h3 h4 ha85 ⊢
  generalize (q ^ 86; q ^ 120)_∞ = a86 at h0 h1 h2 h3 h4 ha86 ⊢
  generalize (q ^ 87; q ^ 120)_∞ = a87 at h0 h1 h2 h3 h4 ha87 ⊢
  generalize (q ^ 88; q ^ 120)_∞ = a88 at h0 h1 h2 h3 h4 ha88 ⊢
  generalize (q ^ 89; q ^ 120)_∞ = a89 at h0 h1 h2 h3 h4 ha89 ⊢
  generalize (q ^ 90; q ^ 120)_∞ = a90 at h0 h1 h2 h3 h4 ha90 ⊢
  generalize (q ^ 91; q ^ 120)_∞ = a91 at h0 h1 h2 h3 h4 ha91 ⊢
  generalize (q ^ 92; q ^ 120)_∞ = a92 at h0 h1 h2 h3 h4 ha92 ⊢
  generalize (q ^ 93; q ^ 120)_∞ = a93 at h0 h1 h2 h3 h4 ha93 ⊢
  generalize (q ^ 94; q ^ 120)_∞ = a94 at h0 h1 h2 h3 h4 ha94 ⊢
  generalize (q ^ 95; q ^ 120)_∞ = a95 at h0 h1 h2 h3 h4 ha95 ⊢
  generalize (q ^ 96; q ^ 120)_∞ = a96 at h0 h1 h2 h3 h4 ha96 ⊢
  generalize (q ^ 97; q ^ 120)_∞ = a97 at h0 h1 h2 h3 h4 ha97 ⊢
  generalize (q ^ 98; q ^ 120)_∞ = a98 at h0 h1 h2 h3 h4 ha98 ⊢
  generalize (q ^ 99; q ^ 120)_∞ = a99 at h0 h1 h2 h3 h4 ha99 ⊢
  generalize (q ^ 100; q ^ 120)_∞ = a100 at h0 h1 h2 h3 h4 ha100 ⊢
  generalize (q ^ 101; q ^ 120)_∞ = a101 at h0 h1 h2 h3 h4 ha101 ⊢
  generalize (q ^ 102; q ^ 120)_∞ = a102 at h0 h1 h2 h3 h4 ha102 ⊢
  generalize (q ^ 103; q ^ 120)_∞ = a103 at h0 h1 h2 h3 h4 ha103 ⊢
  generalize (q ^ 104; q ^ 120)_∞ = a104 at h0 h1 h2 h3 h4 ha104 ⊢
  generalize (q ^ 105; q ^ 120)_∞ = a105 at h0 h1 h2 h3 h4 ha105 ⊢
  generalize (q ^ 106; q ^ 120)_∞ = a106 at h0 h1 h2 h3 h4 ha106 ⊢
  generalize (q ^ 107; q ^ 120)_∞ = a107 at h0 h1 h2 h3 h4 ha107 ⊢
  generalize (q ^ 108; q ^ 120)_∞ = a108 at h0 h1 h2 h3 h4 ha108 ⊢
  generalize (q ^ 109; q ^ 120)_∞ = a109 at h0 h1 h2 h3 h4 ha109 ⊢
  generalize (q ^ 110; q ^ 120)_∞ = a110 at h0 h1 h2 h3 h4 ha110 ⊢
  generalize (q ^ 111; q ^ 120)_∞ = a111 at h0 h1 h2 h3 h4 ha111 ⊢
  generalize (q ^ 112; q ^ 120)_∞ = a112 at h0 h1 h2 h3 h4 ha112 ⊢
  generalize (q ^ 113; q ^ 120)_∞ = a113 at h0 h1 h2 h3 h4 ha113 ⊢
  generalize (q ^ 114; q ^ 120)_∞ = a114 at h0 h1 h2 h3 h4 ha114 ⊢
  generalize (q ^ 115; q ^ 120)_∞ = a115 at h0 h1 h2 h3 h4 ha115 ⊢
  generalize (q ^ 116; q ^ 120)_∞ = a116 at h0 h1 h2 h3 h4 ha116 ⊢
  generalize (q ^ 117; q ^ 120)_∞ = a117 at h0 h1 h2 h3 h4 ha117 ⊢
  generalize (q ^ 118; q ^ 120)_∞ = a118 at h0 h1 h2 h3 h4 ha118 ⊢
  generalize (q ^ 119; q ^ 120)_∞ = a119 at h0 h1 h2 h3 h4 ha119 ⊢
  generalize (q ^ 120; q ^ 120)_∞ = a120 at h0 h1 h2 h3 h4 ha120 ⊢
  linear_combination (norm := skip) (1 : ℂ) * h0 + (-1 : ℂ) / (q ^ 1) * h1 + (-1 : ℂ) * (a40 * a80 *
      a120) * h2 + (1 : ℂ) * (a40 * a80 * a120) / (q ^ 1) * h3 + (-1 : ℂ) * (a40 * a80 * a120) / (q
      ^ 1) * h4
  field_simp
  ring
/-- **Identity (A) at `f₀`**: `2J₄₀³(q⁻¹J_{18}/(J̄₆J̄₁₆) − q⁵J₂/(J̄₁₆J̄₁₄) − q⁻²J_{18}/(J̄₁₄J̄₄) +
    J₂/(J̄₆J̄₄)) = −q⁻²J₁J₅J̄_{0,10}/J_{8,20}` (nome `q⁴⁰` inside the bracket). -/
theorem n77_aj7_A0 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    2 * (q ^ 40; q ^ 40)_∞ ^ 3 * n77_aj2_J q 40 1 18 / (q ^ 1 * n77_aj2_J q 40 (-1) 6 * n77_aj2_J q
        40 (-1) 16) - 2 * q ^ 5 * (q ^ 40; q ^ 40)_∞ ^ 3 * n77_aj2_J q 40 1 2 / (n77_aj2_J q 40 (-1)
        16 * n77_aj2_J q 40 (-1) 14) - 2 * (q ^ 40; q ^ 40)_∞ ^ 3 * n77_aj2_J q 40 1 18 / (q ^ 2 *
        n77_aj2_J q 40 (-1) 14 * n77_aj2_J q 40 (-1) 4) + 2 * (q ^ 40; q ^ 40)_∞ ^ 3 * n77_aj2_J q
        40 1 2 / (n77_aj2_J q 40 (-1) 6 * n77_aj2_J q 40 (-1) 4) = -(q ^ 1; q ^ 1)_∞ * (q ^ 5; q ^
        5)_∞ * n77_aj2_J q 10 (-1) 0 / (q ^ 2 * n77_aj2_J q 20 1 8) := by
  have h0 := n77_aj7_I0a hq0 hq
  have h1 := n77_aj7_I0b hq0 hq
  have h2 := n77_aj7_E0 hq0 hq
  simp only [n77_aj2_J_m1 hq (N := 10) (by norm_num) (m := 0) rfl,
    n77_aj2_J_pos hq0 (N := 10) (m := 4) 4 6 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 1) 1 19 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 5) 5 15 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 8) 8 12 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 9) 9 11 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 4) 4 36 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 6) 6 34 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 14) 14 26 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 16) 16 24 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 40) (m := 2) 2 38 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 40) (m := 18) 18 22 (by norm_num) (by norm_num)] at *
  simp only [n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 4) (by norm_num) 80 8 44 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 6) (by norm_num) 80 12 46 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 10) (by norm_num) 20 20 20 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 14) (by norm_num) 80 28 54 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 16) (by norm_num) 80 32 56 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 24) (by norm_num) 80 48 64 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 26) (by norm_num) 80 52 66 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 34) (by norm_num) 80 68 74 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 36) (by norm_num) 80 72 76 rfl rfl rfl] at *
  simp only [n77_aj2_dis hq (m := 1) (by norm_num) 1 80 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 1 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 2 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 4 8 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 5) (by norm_num) 5 16 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 5 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 6 8 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 8 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 9 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 10 8 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 10 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 11 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 12 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 15 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 18 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 19 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 20 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 22 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 38 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 40 2 80 (by norm_num) rfl] at *
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul, Nat.reduceAdd]
      at *
  have ha1 := n77_aj2_atom_ne hq (r := 1) (M := 80) (by norm_num) (by norm_num)
  have ha2 := n77_aj2_atom_ne hq (r := 2) (M := 80) (by norm_num) (by norm_num)
  have ha3 := n77_aj2_atom_ne hq (r := 3) (M := 80) (by norm_num) (by norm_num)
  have ha4 := n77_aj2_atom_ne hq (r := 4) (M := 80) (by norm_num) (by norm_num)
  have ha5 := n77_aj2_atom_ne hq (r := 5) (M := 80) (by norm_num) (by norm_num)
  have ha6 := n77_aj2_atom_ne hq (r := 6) (M := 80) (by norm_num) (by norm_num)
  have ha7 := n77_aj2_atom_ne hq (r := 7) (M := 80) (by norm_num) (by norm_num)
  have ha8 := n77_aj2_atom_ne hq (r := 8) (M := 80) (by norm_num) (by norm_num)
  have ha9 := n77_aj2_atom_ne hq (r := 9) (M := 80) (by norm_num) (by norm_num)
  have ha10 := n77_aj2_atom_ne hq (r := 10) (M := 80) (by norm_num) (by norm_num)
  have ha11 := n77_aj2_atom_ne hq (r := 11) (M := 80) (by norm_num) (by norm_num)
  have ha12 := n77_aj2_atom_ne hq (r := 12) (M := 80) (by norm_num) (by norm_num)
  have ha13 := n77_aj2_atom_ne hq (r := 13) (M := 80) (by norm_num) (by norm_num)
  have ha14 := n77_aj2_atom_ne hq (r := 14) (M := 80) (by norm_num) (by norm_num)
  have ha15 := n77_aj2_atom_ne hq (r := 15) (M := 80) (by norm_num) (by norm_num)
  have ha16 := n77_aj2_atom_ne hq (r := 16) (M := 80) (by norm_num) (by norm_num)
  have ha17 := n77_aj2_atom_ne hq (r := 17) (M := 80) (by norm_num) (by norm_num)
  have ha18 := n77_aj2_atom_ne hq (r := 18) (M := 80) (by norm_num) (by norm_num)
  have ha19 := n77_aj2_atom_ne hq (r := 19) (M := 80) (by norm_num) (by norm_num)
  have ha20 := n77_aj2_atom_ne hq (r := 20) (M := 80) (by norm_num) (by norm_num)
  have ha21 := n77_aj2_atom_ne hq (r := 21) (M := 80) (by norm_num) (by norm_num)
  have ha22 := n77_aj2_atom_ne hq (r := 22) (M := 80) (by norm_num) (by norm_num)
  have ha23 := n77_aj2_atom_ne hq (r := 23) (M := 80) (by norm_num) (by norm_num)
  have ha24 := n77_aj2_atom_ne hq (r := 24) (M := 80) (by norm_num) (by norm_num)
  have ha25 := n77_aj2_atom_ne hq (r := 25) (M := 80) (by norm_num) (by norm_num)
  have ha26 := n77_aj2_atom_ne hq (r := 26) (M := 80) (by norm_num) (by norm_num)
  have ha27 := n77_aj2_atom_ne hq (r := 27) (M := 80) (by norm_num) (by norm_num)
  have ha28 := n77_aj2_atom_ne hq (r := 28) (M := 80) (by norm_num) (by norm_num)
  have ha29 := n77_aj2_atom_ne hq (r := 29) (M := 80) (by norm_num) (by norm_num)
  have ha30 := n77_aj2_atom_ne hq (r := 30) (M := 80) (by norm_num) (by norm_num)
  have ha31 := n77_aj2_atom_ne hq (r := 31) (M := 80) (by norm_num) (by norm_num)
  have ha32 := n77_aj2_atom_ne hq (r := 32) (M := 80) (by norm_num) (by norm_num)
  have ha33 := n77_aj2_atom_ne hq (r := 33) (M := 80) (by norm_num) (by norm_num)
  have ha34 := n77_aj2_atom_ne hq (r := 34) (M := 80) (by norm_num) (by norm_num)
  have ha35 := n77_aj2_atom_ne hq (r := 35) (M := 80) (by norm_num) (by norm_num)
  have ha36 := n77_aj2_atom_ne hq (r := 36) (M := 80) (by norm_num) (by norm_num)
  have ha37 := n77_aj2_atom_ne hq (r := 37) (M := 80) (by norm_num) (by norm_num)
  have ha38 := n77_aj2_atom_ne hq (r := 38) (M := 80) (by norm_num) (by norm_num)
  have ha39 := n77_aj2_atom_ne hq (r := 39) (M := 80) (by norm_num) (by norm_num)
  have ha40 := n77_aj2_atom_ne hq (r := 40) (M := 80) (by norm_num) (by norm_num)
  have ha41 := n77_aj2_atom_ne hq (r := 41) (M := 80) (by norm_num) (by norm_num)
  have ha42 := n77_aj2_atom_ne hq (r := 42) (M := 80) (by norm_num) (by norm_num)
  have ha43 := n77_aj2_atom_ne hq (r := 43) (M := 80) (by norm_num) (by norm_num)
  have ha44 := n77_aj2_atom_ne hq (r := 44) (M := 80) (by norm_num) (by norm_num)
  have ha45 := n77_aj2_atom_ne hq (r := 45) (M := 80) (by norm_num) (by norm_num)
  have ha46 := n77_aj2_atom_ne hq (r := 46) (M := 80) (by norm_num) (by norm_num)
  have ha47 := n77_aj2_atom_ne hq (r := 47) (M := 80) (by norm_num) (by norm_num)
  have ha48 := n77_aj2_atom_ne hq (r := 48) (M := 80) (by norm_num) (by norm_num)
  have ha49 := n77_aj2_atom_ne hq (r := 49) (M := 80) (by norm_num) (by norm_num)
  have ha50 := n77_aj2_atom_ne hq (r := 50) (M := 80) (by norm_num) (by norm_num)
  have ha51 := n77_aj2_atom_ne hq (r := 51) (M := 80) (by norm_num) (by norm_num)
  have ha52 := n77_aj2_atom_ne hq (r := 52) (M := 80) (by norm_num) (by norm_num)
  have ha53 := n77_aj2_atom_ne hq (r := 53) (M := 80) (by norm_num) (by norm_num)
  have ha54 := n77_aj2_atom_ne hq (r := 54) (M := 80) (by norm_num) (by norm_num)
  have ha55 := n77_aj2_atom_ne hq (r := 55) (M := 80) (by norm_num) (by norm_num)
  have ha56 := n77_aj2_atom_ne hq (r := 56) (M := 80) (by norm_num) (by norm_num)
  have ha57 := n77_aj2_atom_ne hq (r := 57) (M := 80) (by norm_num) (by norm_num)
  have ha58 := n77_aj2_atom_ne hq (r := 58) (M := 80) (by norm_num) (by norm_num)
  have ha59 := n77_aj2_atom_ne hq (r := 59) (M := 80) (by norm_num) (by norm_num)
  have ha60 := n77_aj2_atom_ne hq (r := 60) (M := 80) (by norm_num) (by norm_num)
  have ha61 := n77_aj2_atom_ne hq (r := 61) (M := 80) (by norm_num) (by norm_num)
  have ha62 := n77_aj2_atom_ne hq (r := 62) (M := 80) (by norm_num) (by norm_num)
  have ha63 := n77_aj2_atom_ne hq (r := 63) (M := 80) (by norm_num) (by norm_num)
  have ha64 := n77_aj2_atom_ne hq (r := 64) (M := 80) (by norm_num) (by norm_num)
  have ha65 := n77_aj2_atom_ne hq (r := 65) (M := 80) (by norm_num) (by norm_num)
  have ha66 := n77_aj2_atom_ne hq (r := 66) (M := 80) (by norm_num) (by norm_num)
  have ha67 := n77_aj2_atom_ne hq (r := 67) (M := 80) (by norm_num) (by norm_num)
  have ha68 := n77_aj2_atom_ne hq (r := 68) (M := 80) (by norm_num) (by norm_num)
  have ha69 := n77_aj2_atom_ne hq (r := 69) (M := 80) (by norm_num) (by norm_num)
  have ha70 := n77_aj2_atom_ne hq (r := 70) (M := 80) (by norm_num) (by norm_num)
  have ha71 := n77_aj2_atom_ne hq (r := 71) (M := 80) (by norm_num) (by norm_num)
  have ha72 := n77_aj2_atom_ne hq (r := 72) (M := 80) (by norm_num) (by norm_num)
  have ha73 := n77_aj2_atom_ne hq (r := 73) (M := 80) (by norm_num) (by norm_num)
  have ha74 := n77_aj2_atom_ne hq (r := 74) (M := 80) (by norm_num) (by norm_num)
  have ha75 := n77_aj2_atom_ne hq (r := 75) (M := 80) (by norm_num) (by norm_num)
  have ha76 := n77_aj2_atom_ne hq (r := 76) (M := 80) (by norm_num) (by norm_num)
  have ha77 := n77_aj2_atom_ne hq (r := 77) (M := 80) (by norm_num) (by norm_num)
  have ha78 := n77_aj2_atom_ne hq (r := 78) (M := 80) (by norm_num) (by norm_num)
  have ha79 := n77_aj2_atom_ne hq (r := 79) (M := 80) (by norm_num) (by norm_num)
  have ha80 := n77_aj2_atom_ne hq (r := 80) (M := 80) (by norm_num) (by norm_num)
  generalize (q ^ 1; q ^ 80)_∞ = a1 at h0 h1 h2 ha1 ⊢
  generalize (q ^ 2; q ^ 80)_∞ = a2 at h0 h1 h2 ha2 ⊢
  generalize (q ^ 3; q ^ 80)_∞ = a3 at h0 h1 h2 ha3 ⊢
  generalize (q ^ 4; q ^ 80)_∞ = a4 at h0 h1 h2 ha4 ⊢
  generalize (q ^ 5; q ^ 80)_∞ = a5 at h0 h1 h2 ha5 ⊢
  generalize (q ^ 6; q ^ 80)_∞ = a6 at h0 h1 h2 ha6 ⊢
  generalize (q ^ 7; q ^ 80)_∞ = a7 at h0 h1 h2 ha7 ⊢
  generalize (q ^ 8; q ^ 80)_∞ = a8 at h0 h1 h2 ha8 ⊢
  generalize (q ^ 9; q ^ 80)_∞ = a9 at h0 h1 h2 ha9 ⊢
  generalize (q ^ 10; q ^ 80)_∞ = a10 at h0 h1 h2 ha10 ⊢
  generalize (q ^ 11; q ^ 80)_∞ = a11 at h0 h1 h2 ha11 ⊢
  generalize (q ^ 12; q ^ 80)_∞ = a12 at h0 h1 h2 ha12 ⊢
  generalize (q ^ 13; q ^ 80)_∞ = a13 at h0 h1 h2 ha13 ⊢
  generalize (q ^ 14; q ^ 80)_∞ = a14 at h0 h1 h2 ha14 ⊢
  generalize (q ^ 15; q ^ 80)_∞ = a15 at h0 h1 h2 ha15 ⊢
  generalize (q ^ 16; q ^ 80)_∞ = a16 at h0 h1 h2 ha16 ⊢
  generalize (q ^ 17; q ^ 80)_∞ = a17 at h0 h1 h2 ha17 ⊢
  generalize (q ^ 18; q ^ 80)_∞ = a18 at h0 h1 h2 ha18 ⊢
  generalize (q ^ 19; q ^ 80)_∞ = a19 at h0 h1 h2 ha19 ⊢
  generalize (q ^ 20; q ^ 80)_∞ = a20 at h0 h1 h2 ha20 ⊢
  generalize (q ^ 21; q ^ 80)_∞ = a21 at h0 h1 h2 ha21 ⊢
  generalize (q ^ 22; q ^ 80)_∞ = a22 at h0 h1 h2 ha22 ⊢
  generalize (q ^ 23; q ^ 80)_∞ = a23 at h0 h1 h2 ha23 ⊢
  generalize (q ^ 24; q ^ 80)_∞ = a24 at h0 h1 h2 ha24 ⊢
  generalize (q ^ 25; q ^ 80)_∞ = a25 at h0 h1 h2 ha25 ⊢
  generalize (q ^ 26; q ^ 80)_∞ = a26 at h0 h1 h2 ha26 ⊢
  generalize (q ^ 27; q ^ 80)_∞ = a27 at h0 h1 h2 ha27 ⊢
  generalize (q ^ 28; q ^ 80)_∞ = a28 at h0 h1 h2 ha28 ⊢
  generalize (q ^ 29; q ^ 80)_∞ = a29 at h0 h1 h2 ha29 ⊢
  generalize (q ^ 30; q ^ 80)_∞ = a30 at h0 h1 h2 ha30 ⊢
  generalize (q ^ 31; q ^ 80)_∞ = a31 at h0 h1 h2 ha31 ⊢
  generalize (q ^ 32; q ^ 80)_∞ = a32 at h0 h1 h2 ha32 ⊢
  generalize (q ^ 33; q ^ 80)_∞ = a33 at h0 h1 h2 ha33 ⊢
  generalize (q ^ 34; q ^ 80)_∞ = a34 at h0 h1 h2 ha34 ⊢
  generalize (q ^ 35; q ^ 80)_∞ = a35 at h0 h1 h2 ha35 ⊢
  generalize (q ^ 36; q ^ 80)_∞ = a36 at h0 h1 h2 ha36 ⊢
  generalize (q ^ 37; q ^ 80)_∞ = a37 at h0 h1 h2 ha37 ⊢
  generalize (q ^ 38; q ^ 80)_∞ = a38 at h0 h1 h2 ha38 ⊢
  generalize (q ^ 39; q ^ 80)_∞ = a39 at h0 h1 h2 ha39 ⊢
  generalize (q ^ 40; q ^ 80)_∞ = a40 at h0 h1 h2 ha40 ⊢
  generalize (q ^ 41; q ^ 80)_∞ = a41 at h0 h1 h2 ha41 ⊢
  generalize (q ^ 42; q ^ 80)_∞ = a42 at h0 h1 h2 ha42 ⊢
  generalize (q ^ 43; q ^ 80)_∞ = a43 at h0 h1 h2 ha43 ⊢
  generalize (q ^ 44; q ^ 80)_∞ = a44 at h0 h1 h2 ha44 ⊢
  generalize (q ^ 45; q ^ 80)_∞ = a45 at h0 h1 h2 ha45 ⊢
  generalize (q ^ 46; q ^ 80)_∞ = a46 at h0 h1 h2 ha46 ⊢
  generalize (q ^ 47; q ^ 80)_∞ = a47 at h0 h1 h2 ha47 ⊢
  generalize (q ^ 48; q ^ 80)_∞ = a48 at h0 h1 h2 ha48 ⊢
  generalize (q ^ 49; q ^ 80)_∞ = a49 at h0 h1 h2 ha49 ⊢
  generalize (q ^ 50; q ^ 80)_∞ = a50 at h0 h1 h2 ha50 ⊢
  generalize (q ^ 51; q ^ 80)_∞ = a51 at h0 h1 h2 ha51 ⊢
  generalize (q ^ 52; q ^ 80)_∞ = a52 at h0 h1 h2 ha52 ⊢
  generalize (q ^ 53; q ^ 80)_∞ = a53 at h0 h1 h2 ha53 ⊢
  generalize (q ^ 54; q ^ 80)_∞ = a54 at h0 h1 h2 ha54 ⊢
  generalize (q ^ 55; q ^ 80)_∞ = a55 at h0 h1 h2 ha55 ⊢
  generalize (q ^ 56; q ^ 80)_∞ = a56 at h0 h1 h2 ha56 ⊢
  generalize (q ^ 57; q ^ 80)_∞ = a57 at h0 h1 h2 ha57 ⊢
  generalize (q ^ 58; q ^ 80)_∞ = a58 at h0 h1 h2 ha58 ⊢
  generalize (q ^ 59; q ^ 80)_∞ = a59 at h0 h1 h2 ha59 ⊢
  generalize (q ^ 60; q ^ 80)_∞ = a60 at h0 h1 h2 ha60 ⊢
  generalize (q ^ 61; q ^ 80)_∞ = a61 at h0 h1 h2 ha61 ⊢
  generalize (q ^ 62; q ^ 80)_∞ = a62 at h0 h1 h2 ha62 ⊢
  generalize (q ^ 63; q ^ 80)_∞ = a63 at h0 h1 h2 ha63 ⊢
  generalize (q ^ 64; q ^ 80)_∞ = a64 at h0 h1 h2 ha64 ⊢
  generalize (q ^ 65; q ^ 80)_∞ = a65 at h0 h1 h2 ha65 ⊢
  generalize (q ^ 66; q ^ 80)_∞ = a66 at h0 h1 h2 ha66 ⊢
  generalize (q ^ 67; q ^ 80)_∞ = a67 at h0 h1 h2 ha67 ⊢
  generalize (q ^ 68; q ^ 80)_∞ = a68 at h0 h1 h2 ha68 ⊢
  generalize (q ^ 69; q ^ 80)_∞ = a69 at h0 h1 h2 ha69 ⊢
  generalize (q ^ 70; q ^ 80)_∞ = a70 at h0 h1 h2 ha70 ⊢
  generalize (q ^ 71; q ^ 80)_∞ = a71 at h0 h1 h2 ha71 ⊢
  generalize (q ^ 72; q ^ 80)_∞ = a72 at h0 h1 h2 ha72 ⊢
  generalize (q ^ 73; q ^ 80)_∞ = a73 at h0 h1 h2 ha73 ⊢
  generalize (q ^ 74; q ^ 80)_∞ = a74 at h0 h1 h2 ha74 ⊢
  generalize (q ^ 75; q ^ 80)_∞ = a75 at h0 h1 h2 ha75 ⊢
  generalize (q ^ 76; q ^ 80)_∞ = a76 at h0 h1 h2 ha76 ⊢
  generalize (q ^ 77; q ^ 80)_∞ = a77 at h0 h1 h2 ha77 ⊢
  generalize (q ^ 78; q ^ 80)_∞ = a78 at h0 h1 h2 ha78 ⊢
  generalize (q ^ 79; q ^ 80)_∞ = a79 at h0 h1 h2 ha79 ⊢
  generalize (q ^ 80; q ^ 80)_∞ = a80 at h0 h1 h2 ha80 ⊢
  linear_combination (norm := skip) (2 : ℂ) * (a4 * a6 * a14 * a16 * a18 * a22 * a24 * a26 * a34 *
      a36 * a44 * a46 * a54 * a56 * a58 * a62 * a64 * a66 * a74 * a76) / (a8 * a12 * a28 * a32 * a48
      * a52 * a68 * a72) * h0 + (2 : ℂ) * (a2 * a4 * a6 * a14 * a16 * a24 * a26 * a34 * a36 * a38 *
      a42 * a44 * a46 * a54 * a56 * a64 * a66 * a74 * a76 * a78) / (a8 * a12 * a28 * a32 * a48 * a52
      * a68 * a72) * h1 + (2 : ℂ) * (a4 * a5 * a6 * a14 * a15 * a16 * a20 * a24 * a25 * a26 * a34 *
      a35 * a36 * a44 * a45 * a46 * a54 * a55 * a56 * a60 * a64 * a65 * a66 * a74 * a75 * a76) / (a8
      * a12 * a28 * a32 * a48 * a52 * a68 * a72) * h2
  field_simp
  ring
/-- **Identity (A) at `f₁`**: `2J₄₀³(J_{14}/(J̄₈J̄₁₈) − q³J₆/(J̄₁₈J̄₁₂) − q⁻³J_{14}/(J̄₁₂J̄₂) +
    q⁻²J₆/(J̄₈J̄₂)) = −q⁻³J₁J₅J̄_{0,10}/J_{4,20}` (nome `q⁴⁰` inside the bracket). -/
theorem n77_aj7_A1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    2 * (q ^ 40; q ^ 40)_∞ ^ 3 * n77_aj2_J q 40 1 14 / (n77_aj2_J q 40 (-1) 8 * n77_aj2_J q 40 (-1)
        18) - 2 * q ^ 3 * (q ^ 40; q ^ 40)_∞ ^ 3 * n77_aj2_J q 40 1 6 / (n77_aj2_J q 40 (-1) 18 *
        n77_aj2_J q 40 (-1) 12) - 2 * (q ^ 40; q ^ 40)_∞ ^ 3 * n77_aj2_J q 40 1 14 / (q ^ 3 *
        n77_aj2_J q 40 (-1) 12 * n77_aj2_J q 40 (-1) 2) + 2 * (q ^ 40; q ^ 40)_∞ ^ 3 * n77_aj2_J q
        40 1 6 / (q ^ 2 * n77_aj2_J q 40 (-1) 8 * n77_aj2_J q 40 (-1) 2) = -(q ^ 1; q ^ 1)_∞ * (q ^
        5; q ^ 5)_∞ * n77_aj2_J q 10 (-1) 0 / (q ^ 3 * n77_aj2_J q 20 1 4) := by
  have h0 := n77_aj7_I1a hq0 hq
  have h1 := n77_aj7_I1b hq0 hq
  have h2 := n77_aj7_E1 hq0 hq
  simp only [n77_aj2_J_m1 hq (N := 10) (by norm_num) (m := 0) rfl,
    n77_aj2_J_pos hq0 (N := 10) (m := 2) 2 8 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 3) 3 17 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 4) 4 16 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 5) 5 15 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 20) (m := 7) 7 13 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 2) 2 38 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 8) 8 32 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 12) 12 28 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 40) (m := 18) 18 22 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 40) (m := 6) 6 34 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 40) (m := 14) 14 26 (by norm_num) (by norm_num)] at *
  simp only [n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 2) (by norm_num) 80 4 42 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 8) (by norm_num) 80 16 48 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 10) (by norm_num) (r := 10) (by norm_num) 20 20 20 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 12) (by norm_num) 80 24 52 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 18) (by norm_num) 80 36 58 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 22) (by norm_num) 80 44 62 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 28) (by norm_num) 80 56 68 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 32) (by norm_num) 80 64 72 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 40) (by norm_num) (r := 38) (by norm_num) 80 76 78 rfl rfl rfl] at *
  simp only [n77_aj2_dis hq (m := 1) (by norm_num) 1 80 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 2 8 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 3 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 4 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 5) (by norm_num) 5 16 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 5 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 6 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 7 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 8 8 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 10 8 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 10 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 13 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 14 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 15 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 16 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 17 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 20) (by norm_num) 20 4 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 26 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 34 2 80 (by norm_num) rfl,
    n77_aj2_dis hq (m := 40) (by norm_num) 40 2 80 (by norm_num) rfl] at *
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul, Nat.reduceAdd]
      at *
  have ha1 := n77_aj2_atom_ne hq (r := 1) (M := 80) (by norm_num) (by norm_num)
  have ha2 := n77_aj2_atom_ne hq (r := 2) (M := 80) (by norm_num) (by norm_num)
  have ha3 := n77_aj2_atom_ne hq (r := 3) (M := 80) (by norm_num) (by norm_num)
  have ha4 := n77_aj2_atom_ne hq (r := 4) (M := 80) (by norm_num) (by norm_num)
  have ha5 := n77_aj2_atom_ne hq (r := 5) (M := 80) (by norm_num) (by norm_num)
  have ha6 := n77_aj2_atom_ne hq (r := 6) (M := 80) (by norm_num) (by norm_num)
  have ha7 := n77_aj2_atom_ne hq (r := 7) (M := 80) (by norm_num) (by norm_num)
  have ha8 := n77_aj2_atom_ne hq (r := 8) (M := 80) (by norm_num) (by norm_num)
  have ha9 := n77_aj2_atom_ne hq (r := 9) (M := 80) (by norm_num) (by norm_num)
  have ha10 := n77_aj2_atom_ne hq (r := 10) (M := 80) (by norm_num) (by norm_num)
  have ha11 := n77_aj2_atom_ne hq (r := 11) (M := 80) (by norm_num) (by norm_num)
  have ha12 := n77_aj2_atom_ne hq (r := 12) (M := 80) (by norm_num) (by norm_num)
  have ha13 := n77_aj2_atom_ne hq (r := 13) (M := 80) (by norm_num) (by norm_num)
  have ha14 := n77_aj2_atom_ne hq (r := 14) (M := 80) (by norm_num) (by norm_num)
  have ha15 := n77_aj2_atom_ne hq (r := 15) (M := 80) (by norm_num) (by norm_num)
  have ha16 := n77_aj2_atom_ne hq (r := 16) (M := 80) (by norm_num) (by norm_num)
  have ha17 := n77_aj2_atom_ne hq (r := 17) (M := 80) (by norm_num) (by norm_num)
  have ha18 := n77_aj2_atom_ne hq (r := 18) (M := 80) (by norm_num) (by norm_num)
  have ha19 := n77_aj2_atom_ne hq (r := 19) (M := 80) (by norm_num) (by norm_num)
  have ha20 := n77_aj2_atom_ne hq (r := 20) (M := 80) (by norm_num) (by norm_num)
  have ha21 := n77_aj2_atom_ne hq (r := 21) (M := 80) (by norm_num) (by norm_num)
  have ha22 := n77_aj2_atom_ne hq (r := 22) (M := 80) (by norm_num) (by norm_num)
  have ha23 := n77_aj2_atom_ne hq (r := 23) (M := 80) (by norm_num) (by norm_num)
  have ha24 := n77_aj2_atom_ne hq (r := 24) (M := 80) (by norm_num) (by norm_num)
  have ha25 := n77_aj2_atom_ne hq (r := 25) (M := 80) (by norm_num) (by norm_num)
  have ha26 := n77_aj2_atom_ne hq (r := 26) (M := 80) (by norm_num) (by norm_num)
  have ha27 := n77_aj2_atom_ne hq (r := 27) (M := 80) (by norm_num) (by norm_num)
  have ha28 := n77_aj2_atom_ne hq (r := 28) (M := 80) (by norm_num) (by norm_num)
  have ha29 := n77_aj2_atom_ne hq (r := 29) (M := 80) (by norm_num) (by norm_num)
  have ha30 := n77_aj2_atom_ne hq (r := 30) (M := 80) (by norm_num) (by norm_num)
  have ha31 := n77_aj2_atom_ne hq (r := 31) (M := 80) (by norm_num) (by norm_num)
  have ha32 := n77_aj2_atom_ne hq (r := 32) (M := 80) (by norm_num) (by norm_num)
  have ha33 := n77_aj2_atom_ne hq (r := 33) (M := 80) (by norm_num) (by norm_num)
  have ha34 := n77_aj2_atom_ne hq (r := 34) (M := 80) (by norm_num) (by norm_num)
  have ha35 := n77_aj2_atom_ne hq (r := 35) (M := 80) (by norm_num) (by norm_num)
  have ha36 := n77_aj2_atom_ne hq (r := 36) (M := 80) (by norm_num) (by norm_num)
  have ha37 := n77_aj2_atom_ne hq (r := 37) (M := 80) (by norm_num) (by norm_num)
  have ha38 := n77_aj2_atom_ne hq (r := 38) (M := 80) (by norm_num) (by norm_num)
  have ha39 := n77_aj2_atom_ne hq (r := 39) (M := 80) (by norm_num) (by norm_num)
  have ha40 := n77_aj2_atom_ne hq (r := 40) (M := 80) (by norm_num) (by norm_num)
  have ha41 := n77_aj2_atom_ne hq (r := 41) (M := 80) (by norm_num) (by norm_num)
  have ha42 := n77_aj2_atom_ne hq (r := 42) (M := 80) (by norm_num) (by norm_num)
  have ha43 := n77_aj2_atom_ne hq (r := 43) (M := 80) (by norm_num) (by norm_num)
  have ha44 := n77_aj2_atom_ne hq (r := 44) (M := 80) (by norm_num) (by norm_num)
  have ha45 := n77_aj2_atom_ne hq (r := 45) (M := 80) (by norm_num) (by norm_num)
  have ha46 := n77_aj2_atom_ne hq (r := 46) (M := 80) (by norm_num) (by norm_num)
  have ha47 := n77_aj2_atom_ne hq (r := 47) (M := 80) (by norm_num) (by norm_num)
  have ha48 := n77_aj2_atom_ne hq (r := 48) (M := 80) (by norm_num) (by norm_num)
  have ha49 := n77_aj2_atom_ne hq (r := 49) (M := 80) (by norm_num) (by norm_num)
  have ha50 := n77_aj2_atom_ne hq (r := 50) (M := 80) (by norm_num) (by norm_num)
  have ha51 := n77_aj2_atom_ne hq (r := 51) (M := 80) (by norm_num) (by norm_num)
  have ha52 := n77_aj2_atom_ne hq (r := 52) (M := 80) (by norm_num) (by norm_num)
  have ha53 := n77_aj2_atom_ne hq (r := 53) (M := 80) (by norm_num) (by norm_num)
  have ha54 := n77_aj2_atom_ne hq (r := 54) (M := 80) (by norm_num) (by norm_num)
  have ha55 := n77_aj2_atom_ne hq (r := 55) (M := 80) (by norm_num) (by norm_num)
  have ha56 := n77_aj2_atom_ne hq (r := 56) (M := 80) (by norm_num) (by norm_num)
  have ha57 := n77_aj2_atom_ne hq (r := 57) (M := 80) (by norm_num) (by norm_num)
  have ha58 := n77_aj2_atom_ne hq (r := 58) (M := 80) (by norm_num) (by norm_num)
  have ha59 := n77_aj2_atom_ne hq (r := 59) (M := 80) (by norm_num) (by norm_num)
  have ha60 := n77_aj2_atom_ne hq (r := 60) (M := 80) (by norm_num) (by norm_num)
  have ha61 := n77_aj2_atom_ne hq (r := 61) (M := 80) (by norm_num) (by norm_num)
  have ha62 := n77_aj2_atom_ne hq (r := 62) (M := 80) (by norm_num) (by norm_num)
  have ha63 := n77_aj2_atom_ne hq (r := 63) (M := 80) (by norm_num) (by norm_num)
  have ha64 := n77_aj2_atom_ne hq (r := 64) (M := 80) (by norm_num) (by norm_num)
  have ha65 := n77_aj2_atom_ne hq (r := 65) (M := 80) (by norm_num) (by norm_num)
  have ha66 := n77_aj2_atom_ne hq (r := 66) (M := 80) (by norm_num) (by norm_num)
  have ha67 := n77_aj2_atom_ne hq (r := 67) (M := 80) (by norm_num) (by norm_num)
  have ha68 := n77_aj2_atom_ne hq (r := 68) (M := 80) (by norm_num) (by norm_num)
  have ha69 := n77_aj2_atom_ne hq (r := 69) (M := 80) (by norm_num) (by norm_num)
  have ha70 := n77_aj2_atom_ne hq (r := 70) (M := 80) (by norm_num) (by norm_num)
  have ha71 := n77_aj2_atom_ne hq (r := 71) (M := 80) (by norm_num) (by norm_num)
  have ha72 := n77_aj2_atom_ne hq (r := 72) (M := 80) (by norm_num) (by norm_num)
  have ha73 := n77_aj2_atom_ne hq (r := 73) (M := 80) (by norm_num) (by norm_num)
  have ha74 := n77_aj2_atom_ne hq (r := 74) (M := 80) (by norm_num) (by norm_num)
  have ha75 := n77_aj2_atom_ne hq (r := 75) (M := 80) (by norm_num) (by norm_num)
  have ha76 := n77_aj2_atom_ne hq (r := 76) (M := 80) (by norm_num) (by norm_num)
  have ha77 := n77_aj2_atom_ne hq (r := 77) (M := 80) (by norm_num) (by norm_num)
  have ha78 := n77_aj2_atom_ne hq (r := 78) (M := 80) (by norm_num) (by norm_num)
  have ha79 := n77_aj2_atom_ne hq (r := 79) (M := 80) (by norm_num) (by norm_num)
  have ha80 := n77_aj2_atom_ne hq (r := 80) (M := 80) (by norm_num) (by norm_num)
  generalize (q ^ 1; q ^ 80)_∞ = a1 at h0 h1 h2 ha1 ⊢
  generalize (q ^ 2; q ^ 80)_∞ = a2 at h0 h1 h2 ha2 ⊢
  generalize (q ^ 3; q ^ 80)_∞ = a3 at h0 h1 h2 ha3 ⊢
  generalize (q ^ 4; q ^ 80)_∞ = a4 at h0 h1 h2 ha4 ⊢
  generalize (q ^ 5; q ^ 80)_∞ = a5 at h0 h1 h2 ha5 ⊢
  generalize (q ^ 6; q ^ 80)_∞ = a6 at h0 h1 h2 ha6 ⊢
  generalize (q ^ 7; q ^ 80)_∞ = a7 at h0 h1 h2 ha7 ⊢
  generalize (q ^ 8; q ^ 80)_∞ = a8 at h0 h1 h2 ha8 ⊢
  generalize (q ^ 9; q ^ 80)_∞ = a9 at h0 h1 h2 ha9 ⊢
  generalize (q ^ 10; q ^ 80)_∞ = a10 at h0 h1 h2 ha10 ⊢
  generalize (q ^ 11; q ^ 80)_∞ = a11 at h0 h1 h2 ha11 ⊢
  generalize (q ^ 12; q ^ 80)_∞ = a12 at h0 h1 h2 ha12 ⊢
  generalize (q ^ 13; q ^ 80)_∞ = a13 at h0 h1 h2 ha13 ⊢
  generalize (q ^ 14; q ^ 80)_∞ = a14 at h0 h1 h2 ha14 ⊢
  generalize (q ^ 15; q ^ 80)_∞ = a15 at h0 h1 h2 ha15 ⊢
  generalize (q ^ 16; q ^ 80)_∞ = a16 at h0 h1 h2 ha16 ⊢
  generalize (q ^ 17; q ^ 80)_∞ = a17 at h0 h1 h2 ha17 ⊢
  generalize (q ^ 18; q ^ 80)_∞ = a18 at h0 h1 h2 ha18 ⊢
  generalize (q ^ 19; q ^ 80)_∞ = a19 at h0 h1 h2 ha19 ⊢
  generalize (q ^ 20; q ^ 80)_∞ = a20 at h0 h1 h2 ha20 ⊢
  generalize (q ^ 21; q ^ 80)_∞ = a21 at h0 h1 h2 ha21 ⊢
  generalize (q ^ 22; q ^ 80)_∞ = a22 at h0 h1 h2 ha22 ⊢
  generalize (q ^ 23; q ^ 80)_∞ = a23 at h0 h1 h2 ha23 ⊢
  generalize (q ^ 24; q ^ 80)_∞ = a24 at h0 h1 h2 ha24 ⊢
  generalize (q ^ 25; q ^ 80)_∞ = a25 at h0 h1 h2 ha25 ⊢
  generalize (q ^ 26; q ^ 80)_∞ = a26 at h0 h1 h2 ha26 ⊢
  generalize (q ^ 27; q ^ 80)_∞ = a27 at h0 h1 h2 ha27 ⊢
  generalize (q ^ 28; q ^ 80)_∞ = a28 at h0 h1 h2 ha28 ⊢
  generalize (q ^ 29; q ^ 80)_∞ = a29 at h0 h1 h2 ha29 ⊢
  generalize (q ^ 30; q ^ 80)_∞ = a30 at h0 h1 h2 ha30 ⊢
  generalize (q ^ 31; q ^ 80)_∞ = a31 at h0 h1 h2 ha31 ⊢
  generalize (q ^ 32; q ^ 80)_∞ = a32 at h0 h1 h2 ha32 ⊢
  generalize (q ^ 33; q ^ 80)_∞ = a33 at h0 h1 h2 ha33 ⊢
  generalize (q ^ 34; q ^ 80)_∞ = a34 at h0 h1 h2 ha34 ⊢
  generalize (q ^ 35; q ^ 80)_∞ = a35 at h0 h1 h2 ha35 ⊢
  generalize (q ^ 36; q ^ 80)_∞ = a36 at h0 h1 h2 ha36 ⊢
  generalize (q ^ 37; q ^ 80)_∞ = a37 at h0 h1 h2 ha37 ⊢
  generalize (q ^ 38; q ^ 80)_∞ = a38 at h0 h1 h2 ha38 ⊢
  generalize (q ^ 39; q ^ 80)_∞ = a39 at h0 h1 h2 ha39 ⊢
  generalize (q ^ 40; q ^ 80)_∞ = a40 at h0 h1 h2 ha40 ⊢
  generalize (q ^ 41; q ^ 80)_∞ = a41 at h0 h1 h2 ha41 ⊢
  generalize (q ^ 42; q ^ 80)_∞ = a42 at h0 h1 h2 ha42 ⊢
  generalize (q ^ 43; q ^ 80)_∞ = a43 at h0 h1 h2 ha43 ⊢
  generalize (q ^ 44; q ^ 80)_∞ = a44 at h0 h1 h2 ha44 ⊢
  generalize (q ^ 45; q ^ 80)_∞ = a45 at h0 h1 h2 ha45 ⊢
  generalize (q ^ 46; q ^ 80)_∞ = a46 at h0 h1 h2 ha46 ⊢
  generalize (q ^ 47; q ^ 80)_∞ = a47 at h0 h1 h2 ha47 ⊢
  generalize (q ^ 48; q ^ 80)_∞ = a48 at h0 h1 h2 ha48 ⊢
  generalize (q ^ 49; q ^ 80)_∞ = a49 at h0 h1 h2 ha49 ⊢
  generalize (q ^ 50; q ^ 80)_∞ = a50 at h0 h1 h2 ha50 ⊢
  generalize (q ^ 51; q ^ 80)_∞ = a51 at h0 h1 h2 ha51 ⊢
  generalize (q ^ 52; q ^ 80)_∞ = a52 at h0 h1 h2 ha52 ⊢
  generalize (q ^ 53; q ^ 80)_∞ = a53 at h0 h1 h2 ha53 ⊢
  generalize (q ^ 54; q ^ 80)_∞ = a54 at h0 h1 h2 ha54 ⊢
  generalize (q ^ 55; q ^ 80)_∞ = a55 at h0 h1 h2 ha55 ⊢
  generalize (q ^ 56; q ^ 80)_∞ = a56 at h0 h1 h2 ha56 ⊢
  generalize (q ^ 57; q ^ 80)_∞ = a57 at h0 h1 h2 ha57 ⊢
  generalize (q ^ 58; q ^ 80)_∞ = a58 at h0 h1 h2 ha58 ⊢
  generalize (q ^ 59; q ^ 80)_∞ = a59 at h0 h1 h2 ha59 ⊢
  generalize (q ^ 60; q ^ 80)_∞ = a60 at h0 h1 h2 ha60 ⊢
  generalize (q ^ 61; q ^ 80)_∞ = a61 at h0 h1 h2 ha61 ⊢
  generalize (q ^ 62; q ^ 80)_∞ = a62 at h0 h1 h2 ha62 ⊢
  generalize (q ^ 63; q ^ 80)_∞ = a63 at h0 h1 h2 ha63 ⊢
  generalize (q ^ 64; q ^ 80)_∞ = a64 at h0 h1 h2 ha64 ⊢
  generalize (q ^ 65; q ^ 80)_∞ = a65 at h0 h1 h2 ha65 ⊢
  generalize (q ^ 66; q ^ 80)_∞ = a66 at h0 h1 h2 ha66 ⊢
  generalize (q ^ 67; q ^ 80)_∞ = a67 at h0 h1 h2 ha67 ⊢
  generalize (q ^ 68; q ^ 80)_∞ = a68 at h0 h1 h2 ha68 ⊢
  generalize (q ^ 69; q ^ 80)_∞ = a69 at h0 h1 h2 ha69 ⊢
  generalize (q ^ 70; q ^ 80)_∞ = a70 at h0 h1 h2 ha70 ⊢
  generalize (q ^ 71; q ^ 80)_∞ = a71 at h0 h1 h2 ha71 ⊢
  generalize (q ^ 72; q ^ 80)_∞ = a72 at h0 h1 h2 ha72 ⊢
  generalize (q ^ 73; q ^ 80)_∞ = a73 at h0 h1 h2 ha73 ⊢
  generalize (q ^ 74; q ^ 80)_∞ = a74 at h0 h1 h2 ha74 ⊢
  generalize (q ^ 75; q ^ 80)_∞ = a75 at h0 h1 h2 ha75 ⊢
  generalize (q ^ 76; q ^ 80)_∞ = a76 at h0 h1 h2 ha76 ⊢
  generalize (q ^ 77; q ^ 80)_∞ = a77 at h0 h1 h2 ha77 ⊢
  generalize (q ^ 78; q ^ 80)_∞ = a78 at h0 h1 h2 ha78 ⊢
  generalize (q ^ 79; q ^ 80)_∞ = a79 at h0 h1 h2 ha79 ⊢
  generalize (q ^ 80; q ^ 80)_∞ = a80 at h0 h1 h2 ha80 ⊢
  linear_combination (norm := skip) (2 : ℂ) * (a2 * a8 * a12 * a14 * a18 * a22 * a26 * a28 * a32 *
      a38 * a42 * a48 * a52 * a54 * a58 * a62 * a66 * a68 * a72 * a78) / (a4 * a16 * a24 * a36 * a44
      * a56 * a64 * a76) * h0 + (2 : ℂ) * (a2 * a6 * a8 * a12 * a18 * a22 * a28 * a32 * a34 * a38 *
      a42 * a46 * a48 * a52 * a58 * a62 * a68 * a72 * a74 * a78) / (a4 * a16 * a24 * a36 * a44 * a56
      * a64 * a76) * h1 + (2 : ℂ) * (a2 * a5 * a8 * a12 * a15 * a18 * a20 * a22 * a25 * a28 * a32 *
      a35 * a38 * a42 * a45 * a48 * a52 * a55 * a58 * a60 * a62 * a65 * a68 * a72 * a75 * a78) / (q
      ^ 2 * a4 * a16 * a24 * a36 * a44 * a56 * a64 * a76) * h2
  field_simp
  ring
end MockTheta.N77
