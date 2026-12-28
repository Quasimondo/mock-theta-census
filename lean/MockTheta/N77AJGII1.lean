module

public import MockTheta.N77AJGBase
public import MockTheta.N77AJFWatson
import Mathlib.Tactic

/-!
# The theta identity `(II₁)`: the `D`-part of `TI1`

For `q ∈ ℂ`, `0 < |q| < 1`, with `J₁ = (q; q)_∞`, `J(N, s, m) = j(s qᵐ; q^N)` (`n77_aj2_J`),
`D(x, z) = alSplitTwoCorr (q¹⁵) x z` and `R₁ = n77_ajf_R1`:

* `n77_ajg_X1`: the identity in the `J` notation, after dividing by `3J₁` (the eight `Δ`-terms of
  `q⁻²D(q, q⁵)`, `q⁻⁵D(q⁻⁴, q¹⁰)` from `n77_ajg_D`, `n77_ajg_delta`);
* `n77_ajg_II1`: `(II₁)` `−3J₁(q⁻²D(q, q⁵) + q⁻⁵D(q⁻⁴, q¹⁰)) + 3J₁R₁ =
  (3/2)q⁻⁵J₅ j(q; q⁵) j(q²⁴; q¹²⁰) j(q⁶⁰; q¹²⁰)/(j(q¹²; q¹²⁰) j(q⁴⁸; q¹²⁰))`.

Proof as for `(II₀)` (`MockTheta.N77AJGII0`): pairwise merges of the `Δ`-terms by Weierstrass'
three-term relation with nome `q⁶⁰`, the `2`-dissection of `K(q¹⁵; q⁶, q¹²)` (`n77_ajg_K2_1`) for
`R₁`, two more three-term relations, and the `3`-dissection of `K(q¹⁰; q², q³)` (`n77_ajg_K3_1`).
The theta functions are written in the atoms `(qʳ; q¹²⁰)_∞` and the proof closes with
`linear_combination` (multipliers from `tmp/t357/AJ7/tg.py`; scripts `tmp/t357/AJG/g0.py`,
`tmp/t357/AJG/mkfiles.py`).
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

set_option maxHeartbeats 4000000 in
-- The closing `field_simp`/`ring` over the atoms `(qʳ; q¹²⁰)_∞` needs more heartbeats.
/-- **`(II₁)` in the `J` notation**, divided by `3J₁`: `−q⁻²D(q, q⁵) − q⁻⁵D(q⁻⁴, q¹⁰) + R₁ =
    (1/2)q⁻⁵J₅J(5, 1, 1)J(120, 1, 24)J(120, 1, 60)/(J₁J(120, 1, 12)J(120, 1, 48))` with the
    `D`-terms expanded into `Δ`-terms. -/
theorem n77_ajg_X1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (q ^ 60; q ^ 60)_∞ ^ 3 * n77_aj2_J q 60 1 25 * n77_aj2_J q 60 (-1) 42 / (q ^ 2 * n77_aj2_J q 60
        (-1) 0 * n77_aj2_J q 60 1 17 * n77_aj2_J q 60 1 42 * n77_aj2_J q 15 1 5) - (q ^ 60; q ^
        60)_∞ ^ 3 * n77_aj2_J q 60 1 25 * n77_aj2_J q 60 (-1) 12 / (q ^ 16 * n77_aj2_J q 60 (-1) 0 *
        n77_aj2_J q 60 1 (-13) * n77_aj2_J q 60 1 12 * n77_aj2_J q 15 1 5) - q ^ 3 * (q ^ 60; q ^
        60)_∞ ^ 3 * n77_aj2_J q 60 1 55 * n77_aj2_J q 60 (-1) 72 / (n77_aj2_J q 60 (-1) 0 *
        n77_aj2_J q 60 1 17 * n77_aj2_J q 60 1 72 * n77_aj2_J q 15 1 5) + (q ^ 60; q ^ 60)_∞ ^ 3 *
        n77_aj2_J q 60 1 55 * n77_aj2_J q 60 (-1) 42 / (q ^ 11 * n77_aj2_J q 60 (-1) 0 * n77_aj2_J q
        60 1 (-13) * n77_aj2_J q 60 1 42 * n77_aj2_J q 15 1 5) + (q ^ 60; q ^ 60)_∞ ^ 3 * n77_aj2_J
        q 60 1 35 * n77_aj2_J q 60 (-1) 42 / (q ^ 5 * n77_aj2_J q 60 (-1) 0 * n77_aj2_J q 60 1 7 *
        n77_aj2_J q 60 1 42 * n77_aj2_J q 15 1 10) - (q ^ 60; q ^ 60)_∞ ^ 3 * n77_aj2_J q 60 1 35 *
        n77_aj2_J q 60 (-1) 12 / (q ^ 24 * n77_aj2_J q 60 (-1) 0 * n77_aj2_J q 60 1 (-23) *
        n77_aj2_J q 60 1 12 * n77_aj2_J q 15 1 10) - q ^ 5 * (q ^ 60; q ^ 60)_∞ ^ 3 * n77_aj2_J q 60
        1 65 * n77_aj2_J q 60 (-1) 72 / (n77_aj2_J q 60 (-1) 0 * n77_aj2_J q 60 1 7 * n77_aj2_J q 60
        1 72 * n77_aj2_J q 15 1 10) + (q ^ 60; q ^ 60)_∞ ^ 3 * n77_aj2_J q 60 1 65 * n77_aj2_J q 60
        (-1) 42 / (q ^ 14 * n77_aj2_J q 60 (-1) 0 * n77_aj2_J q 60 1 (-23) * n77_aj2_J q 60 1 42 *
        n77_aj2_J q 15 1 10) + q ^ 1 * (q ^ 15; q ^ 15)_∞ ^ 3 / ((q ^ 5; q ^ 5)_∞ * n77_aj2_J q 15 1
        6) = (1 / 2) * (q ^ 5; q ^ 5)_∞ * n77_aj2_J q 5 1 1 * n77_aj2_J q 120 1 24 * n77_aj2_J q 120
        1 60 / (q ^ 5 * (q ^ 1; q ^ 1)_∞ * n77_aj2_J q 120 1 12 * n77_aj2_J q 120 1 48) := by
  have h0 := n77_aj2_rel hq0 hq (N := 60) (by norm_num) (sx := 1) (s₀ := 1) (s₁ := 1) (s₂ := 1) (by
      norm_num) (by norm_num) (by norm_num) (by norm_num) 4 5 26 9 (n77_aj2_nd hq0 hq (by norm_num))
      (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by
      norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.reduceAdd, Int.reduceSub,
      Int.reduceAdd, Int.reduceNeg, mul_neg, neg_mul, one_mul, mul_one, neg_neg] at h0
  have h1 := n77_aj2_rel hq0 hq (N := 60) (by norm_num) (sx := 1) (s₀ := 1) (s₁ := 1) (s₂ := 1) (by
      norm_num) (by norm_num) (by norm_num) (by norm_num) 1 5 11 24 (n77_aj2_nd hq0 hq (by
      norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0
      hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.reduceAdd, Int.reduceSub,
      Int.reduceAdd, Int.reduceNeg, mul_neg, neg_mul, one_mul, mul_one, neg_neg] at h1
  have h2 := n77_aj2_rel hq0 hq (N := 60) (by norm_num) (sx := 1) (s₀ := 1) (s₁ := 1) (s₂ := 1) (by
      norm_num) (by norm_num) (by norm_num) (by norm_num) 2 5 14 23 (n77_aj2_nd hq0 hq (by
      norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0
      hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.reduceAdd, Int.reduceSub,
      Int.reduceAdd, Int.reduceNeg, mul_neg, neg_mul, one_mul, mul_one, neg_neg] at h2
  have h3 := n77_aj2_rel hq0 hq (N := 60) (by norm_num) (sx := 1) (s₀ := 1) (s₁ := 1) (s₂ := 1) (by
      norm_num) (by norm_num) (by norm_num) (by norm_num) 1 5 29 6 (n77_aj2_nd hq0 hq (by norm_num))
      (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by
      norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.reduceAdd, Int.reduceSub,
      Int.reduceAdd, Int.reduceNeg, mul_neg, neg_mul, one_mul, mul_one, neg_neg] at h3
  have h4 := n77_aj2_rel hq0 hq (N := 60) (by norm_num) (sx := 1) (s₀ := 1) (s₁ := 1) (s₂ := -1) (by
      norm_num) (by norm_num) (by norm_num) (by norm_num) 4 16 20 13 (n77_aj2_nd hq0 hq (by
      norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0
      hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.reduceAdd, Int.reduceSub,
      Int.reduceAdd, Int.reduceNeg, mul_neg, neg_mul, one_mul, mul_one, neg_neg] at h4
  have h5 := n77_ajg_K2_1 hq0 hq
  have h6 := n77_aj2_rel hq0 hq (N := 60) (by norm_num) (sx := 1) (s₀ := -1) (s₁ := 1) (s₂ := 1) (by
      norm_num) (by norm_num) (by norm_num) (by norm_num) 12 0 9 12 (n77_aj2_nd hq0 hq (by
      norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0
      hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.reduceAdd, Int.reduceSub,
      Int.reduceAdd, Int.reduceNeg, mul_neg, neg_mul, one_mul, mul_one, neg_neg] at h6
  have h7 := n77_aj2_rel hq0 hq (N := 60) (by norm_num) (sx := 1) (s₀ := 1) (s₁ := 1) (s₂ := -1) (by
      norm_num) (by norm_num) (by norm_num) (by norm_num) 6 12 18 18 (n77_aj2_nd hq0 hq (by
      norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0
      hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num)) (n77_aj2_nd hq0 hq (by norm_num))
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.reduceAdd, Int.reduceSub,
      Int.reduceAdd, Int.reduceNeg, mul_neg, neg_mul, one_mul, mul_one, neg_neg] at h7
  have h8 := n77_ajg_K3_1 hq0 hq
  simp only [n77_aj7_redN hq0 hq (N := 15) (by norm_num) (s := 1) (by norm_num) 1 3 (m := 18) (by
      norm_num) (-1) (by norm_num) 3 (by norm_num [zChoose2]),
    n77_aj7_redN hq0 hq (N := 30) (by norm_num) (s := 1) (by norm_num) 1 9 (m := 39) (by norm_num)
        (-1) (by norm_num) 9 (by norm_num [zChoose2]),
    n77_aj7_redN hq0 hq (N := 60) (by norm_num) (s := -1) (by norm_num) (-1) 48 (m := (-12)) (by
        norm_num) 1 (by norm_num) 12 (by norm_num [zChoose2]),
    n77_aj7_redN hq0 hq (N := 60) (by norm_num) (s := -1) (by norm_num) (-1) 53 (m := (-7)) (by
        norm_num) 1 (by norm_num) 7 (by norm_num [zChoose2]),
    n77_aj7_redN hq0 hq (N := 60) (by norm_num) (s := -1) (by norm_num) (-1) 54 (m := (-6)) (by
        norm_num) 1 (by norm_num) 6 (by norm_num [zChoose2]),
    n77_aj7_redN hq0 hq (N := 60) (by norm_num) (s := -1) (by norm_num) 1 12 (m := 72) (by norm_num)
        1 (by norm_num) 12 (by norm_num [zChoose2]),
    n77_aj7_redN hq0 hq (N := 60) (by norm_num) (s := 1) (by norm_num) (-1) 37 (m := (-23)) (by
        norm_num) (-1) (by norm_num) 23 (by norm_num [zChoose2]),
    n77_aj7_redN hq0 hq (N := 60) (by norm_num) (s := 1) (by norm_num) (-1) 41 (m := (-19)) (by
        norm_num) (-1) (by norm_num) 19 (by norm_num [zChoose2]),
    n77_aj7_redN hq0 hq (N := 60) (by norm_num) (s := 1) (by norm_num) (-1) 42 (m := (-18)) (by
        norm_num) (-1) (by norm_num) 18 (by norm_num [zChoose2]),
    n77_aj7_redN hq0 hq (N := 60) (by norm_num) (s := 1) (by norm_num) (-1) 43 (m := (-17)) (by
        norm_num) (-1) (by norm_num) 17 (by norm_num [zChoose2]),
    n77_aj7_redN hq0 hq (N := 60) (by norm_num) (s := 1) (by norm_num) (-1) 47 (m := (-13)) (by
        norm_num) (-1) (by norm_num) 13 (by norm_num [zChoose2]),
    n77_aj7_redN hq0 hq (N := 60) (by norm_num) (s := 1) (by norm_num) (-1) 56 (m := (-4)) (by
        norm_num) (-1) (by norm_num) 4 (by norm_num [zChoose2]),
    n77_aj7_redN hq0 hq (N := 60) (by norm_num) (s := 1) (by norm_num) (-1) 59 (m := (-1)) (by
        norm_num) (-1) (by norm_num) 1 (by norm_num [zChoose2]),
    n77_aj7_redN hq0 hq (N := 60) (by norm_num) (s := 1) (by norm_num) 1 5 (m := 65) (by norm_num)
        (-1) (by norm_num) 5 (by norm_num [zChoose2]),
    n77_aj7_redN hq0 hq (N := 60) (by norm_num) (s := 1) (by norm_num) 1 12 (m := 72) (by norm_num)
        (-1) (by norm_num) 12 (by norm_num [zChoose2])] at *
  simp only [n77_aj2_J_pos hq0 (N := 5) (m := 1) 1 4 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 10) (m := 2) 2 8 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 10) (m := 3) 3 7 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 10) (m := 5) 5 5 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 15) (m := 3) 3 12 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 15) (m := 5) 5 10 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 15) (m := 6) 6 9 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 15) (m := 10) 10 5 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 15) (m := 12) 12 3 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 30) (m := 3) 3 27 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 30) (m := 6) 6 24 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 30) (m := 9) 9 21 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 30) (m := 12) 12 18 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 30) (m := 13) 13 17 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 30) (m := 19) 19 11 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 30) (m := 23) 23 7 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 30) (m := 24) 24 6 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 30) (m := 27) 27 3 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 30) (m := 29) 29 1 (by norm_num) (by norm_num),
    n77_aj2_J_m1 hq (N := 60) (by norm_num) (m := 0) rfl,
    n77_aj2_J_negs hq0 (N := 60) (m := 3) 3 57 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 9) 9 51 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 12) 12 48 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 13) 13 47 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 17) 17 43 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 18) 18 42 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 21) 21 39 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 24) 24 36 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 33) 33 27 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 36) 36 24 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 37) 37 23 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 42) 42 18 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 48) 48 12 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 53) 53 7 (by norm_num) (by norm_num),
    n77_aj2_J_negs hq0 (N := 60) (m := 54) 54 6 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 3) 3 57 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 4) 4 56 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 5) 5 55 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 6) 6 54 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 7) 7 53 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 9) 9 51 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 11) 11 49 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 12) 12 48 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 13) 13 47 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 14) 14 46 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 16) 16 44 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 17) 17 43 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 18) 18 42 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 20) 20 40 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 21) 21 39 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 23) 23 37 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 24) 24 36 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 25) 25 35 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 26) 26 34 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 29) 29 31 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 30) 30 30 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 33) 33 27 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 35) 35 25 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 36) 36 24 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 37) 37 23 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 39) 39 21 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 40) 40 20 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 41) 41 19 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 42) 42 18 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 43) 43 17 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 47) 47 13 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 55) 55 5 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 56) 56 4 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 60) (m := 59) 59 1 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 120) (m := 12) 12 108 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 120) (m := 24) 24 96 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 120) (m := 48) 48 72 (by norm_num) (by norm_num),
    n77_aj2_J_pos hq0 (N := 120) (m := 60) 60 60 (by norm_num) (by norm_num)] at *
  simp only [n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 3) (by norm_num) 120 6 63 rfl rfl
      rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 6) (by norm_num) 120 12 66 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 7) (by norm_num) 120 14 67 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 9) (by norm_num) 120 18 69 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 12) (by norm_num) 120 24 72 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 13) (by norm_num) 120 26 73 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 17) (by norm_num) 120 34 77 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 18) (by norm_num) 120 36 78 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 21) (by norm_num) 120 42 81 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 23) (by norm_num) 120 46 83 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 24) (by norm_num) 120 48 84 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 27) (by norm_num) 120 54 87 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 33) (by norm_num) 120 66 93 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 36) (by norm_num) 120 72 96 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 37) (by norm_num) 120 74 97 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 39) (by norm_num) 120 78 99 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 42) (by norm_num) 120 84 102 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 43) (by norm_num) 120 86 103 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 47) (by norm_num) 120 94 107 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 48) (by norm_num) 120 96 108 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 51) (by norm_num) 120 102 111 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 53) (by norm_num) 120 106 113 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 54) (by norm_num) 120 108 114 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 57) (by norm_num) 120 114 117 rfl rfl rfl,
    n77_aj2_negsplit hq (N := 60) (by norm_num) (r := 60) (by norm_num) 120 120 120 rfl rfl rfl] at
        *
  simp only [n77_aj2_dis hq (m := 1) (by norm_num) 1 120 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 5) (by norm_num) 1 24 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 1 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 1 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 2 12 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 3 12 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 15) (by norm_num) 3 8 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 3 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 3 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 5) (by norm_num) 4 24 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 4 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 5) (by norm_num) 5 24 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 5 12 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 15) (by norm_num) 5 8 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 5 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 15) (by norm_num) 6 8 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 6 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 6 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 7 12 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 7 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 7 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 8 12 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 15) (by norm_num) 9 8 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 9 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 9 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 10) (by norm_num) 10 12 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 15) (by norm_num) 10 8 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 11 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 11 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 15) (by norm_num) 12 8 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 12 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 12 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 13 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 13 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 14 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 15) (by norm_num) 15 8 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 16 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 17 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 17 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 18 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 18 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 19 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 19 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 20 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 21 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 21 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 23 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 23 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 24 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 24 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 25 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 26 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 27 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 27 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 29 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 29 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 30) (by norm_num) 30 4 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 30 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 31 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 33 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 34 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 35 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 36 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 37 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 39 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 40 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 41 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 42 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 43 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 44 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 46 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 47 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 48 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 49 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 51 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 53 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 54 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 55 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 56 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 57 2 120 (by norm_num) rfl,
    n77_aj2_dis hq (m := 60) (by norm_num) 59 2 120 (by norm_num) rfl,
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
  generalize (q ^ 1; q ^ 120)_∞ = a1 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha1 ⊢
  generalize (q ^ 2; q ^ 120)_∞ = a2 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha2 ⊢
  generalize (q ^ 3; q ^ 120)_∞ = a3 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha3 ⊢
  generalize (q ^ 4; q ^ 120)_∞ = a4 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha4 ⊢
  generalize (q ^ 5; q ^ 120)_∞ = a5 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha5 ⊢
  generalize (q ^ 6; q ^ 120)_∞ = a6 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha6 ⊢
  generalize (q ^ 7; q ^ 120)_∞ = a7 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha7 ⊢
  generalize (q ^ 8; q ^ 120)_∞ = a8 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha8 ⊢
  generalize (q ^ 9; q ^ 120)_∞ = a9 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha9 ⊢
  generalize (q ^ 10; q ^ 120)_∞ = a10 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha10 ⊢
  generalize (q ^ 11; q ^ 120)_∞ = a11 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha11 ⊢
  generalize (q ^ 12; q ^ 120)_∞ = a12 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha12 ⊢
  generalize (q ^ 13; q ^ 120)_∞ = a13 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha13 ⊢
  generalize (q ^ 14; q ^ 120)_∞ = a14 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha14 ⊢
  generalize (q ^ 15; q ^ 120)_∞ = a15 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha15 ⊢
  generalize (q ^ 16; q ^ 120)_∞ = a16 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha16 ⊢
  generalize (q ^ 17; q ^ 120)_∞ = a17 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha17 ⊢
  generalize (q ^ 18; q ^ 120)_∞ = a18 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha18 ⊢
  generalize (q ^ 19; q ^ 120)_∞ = a19 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha19 ⊢
  generalize (q ^ 20; q ^ 120)_∞ = a20 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha20 ⊢
  generalize (q ^ 21; q ^ 120)_∞ = a21 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha21 ⊢
  generalize (q ^ 22; q ^ 120)_∞ = a22 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha22 ⊢
  generalize (q ^ 23; q ^ 120)_∞ = a23 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha23 ⊢
  generalize (q ^ 24; q ^ 120)_∞ = a24 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha24 ⊢
  generalize (q ^ 25; q ^ 120)_∞ = a25 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha25 ⊢
  generalize (q ^ 26; q ^ 120)_∞ = a26 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha26 ⊢
  generalize (q ^ 27; q ^ 120)_∞ = a27 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha27 ⊢
  generalize (q ^ 28; q ^ 120)_∞ = a28 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha28 ⊢
  generalize (q ^ 29; q ^ 120)_∞ = a29 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha29 ⊢
  generalize (q ^ 30; q ^ 120)_∞ = a30 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha30 ⊢
  generalize (q ^ 31; q ^ 120)_∞ = a31 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha31 ⊢
  generalize (q ^ 32; q ^ 120)_∞ = a32 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha32 ⊢
  generalize (q ^ 33; q ^ 120)_∞ = a33 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha33 ⊢
  generalize (q ^ 34; q ^ 120)_∞ = a34 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha34 ⊢
  generalize (q ^ 35; q ^ 120)_∞ = a35 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha35 ⊢
  generalize (q ^ 36; q ^ 120)_∞ = a36 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha36 ⊢
  generalize (q ^ 37; q ^ 120)_∞ = a37 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha37 ⊢
  generalize (q ^ 38; q ^ 120)_∞ = a38 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha38 ⊢
  generalize (q ^ 39; q ^ 120)_∞ = a39 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha39 ⊢
  generalize (q ^ 40; q ^ 120)_∞ = a40 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha40 ⊢
  generalize (q ^ 41; q ^ 120)_∞ = a41 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha41 ⊢
  generalize (q ^ 42; q ^ 120)_∞ = a42 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha42 ⊢
  generalize (q ^ 43; q ^ 120)_∞ = a43 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha43 ⊢
  generalize (q ^ 44; q ^ 120)_∞ = a44 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha44 ⊢
  generalize (q ^ 45; q ^ 120)_∞ = a45 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha45 ⊢
  generalize (q ^ 46; q ^ 120)_∞ = a46 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha46 ⊢
  generalize (q ^ 47; q ^ 120)_∞ = a47 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha47 ⊢
  generalize (q ^ 48; q ^ 120)_∞ = a48 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha48 ⊢
  generalize (q ^ 49; q ^ 120)_∞ = a49 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha49 ⊢
  generalize (q ^ 50; q ^ 120)_∞ = a50 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha50 ⊢
  generalize (q ^ 51; q ^ 120)_∞ = a51 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha51 ⊢
  generalize (q ^ 52; q ^ 120)_∞ = a52 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha52 ⊢
  generalize (q ^ 53; q ^ 120)_∞ = a53 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha53 ⊢
  generalize (q ^ 54; q ^ 120)_∞ = a54 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha54 ⊢
  generalize (q ^ 55; q ^ 120)_∞ = a55 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha55 ⊢
  generalize (q ^ 56; q ^ 120)_∞ = a56 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha56 ⊢
  generalize (q ^ 57; q ^ 120)_∞ = a57 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha57 ⊢
  generalize (q ^ 58; q ^ 120)_∞ = a58 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha58 ⊢
  generalize (q ^ 59; q ^ 120)_∞ = a59 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha59 ⊢
  generalize (q ^ 60; q ^ 120)_∞ = a60 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha60 ⊢
  generalize (q ^ 61; q ^ 120)_∞ = a61 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha61 ⊢
  generalize (q ^ 62; q ^ 120)_∞ = a62 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha62 ⊢
  generalize (q ^ 63; q ^ 120)_∞ = a63 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha63 ⊢
  generalize (q ^ 64; q ^ 120)_∞ = a64 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha64 ⊢
  generalize (q ^ 65; q ^ 120)_∞ = a65 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha65 ⊢
  generalize (q ^ 66; q ^ 120)_∞ = a66 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha66 ⊢
  generalize (q ^ 67; q ^ 120)_∞ = a67 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha67 ⊢
  generalize (q ^ 68; q ^ 120)_∞ = a68 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha68 ⊢
  generalize (q ^ 69; q ^ 120)_∞ = a69 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha69 ⊢
  generalize (q ^ 70; q ^ 120)_∞ = a70 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha70 ⊢
  generalize (q ^ 71; q ^ 120)_∞ = a71 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha71 ⊢
  generalize (q ^ 72; q ^ 120)_∞ = a72 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha72 ⊢
  generalize (q ^ 73; q ^ 120)_∞ = a73 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha73 ⊢
  generalize (q ^ 74; q ^ 120)_∞ = a74 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha74 ⊢
  generalize (q ^ 75; q ^ 120)_∞ = a75 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha75 ⊢
  generalize (q ^ 76; q ^ 120)_∞ = a76 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha76 ⊢
  generalize (q ^ 77; q ^ 120)_∞ = a77 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha77 ⊢
  generalize (q ^ 78; q ^ 120)_∞ = a78 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha78 ⊢
  generalize (q ^ 79; q ^ 120)_∞ = a79 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha79 ⊢
  generalize (q ^ 80; q ^ 120)_∞ = a80 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha80 ⊢
  generalize (q ^ 81; q ^ 120)_∞ = a81 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha81 ⊢
  generalize (q ^ 82; q ^ 120)_∞ = a82 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha82 ⊢
  generalize (q ^ 83; q ^ 120)_∞ = a83 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha83 ⊢
  generalize (q ^ 84; q ^ 120)_∞ = a84 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha84 ⊢
  generalize (q ^ 85; q ^ 120)_∞ = a85 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha85 ⊢
  generalize (q ^ 86; q ^ 120)_∞ = a86 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha86 ⊢
  generalize (q ^ 87; q ^ 120)_∞ = a87 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha87 ⊢
  generalize (q ^ 88; q ^ 120)_∞ = a88 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha88 ⊢
  generalize (q ^ 89; q ^ 120)_∞ = a89 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha89 ⊢
  generalize (q ^ 90; q ^ 120)_∞ = a90 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha90 ⊢
  generalize (q ^ 91; q ^ 120)_∞ = a91 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha91 ⊢
  generalize (q ^ 92; q ^ 120)_∞ = a92 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha92 ⊢
  generalize (q ^ 93; q ^ 120)_∞ = a93 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha93 ⊢
  generalize (q ^ 94; q ^ 120)_∞ = a94 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha94 ⊢
  generalize (q ^ 95; q ^ 120)_∞ = a95 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha95 ⊢
  generalize (q ^ 96; q ^ 120)_∞ = a96 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha96 ⊢
  generalize (q ^ 97; q ^ 120)_∞ = a97 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha97 ⊢
  generalize (q ^ 98; q ^ 120)_∞ = a98 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha98 ⊢
  generalize (q ^ 99; q ^ 120)_∞ = a99 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha99 ⊢
  generalize (q ^ 100; q ^ 120)_∞ = a100 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha100 ⊢
  generalize (q ^ 101; q ^ 120)_∞ = a101 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha101 ⊢
  generalize (q ^ 102; q ^ 120)_∞ = a102 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha102 ⊢
  generalize (q ^ 103; q ^ 120)_∞ = a103 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha103 ⊢
  generalize (q ^ 104; q ^ 120)_∞ = a104 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha104 ⊢
  generalize (q ^ 105; q ^ 120)_∞ = a105 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha105 ⊢
  generalize (q ^ 106; q ^ 120)_∞ = a106 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha106 ⊢
  generalize (q ^ 107; q ^ 120)_∞ = a107 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha107 ⊢
  generalize (q ^ 108; q ^ 120)_∞ = a108 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha108 ⊢
  generalize (q ^ 109; q ^ 120)_∞ = a109 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha109 ⊢
  generalize (q ^ 110; q ^ 120)_∞ = a110 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha110 ⊢
  generalize (q ^ 111; q ^ 120)_∞ = a111 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha111 ⊢
  generalize (q ^ 112; q ^ 120)_∞ = a112 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha112 ⊢
  generalize (q ^ 113; q ^ 120)_∞ = a113 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha113 ⊢
  generalize (q ^ 114; q ^ 120)_∞ = a114 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha114 ⊢
  generalize (q ^ 115; q ^ 120)_∞ = a115 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha115 ⊢
  generalize (q ^ 116; q ^ 120)_∞ = a116 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha116 ⊢
  generalize (q ^ 117; q ^ 120)_∞ = a117 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha117 ⊢
  generalize (q ^ 118; q ^ 120)_∞ = a118 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha118 ⊢
  generalize (q ^ 119; q ^ 120)_∞ = a119 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha119 ⊢
  generalize (q ^ 120; q ^ 120)_∞ = a120 at h0 h1 h2 h3 h4 h5 h6 h7 h8 ha120 ⊢
  linear_combination (norm := skip) ((1 : ℂ) / 2) * (a36 * a84) / (q ^ 7 * a5 * a9 * a10 * a13 * a15
      * a17 * a18 ^ 2 * a20 * a21 * a25 * a30 * a35 * a39 * a40 * a42 ^ 2 * a43 * a45 * a47 * a50 *
      a51 * a55 * a60 * a65 * a69 * a70 * a73 * a75 * a77 * a78 ^ 2 * a80 * a81 * a85 * a90 * a95 *
      a99 * a100 * a102 ^ 2 * a103 * a105 * a107 * a110 * a111 * a115 * a120 ^ 3) * h0 + ((1 : ℂ) /
      2) / (q ^ 8 * a5 * a6 * a10 * a12 ^ 2 * a13 * a15 * a17 * a20 * a25 * a30 * a35 * a36 * a40 *
      a43 * a45 * a47 * a48 ^ 2 * a50 * a54 * a55 * a60 * a65 * a66 * a70 * a72 ^ 2 * a73 * a75 *
      a77 * a80 * a84 * a85 * a90 * a95 * a100 * a103 * a105 * a107 * a108 ^ 2 * a110 * a114 * a115
      * a120 ^ 3) * h1 + ((1 : ℂ) / 2) * (a36 * a84) / (q ^ 10 * a5 * a7 * a9 * a10 * a15 * a18 ^ 2
      * a20 * a21 * a23 * a25 * a30 * a35 * a37 * a39 * a40 * a42 ^ 2 * a45 * a50 * a51 * a53 * a55
      * a60 * a65 * a67 * a69 * a70 * a75 * a78 ^ 2 * a80 * a81 * a83 * a85 * a90 * a95 * a97 * a99
      * a100 * a102 ^ 2 * a105 * a110 * a111 * a113 * a115 * a120 ^ 3) * h2 + ((1 : ℂ) / 2) / (q ^ 6
      * a5 * a6 * a7 * a10 * a12 ^ 2 * a15 * a20 * a23 * a25 * a30 * a35 * a36 * a37 * a40 * a45 *
      a48 ^ 2 * a50 * a53 * a54 * a55 * a60 * a65 * a66 * a67 * a70 * a72 ^ 2 * a75 * a80 * a83 *
      a84 * a85 * a90 * a95 * a97 * a100 * a105 * a108 ^ 2 * a110 * a113 * a114 * a115 * a120 ^ 3) *
      h3 + ((1 : ℂ) / 2) * (a30 * a36 * a84 * a90) / (q ^ 18 * a5 * a9 * a10 * a15 * a18 * a20 ^ 2 *
      a21 * a25 * a35 * a39 * a40 ^ 2 * a42 * a45 * a50 * a51 * a55 * a60 * a65 * a69 * a70 * a75 *
      a78 * a80 ^ 2 * a81 * a85 * a95 * a99 * a100 ^ 2 * a102 * a105 * a110 * a111 * a115 * a120 ^
      3) * h4 + (-1 : ℂ) * (q ^ 4) / (a5 * a10 * a15 * a20 * a25 * a30 * a35 * a40 * a45 * a50 * a55
      * a60 * a65 * a70 * a75 * a80 * a85 * a90 * a95 * a100 * a105 * a110 * a115 * a120) * h5 +
      ((-1 : ℂ) / 2) * (a6 * a30 * a36 * a54 * a66 * a84 * a90 * a114) / (q ^ 5 * a3 * a5 * a10 *
      a12 * a15 * a18 ^ 2 * a20 * a25 * a27 * a33 * a35 * a40 * a42 ^ 2 * a45 * a48 * a50 * a55 *
      a57 * a60 * a63 * a65 * a70 * a72 * a75 * a78 ^ 2 * a80 * a85 * a87 * a93 * a95 * a100 * a102
      ^ 2 * a105 * a108 * a110 * a115 * a117 * a120 ^ 3) * h6 + ((1 : ℂ) / 2) * (a9 * a21 * a30 *
      a39 * a51 * a69 * a81 * a90 * a99 * a111) / (q ^ 17 * a3 * a5 * a10 * a12 ^ 2 * a15 * a18 *
      a20 * a25 * a27 * a33 * a35 * a36 * a40 * a42 * a45 * a48 ^ 2 * a50 * a55 * a57 * a60 * a63 *
      a65 * a70 * a72 ^ 2 * a75 * a78 * a80 * a84 * a85 * a87 * a93 * a95 * a100 * a102 * a105 *
      a108 ^ 2 * a110 * a115 * a117 * a120 ^ 3) * h7 + ((-1 : ℂ) / 2) * (a24 * a60 * a96) / (q ^ 5 *
      a5 * a10 * a12 * a15 * a20 * a25 * a30 * a35 * a40 * a45 * a48 * a50 * a55 * a65 * a70 * a72 *
      a75 * a80 * a85 * a90 * a95 * a100 * a105 * a108 * a110 * a115 * a120) * h8
  field_simp
  ring


set_option maxHeartbeats 4000000 in
-- The closing `field_simp`/`ring` over the atoms `(qʳ; q¹²⁰)_∞` needs more heartbeats.
/-- **The theta identity `(II₁)`**: for `0 < ‖q‖ < 1`,
`−3J₁(q⁻²D(q, q⁵) + q⁻⁵D(q⁻⁴, q¹⁰)) + 3J₁R₁ =
(3/2)q⁻⁵J₅ j(q; q⁵) j(q²⁴; q¹²⁰) j(q⁶⁰; q¹²⁰)/(j(q¹²; q¹²⁰) j(q⁴⁸; q¹²⁰))`
(the left-hand side is the `D`- and `R₁`-part of the right-hand side of `n77_ajf_TI1`). -/
theorem n77_ajg_II1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    -(3 * qPochhammerInf q q * (alSplitTwoCorr (q ^ 15) q (q ^ 5) / q ^ 2 +
      alSplitTwoCorr (q ^ 15) (q ^ (-4 : ℤ)) (q ^ 10) / q ^ 5)) +
        3 * qPochhammerInf q q * n77_ajf_R1 q =
      3 / 2 * qPochhammerInf (q ^ 5) (q ^ 5) * jTheta (q ^ 5) q *
        jTheta (q ^ 120) (q ^ 24) * jTheta (q ^ 120) (q ^ 60) /
          (q ^ 5 * jTheta (q ^ 120) (q ^ 12) * jTheta (q ^ 120) (q ^ 48)) := by
  have h := n77_ajg_X1 hq0 hq
  have e := n77_ajg_D hq0 1 5
  rw [zpow_one] at e
  rw [e, n77_ajg_D hq0 (-4) 10]
  simp only [n77_ajg_delta hq0, n77_ajf_R1, n77_ajg_jJ, n77_ajg_jJ1]
  simp only [Int.reduceAdd, Int.reduceMul, Int.reduceSub, Nat.cast_ofNat, Int.reduceNeg,
    zpow_ofNat, zpow_neg]
  have := n77_ajg_Jne hq0 hq (N := 5) (by norm_num) (s := 1) 1 (Or.inr ⟨rfl, by norm_num⟩)
  have := n77_ajg_Jne hq0 hq (N := 15) (by norm_num) (s := 1) 5 (Or.inr ⟨rfl, by norm_num⟩)
  have := n77_ajg_Jne hq0 hq (N := 15) (by norm_num) (s := 1) 6 (Or.inr ⟨rfl, by norm_num⟩)
  have := n77_ajg_Jne hq0 hq (N := 15) (by norm_num) (s := 1) 10 (Or.inr ⟨rfl, by norm_num⟩)
  have := n77_ajg_Jne hq0 hq (N := 60) (by norm_num) (s := (-1)) 0 (Or.inl rfl)
  have := n77_ajg_Jne hq0 hq (N := 60) (by norm_num) (s := (-1)) 12 (Or.inl rfl)
  have := n77_ajg_Jne hq0 hq (N := 60) (by norm_num) (s := (-1)) 25 (Or.inl rfl)
  have := n77_ajg_Jne hq0 hq (N := 60) (by norm_num) (s := (-1)) 35 (Or.inl rfl)
  have := n77_ajg_Jne hq0 hq (N := 60) (by norm_num) (s := (-1)) 42 (Or.inl rfl)
  have := n77_ajg_Jne hq0 hq (N := 60) (by norm_num) (s := (-1)) 55 (Or.inl rfl)
  have := n77_ajg_Jne hq0 hq (N := 60) (by norm_num) (s := (-1)) 65 (Or.inl rfl)
  have := n77_ajg_Jne hq0 hq (N := 60) (by norm_num) (s := (-1)) 72 (Or.inl rfl)
  have := n77_ajg_Jne hq0 hq (N := 60) (by norm_num) (s := 1) (-23) (Or.inr ⟨rfl, by norm_num⟩)
  have := n77_ajg_Jne hq0 hq (N := 60) (by norm_num) (s := 1) (-13) (Or.inr ⟨rfl, by norm_num⟩)
  have := n77_ajg_Jne hq0 hq (N := 60) (by norm_num) (s := 1) 7 (Or.inr ⟨rfl, by norm_num⟩)
  have := n77_ajg_Jne hq0 hq (N := 60) (by norm_num) (s := 1) 12 (Or.inr ⟨rfl, by norm_num⟩)
  have := n77_ajg_Jne hq0 hq (N := 60) (by norm_num) (s := 1) 17 (Or.inr ⟨rfl, by norm_num⟩)
  have := n77_ajg_Jne hq0 hq (N := 60) (by norm_num) (s := 1) 25 (Or.inr ⟨rfl, by norm_num⟩)
  have := n77_ajg_Jne hq0 hq (N := 60) (by norm_num) (s := 1) 35 (Or.inr ⟨rfl, by norm_num⟩)
  have := n77_ajg_Jne hq0 hq (N := 60) (by norm_num) (s := 1) 42 (Or.inr ⟨rfl, by norm_num⟩)
  have := n77_ajg_Jne hq0 hq (N := 60) (by norm_num) (s := 1) 55 (Or.inr ⟨rfl, by norm_num⟩)
  have := n77_ajg_Jne hq0 hq (N := 60) (by norm_num) (s := 1) 65 (Or.inr ⟨rfl, by norm_num⟩)
  have := n77_ajg_Jne hq0 hq (N := 60) (by norm_num) (s := 1) 72 (Or.inr ⟨rfl, by norm_num⟩)
  have := n77_ajg_Jne hq0 hq (N := 120) (by norm_num) (s := 1) 12 (Or.inr ⟨rfl, by norm_num⟩)
  have := n77_ajg_Jne hq0 hq (N := 120) (by norm_num) (s := 1) 24 (Or.inr ⟨rfl, by norm_num⟩)
  have := n77_ajg_Jne hq0 hq (N := 120) (by norm_num) (s := 1) 48 (Or.inr ⟨rfl, by norm_num⟩)
  have := n77_ajg_Jne hq0 hq (N := 120) (by norm_num) (s := 1) 60 (Or.inr ⟨rfl, by norm_num⟩)
  have hJ1 : qPochhammerInf q q ≠ 0 := QSeries.AppellLerch.qPochhammerInf_self_ne_zero hq
  simp only [pow_one] at h ⊢
  linear_combination (norm := skip) (3 * qPochhammerInf q q) * h
  field_simp
  ring

end MockTheta.N77
