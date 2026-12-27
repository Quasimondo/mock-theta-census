module

public import MockTheta.N77AJ6Hecke
public import QSeries.AppellLerch.HeckeThm03Y
public import QSeries.AppellLerch.JThetaParity
public import QSeries.AppellLerch.ThetaCube
import Mathlib.Tactic

/-!
# Theorem 0.3 of Hickerson–Mortenson at the points of `f₀` and `f₁`

For `w ∈ ℂ`, `0 < |w| < 1`, `q = w⁸`, `x = wᵏ`, `y = −wᵏ`, `k ∈ {5, 9}`:

* `n77_aj6_notPole`: `x` is no pole of type I or II of `f_{3,7,3}(x, y, −w²)` (`20 ∤ k + 7`);
* `n77_aj6_heckeGArg`: the arguments of the Appell–Lerch sums in `g_{3,7,3}` are
  `w^{132 − 80t − 4k}`, with nome `(−w²)^{120} = q³⁰`;
* `n77_aj6_g_f0`: `g_{3,7,3}(w⁵, −w⁵, −w², −1, −1) = 2(q)_∞(m(q¹⁴, q³⁰, −1) + q⁻²m(q⁴, q³⁰, −1))`;
* `n77_aj6_g_f1`: `g_{3,7,3}(w⁹, −w⁹, −w², −1, −1) = 2(q)_∞(q⁻³m(q², q³⁰, −1) +
  q⁻⁹m(q⁻⁸, q³⁰, −1))`.

The theta coefficients `j(Q^{7t}x; Q³) ± j(−Q^{7t}x; Q³)`, `Q = −w²`, are the even and odd parts
`jTheta_add_neg`, `jTheta_sub_neg` (nome `Q¹² = q³`), reduced with `jTheta_zpow_mul` to
`j(q; q³) = j(q²; q³) = (q)_∞` and `j(1; q³) = 0`.
-/

@[expose] public section

open Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Analytic QSeries.Identities

variable {w : ℂ}

lemma n77_aj6_zc (n : ℤ) (_h : n ∈ ({0, 1, 2, 3, 4, 5, 8} : Finset ℤ)) :
    zChoose2 n = n * (n - 1) / 2 := rfl

lemma n77_aj6_norm_inj (hw0 : w ≠ 0) (hw : ‖w‖ < 1) {m n : ℤ} (h : ‖w‖ ^ m = ‖w‖ ^ n) :
    m = n :=
  zpow_right_injective₀ (norm_pos_iff.mpr hw0) hw.ne h

/-- `wᵏ` is no pole of `f_{3,7,3}(wᵏ, −wᵏ, −w²)` if `20 ∤ k + 7`. -/
theorem n77_aj6_notPole (hw0 : w ≠ 0) (hw : ‖w‖ < 1) (k : ℤ) (hk : ¬ (20 : ℤ) ∣ k + 7) :
    w ^ k ∉ heckePoleI 1 4 (-w ^ k) (-w ^ 2) ∧ w ^ k ∉ heckePoleII 1 4 (-w ^ k) (-w ^ 2) := by
  have hE : heckeThE 1 4 = 14 := by decide
  have hD : heckeThD 1 4 = 40 := by decide
  have ha : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  constructor
  · rintro ⟨v, hv⟩
    rw [hE, hD, neg_neg] at hv
    have h := congrArg norm hv
    simp only [norm_zpow, norm_neg, norm_mul, norm_pow] at h
    simp only [← zpow_natCast ‖w‖ 2, ← zpow_mul] at h
    rw [← zpow_add₀ ha.ne'] at h
    have := n77_aj6_norm_inj hw0 hw h
    push_cast at this
    exact hk ⟨-v, by linarith⟩
  · rintro ⟨v, hv⟩
    rw [hE, hD, neg_neg] at hv
    have h := congrArg norm hv
    simp only [norm_zpow, norm_neg, norm_mul, norm_pow] at h
    simp only [← zpow_natCast ‖w‖ 2, ← zpow_mul] at h
    rw [← zpow_add₀ ha.ne'] at h
    have := n77_aj6_norm_inj hw0 hw h
    push_cast at this
    exact hk ⟨-v, by linarith⟩

lemma n77_aj6_negsq_zpow (e : ℤ) (he : Even e) : (-w ^ 2) ^ e = w ^ (2 * e) := by
  rw [he.neg_zpow, ← zpow_natCast w 2, ← zpow_mul]
  rfl

/-- The arguments of `g_{3,7,3}(wᵏ, −wᵏ, −w², ·, ·)`. -/
theorem n77_aj6_heckeGArg (hw0 : w ≠ 0) (k t : ℤ) :
    heckeGArg 3 7 3 (w ^ k) (-w ^ k) (-w ^ 2) t = w ^ (132 - 80 * t - 4 * k) ∧
      heckeGArg 3 7 3 (-w ^ k) (w ^ k) (-w ^ 2) t = w ^ (132 - 80 * t - 4 * k) := by
  have c8 : zChoose2 (7 + 1) = 28 := by decide
  have c4 : zChoose2 (3 + 1) = 6 := by decide
  have ev : Even (3 * 28 - 3 * 6 - t * (7 ^ 2 - 3 * 3)) := ⟨33 - 20 * t, by ring⟩
  have o3 : Odd (3 : ℤ) := by decide
  have o7 : Odd (7 : ℤ) := by decide
  simp only [heckeGArg]
  rw [c8, c4, n77_aj6_negsq_zpow _ ev, neg_neg]
  constructor
  · simp only [o7.neg_zpow, ← zpow_mul]
    rw [neg_mul, neg_div_neg_eq,
      ← zpow_add₀ hw0, ← zpow_sub₀ hw0]
    congr 1; ring
  · simp only [o3.neg_zpow, ← zpow_mul]
    rw [neg_mul_neg, mul_div_assoc,
      ← zpow_sub₀ hw0, ← zpow_add₀ hw0]
    congr 1; ring

lemma n77_aj6_heckeG_expand (x y Q z : ℂ) :
    heckeG 3 7 3 x y Q z z =
      ∑ t ∈ range 3, (heckeGT 3 7 3 x y Q z t + heckeGT 3 7 3 y x Q z t) := by
  rw [heckeG, sum_add_distrib]
  rfl

lemma n77_aj6_pair (x Q z : ℂ) (t : ℤ)
    (hA : heckeGArg 3 7 3 (-x) x Q t = heckeGArg 3 7 3 x (-x) Q t) :
    heckeGT 3 7 3 x (-x) Q z t + heckeGT 3 7 3 (-x) x Q z t =
      Q ^ (3 * zChoose2 t) * (x ^ t * jTheta (Q ^ (3 : ℤ)) (Q ^ (7 * t) * x) +
        (-x) ^ t * jTheta (Q ^ (3 : ℤ)) (-(Q ^ (7 * t) * x))) *
      appellLerch (heckeGArg 3 7 3 x (-x) Q t) (Q ^ (3 * (7 ^ 2 - 3 * 3) : ℤ)) z := by
  simp only [heckeGT, hA, neg_neg, mul_neg]
  ring

lemma n77_aj6_P (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
    (-w ^ 2) ^ (3 : ℤ) = -w ^ 6 ∧ -w ^ 6 ≠ 0 ∧ ‖-w ^ 6‖ < 1 := by
  refine ⟨by rw [zpow_ofNat]; ring, neg_ne_zero.mpr (pow_ne_zero 6 hw0), ?_⟩
  rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw (by norm_num)

lemma n77_aj6_q (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
    w ^ 8 ≠ 0 ∧ ‖w ^ 8‖ < 1 ∧ (w ^ 8) ^ 3 ≠ 0 ∧ ‖(w ^ 8) ^ 3‖ < 1 := by
  have h1 : ‖w ^ 8‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw (by norm_num)
  refine ⟨pow_ne_zero 8 hw0, h1, pow_ne_zero 3 (pow_ne_zero 8 hw0), ?_⟩
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h1 (by norm_num)

lemma n77_aj6_base : (-w ^ 2) ^ (3 * (7 ^ 2 - 3 * 3) : ℤ) = (w ^ 8) ^ 30 := by
  rw [n77_aj6_negsq_zpow _ ⟨60, by norm_num⟩,
    show (2 * (3 * (7 ^ 2 - 3 * 3)) : ℤ) = 240 by norm_num, zpow_ofNat]
  ring

/-- `j(q^{3k}z; q³)` for `q = w⁸`. -/
lemma n77_aj6_jred (hw0 : w ≠ 0) (hw : ‖w‖ < 1) (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    jTheta ((w ^ 8) ^ 3) (((w ^ 8) ^ 3) ^ k * z) =
      (-1) ^ k * ((w ^ 8) ^ 3) ^ (-zChoose2 k) * z ^ (-k) * jTheta ((w ^ 8) ^ 3) z := by
  obtain ⟨_, _, h3, h4⟩ := n77_aj6_q hw0 hw
  exact jTheta_zpow_mul h3 h4 hz k

/-- **`g_{3,7,3}` at the point of `f₀`**. -/
theorem n77_aj6_g_f0 (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
    heckeG 3 7 3 (w ^ 5) (-w ^ 5) (-w ^ 2) (-1) (-1) =
      2 * qPochhammerInf (w ^ 8) (w ^ 8) * (appellLerch ((w ^ 8) ^ 14) ((w ^ 8) ^ 30) (-1) +
        appellLerch ((w ^ 8) ^ 4) ((w ^ 8) ^ 30) (-1) / (w ^ 8) ^ 2) := by
  obtain ⟨hPe, hP0, hP⟩ := n77_aj6_P hw0 hw
  obtain ⟨hq0, hq, h30, h3⟩ := n77_aj6_q hw0 hw
  have e : (w ^ 5 : ℂ) = w ^ (5 : ℤ) := (zpow_natCast w 5).symm
  rw [e, n77_aj6_heckeG_expand]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one]
  rw [n77_aj6_pair _ _ _ 0 ((n77_aj6_heckeGArg hw0 5 0).2.trans (n77_aj6_heckeGArg hw0 5 0).1.symm),
    n77_aj6_pair _ _ _ 1 ((n77_aj6_heckeGArg hw0 5 1).2.trans (n77_aj6_heckeGArg hw0 5 1).1.symm),
    n77_aj6_pair _ _ _ 2 ((n77_aj6_heckeGArg hw0 5 2).2.trans (n77_aj6_heckeGArg hw0 5 2).1.symm)]
  simp only [(n77_aj6_heckeGArg hw0 5 _).1, n77_aj6_base, hPe]
  have c0 : zChoose2 0 = 0 := by decide
  have c1 : zChoose2 1 = 0 := by decide
  have c2 : zChoose2 2 = 1 := by decide
  push_cast
  rw [c0, c1, c2, ← e]
  norm_num
  -- `t = 0`
  have j0 := jTheta_add_neg hP0 hP (pow_ne_zero 5 hw0)
  rw [show -(-w ^ 6) * (w ^ 5) ^ 2 = (w ^ 8) ^ 2 by ring, show (-w ^ 6) ^ 4 = (w ^ 8) ^ 3 by ring,
    jTheta_cube_sq hq0 hq] at j0
  -- `t = 1`
  have j1 := jTheta_sub_neg hP0 hP (z := (-w ^ 2) ^ 7 * w ^ 5) (by
    exact mul_ne_zero (pow_ne_zero 7 (neg_ne_zero.mpr (pow_ne_zero 2 hw0))) (pow_ne_zero 5 hw0))
  rw [show -(-w ^ 6) ^ 3 * ((-w ^ 2) ^ 7 * w ^ 5) ^ 2 = ((w ^ 8) ^ 3) ^ (2 : ℤ) * w ^ 8 by
      rw [zpow_ofNat]; ring, show (-w ^ 6) ^ 4 = (w ^ 8) ^ 3 by ring,
    n77_aj6_jred hw0 hw 2 hq0, jTheta_cube_self hq0 hq, c2] at j1
  -- `t = 2`
  have j2 := jTheta_add_neg hP0 hP (z := (w ^ 2) ^ 14 * w ^ 5) (by
    exact mul_ne_zero (pow_ne_zero 14 (pow_ne_zero 2 hw0)) (pow_ne_zero 5 hw0))
  rw [show -(-w ^ 6) * ((w ^ 2) ^ 14 * w ^ 5) ^ 2 = ((w ^ 8) ^ 3) ^ (3 : ℤ) * 1 by
      rw [zpow_ofNat]; ring, show (-w ^ 6) ^ 4 = (w ^ 8) ^ 3 by ring,
    n77_aj6_jred hw0 hw 3 one_ne_zero, jTheta_one h3] at j2
  rw [show w ^ 112 = (w ^ 8) ^ 14 by ring, show w ^ 32 = (w ^ 8) ^ 4 by ring]
  norm_num at j1 j2
  linear_combination (norm := skip) appellLerch ((w ^ 8) ^ 14) ((w ^ 8) ^ 30) (-1) * j0 +
    w ^ 5 * appellLerch ((w ^ 8) ^ 4) ((w ^ 8) ^ 30) (-1) * j1 +
    ((-w ^ 2) ^ 3 * (w ^ 5) ^ 2 * appellLerch (w ^ 48)⁻¹ ((w ^ 8) ^ 30) (-1)) * j2
  field_simp
  ring

/-- **`g_{3,7,3}` at the point of `f₁`**. -/
theorem n77_aj6_g_f1 (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
    heckeG 3 7 3 (w ^ 9) (-w ^ 9) (-w ^ 2) (-1) (-1) =
      2 * qPochhammerInf (w ^ 8) (w ^ 8) *
        (appellLerch ((w ^ 8) ^ 2) ((w ^ 8) ^ 30) (-1) / (w ^ 8) ^ 3 +
          appellLerch ((w ^ 8) ^ 8)⁻¹ ((w ^ 8) ^ 30) (-1) / (w ^ 8) ^ 9) := by
  obtain ⟨hPe, hP0, hP⟩ := n77_aj6_P hw0 hw
  obtain ⟨hq0, hq, h30, h3⟩ := n77_aj6_q hw0 hw
  have e : (w ^ 9 : ℂ) = w ^ (9 : ℤ) := (zpow_natCast w 9).symm
  rw [e, n77_aj6_heckeG_expand]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one]
  rw [n77_aj6_pair _ _ _ 0 ((n77_aj6_heckeGArg hw0 9 0).2.trans (n77_aj6_heckeGArg hw0 9 0).1.symm),
    n77_aj6_pair _ _ _ 1 ((n77_aj6_heckeGArg hw0 9 1).2.trans (n77_aj6_heckeGArg hw0 9 1).1.symm),
    n77_aj6_pair _ _ _ 2 ((n77_aj6_heckeGArg hw0 9 2).2.trans (n77_aj6_heckeGArg hw0 9 2).1.symm)]
  simp only [(n77_aj6_heckeGArg hw0 9 _).1, n77_aj6_base, hPe]
  have c0 : zChoose2 0 = 0 := by decide
  have c1 : zChoose2 1 = 0 := by decide
  have c2 : zChoose2 2 = 1 := by decide
  push_cast
  rw [c0, c1, c2, ← e]
  norm_num
  -- `t = 0`
  have j0 := jTheta_add_neg hP0 hP (pow_ne_zero 9 hw0)
  rw [show -(-w ^ 6) * (w ^ 9) ^ 2 = (w ^ 8) ^ 3 * 1 by ring,
    show (-w ^ 6) ^ 4 = (w ^ 8) ^ 3 by ring, jTheta_mul_q h30 h3 one_ne_zero, jTheta_one h3] at j0
  -- `t = 1`
  have j1 := jTheta_sub_neg hP0 hP (z := (-w ^ 2) ^ 7 * w ^ 9) (by
    exact mul_ne_zero (pow_ne_zero 7 (neg_ne_zero.mpr (pow_ne_zero 2 hw0))) (pow_ne_zero 9 hw0))
  rw [show -(-w ^ 6) ^ 3 * ((-w ^ 2) ^ 7 * w ^ 9) ^ 2 = ((w ^ 8) ^ 3) ^ (2 : ℤ) * (w ^ 8) ^ 2 by
      rw [zpow_ofNat]; ring, show (-w ^ 6) ^ 4 = (w ^ 8) ^ 3 by ring,
    n77_aj6_jred hw0 hw 2 (pow_ne_zero 2 hq0), jTheta_cube_sq hq0 hq, c2] at j1
  -- `t = 2`
  have j2 := jTheta_add_neg hP0 hP (z := (w ^ 2) ^ 14 * w ^ 9) (by
    exact mul_ne_zero (pow_ne_zero 14 (pow_ne_zero 2 hw0)) (pow_ne_zero 9 hw0))
  rw [show -(-w ^ 6) * ((w ^ 2) ^ 14 * w ^ 9) ^ 2 = ((w ^ 8) ^ 3) ^ (3 : ℤ) * w ^ 8 by
      rw [zpow_ofNat]; ring, show (-w ^ 6) ^ 4 = (w ^ 8) ^ 3 by ring,
    n77_aj6_jred hw0 hw 3 hq0, jTheta_cube_self hq0 hq] at j2
  have c3 : zChoose2 3 = 3 := by decide
  rw [c3] at j2
  rw [show w ^ 16 = (w ^ 8) ^ 2 by ring, show (w ^ 64)⁻¹ = ((w ^ 8) ^ 8)⁻¹ by ring]
  norm_num at j0 j1 j2
  linear_combination (norm := skip) appellLerch (w ^ 96) ((w ^ 8) ^ 30) (-1) * j0 +
    w ^ 9 * appellLerch ((w ^ 8) ^ 2) ((w ^ 8) ^ 30) (-1) * j1 +
    ((-w ^ 2) ^ 3 * (w ^ 9) ^ 2 * appellLerch ((w ^ 8) ^ 8)⁻¹ ((w ^ 8) ^ 30) (-1)) * j2
  field_simp
  ring

end MockTheta.N77

end
