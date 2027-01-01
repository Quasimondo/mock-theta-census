module

public import MockTheta.N77AJFBase
public import QSeries.AppellLerch.JThetaDissect
public import QSeries.AppellLerch.ThetaCube
import Mathlib.Tactic

/-!
# The Appell–Lerch parts of `χ₀` and `χ₁`

Over `ℂ`, `0 < ‖q‖ < 1`, with `M(e) = m(−qᵉ, q⁶⁰, −1)`, `θ(A, B)` as in `MockTheta.N77AJFBase`
and `J̄ = j(−1; q⁶⁰)`: Theorem 0.3 of Hickerson–Mortenson at the sixteen points of
`n77_ajc_chi0_hecke`, `n77_ajc_chi1_hecke` (`n77_ajf_F`), the reductions `M(−e) = −qᵉM(e)`,
`M(e) = 1 − M(60 − e)` of the thirty-two Appell–Lerch sums and of their theta coefficients
`j(−q^{A+18t}; q¹²)` to `j(−qˢ; q¹²)`, `0 ≤ s ≤ 6`, and
`(q; q)_∞ = j(q; q³) = j(−q⁵; q¹²) − q j(−q; q¹²)` (`n77_ajf_J1`) give

* `n77_ajf_chi0_red`: `(q)_∞χ₀(q) = 2(q)_∞ − 3(q)_∞(M(29) + q⁻⁷M(1) + q⁻¹M(19) + q⁻³M(11))
  + Θ₀/J̄`;
* `n77_ajf_chi1_red`: `(q)_∞χ₁(q) = −3(q)_∞(q⁻²M(17) + q⁻³M(13) + q⁻⁵M(7) + q⁻¹M(23)) + Θ₁/J̄`;

with `Θ₀ = θ(8, 11) + qθ(11, 13) − qθ(14, 11) − q⁴θ(16, 23) − q²θ(17, 13) − q⁴θ(17, 17)
− q⁶θ(20, 19) + q⁵θ(23, 17)` (`n77_ajf_Th0`) and `Θ₁ = θ(10, 11) + qθ(13, 13) − q²θ(14, 17)
− q³θ(16, 17) − q⁴θ(17, 19) − q⁴θ(19, 17) − q⁵θ(19, 19) − q⁶θ(22, 19)` (`n77_ajf_Th1`).
The reduction was found by the scratch script `tmp/t357/AJF/gen.py` (after `tmp/t357/AJD/c3b.py`).
-/

@[expose] public section

open Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Identities QSeries.Analytic

variable {q : ℂ}

/-- `(q; q)_∞ = j(−q⁵; q¹²) − q j(−q; q¹²)`. -/
lemma n77_ajf_J1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    qPochhammerInf q q = n77_ajf_Jt q 5 - q * n77_ajf_Jt q 1 := by
  have h3 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  have h := jTheta_dissect h3 (n77_ajf_norm_pow hq 3 (by norm_num)) hq0 (m := 2) (by norm_num)
  rw [jTheta_cube_self hq0 hq] at h
  rw [h, ← n77_ajf_Jt_refl hq0 hq 1 11 (by norm_num)]
  simp only [show (2 : ℤ).toNat = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_zero,
    jDissectTerm, n77_ajf_Jt]
  have c2 : zChoose2 2 = 1 := by decide
  have c0 : zChoose2 ((0 : ℕ) : ℤ) = 0 := by decide
  have c1 : zChoose2 ((1 : ℕ) : ℤ) = 0 := by decide
  rw [c2, c0, c1]
  simp only [Nat.cast_zero, Nat.cast_one, zpow_zero, zpow_one, zero_mul, add_zero, one_mul,
    mul_one]
  rw [show (2 : ℤ) ^ 2 = 4 by norm_num, show (2 : ℤ) + 1 = 3 by norm_num,
    show (1 : ℤ) + 2 = 3 by norm_num]
  simp only [zpow_ofNat]
  rw [show (q ^ 3) ^ 4 = q ^ 12 by ring, show (-1 : ℂ) ^ 3 * q ^ 3 * q ^ 2 = -q ^ 5 by ring,
    show (-1 : ℂ) ^ 3 * (q ^ 3) ^ (1 + 2) * q ^ 2 = -q ^ 11 by ring]
  ring

/-- `Θ₀`, the theta part of `(q)_∞χ₀`. -/
def n77_ajf_Th0 (q : ℂ) : ℂ :=
  n77_ajf_th q 8 11 + q * n77_ajf_th q 11 13 - q * n77_ajf_th q 14 11 - q ^ 4 * n77_ajf_th q 16 23
  - q ^ 2 * n77_ajf_th q 17 13 - q ^ 4 * n77_ajf_th q 17 17 - q ^ 6 * n77_ajf_th q 20 19 +
  q ^ 5 * n77_ajf_th q 23 17

/-- **The Appell–Lerch part of `χ₀`** (see the module docstring). -/
theorem n77_ajf_chi0_red (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    qPochhammerInf q q * n77_ac1_chi0 q =
      2 * qPochhammerInf q q - 3 * qPochhammerInf q q * (n77_ajf_M q 29 +
        n77_ajf_M q 1 / q ^ 7 + n77_ajf_M q 19 / q + n77_ajf_M q 11 / q ^ 3) +
      n77_ajf_Th0 q / jTheta (q ^ 60) (-1) := by
  have hJ8 : n77_ajf_Jt q 8 = q ^ (0 : ℤ) * n77_ajf_Jt q 4 := by
    rw [n77_ajf_Jt_shift hq0 hq 8 0 8 0 (by norm_num) (by norm_num),
      n77_ajf_Jt_refl hq0 hq 4 8 (by norm_num)]
  have hJ11 : n77_ajf_Jt q 11 = q ^ (0 : ℤ) * n77_ajf_Jt q 1 := by
    rw [n77_ajf_Jt_shift hq0 hq 11 0 11 0 (by norm_num) (by norm_num),
      n77_ajf_Jt_refl hq0 hq 1 11 (by norm_num)]
  have hJ13 : n77_ajf_Jt q 13 = q ^ (-1 : ℤ) * n77_ajf_Jt q 1 :=
    n77_ajf_Jt_shift hq0 hq 1 1 13 (-1) (by norm_num) (by norm_num)
  have hJ14 : n77_ajf_Jt q 14 = q ^ (-2 : ℤ) * n77_ajf_Jt q 2 :=
    n77_ajf_Jt_shift hq0 hq 2 1 14 (-2) (by norm_num) (by norm_num)
  have hJ16 : n77_ajf_Jt q 16 = q ^ (-4 : ℤ) * n77_ajf_Jt q 4 :=
    n77_ajf_Jt_shift hq0 hq 4 1 16 (-4) (by norm_num) (by norm_num)
  have hJ17 : n77_ajf_Jt q 17 = q ^ (-5 : ℤ) * n77_ajf_Jt q 5 :=
    n77_ajf_Jt_shift hq0 hq 5 1 17 (-5) (by norm_num) (by norm_num)
  have hJ19 : n77_ajf_Jt q 19 = q ^ (-7 : ℤ) * n77_ajf_Jt q 5 := by
    rw [n77_ajf_Jt_shift hq0 hq 7 1 19 (-7) (by norm_num) (by norm_num),
      n77_ajf_Jt_refl hq0 hq 5 7 (by norm_num)]
  have hJ20 : n77_ajf_Jt q 20 = q ^ (-8 : ℤ) * n77_ajf_Jt q 4 := by
    rw [n77_ajf_Jt_shift hq0 hq 8 1 20 (-8) (by norm_num) (by norm_num),
      n77_ajf_Jt_refl hq0 hq 4 8 (by norm_num)]
  have hJ23 : n77_ajf_Jt q 23 = q ^ (-11 : ℤ) * n77_ajf_Jt q 1 := by
    rw [n77_ajf_Jt_shift hq0 hq 11 1 23 (-11) (by norm_num) (by norm_num),
      n77_ajf_Jt_refl hq0 hq 1 11 (by norm_num)]
  have hJ26 : n77_ajf_Jt q 26 = q ^ (-16 : ℤ) * n77_ajf_Jt q 2 :=
    n77_ajf_Jt_shift hq0 hq 2 2 26 (-16) (by norm_num) (by norm_num)
  have hJ29 : n77_ajf_Jt q 29 = q ^ (-22 : ℤ) * n77_ajf_Jt q 5 :=
    n77_ajf_Jt_shift hq0 hq 5 2 29 (-22) (by norm_num) (by norm_num)
  have hJ31 : n77_ajf_Jt q 31 = q ^ (-26 : ℤ) * n77_ajf_Jt q 5 := by
    rw [n77_ajf_Jt_shift hq0 hq 7 2 31 (-26) (by norm_num) (by norm_num),
      n77_ajf_Jt_refl hq0 hq 5 7 (by norm_num)]
  have hJ32 : n77_ajf_Jt q 32 = q ^ (-28 : ℤ) * n77_ajf_Jt q 4 := by
    rw [n77_ajf_Jt_shift hq0 hq 8 2 32 (-28) (by norm_num) (by norm_num),
      n77_ajf_Jt_refl hq0 hq 4 8 (by norm_num)]
  have hJ34 : n77_ajf_Jt q 34 = q ^ (-32 : ℤ) * n77_ajf_Jt q 2 := by
    rw [n77_ajf_Jt_shift hq0 hq 10 2 34 (-32) (by norm_num) (by norm_num),
      n77_ajf_Jt_refl hq0 hq 2 10 (by norm_num)]
  have hJ35 : n77_ajf_Jt q 35 = q ^ (-34 : ℤ) * n77_ajf_Jt q 1 := by
    rw [n77_ajf_Jt_shift hq0 hq 11 2 35 (-34) (by norm_num) (by norm_num),
      n77_ajf_Jt_refl hq0 hq 1 11 (by norm_num)]
  have hJ37 : n77_ajf_Jt q 37 = q ^ (-39 : ℤ) * n77_ajf_Jt q 1 :=
    n77_ajf_Jt_shift hq0 hq 1 3 37 (-39) (by norm_num) (by norm_num)
  have hJ38 : n77_ajf_Jt q 38 = q ^ (-42 : ℤ) * n77_ajf_Jt q 2 :=
    n77_ajf_Jt_shift hq0 hq 2 3 38 (-42) (by norm_num) (by norm_num)
  have hJ41 : n77_ajf_Jt q 41 = q ^ (-51 : ℤ) * n77_ajf_Jt q 5 :=
    n77_ajf_Jt_shift hq0 hq 5 3 41 (-51) (by norm_num) (by norm_num)
  have hMm31 : n77_ajf_M q (-31) = -q ^ (-(-31) : ℤ) * (1 - n77_ajf_M q 29) :=
    n77_ajf_M_neg_refl hq0 hq (-31) 29 (by norm_num) (by omega)
  have hMm29 : n77_ajf_M q (-29) = -q ^ (29 : ℤ) * n77_ajf_M q 29 :=
    n77_ajf_M_neg_eq hq0 hq (-29) 29 (by norm_num)
  have hMm19 : n77_ajf_M q (-19) = -q ^ (19 : ℤ) * n77_ajf_M q 19 :=
    n77_ajf_M_neg_eq hq0 hq (-19) 19 (by norm_num)
  have hMm16 : n77_ajf_M q (-16) = -q ^ (16 : ℤ) * n77_ajf_M q 16 :=
    n77_ajf_M_neg_eq hq0 hq (-16) 16 (by norm_num)
  have hMm14 : n77_ajf_M q (-14) = -q ^ (14 : ℤ) * n77_ajf_M q 14 :=
    n77_ajf_M_neg_eq hq0 hq (-14) 14 (by norm_num)
  have hMm11 : n77_ajf_M q (-11) = -q ^ (11 : ℤ) * n77_ajf_M q 11 :=
    n77_ajf_M_neg_eq hq0 hq (-11) 11 (by norm_num)
  have hMm1 : n77_ajf_M q (-1) = -q ^ (1 : ℤ) * n77_ajf_M q 1 :=
    n77_ajf_M_neg_eq hq0 hq (-1) 1 (by norm_num)
  have hM31 : n77_ajf_M q 31 = 1 - n77_ajf_M q 29 :=
    n77_ajf_M_refl hq0 hq 31 29 (by norm_num) (by omega)
  have hM34 : n77_ajf_M q 34 = 1 - n77_ajf_M q 26 :=
    n77_ajf_M_refl hq0 hq 34 26 (by norm_num) (by omega)
  rw [n77_ajc_chi0_hecke hq0 hq,
    n77_ajf_F hq0 hq 8 11 8 11 26 29 34 4 19 (-11) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega),
    n77_ajf_F hq0 hq 11 13 11 13 29 31 29 (-1) 19 (-11) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega),
    n77_ajf_F hq0 hq 14 11 14 11 32 29 16 (-14) 31 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega),
    n77_ajf_F hq0 hq 16 23 16 23 34 41 34 4 (-1) (-31) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega),
    n77_ajf_F hq0 hq 17 13 17 13 35 31 11 (-19) 31 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega),
    n77_ajf_F hq0 hq 17 17 17 17 35 35 19 (-11) 19 (-11) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega),
    n77_ajf_F hq0 hq 20 19 20 19 38 37 14 (-16) 19 (-11) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega),
    n77_ajf_F hq0 hq 23 17 23 17 41 35 1 (-29) 31 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)]
  simp only [hJ8, hJ11, hJ13, hJ14, hJ16, hJ17, hJ19, hJ20, hJ23, hJ26, hJ29, hJ31, hJ32, hJ34,
    hJ35, hJ37, hJ38, hJ41, hMm31, hMm29, hMm19, hMm16, hMm14, hMm11, hMm1, hM31, hM34]
  rw [n77_ajf_J1 hq0 hq]
  unfold n77_ajf_Th0
  simp only [neg_neg, zpow_neg, zpow_ofNat]
  field_simp
  ring

/-- `Θ₁`, the theta part of `(q)_∞χ₁`. -/
def n77_ajf_Th1 (q : ℂ) : ℂ :=
  n77_ajf_th q 10 11 + q * n77_ajf_th q 13 13 - q ^ 2 * n77_ajf_th q 14 17 -
  q ^ 3 * n77_ajf_th q 16 17 - q ^ 4 * n77_ajf_th q 17 19 - q ^ 4 * n77_ajf_th q 19 17 -
  q ^ 5 * n77_ajf_th q 19 19 - q ^ 6 * n77_ajf_th q 22 19

/-- **The Appell–Lerch part of `χ₁`** (see the module docstring). -/
theorem n77_ajf_chi1_red (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    qPochhammerInf q q * n77_ac1_chi1 q =
      -(3 * qPochhammerInf q q * (n77_ajf_M q 17 / q ^ 2 +
        n77_ajf_M q 13 / q ^ 3 + n77_ajf_M q 7 / q ^ 5 + n77_ajf_M q 23 / q)) +
      n77_ajf_Th1 q / jTheta (q ^ 60) (-1) := by
  have hJ10 : n77_ajf_Jt q 10 = q ^ (0 : ℤ) * n77_ajf_Jt q 2 := by
    rw [n77_ajf_Jt_shift hq0 hq 10 0 10 0 (by norm_num) (by norm_num),
      n77_ajf_Jt_refl hq0 hq 2 10 (by norm_num)]
  have hJ11 : n77_ajf_Jt q 11 = q ^ (0 : ℤ) * n77_ajf_Jt q 1 := by
    rw [n77_ajf_Jt_shift hq0 hq 11 0 11 0 (by norm_num) (by norm_num),
      n77_ajf_Jt_refl hq0 hq 1 11 (by norm_num)]
  have hJ13 : n77_ajf_Jt q 13 = q ^ (-1 : ℤ) * n77_ajf_Jt q 1 :=
    n77_ajf_Jt_shift hq0 hq 1 1 13 (-1) (by norm_num) (by norm_num)
  have hJ14 : n77_ajf_Jt q 14 = q ^ (-2 : ℤ) * n77_ajf_Jt q 2 :=
    n77_ajf_Jt_shift hq0 hq 2 1 14 (-2) (by norm_num) (by norm_num)
  have hJ16 : n77_ajf_Jt q 16 = q ^ (-4 : ℤ) * n77_ajf_Jt q 4 :=
    n77_ajf_Jt_shift hq0 hq 4 1 16 (-4) (by norm_num) (by norm_num)
  have hJ17 : n77_ajf_Jt q 17 = q ^ (-5 : ℤ) * n77_ajf_Jt q 5 :=
    n77_ajf_Jt_shift hq0 hq 5 1 17 (-5) (by norm_num) (by norm_num)
  have hJ19 : n77_ajf_Jt q 19 = q ^ (-7 : ℤ) * n77_ajf_Jt q 5 := by
    rw [n77_ajf_Jt_shift hq0 hq 7 1 19 (-7) (by norm_num) (by norm_num),
      n77_ajf_Jt_refl hq0 hq 5 7 (by norm_num)]
  have hJ22 : n77_ajf_Jt q 22 = q ^ (-10 : ℤ) * n77_ajf_Jt q 2 := by
    rw [n77_ajf_Jt_shift hq0 hq 10 1 22 (-10) (by norm_num) (by norm_num),
      n77_ajf_Jt_refl hq0 hq 2 10 (by norm_num)]
  have hJ28 : n77_ajf_Jt q 28 = q ^ (-20 : ℤ) * n77_ajf_Jt q 4 :=
    n77_ajf_Jt_shift hq0 hq 4 2 28 (-20) (by norm_num) (by norm_num)
  have hJ29 : n77_ajf_Jt q 29 = q ^ (-22 : ℤ) * n77_ajf_Jt q 5 :=
    n77_ajf_Jt_shift hq0 hq 5 2 29 (-22) (by norm_num) (by norm_num)
  have hJ31 : n77_ajf_Jt q 31 = q ^ (-26 : ℤ) * n77_ajf_Jt q 5 := by
    rw [n77_ajf_Jt_shift hq0 hq 7 2 31 (-26) (by norm_num) (by norm_num),
      n77_ajf_Jt_refl hq0 hq 5 7 (by norm_num)]
  have hJ32 : n77_ajf_Jt q 32 = q ^ (-28 : ℤ) * n77_ajf_Jt q 4 := by
    rw [n77_ajf_Jt_shift hq0 hq 8 2 32 (-28) (by norm_num) (by norm_num),
      n77_ajf_Jt_refl hq0 hq 4 8 (by norm_num)]
  have hJ34 : n77_ajf_Jt q 34 = q ^ (-32 : ℤ) * n77_ajf_Jt q 2 := by
    rw [n77_ajf_Jt_shift hq0 hq 10 2 34 (-32) (by norm_num) (by norm_num),
      n77_ajf_Jt_refl hq0 hq 2 10 (by norm_num)]
  have hJ35 : n77_ajf_Jt q 35 = q ^ (-34 : ℤ) * n77_ajf_Jt q 1 := by
    rw [n77_ajf_Jt_shift hq0 hq 11 2 35 (-34) (by norm_num) (by norm_num),
      n77_ajf_Jt_refl hq0 hq 1 11 (by norm_num)]
  have hJ37 : n77_ajf_Jt q 37 = q ^ (-39 : ℤ) * n77_ajf_Jt q 1 :=
    n77_ajf_Jt_shift hq0 hq 1 3 37 (-39) (by norm_num) (by norm_num)
  have hJ40 : n77_ajf_Jt q 40 = q ^ (-48 : ℤ) * n77_ajf_Jt q 4 :=
    n77_ajf_Jt_shift hq0 hq 4 3 40 (-48) (by norm_num) (by norm_num)
  have hMm22 : n77_ajf_M q (-22) = -q ^ (22 : ℤ) * n77_ajf_M q 22 :=
    n77_ajf_M_neg_eq hq0 hq (-22) 22 (by norm_num)
  have hMm17 : n77_ajf_M q (-17) = -q ^ (17 : ℤ) * n77_ajf_M q 17 :=
    n77_ajf_M_neg_eq hq0 hq (-17) 17 (by norm_num)
  have hMm13 : n77_ajf_M q (-13) = -q ^ (13 : ℤ) * n77_ajf_M q 13 :=
    n77_ajf_M_neg_eq hq0 hq (-13) 13 (by norm_num)
  have hMm8 : n77_ajf_M q (-8) = -q ^ (8 : ℤ) * n77_ajf_M q 8 :=
    n77_ajf_M_neg_eq hq0 hq (-8) 8 (by norm_num)
  have hMm7 : n77_ajf_M q (-7) = -q ^ (7 : ℤ) * n77_ajf_M q 7 :=
    n77_ajf_M_neg_eq hq0 hq (-7) 7 (by norm_num)
  have hMm2 : n77_ajf_M q (-2) = -q ^ (2 : ℤ) * n77_ajf_M q 2 :=
    n77_ajf_M_neg_eq hq0 hq (-2) 2 (by norm_num)
  rw [n77_ajc_chi1_hecke hq0 hq,
    n77_ajf_F hq0 hq 10 11 10 11 28 29 28 (-2) 23 (-7) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega),
    n77_ajf_F hq0 hq 13 13 13 13 31 31 23 (-7) 23 (-7) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega),
    n77_ajf_F hq0 hq 14 17 14 17 32 35 28 (-2) 13 (-17) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega),
    n77_ajf_F hq0 hq 16 17 16 17 34 35 22 (-8) 17 (-13) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega),
    n77_ajf_F hq0 hq 17 19 17 19 35 37 23 (-7) 13 (-17) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega),
    n77_ajf_F hq0 hq 19 17 19 17 37 35 13 (-17) 23 (-7) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega),
    n77_ajf_F hq0 hq 19 19 19 19 37 37 17 (-13) 17 (-13) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega),
    n77_ajf_F hq0 hq 22 19 22 19 40 37 8 (-22) 23 (-7) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)]
  simp only [hJ10, hJ11, hJ13, hJ14, hJ16, hJ17, hJ19, hJ22, hJ28, hJ29, hJ31, hJ32, hJ34, hJ35,
    hJ37, hJ40, hMm22, hMm17, hMm13, hMm8, hMm7, hMm2]
  rw [n77_ajf_J1 hq0 hq]
  unfold n77_ajf_Th1
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  ring

end MockTheta.N77

end
