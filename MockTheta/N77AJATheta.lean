module

public import MockTheta.N77AJ6Theta
public import MockTheta.N77AJ7ThetaA
public import MockTheta.N77AJAB
import Mathlib.Tactic

/-!
# The theta part `θ_{3,4}` at the points of `f₀` and `f₁` in product form

For `w ∈ ℂ`, `0 < |w| < 1`, `q = w⁸`, `J(N, s, m) = j(s qᵐ; q^N)` (`n77_aj2_J`):

* `n77_aja_theta0`: `θ_{3,4}(w⁵, −w⁵, −w²) = −J_{3,12}J₁J₅J̄_{0,10}/(q²J_{8,20})`;
* `n77_aja_theta1`: `θ_{3,4}(w⁹, −w⁹, −w²) = −J_{3,12}J₁J₅J̄_{0,10}/(q³J_{4,20})`.

Of the sixteen terms `T_{r,s}` (`n77_aj6_thetaT`) the four with `r = s` vanish (`j(1) = 0`), the
pairs with `s − r = ±2` cancel and the pairs with `s − r` odd are equal (`j(1/z) = −j(z)/z`,
`j(Qz) = −j(z)/z`, `j(Q/z) = j(z)`); the remaining four-term sum is `J_{3,12}` times the bracket
of `n77_aj7_A0` resp. `n77_aj7_A1`.
-/

@[expose] public section

open Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Analytic QSeries.Identities

variable {w : ℂ}

/-- **The theta part at `f₀`**: `θ_{3,4}(w⁵, −w⁵, −w²) = J_{3,12}·(−J₁J₅J̄_{0,10}/(q²J_{8,20}))`
for `q = w⁸`. -/
theorem n77_aja_theta0 (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
    heckeTheta 1 4 (w ^ (5:ℤ)) (-w ^ (5:ℤ)) (-w ^ 2) =
    n77_aj2_J (w ^ 8) 12 1 3 * (-((w ^ 8) ^ 1; (w ^ 8) ^ 1)_∞ * ((w ^ 8) ^ 5; (w ^ 8) ^ 5)_∞ *
      n77_aj2_J (w ^ 8) 10 (-1) 0 / ((w ^ 8) ^ 2 * n77_aj2_J (w ^ 8) 20 1 8)) := by
  have hq0 : w ^ 8 ≠ 0 := pow_ne_zero 8 hw0
  have hq : ‖w ^ 8‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw (by norm_num)
  rw [← n77_aj7_A0 hq0 hq]
  have c0 : zChoose2 0 = 0 := by decide
  have c1 : zChoose2 1 = 0 := by decide
  have c2 : zChoose2 2 = 1 := by decide
  have c3 : zChoose2 3 = 3 := by decide
  have c4 : zChoose2 4 = 6 := by decide
  have c5 : zChoose2 5 = 10 := by decide
  have cm : zChoose2 (-1) = 1 := by decide
  simp only [heckeTheta, show (4 : ℤ).toNat = 4 from rfl, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    n77_aj6_thetaT hw0]
  norm_num [n77_aj6_thE, c0, c1, c2, c3, c4, c5, cm]
  simp only [n77_aj2_J, ← pow_mul, Nat.reduceMul, one_mul, neg_one_mul, zpow_ofNat]
  have h96 : ‖w ^ 96‖ < 1 := n77_aj2_norm_pow hw (by norm_num)
  have h320 : ‖w ^ 320‖ < 1 := n77_aj2_norm_pow hw (by norm_num)
  have hW0 : w ^ 320 ≠ 0 := pow_ne_zero _ hw0
  have rp := fun (N : ℕ) (hN : 0 < N) a b hab ↦
    n77_aja_refl hw0 hw (N := N) hN 1 (by norm_num) a b hab
  have rn := fun (N : ℕ) (hN : 0 < N) a b hab ↦
    n77_aja_refl hw0 hw (N := N) hN (-1) (by norm_num) a b hab
  simp only [neg_one_mul, one_mul] at rn rp
  have sh := fun (a : ℕ) ↦ jTheta_mul_q hW0 h320 (pow_ne_zero a hw0)
  have iv := fun (a : ℕ) ↦ jTheta_inv h96 (pow_ne_zero a hw0)
  rw [jTheta_one h96, iv 24, iv 48, iv 72, rp 96 (by norm_num) 72 24 rfl,
    show w ^ 336 = w ^ 320 * w ^ 16 by ring, show w ^ 416 = w ^ 320 * w ^ 96 by ring,
    show w ^ 496 = w ^ 320 * w ^ 176 by ring, sh, sh, sh, rp 320 (by norm_num) 176 144 rfl,
    rp 320 (by norm_num) 256 64 rfl, rn 320 (by norm_num) 208 112 rfl,
    rn 320 (by norm_num) 288 32 rfl]
  have nN := fun (N : ℕ) (hN : 0 < N) (k : ℕ) ↦ n77_aj8_negpow_ne hw0 hw (a := k) (N := N) hN
  have n1 := nN 320 (by norm_num) 48
  have n2 := nN 320 (by norm_num) 128
  have n3 := nN 320 (by norm_num) 112
  have n4 := nN 320 (by norm_num) 32
  field_simp
  ring

/-- **The theta part at `f₁`**: `θ_{3,4}(w⁹, −w⁹, −w²) = J_{3,12}·(−J₁J₅J̄_{0,10}/(q³J_{4,20}))`
for `q = w⁸`. -/
theorem n77_aja_theta1 (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
    heckeTheta 1 4 (w ^ (9:ℤ)) (-w ^ (9:ℤ)) (-w ^ 2) =
    n77_aj2_J (w ^ 8) 12 1 3 * (-((w ^ 8) ^ 1; (w ^ 8) ^ 1)_∞ * ((w ^ 8) ^ 5; (w ^ 8) ^ 5)_∞ *
      n77_aj2_J (w ^ 8) 10 (-1) 0 / ((w ^ 8) ^ 3 * n77_aj2_J (w ^ 8) 20 1 4)) := by
  have hq0 : w ^ 8 ≠ 0 := pow_ne_zero 8 hw0
  have hq : ‖w ^ 8‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw (by norm_num)
  rw [← n77_aj7_A1 hq0 hq]
  have c0 : zChoose2 0 = 0 := by decide
  have c1 : zChoose2 1 = 0 := by decide
  have c2 : zChoose2 2 = 1 := by decide
  have c3 : zChoose2 3 = 3 := by decide
  have c4 : zChoose2 4 = 6 := by decide
  have c5 : zChoose2 5 = 10 := by decide
  have cm : zChoose2 (-1) = 1 := by decide
  simp only [heckeTheta, show (4 : ℤ).toNat = 4 from rfl, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    n77_aj6_thetaT hw0]
  norm_num [n77_aj6_thE, c0, c1, c2, c3, c4, c5, cm]
  simp only [n77_aj2_J, ← pow_mul, Nat.reduceMul, one_mul, neg_one_mul, zpow_ofNat]
  have h96 : ‖w ^ 96‖ < 1 := n77_aj2_norm_pow hw (by norm_num)
  have h320 : ‖w ^ 320‖ < 1 := n77_aj2_norm_pow hw (by norm_num)
  have hW0 : w ^ 320 ≠ 0 := pow_ne_zero _ hw0
  have rp := fun (N : ℕ) (hN : 0 < N) a b hab ↦
    n77_aja_refl hw0 hw (N := N) hN 1 (by norm_num) a b hab
  have rn := fun (N : ℕ) (hN : 0 < N) a b hab ↦
    n77_aja_refl hw0 hw (N := N) hN (-1) (by norm_num) a b hab
  simp only [neg_one_mul, one_mul] at rn rp
  have sh := fun (a : ℕ) ↦ jTheta_mul_q hW0 h320 (pow_ne_zero a hw0)
  have iv := fun (a : ℕ) ↦ jTheta_inv h96 (pow_ne_zero a hw0)
  rw [jTheta_one h96, iv 24, iv 48, iv 72, rp 96 (by norm_num) 72 24 rfl,
    show w ^ 368 = w ^ 320 * w ^ 48 by ring, show w ^ 448 = w ^ 320 * w ^ 128 by ring,
    show w ^ 528 = w ^ 320 * w ^ 208 by ring, sh, sh, sh, rp 320 (by norm_num) 208 112 rfl,
    rp 320 (by norm_num) 288 32 rfl, rn 320 (by norm_num) 224 96 rfl,
    rn 320 (by norm_num) 304 16 rfl]
  have nN := fun (N : ℕ) (hN : 0 < N) (k : ℕ) ↦ n77_aj8_negpow_ne hw0 hw (a := k) (N := N) hN
  have n1 := nN 320 (by norm_num) 64
  have n2 := nN 320 (by norm_num) 144
  have n3 := nN 320 (by norm_num) 96
  have n4 := nN 320 (by norm_num) 16
  field_simp
  ring

end MockTheta.N77
