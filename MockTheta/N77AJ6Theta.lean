module

public import MockTheta.N77AJ6G
import Mathlib.Tactic

/-!
# The theta part `θ_{3,4}` at the points of `f₀` and `f₁`

`n77_aj6_thetaT`: for `w ≠ 0` and `k, r, s ∈ ℤ`, the term `T_{r,s}` of Hickerson–Mortenson's
`θ_{3,4}(wᵏ, −wᵏ, −w²)` (`heckeThetaT 1 4`) in powers of `w`: sign `(−1)^{e+r−1}`, prefactor
`w^{2e+k(r+s+1)}` with `e = 3C(r−1) + 7(r−1)(s+2) + 3C(s+2)` (`n77_aj6_thE`), and theta factors
`J(w³²⁰)³ j(w²⁴⁽ˢ⁻ʳ⁾; w⁹⁶) j(w^{80(r+s)+56+8k}; w³²⁰)/(j(−w^{80r+28+4k}; w³²⁰)
j(−w^{80s+28+4k}; w³²⁰))`. Summing the sixteen terms at `k = 5, 9` is not yet done.
-/

@[expose] public section

open Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Analytic QSeries.Identities

variable {w : ℂ}

/-- The exponent of `−w²` in the prefactor of `T_{r,s}`. -/
def n77_aj6_thE (r s : ℤ) : ℤ :=
  3 * zChoose2 (r - 1) + 7 * ((r - 1) * (s + 2)) + 3 * zChoose2 (s + 2)

lemma n77_aj6_negsq_gen (E : ℤ) : (-w ^ 2) ^ E = (-1) ^ E * w ^ (2 * E) := by
  rw [show -w ^ 2 = (-1) * w ^ 2 by ring, mul_zpow, ← zpow_natCast w 2, ← zpow_mul]
  rfl

lemma n77_aj6_negk (k E : ℤ) : (-w ^ k) ^ E = (-1) ^ E * w ^ (k * E) := by
  rw [show -w ^ k = (-1) * w ^ k by ring, mul_zpow, ← zpow_mul]

/-- `T_{r,s}` of `θ_{3,4}(wᵏ, −wᵏ, −w²)`, `n = 3`, `p = 4`, in powers of `w`. -/
theorem n77_aj6_thetaT (hw0 : w ≠ 0) (k r s : ℤ) :
    heckeThetaT 1 4 (w ^ k) (-w ^ k) (-w ^ 2) r s =
      (-1) ^ (n77_aj6_thE r s + (r - 1)) * w ^ (2 * n77_aj6_thE r s + k * (r + s + 1)) *
        qPochhammerInf (w ^ 320) (w ^ 320) ^ 3 * jTheta (w ^ 96) (w ^ (24 * (s - r))) *
        jTheta (w ^ 320) (w ^ (80 * (r + s) + 56 + 8 * k)) /
      (jTheta (w ^ 320) (-w ^ (80 * r + 28 + 4 * k)) *
        jTheta (w ^ 320) (-w ^ (80 * s + 28 + 4 * k))) := by
  have hE : heckeThE 1 4 = 14 := by decide
  have hD : heckeThD 1 4 = 40 := by decide
  have h1 : (-1 : ℂ) ≠ 0 := by norm_num
  have hk : w ^ k ≠ 0 := zpow_ne_zero _ hw0
  have ev : ∀ E : ℤ, Even E → (-1 : ℂ) ^ E = 1 := fun E hE ↦ hE.neg_one_zpow
  have a1 : (-w ^ 2) ^ (4 * 40 : ℤ) = w ^ 320 := by
    rw [n77_aj6_negsq_gen, ev _ ⟨80, by norm_num⟩, one_mul,
      show (2 * (4 * 40) : ℤ) = 320 by norm_num, zpow_ofNat]
  have a2 : (-w ^ 2) ^ ((2 * 1 + 1) * 4 ^ 2 : ℤ) = w ^ 96 := by
    rw [n77_aj6_negsq_gen, ev _ ⟨24, by norm_num⟩, one_mul,
      show (2 * ((2 * 1 + 1) * 4 ^ 2) : ℤ) = 96 by norm_num, zpow_ofNat]
  have a3 : (-w ^ 2) ^ ((2 * 1 + 1) * 4 * (s - r)) * -((-w ^ k) ^ (2 * 1 + 1 : ℤ) /
      (w ^ k) ^ (2 * 1 + 1 : ℤ)) = w ^ (24 * (s - r)) := by
    rw [n77_aj6_negsq_gen, ev _ ⟨6 * (s - r), by ring⟩, show (2 * 1 + 1 : ℤ) = 3 by norm_num,
      (by decide : Odd (3 : ℤ)).neg_zpow, neg_div, neg_neg, div_self (zpow_ne_zero _ hk)]
    ring_nf
  have a4 : (-w ^ 2) ^ (40 * (r + s) + 2 * 14) * ((-w ^ k) ^ (4 : ℤ) * (w ^ k) ^ (4 : ℤ)) =
      w ^ (80 * (r + s) + 56 + 8 * k) := by
    rw [n77_aj6_negsq_gen, ev _ ⟨20 * (r + s) + 14, by ring⟩,
      (by decide : Even (4 : ℤ)).neg_zpow, ← zpow_mul, ← zpow_add₀ hw0, one_mul, ← zpow_add₀ hw0]
    congr 1; ring
  have a5 : (-w ^ 2) ^ (40 * r + 14) *
      ((w ^ k) ^ (2 * 1 + 1 + 4 : ℤ) / (-w ^ k) ^ (2 * 1 + 1 : ℤ)) =
      -w ^ (80 * r + 28 + 4 * k) := by
    rw [n77_aj6_negsq_gen, ev _ ⟨20 * r + 7, by ring⟩, show (2 * 1 + 1 : ℤ) = 3 by norm_num,
      (by decide : Odd (3 : ℤ)).neg_zpow, ← zpow_mul, ← zpow_mul, one_mul, div_neg, mul_neg,
      ← zpow_sub₀ hw0, ← zpow_add₀ hw0]
    congr 2; ring
  have a6 : (-w ^ 2) ^ (40 * s + 14) *
      ((-w ^ k) ^ (2 * 1 + 1 + 4 : ℤ) / (w ^ k) ^ (2 * 1 + 1 : ℤ)) =
      -w ^ (80 * s + 28 + 4 * k) := by
    rw [n77_aj6_negsq_gen, ev _ ⟨20 * s + 7, by ring⟩, show (2 * 1 + 1 + 4 : ℤ) = 7 by norm_num,
      show (2 * 1 + 1 : ℤ) = 3 by norm_num, (by decide : Odd (7 : ℤ)).neg_zpow, ← zpow_mul,
      ← zpow_mul, one_mul, neg_div, mul_neg, ← zpow_sub₀ hw0, ← zpow_add₀ hw0]
    congr 2; ring
  have a7 : (-w ^ 2) ^ ((2 * 1 + 1) * zChoose2 (r - 1) +
      (2 * 1 + 1 + 4) * ((r - 1) * (s + 1 + 1)) + (2 * 1 + 1) * zChoose2 (s + 1 + 1)) *
      (-w ^ k) ^ (r - 1) * (w ^ k) ^ (s + 1 + 1) =
      (-1) ^ (n77_aj6_thE r s + (r - 1)) * w ^ (2 * n77_aj6_thE r s + k * (r + s + 1)) := by
    rw [n77_aj6_negsq_gen, n77_aj6_negk, ← zpow_mul,
      show (2 * 1 + 1) * zChoose2 (r - 1) + (2 * 1 + 1 + 4) * ((r - 1) * (s + 1 + 1)) +
        (2 * 1 + 1) * zChoose2 (s + 1 + 1) = n77_aj6_thE r s by
          rw [n77_aj6_thE]; ring_nf, zpow_add₀ h1, zpow_add₀ hw0,
      show k * (r + s + 1) = k * (r - 1) + k * (s + 1 + 1) by ring, zpow_add₀ hw0]
    ring
  simp only [heckeThetaT, hD, hE, neg_neg]
  rw [a1, a2, a3, a4, a5, a6, ← a7]

end MockTheta.N77

end
