module

public import MockTheta.N77AJATheta
public import MockTheta.N77AJAProd
public import MockTheta.N77AJ6Phi
public import MockTheta.N77AJ1AGRed
import Mathlib.Tactic

/-!
# The mock theta conjectures for `f₀` and `f₁`

For `q ∈ ℂ`, `0 < |q| < 1` (`n77_aja_MTC`, the hypothesis `n77_aj1_MTC` of Andrews–Garvan's
reduction `MockTheta.N77AJ1AGRed`):

`f₀(q) = −2Φ(q²) + θ₄(q⁵)G(q)`, `f₁(q) = −2qΨ(q²) + θ₄(q⁵)H(q)`

(Hickerson 1988, (0.9), (0.10)), along Hickerson–Mortenson (Proc. LMS 109 (2014), Section 8), with
`q = w⁸`:

* `(q)_∞f₀(q) = f_{3,7,3}(w⁵, −w⁵, −w²)` (`n77_aj6_hecke_f0`) `= g_{3,7,3}(·, −1, −1) +
  θ_{3,4}/J̄_{0,30}` (H–M Theorem 0.3, `heckeF_eq_heckeG_add_theta_of_notMem`, `n77_aja_E0`);
* `g_{3,7,3} = 2(q)_∞(m(q¹⁴, q³⁰, −1) + q⁻²m(q⁴, q³⁰, −1))` (`n77_aj6_g_f0`) and
  `Φ(q²) = −q⁻²m(q⁴, q³⁰, q²⁰) − m(q¹⁴, q³⁰, q¹⁰) + q²J₃₀³/(J₁₀J_{6,30})` (`n77_aj6_Phi2`); the
  difference is a theta quotient (`n77_aja_B0`, `3`-dissection of Kronecker's quotient);
* `θ_{3,4} = −J_{3,12}J₁J₅J̄_{0,10}/(q²J_{8,20})` (`n77_aja_theta0`);
* H–M (8.17) (`n77_aj8_hm817`), `J̄_{0,30} = 2J̄_{30,120}` and two product identities
  (`n77_aja_i0`, `n77_aja_ii0`) give `X₀`.

`f₁` likewise (`n77_aj6_hecke_f1`, `n77_aj6_g_f1`, `n77_aj6_Psi2`, `n77_aja_B1`,
`n77_aja_theta1`, `n77_aj8_hm819`, `n77_aja_i1`, `n77_aja_ii1`).
-/

@[expose] public section

open Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Analytic QSeries.Identities MockTheta.N6

variable {w : ℂ}

/-- `(q; q)_∞f₀(q) = 2(q; q)_∞(m(q¹⁴, q³⁰, −1) + q⁻²m(q⁴, q³⁰, −1)) +
θ_{3,4}(w⁵, −w⁵, −w²)/J̄_{0,30}` for `q = w⁸` (H–M Theorem 0.3 at the point of `f₀`). -/
theorem n77_aja_E0 (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
    qPochhammerInf (w ^ 8) (w ^ 8) * n6_c101_f0 (w ^ 8) =
      2 * qPochhammerInf (w ^ 8) (w ^ 8) * (appellLerch ((w ^ 8) ^ 14) ((w ^ 8) ^ 30) (-1) +
        appellLerch ((w ^ 8) ^ 4) ((w ^ 8) ^ 30) (-1) / (w ^ 8) ^ 2) +
      heckeTheta 1 4 (w ^ (5:ℤ)) (-w ^ (5:ℤ)) (-w ^ 2) / jTheta ((w ^ 8) ^ 30) (-1) := by
  obtain ⟨hI, hII⟩ := n77_aj6_notPole hw0 hw 5 (by norm_num)
  have hQ0 : -w ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hw0)
  have hQ : ‖-w ^ 2‖ < 1 := by
    rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw (by norm_num)
  have H := heckeF_eq_heckeG_add_theta_of_notMem hQ0 hQ (h := 1) (p := 4) (by norm_num)
    (by norm_num) (zpow_ne_zero 5 hw0) (neg_ne_zero.mpr (zpow_ne_zero 5 hw0)) hI hII
  have hD : heckeThD 1 4 = 40 := by decide
  rw [hD, show ((2 : ℤ) * 1 + 1) * 40 = 120 by norm_num,
    n77_aj6_negsq_zpow (w := w) 120 ⟨60, by norm_num⟩,
    show (2 : ℤ) * 120 = ((240 : ℕ) : ℤ) by norm_num, zpow_natCast,
    show w ^ 240 = (w ^ 8) ^ 30 by ring, show (2 : ℤ) * 1 + 1 = 3 by norm_num,
    show (3 : ℤ) + 4 = 7 by norm_num, zpow_ofNat] at H
  rw [n77_aj6_hecke_f0 hw0 hw, H, n77_aj6_g_f0 hw0 hw, zpow_ofNat]

/-- `(q; q)_∞f₁(q) = 2(q; q)_∞(q⁻³m(q², q³⁰, −1) + q⁻⁹m(q⁻⁸, q³⁰, −1)) +
θ_{3,4}(w⁹, −w⁹, −w²)/J̄_{0,30}` for `q = w⁸` (H–M Theorem 0.3 at the point of `f₁`). -/
theorem n77_aja_E1 (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
    qPochhammerInf (w ^ 8) (w ^ 8) * n6_c101_f1 (w ^ 8) =
      2 * qPochhammerInf (w ^ 8) (w ^ 8) *
        (appellLerch ((w ^ 8) ^ 2) ((w ^ 8) ^ 30) (-1) / (w ^ 8) ^ 3 +
          appellLerch ((w ^ 8) ^ 8)⁻¹ ((w ^ 8) ^ 30) (-1) / (w ^ 8) ^ 9) +
      heckeTheta 1 4 (w ^ (9:ℤ)) (-w ^ (9:ℤ)) (-w ^ 2) / jTheta ((w ^ 8) ^ 30) (-1) := by
  obtain ⟨hI, hII⟩ := n77_aj6_notPole hw0 hw 9 (by norm_num)
  have hQ0 : -w ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hw0)
  have hQ : ‖-w ^ 2‖ < 1 := by
    rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw (by norm_num)
  have H := heckeF_eq_heckeG_add_theta_of_notMem hQ0 hQ (h := 1) (p := 4) (by norm_num)
    (by norm_num) (zpow_ne_zero 9 hw0) (neg_ne_zero.mpr (zpow_ne_zero 9 hw0)) hI hII
  have hD : heckeThD 1 4 = 40 := by decide
  rw [hD, show ((2 : ℤ) * 1 + 1) * 40 = 120 by norm_num,
    n77_aj6_negsq_zpow (w := w) 120 ⟨60, by norm_num⟩,
    show (2 : ℤ) * 120 = ((240 : ℕ) : ℤ) by norm_num, zpow_natCast,
    show w ^ 240 = (w ^ 8) ^ 30 by ring, show (2 : ℤ) * 1 + 1 = 3 by norm_num,
    show (3 : ℤ) + 4 = 7 by norm_num, zpow_ofNat] at H
  rw [n77_aj6_hecke_f1 hw0 hw, H, n77_aj6_g_f1 hw0 hw, zpow_ofNat]

/-- The mock theta conjecture for `f₀` at `q = w⁸`. -/
theorem n77_aja_MTC0_w (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
    n77_ac2_f0 (w ^ 8) = -2 * n77_ac2_Phi ((w ^ 8) ^ 2) + n77_aj1_X0 (w ^ 8) := by
  have E := n77_aja_E0 hw0 hw
  rw [n77_aja_theta0 hw0 hw] at E
  obtain ⟨hq0, hq, -, -⟩ := n77_aj6_q hw0 hw
  change n6_c101_f0 (w ^ 8) = _
  generalize w ^ 8 = q at E hq0 hq ⊢
  have Ph := n77_aj6_Phi2 hq0 hq
  have B := n77_aja_B0 hq0 hq
  have i0 := n77_aja_i0 hq0 hq
  have ii0 := n77_aja_ii0 hq0 hq
  have hm := n77_aj8_hm817 hq0 hq
  have two := jTheta_neg_one_eq_two (pow_ne_zero 30 hq0)
    (n77_aj2_norm_pow hq (N := 30) (by norm_num)) (P := q ^ 120) (by ring)
  unfold n77_aj1_X0 at ii0 ⊢
  simp only [n77_aj2_J, zpow_ofNat, one_mul, neg_one_mul, pow_one]
    at E i0 ii0 ⊢
  have nP1 := QSeries.AppellLerch.qPochhammerInf_self_ne_zero hq
  have nD0 : jTheta (q ^ 30) (-1) ≠ 0 := jTheta_ne_zero (pow_ne_zero 30 hq0)
    (n77_aj2_norm_pow hq (by norm_num)) (by norm_num)
    (fun k h ↦ n77_aja_ndn hq0 hq 0 k (by rw [← h]; ring))
  have t2 := n77_aja_jne hq0 hq (N := 10) (k := 2) (by norm_num) (by norm_num)
  have j2 := n77_aja_jne hq0 hq (N := 20) (k := 2) (by norm_num) (by norm_num)
  have j8 := n77_aja_jne hq0 hq (N := 20) (k := 8) (by norm_num) (by norm_num)
  linear_combination (norm := skip) E / qPochhammerInf q q + 2 * Ph + B +
    jTheta (q ^ 30) (-q ^ 6) / (q ^ 2 * jTheta (q ^ 30) (-1)) * i0 +
    (q ^ 5; q ^ 5)_∞ * jTheta (q ^ 10) (-1) /
      (q ^ 2 * jTheta (q ^ 30) (-1) * jTheta (q ^ 20) (q ^ 2) * jTheta (q ^ 20) (q ^ 8)) * hm +
    jTheta (q ^ 120) (-q ^ 30) / jTheta (q ^ 30) (-1) * ii0 -
    (q ^ 5; q ^ 10)_∞ ^ 2 * (q ^ 10; q ^ 10)_∞ / ((q; q ^ 10)_∞ * (q ^ 4; q ^ 10)_∞ *
      (q ^ 6; q ^ 10)_∞ * (q ^ 9; q ^ 10)_∞) / jTheta (q ^ 30) (-1) * two
  field_simp
  ring

/-- The mock theta conjecture for `f₁` at `q = w⁸`. -/
theorem n77_aja_MTC1_w (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
    n77_ac2_f1 (w ^ 8) = -2 * w ^ 8 * n77_ac2_Psi ((w ^ 8) ^ 2) + n77_aj1_X1 (w ^ 8) := by
  have E := n77_aja_E1 hw0 hw
  rw [n77_aja_theta1 hw0 hw] at E
  obtain ⟨hq0, hq, -, -⟩ := n77_aj6_q hw0 hw
  change n6_c101_f1 (w ^ 8) = _
  generalize w ^ 8 = q at E hq0 hq ⊢
  have Ph := n77_aj6_Psi2 hq0 hq
  have B := n77_aja_B1 hq0 hq
  have i0 := n77_aja_i1 hq0 hq
  have ii0 := n77_aja_ii1 hq0 hq
  have hm := n77_aj8_hm819 hq0 hq
  have two := jTheta_neg_one_eq_two (pow_ne_zero 30 hq0)
    (n77_aj2_norm_pow hq (N := 30) (by norm_num)) (P := q ^ 120) (by ring)
  unfold n77_aj1_X1 at ii0 ⊢
  simp only [n77_aj2_J, zpow_ofNat, one_mul, neg_one_mul, pow_one]
    at E i0 ii0 ⊢
  have nP1 := QSeries.AppellLerch.qPochhammerInf_self_ne_zero hq
  have nD0 : jTheta (q ^ 30) (-1) ≠ 0 := jTheta_ne_zero (pow_ne_zero 30 hq0)
    (n77_aj2_norm_pow hq (by norm_num)) (by norm_num)
    (fun k h ↦ n77_aja_ndn hq0 hq 0 k (by rw [← h]; ring))
  have t2 := n77_aja_jne hq0 hq (N := 10) (k := 4) (by norm_num) (by norm_num)
  have j2 := n77_aja_jne hq0 hq (N := 20) (k := 6) (by norm_num) (by norm_num)
  have j8 := n77_aja_jne hq0 hq (N := 20) (k := 4) (by norm_num) (by norm_num)
  linear_combination (norm := skip) E / qPochhammerInf q q + 2 * Ph + B +
    jTheta (q ^ 30) (-q ^ 12) / (q ^ 3 * jTheta (q ^ 30) (-1)) * i0 +
    (q ^ 5; q ^ 5)_∞ * jTheta (q ^ 10) (-1) /
      (q ^ 3 * jTheta (q ^ 30) (-1) * jTheta (q ^ 20) (q ^ 6) * jTheta (q ^ 20) (q ^ 4)) * hm +
    jTheta (q ^ 120) (-q ^ 30) / jTheta (q ^ 30) (-1) * ii0 -
    (q ^ 5; q ^ 10)_∞ ^ 2 * (q ^ 10; q ^ 10)_∞ / ((q ^ 2; q ^ 10)_∞ * (q ^ 3; q ^ 10)_∞ *
      (q ^ 7; q ^ 10)_∞ * (q ^ 8; q ^ 10)_∞) / jTheta (q ^ 30) (-1) * two
  field_simp
  ring

/-- **The mock theta conjectures** (Hickerson 1988, (0.9), (0.10); Hickerson–Mortenson 2014,
Section 8): for `0 < ‖q‖ < 1`, `f₀(q) = −2Φ(q²) + θ₄(q⁵)G(q)` and
`f₁(q) = −2qΨ(q²) + θ₄(q⁵)H(q)` (`n77_aj1_MTC`). -/
theorem n77_aja_MTC (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : n77_aj1_MTC q := by
  obtain ⟨w, hw8⟩ := IsAlgClosed.exists_pow_nat_eq q (n := 8) (by norm_num)
  have hw0 : w ≠ 0 := by rintro rfl; exact hq0 (by rw [← hw8]; ring)
  have hw : ‖w‖ < 1 := by
    have h : ‖w‖ ^ 8 < 1 := by rw [← norm_pow, hw8]; exact hq
    by_contra hc
    exact absurd h (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))
  subst hw8
  exact ⟨n77_aja_MTC0_w hw0 hw, n77_aja_MTC1_w hw0 hw⟩

end MockTheta.N77
