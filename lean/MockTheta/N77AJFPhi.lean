module

public import MockTheta.N77AJFBase
public import MockTheta.N77AJ6Phi
public import MockTheta.N77AJ1AGRed
public import QSeries.AppellLerch.ALSplitTwoZ
import Mathlib.Tactic

/-!
# `Φ` and `Ψ` through `M(e) = m(−qᵉ, q⁶⁰, −1)`

Over `ℂ`, `0 < ‖q‖ < 1`, with `D(x, z) = alSplitTwoCorr (q¹⁵) x z` (the theta remainder of the
`2`-splitting with `z = −1`, `QSeries.AppellLerch.appellLerch_split_two_neg_one`):

* `n77_ajf_Phi`, `n77_ajf_Psi`: `Φ(q) = −q⁻¹m(q², q¹⁵, q¹⁰) − m(q⁷, q¹⁵, q⁵)
  + qJ₁₅³/(J₅ j(q³; q¹⁵))` and `Ψ(q) = −q⁻²m(q, q¹⁵, q⁵) − q⁻⁵m(q⁻⁴, q¹⁵, q¹⁰)
  + qJ₁₅³/(J₅ j(q⁶; q¹⁵))` (`n77_aj6_Phi2`, `n77_aj6_Psi2` at a square root of `q`);
* `n77_ajf_split`: `m(qᵃ, q¹⁵, qᶜ) = M(15 + 2a) − q^{a−15}M(2a − 15) + D(qᵃ, qᶜ)`;
* `n77_ajf_Phi_red`: `Φ(q) = −(M(29) + q⁻⁷M(1) + q⁻¹M(19) + q⁻³M(11)) − D(q⁷, q⁵)
  − q⁻¹D(q², q¹⁰) + qJ₁₅³/(J₅ j(q³; q¹⁵))`;
* `n77_ajf_Psi_red`: `Ψ(q) = −(q⁻²M(17) + q⁻³M(13) + q⁻⁵M(7) + q⁻¹M(23)) − q⁻²D(q, q⁵)
  − q⁻⁵D(q⁻⁴, q¹⁰) + qJ₁₅³/(J₅ j(q⁶; q¹⁵))`.
-/

@[expose] public section

open Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Identities QSeries.Analytic

variable {q : ℂ}

/-- `Φ(q) = −q⁻¹m(q², q¹⁵, q¹⁰) − m(q⁷, q¹⁵, q⁵) + qJ₁₅³/(J₅ j(q³; q¹⁵))`. -/
theorem n77_ajf_Phi (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_ac2_Phi q = -(appellLerch (q ^ 2) (q ^ 15) (q ^ 10) / q) -
      appellLerch (q ^ 7) (q ^ 15) (q ^ 5) + q * qPochhammerInf (q ^ 15) (q ^ 15) ^ 3 /
        (qPochhammerInf (q ^ 5) (q ^ 5) * jTheta (q ^ 15) (q ^ 3)) := by
  obtain ⟨r, rfl, hr0, hr⟩ := n77_aj1_sqrt hq0 hq
  rw [n77_aj6_Phi2 hr0 hr]
  simp only [← pow_mul]

/-- `Ψ(q) = −q⁻²m(q, q¹⁵, q⁵) − q⁻⁵m(q⁻⁴, q¹⁵, q¹⁰) + qJ₁₅³/(J₅ j(q⁶; q¹⁵))`. -/
theorem n77_ajf_Psi (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_ac2_Psi q = -(appellLerch q (q ^ 15) (q ^ 5) / q ^ 2) -
      appellLerch (q ^ 4)⁻¹ (q ^ 15) (q ^ 10) / q ^ 5 +
        q * qPochhammerInf (q ^ 15) (q ^ 15) ^ 3 /
          (qPochhammerInf (q ^ 5) (q ^ 5) * jTheta (q ^ 15) (q ^ 6)) := by
  obtain ⟨r, rfl, hr0, hr⟩ := n77_aj1_sqrt hq0 hq
  have h := n77_aj6_Psi2 hr0 hr
  simp only [← pow_mul] at h ⊢
  apply mul_left_cancel₀ hr0
  rw [h]
  field_simp
  ring

/-- **The `2`-splitting at `x = qᵃ`, `z = qᶜ`, nome `q¹⁵`**:
`m(qᵃ, q¹⁵, qᶜ) = M(15 + 2a) − q^{a−15}M(2a − 15) + D(qᵃ, qᶜ)`. -/
theorem n77_ajf_split (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (a c eA eB : ℤ) (hA : eA = 15 + 2 * a)
    (hB : eB = 2 * a - 15) (h1 : ¬ (15 : ℤ) ∣ a + c) (h2 : ¬ (15 : ℤ) ∣ c)
    (h3 : ¬ (60 : ℤ) ∣ 15 + 2 * c) (h4 : ¬ (60 : ℤ) ∣ 45 + 2 * c) (h5 : ¬ (60 : ℤ) ∣ eA)
    (h6 : ¬ (60 : ℤ) ∣ eB) :
    appellLerch (q ^ a) (q ^ 15) (q ^ c) =
      n77_ajf_M q eA - q ^ (a - 15) * n77_ajf_M q eB + alSplitTwoCorr (q ^ 15) (q ^ a) (q ^ c) := by
  have hp0 : q ^ 15 ≠ 0 := pow_ne_zero _ hq0
  have hp := n77_ajf_norm_pow hq 15 (by norm_num)
  have z15 : ∀ e : ℤ, (q ^ (15 : ℕ) : ℂ) ^ e = q ^ (15 * e) := fun e ↦ by
    rw [← zpow_natCast, ← zpow_mul]; rfl
  have z60 : ∀ e : ℤ, ((q ^ (15 : ℕ)) ^ 4 : ℂ) ^ e = (q ^ 60) ^ e := fun e ↦ by ring_nf
  have eP : (q ^ 15 : ℂ) ^ 4 = q ^ 60 := by ring
  have eA' : -q ^ 15 * (q ^ a) ^ 2 = -q ^ eA := by
    rw [hA, zpow_add₀ hq0, show (2 : ℤ) * a = a * 2 by ring, zpow_mul, zpow_ofNat, zpow_ofNat]
    ring
  have eB' : -(q ^ a) ^ 2 / q ^ 15 = -q ^ eB := by
    rw [hB, zpow_sub₀ hq0, show (2 : ℤ) * a = a * 2 by ring, zpow_mul, zpow_ofNat, zpow_ofNat]
    ring
  have eX : q ^ a / q ^ 15 = q ^ (a - 15) := by rw [zpow_sub₀ hq0, zpow_ofNat]
  have h := appellLerch_split_two_neg_one hp0 hp (zpow_ne_zero a hq0) (zpow_ne_zero c hq0)
    (fun k ↦ by
      rw [← zpow_add₀ hq0, z15]
      exact fun h ↦ h1 ⟨k, n77_ajf_exp_inj hq0 hq (by rw [← norm_zpow, h, norm_zpow])⟩)
    (fun k ↦ by
      rw [← zpow_add₀ hq0, z15]
      exact fun h ↦ h1 ⟨k, n77_ajf_exp_inj hq0 hq (by
        rw [← norm_zpow, h, norm_neg, norm_zpow])⟩)
    (jTheta_ne_zero hp0 hp (zpow_ne_zero c hq0) fun k ↦ n77_ajf_pos_zpow_ne hq0 hq (N := 15) h2 k)
    (by
      rw [eP, show -q ^ 15 * (q ^ c) ^ 2 = -q ^ (15 + 2 * c) by
        rw [zpow_add₀ hq0, show (2 : ℤ) * c = c * 2 by ring, zpow_mul, zpow_ofNat, zpow_ofNat]
        ring]
      exact jTheta_ne_zero (pow_ne_zero _ hq0) (n77_ajf_norm_pow hq 60 (by norm_num))
        (neg_ne_zero.mpr (zpow_ne_zero _ hq0)) (n77_ajf_neg_zpow_ne hq0 hq h3))
    (by
      rw [eP, show -(q ^ 15) ^ 3 * (q ^ c) ^ 2 = -q ^ (45 + 2 * c) by
        rw [zpow_add₀ hq0, show (2 : ℤ) * c = c * 2 by ring, zpow_mul, zpow_ofNat, zpow_ofNat]
        ring]
      exact jTheta_ne_zero (pow_ne_zero _ hq0) (n77_ajf_norm_pow hq 60 (by norm_num))
        (neg_ne_zero.mpr (zpow_ne_zero _ hq0)) (n77_ajf_neg_zpow_ne hq0 hq h4))
    (fun k ↦ by
      rw [eP, show q ^ 15 * (q ^ a) ^ 2 = -(-q ^ 15 * (q ^ a) ^ 2) by ring, eA', neg_neg]
      exact n77_ajf_pos_zpow_ne hq0 hq h5 k)
    (fun k ↦ by
      rw [eP, show (q ^ a) ^ 2 / q ^ 15 = -(-(q ^ a) ^ 2 / q ^ 15) by ring, eB', neg_neg]
      exact n77_ajf_pos_zpow_ne hq0 hq h6 k)
  rw [h, eP, eA', eB', eX]
  rfl

/-- `n77_ajf_split` with `z = qᶜ`, `c ∈ ℕ`. -/
theorem n77_ajf_split_nat (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (a : ℤ) (c : ℕ) (eA eB : ℤ)
    (hA : eA = 15 + 2 * a) (hB : eB = 2 * a - 15) (h1 : ¬ (15 : ℤ) ∣ a + c) (h2 : ¬ (15 : ℤ) ∣ c)
    (h3 : ¬ (60 : ℤ) ∣ 15 + 2 * c) (h4 : ¬ (60 : ℤ) ∣ 45 + 2 * c) (h5 : ¬ (60 : ℤ) ∣ eA)
    (h6 : ¬ (60 : ℤ) ∣ eB) :
    appellLerch (q ^ a) (q ^ 15) (q ^ c) =
      n77_ajf_M q eA - q ^ (a - 15) * n77_ajf_M q eB + alSplitTwoCorr (q ^ 15) (q ^ a) (q ^ c) := by
  have h := n77_ajf_split hq0 hq a c eA eB hA hB h1 h2 h3 h4 h5 h6
  rwa [zpow_natCast] at h

/-- **`Φ` through `M`**: `Φ(q) = −(M(29) + q⁻⁷M(1) + q⁻¹M(19) + q⁻³M(11)) − D(q⁷, q⁵)
− q⁻¹D(q², q¹⁰) + qJ₁₅³/(J₅ j(q³; q¹⁵))`. -/
theorem n77_ajf_Phi_red (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_ac2_Phi q = -(n77_ajf_M q 29 + n77_ajf_M q 1 / q ^ 7 + n77_ajf_M q 19 / q +
        n77_ajf_M q 11 / q ^ 3) -
      (alSplitTwoCorr (q ^ 15) (q ^ (7 : ℤ)) (q ^ 5) +
        alSplitTwoCorr (q ^ 15) (q ^ (2 : ℤ)) (q ^ 10) / q) +
      q * qPochhammerInf (q ^ 15) (q ^ 15) ^ 3 /
        (qPochhammerInf (q ^ 5) (q ^ 5) * jTheta (q ^ 15) (q ^ 3)) := by
  have s7 := n77_ajf_split_nat hq0 hq 7 5 29 (-1) (by norm_num) (by norm_num) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have s2 := n77_ajf_split_nat hq0 hq 2 10 19 (-11) (by norm_num) (by norm_num) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [n77_ajf_M_neg_eq hq0 hq (-1) 1 (by norm_num)] at s7
  rw [n77_ajf_M_neg_eq hq0 hq (-11) 11 (by norm_num)] at s2
  rw [n77_ajf_Phi hq0 hq, ← zpow_ofNat q 7, ← zpow_ofNat q 2, s7, s2]
  simp only [zpow_neg, zpow_ofNat, show (7 : ℤ) - 15 = -8 by norm_num,
    show (2 : ℤ) - 15 = -13 by norm_num]
  field_simp
  ring

/-- **`Ψ` through `M`**: `Ψ(q) = −(q⁻²M(17) + q⁻³M(13) + q⁻⁵M(7) + q⁻¹M(23)) − q⁻²D(q, q⁵)
− q⁻⁵D(q⁻⁴, q¹⁰) + qJ₁₅³/(J₅ j(q⁶; q¹⁵))`. -/
theorem n77_ajf_Psi_red (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_ac2_Psi q = -(n77_ajf_M q 17 / q ^ 2 + n77_ajf_M q 13 / q ^ 3 + n77_ajf_M q 7 / q ^ 5 +
        n77_ajf_M q 23 / q) -
      (alSplitTwoCorr (q ^ 15) q (q ^ 5) / q ^ 2 +
        alSplitTwoCorr (q ^ 15) (q ^ (-4 : ℤ)) (q ^ 10) / q ^ 5) +
      q * qPochhammerInf (q ^ 15) (q ^ 15) ^ 3 /
        (qPochhammerInf (q ^ 5) (q ^ 5) * jTheta (q ^ 15) (q ^ 6)) := by
  have s1 := n77_ajf_split_nat hq0 hq 1 5 17 (-13) (by norm_num) (by norm_num) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have s4 := n77_ajf_split_nat hq0 hq (-4) 10 7 (-23) (by norm_num) (by norm_num) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [n77_ajf_M_neg_eq hq0 hq (-13) 13 (by norm_num)] at s1
  rw [n77_ajf_M_neg_eq hq0 hq (-23) 23 (by norm_num)] at s4
  rw [zpow_one] at s1
  rw [n77_ajf_Psi hq0 hq, show (q ^ 4)⁻¹ = q ^ (-4 : ℤ) by rw [zpow_neg, zpow_ofNat], s1, s4]
  simp only [zpow_neg, zpow_ofNat, show (1 : ℤ) - 15 = -14 by norm_num,
    show (-4 : ℤ) - 15 = -19 by norm_num]
  field_simp
  ring

end MockTheta.N77

end
