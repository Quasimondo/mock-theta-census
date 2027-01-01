module

public import MockTheta.MomentsK1
import Mathlib.Tactic

/-!
# v149 Lemma P126 for every integer `j`

`e_{m,j} = (Q^j; Q)_m + Q^j(Q^{j+1}; Q)_m` has negative powers of `Q = s²` for `j < 0`, so it is
defined here in `K⸨X⸩` (`s = pp`, `Q = pp²`) for every integer `j` (`bla_eL`). With it, Lemma
P126 (ii) holds for every integer `j`, and (iii) includes the vanishing for `−m < j < 0`.
-/

@[expose] public section

open PowerSeries Finset
open scoped QTheory PowerSeries.DiscreteTopology LaurentSeries

namespace MockTheta.ZS

open Theorem31

variable {K : Type*} [Field K]

/-- `e_{m,j} = (Q^j; Q)_m + Q^j(Q^{j+1}; Q)_m` (v149) for every integer `j`, in `K⸨X⸩` with
`Q = pp²` (`pp = s`); for `j ≥ 0` it is the image of `eC m j` (`bla_eL_nat`). -/
noncomputable def bla_eL (m : ℕ) (j : ℤ) : K⸨X⸩ :=
  (pp ^ (2 * j); pp ^ 2)_m + pp ^ (2 * j) * (pp ^ (2 * j + 2); pp ^ 2)_m

lemma bla_eL_nat (m j : ℕ) :
    HahnSeries.ofPowerSeries ℤ K (eC m j) = bla_eL m j := by
  have e1 : (pp : K⸨X⸩) ^ (2 * (j : ℤ)) = HahnSeries.ofPowerSeries ℤ K (X ^ (2 * j)) := by
    rw [map_pow, HahnSeries.ofPowerSeries_X, ← pp, ← zpow_natCast]; push_cast; rfl
  have e2 : (pp : K⸨X⸩) ^ (2 * (j : ℤ) + 2) =
      HahnSeries.ofPowerSeries ℤ K (X ^ (2 * j + 2)) := by
    rw [map_pow, HahnSeries.ofPowerSeries_X, ← pp, ← zpow_natCast]; push_cast; rfl
  have e3 : (pp : K⸨X⸩) ^ 2 = HahnSeries.ofPowerSeries ℤ K (X ^ 2) := by
    rw [map_pow, HahnSeries.ofPowerSeries_X, ← pp]
  rw [eC, bla_eL, map_add, map_mul, map_qPochhammer, map_qPochhammer, e1, e2, e3]

/-- `CT[Θ·H_m·z^{m+2j}] = (−1)ʲQ^{j(j−1)/2}e_{m,j}` for every integer `j`, in `K⸨X⸩`. -/
theorem bla_CT_Θ_H (m : ℕ) (j : ℤ) :
    HahnSeries.ofPowerSeries ℤ K (CT (Θ (K := K) * (H m * z ((m : ℤ) + 2 * j)))) =
      (j.negOnePow : K⸨X⸩) * pp ^ (j * (j - 1)) * bla_eL m j := by
  rw [CT_Θ_H_gen, map_sum]
  have hp := pp_ne_zero (K := K)
  set q : K⸨X⸩ := pp ^ 2 with hq
  set a : K⸨X⸩ := pp ^ (2 * j) with ha
  set b : K⸨X⸩ := pp ^ (2 * j + 2) with hb
  have key : ∀ i ∈ range (m + 1), HahnSeries.ofPowerSeries ℤ K
      (qChoose (X ^ 2 : K⟦X⟧) m i * θc ((i : ℤ) + j)) =
      (j.negOnePow : K⸨X⸩) * pp ^ (j * (j - 1)) *
        (qChoose q m i * (-a) ^ i * q ^ i.choose 2) +
      (j.negOnePow : K⸨X⸩) * pp ^ (j * (j - 1)) * a *
        (qChoose q m i * (-b) ^ i * q ^ i.choose 2) := fun i _ ↦ by
    have hc := choose_two_mul_two i
    have hA : (-a) ^ i = (-1) ^ i * pp ^ (2 * j * i) := by
      rw [neg_pow, ha, ← zpow_natCast (pp ^ _) i, ← zpow_mul]
    have hB : (-b) ^ i = (-1) ^ i * pp ^ ((2 * j + 2) * i) := by
      rw [neg_pow, hb, ← zpow_natCast (pp ^ _) i, ← zpow_mul]
    have hQ : q ^ i.choose 2 = pp ^ (2 * ((i.choose 2 : ℕ) : ℤ)) := by
      rw [hq, ← pow_mul, ← zpow_natCast]; push_cast; ring_nf
    rw [map_mul, map_qChoose, map_pow, HahnSeries.ofPowerSeries_X, ← pp, θc, map_mul,
      map_negOnePow, map_add, map_X_tri, map_X_tri, Int.negOnePow_add, Units.val_mul,
      Int.cast_mul, Int.cast_negOnePow_natCast, hA, hB, hQ, ← hq]
    have e1 : (pp : K⸨X⸩) ^ (((i : ℤ) + j) * ((i : ℤ) + j + 1)) = pp ^ (j * (j - 1)) * a *
        (pp ^ ((2 * j + 2) * i) * pp ^ (2 * ((i.choose 2 : ℕ) : ℤ))) := by
      rw [ha, ← zpow_add₀ hp, ← zpow_add₀ hp, ← zpow_add₀ hp]; congr 1
      linear_combination -hc
    have e2 : (pp : K⸨X⸩) ^ (((i : ℤ) + j - 1) * ((i : ℤ) + j - 1 + 1)) =
        pp ^ (j * (j - 1)) * (pp ^ (2 * j * i) * pp ^ (2 * ((i.choose 2 : ℕ) : ℤ))) := by
      rw [← zpow_add₀ hp, ← zpow_add₀ hp]; congr 1; linear_combination -hc
    rw [e1, e2]
    ring
  rw [sum_congr rfl key, sum_add_distrib, ← mul_sum, ← mul_sum, bla_eL, ← ha, ← hq,
    show (pp : K⸨X⸩) ^ (2 * j + 2) = b from rfl, qPochhammer_eq_sum_qChoose,
    qPochhammer_eq_sum_qChoose]
  ring

lemma bla_poch_ne_zero (n : ℕ) : (((pp : K⸨X⸩) ^ 2; pp ^ 2)_n) ≠ 0 := by
  have e3 : (pp : K⸨X⸩) ^ 2 = HahnSeries.ofPowerSeries ℤ K (X ^ 2) := by
    rw [map_pow, HahnSeries.ofPowerSeries_X, ← pp]
  have h0 : ((X ^ 2 : K⟦X⟧); X ^ 2)_n ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h0
    simp [qPochhammer, map_prod] at this
  rw [e3, ← map_qPochhammer]
  exact (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr h0

/-- Lemma P126 (iii) in `K⸨X⸩`: `e_{m,j} = (1 − Q^{m+2j})(Q)_{m+j−1}/(Q)_j` for `j ≥ 1`,
`e_{m,0} = (Q)_m` for `m ≥ 1`, `e_{0,0} = 2`, `e_{m,j} = 0` for `−m < j < 0`. -/
theorem bla_eL_iii :
    (∀ (m : ℕ) (j : ℕ), 1 ≤ j → (bla_eL m j : K⸨X⸩) = (1 - (pp ^ 2) ^ (m + 2 * j)) *
      (pp ^ 2; pp ^ 2)_(m + j - 1) / (pp ^ 2; pp ^ 2)_j) ∧
    (∀ m : ℕ, 1 ≤ m → (bla_eL m 0 : K⸨X⸩) = (pp ^ 2; pp ^ 2)_m) ∧ (bla_eL 0 0 : K⸨X⸩) = 2 ∧
    (∀ (m : ℕ) (j : ℤ), -(m : ℤ) < j → j < 0 → (bla_eL m j : K⸨X⸩) = 0) := by
  have hp := pp_ne_zero (K := K)
  refine ⟨fun m j hj ↦ ?_, fun m hm ↦ ?_, ?_, fun m j h1 h2 ↦ ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [eq_div_iff (bla_poch_ne_zero _), bla_eL]
    have h := eF_succ_mul ((pp : K⸨X⸩) ^ 2) m k
    have ea : (pp : K⸨X⸩) ^ (2 * ((k + 1 : ℕ) : ℤ)) = (pp ^ 2) ^ (k + 1) := by
      rw [← pow_mul, ← zpow_natCast]; push_cast; rfl
    have eb : (pp : K⸨X⸩) ^ (2 * ((k + 1 : ℕ) : ℤ) + 2) = (pp ^ 2) ^ (k + 1 + 1) := by
      rw [← pow_mul, ← zpow_natCast]; push_cast; ring_nf
    rw [ea, eb, h, show m + 2 * (k + 1) = m + 2 * k + 2 by ring,
      show m + (k + 1) - 1 = m + k by omega]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [bla_eL, mul_zero, zpow_zero, qPochhammer_succ (a := (1 : K⸨X⸩))]
    simp
  · simp [bla_eL]; norm_num
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, j = -(t : ℤ) := ⟨j.natAbs, by omega⟩
    have hz1 : ((pp : K⸨X⸩) ^ (2 * -(t : ℤ)); pp ^ 2)_m = 0 :=
      qPochhammer_eq_zero_of (k := t) (by omega) (by
        rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hp]
        convert zpow_zero (pp : K⸨X⸩) using 2; push_cast; ring)
    have hz2 : ((pp : K⸨X⸩) ^ (2 * -(t : ℤ) + 2); pp ^ 2)_m = 0 :=
      qPochhammer_eq_zero_of (k := t - 1) (by omega) (by
        rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hp]
        convert zpow_zero (pp : K⸨X⸩) using 2; push_cast [show 1 ≤ t by omega]; ring)
    rw [bla_eL, hz1, hz2]; ring

/-- **Lemma P126** (v149): (i) `Θ(z) = Σ_k (−1)ᵏQ^{k(k−1)/2}(1 + Qᵏ)z^{2k}`; (ii) for `m ≥ 0` and
every integer `j`, `CT[Θ(z)H_m(z)z^{m+2j}] = (−1)ʲQ^{j(j−1)/2}e_{m,j}`, and `CT[Θ·H_m·z^N] = 0`
for `N ≢ m mod 2`; (iii) `e_{m,j} = (1 − Q^{m+2j})(Q)_{m+j−1}/(Q)_j` for `j ≥ 1`,
`e_{m,0} = (Q)_m` for `m ≥ 1`, `e_{0,0} = 2`, `e_{m,j} = 0` for `−m < j < 0`.

Scope: in `K[z, z⁻¹][[s]]` (`K` any field), `Q = s²`, `Θ = (Q)∞(z²; Q)∞(z⁻²; Q)∞`, `H_m` the
q-Hermite polynomials; the sum in (i) in the coefficientwise topology, with the coefficient
written `(−1)ʲ(Q^{j(j+1)/2} + Q^{j(j−1)/2})`. Since `e_{m,j}` has negative powers of `Q` for
`j < 0`, (ii) and (iii) are stated in `K⸨s⸩` (`bla_eL`, the constant term mapped there), with
the quotient by `(Q)_j` a division in this field. Nothing of the statement is left out.

[formalises: v149 Lemma P126] -/
theorem lemmaP126 :
    HasSum (fun j : ℤ ↦ ι (θc j) * z (2 * j)) (Θ : ZR K) ∧
    (∀ (m : ℕ) (j : ℤ),
      HahnSeries.ofPowerSeries ℤ K (CT (Θ (K := K) * (H m * z ((m : ℤ) + 2 * j)))) =
        (j.negOnePow : K⸨X⸩) * pp ^ (j * (j - 1)) * bla_eL m j) ∧
    (∀ (m : ℕ) (k : ℤ), CT (Θ (K := K) * (H m * z ((m : ℤ) + 2 * k + 1))) = 0) ∧
    ((∀ (m : ℕ) (j : ℕ), 1 ≤ j → (bla_eL m j : K⸨X⸩) = (1 - (pp ^ 2) ^ (m + 2 * j)) *
      (pp ^ 2; pp ^ 2)_(m + j - 1) / (pp ^ 2; pp ^ 2)_j) ∧
    (∀ m : ℕ, 1 ≤ m → (bla_eL m 0 : K⸨X⸩) = (pp ^ 2; pp ^ 2)_m) ∧ (bla_eL 0 0 : K⸨X⸩) = 2 ∧
    (∀ (m : ℕ) (j : ℤ), -(m : ℤ) < j → j < 0 → (bla_eL m j : K⸨X⸩) = 0)) :=
  ⟨hasSum_Θ, bla_CT_Θ_H, CT_Θ_H_odd, bla_eL_iii⟩

end MockTheta.ZS
