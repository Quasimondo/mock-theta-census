module

public import MockTheta.K156P150
import Mathlib.Tactic
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v156 Lemma P150: the expansion of `Λ₂` as a double `q`-binomial series; Lemma P150 whole
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

lemma km_z_pow (e : ℤ) (a : ℕ) : (z e : ZR K) ^ a = z (e * a) := by
  induction a with
  | zero => simp [z_zero]
  | succ a ih => rw [pow_succ, ih, ← z_add]; congr 1; push_cast; ring

lemma km_zQ2_pow (e : ℤ) (a : ℕ) : (z e * Q ^ 2 : ZR K) ^ a = ι (X ^ (4 * a)) * z (e * a) := by
  rw [mul_pow, km_z_pow, km_ι_X_pow, show (Q : ZR K) = X ^ 2 from rfl, ← pow_mul, ← pow_mul,
    mul_comm]
  congr 2; ring

lemma km_bInv_poch (a : ℕ) : bInv ((Q; Q)_a : ZR K) = ι (Pinv a) := by
  have h : ((Q; Q)_a : ZR K) * ι (Pinv a) = 1 := by
    rw [show ((Q; Q)_a : ZR K) = ι (((X : K⟦X⟧) ^ 2; X ^ 2)_a) by
      rw [map_qPochhammer, map_pow, ι_X]; rfl, ← map_mul, poch_mul_Pinv, map_one]
  have hu : IsUnit ((Q; Q)_a : ZR K) := ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩
  exact hu.bInv_eq_of_mul_eq_one h

lemma km_isUnit_pochInf (e : ℤ) : IsUnit ((z e * Q ^ 2; Q)_∞ : ZR K) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, km_cc_pochInf _ (by simp [Q])]; exact isUnit_one

/-- `(Q)∞·Λ₂ = Σ_{a,b≥0} Q^{2(a+b)} z^{2(a−b)}/((Q)_a(Q)_b)`. -/
lemma km_hasSum_Λ₂ :
    HasSum (fun p : ℕ × ℕ ↦ ι (Pinv p.1 * Pinv p.2 * X ^ (4 * (p.1 + p.2))) *
      z (2 * ((p.1 : ℤ) - p.2))) ((Q; Q)_∞ * km_Λ₂ : ZR K) := by
  have hB := hasSum_bInv_qPochhammerInf (z 2 * Q ^ 2 : ZR K) Q (by simp [Q]) isTopNil_Q
  have hA := hasSum_bInv_qPochhammerInf (z (-2) * Q ^ 2 : ZR K) Q (by simp [Q]) isTopNil_Q
  have hP : IsUnit ((Q; Q)_∞ : ZR K) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, km_cc_pochInf _ (by simp [Q])]; exact isUnit_one
  have hv : ((Q; Q)_∞ * km_Λ₂ : ZR K) =
      bInv (z 2 * Q ^ 2; Q)_∞ * bInv (z (-2) * Q ^ 2; Q)_∞ := by
    rw [km_Λ₂, km_Lam, (hP.mul (km_isUnit_pochInf _)).bInv_mul_rev (km_isUnit_pochInf _),
      hP.bInv_mul_rev (km_isUnit_pochInf _), mul_left_comm, mul_left_comm _ (bInv _),
      hP.mul_bInv_cancel, mul_one]
  rw [hv]
  refine (hB.mul_of_nonarchimedean hA).congr_fun fun p ↦ ?_
  rw [km_bInv_poch, km_bInv_poch, km_zQ2_pow, km_zQ2_pow,
    show (2 * ((p.1 : ℤ) - p.2)) = 2 * p.1 + -2 * p.2 by ring, z_add, mul_add, pow_add]
  simp only [map_mul]
  ring

/-- **Lemma P150** (v156), whole: the parts of `lemmaP150` and the expansion
`Λ₂ = (1/(Q)∞)·Σ_{a,b≥0} Q^{2(a+b)}·z^{2(a−b)}/((Q)_a(Q)_b)`.

Scope: as in `lemmaP150` (`K[z, z⁻¹][[s]]`, `K` a field with `2 ≠ 0`, `Q = s²`, `k ≥ 1`,
`1 ≤ ρ ≤ k`; the order bound with the explicit constant `C = 4k + 4`); the expansion multiplied by
`(Q)∞`, as a `HasSum` over `(a, b) ∈ ℕ²`, from Euler's `1/(x; Q)∞ = Σ_a x^a/(Q)_a`
(`hasSum_bInv_qPochhammerInf`) at `x = Q²z^{±2}`.

[formalises: v156 Lemma P150] -/
theorem lemmaP150_whole (h2 : (2 : K) ≠ 0) (k : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    type_of% (lemmaP150 (K := K) h2 k ρ hρ1 hρ) ∧
    HasSum (fun p : ℕ × ℕ ↦ ι (Pinv p.1 * Pinv p.2 * X ^ (4 * (p.1 + p.2))) *
      z (2 * ((p.1 : ℤ) - p.2))) ((Q; Q)_∞ * km_Λ₂ : ZR K) :=
  ⟨lemmaP150 h2 k ρ hρ1 hρ, km_hasSum_Λ₂⟩

end MockTheta.KM
