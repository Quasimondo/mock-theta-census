module

public import MockTheta.K154Thm
public import MockTheta.Kronecker
import Mathlib.Tactic
import RogersRamanujan.Algebra.Group.Units.Hom
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# The symmetry `z ↦ 1/z` and the uniqueness of a symmetric series with given moments

`km_flip` is the ring endomorphism `f(z) ↦ f(1/z)` of `K[z, z⁻¹][[s]]` (coefficientwise
`LaurentPolynomial.invert`). A series is symmetric if `km_flip f = f`. If `2 ≠ 0` in `K`, a
symmetric `f` with `CT[Θ·H_κ·f] = 0` for every `κ` is `0` (v148 §1): the `H_κ` span the symmetric
Laurent polynomials, so every coefficient of the symmetric `Θ·f` vanishes, and `Θ ≠ 0` in the
domain `K[z, z⁻¹][[s]]`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-- `f(z) ↦ f(1/z)` on `K[z, z⁻¹][[s]]`. -/
noncomputable def km_flip : ZR K →+* ZR K :=
  PowerSeries.map (LaurentPolynomial.invert (R := K)).toRingEquiv.toRingHom

lemma km_flip_z (n : ℤ) : km_flip (z n : ZR K) = z (-n) := by
  simp [km_flip, z]

lemma km_flip_ι (c : K⟦X⟧) : km_flip (ι c : ZR K) = ι c := by
  ext n d
  simp [km_flip, ι, coeff_map]

lemma km_flip_X : km_flip (X : ZR K) = X := by simp [km_flip]

lemma km_continuous_flip : Continuous (km_flip (K := K)) :=
  PowerSeries.DiscreteTopology.continuous_map

lemma km_CT_flip (f : ZR K) : CT (km_flip f) = CT f := by
  ext n
  simp [coeff_CT, km_flip, coeff_map]

lemma km_flip_H (κ : ℕ) : km_flip (H κ : ZR K) = H κ := by
  conv_rhs => rw [H_reflect]
  rw [H, map_sum]
  exact sum_congr rfl fun i _ ↦ by rw [map_mul, km_flip_ι, km_flip_z]

lemma km_flip_of_hasSum {α : Type*} {f : α → ZR K} {a : ZR K} (h : HasSum f a)
    (hf : ∀ i, km_flip (f i) = f i) : km_flip a = a :=
  ((h.map km_flip km_continuous_flip).congr_fun fun i ↦ by simp [hf]).unique h |>.symm |>.symm

lemma km_flip_E : km_flip (E : ZR K) = E :=
  km_flip_of_hasSum hasSum_E fun n ↦ by
    rw [map_mul, map_mul, km_flip_ι, map_pow, km_flip_X, km_flip_H]

lemma km_flip_Q : km_flip (Q : ZR K) = Q := by rw [Q, map_pow, km_flip_X]

lemma km_flip_Θ : km_flip (Θ : ZR K) = Θ := by
  rw [Θ, map_mul, map_mul,
    map_qPochhammerInf km_flip km_continuous_flip _ isTopNil_Q,
    map_qPochhammerInf km_flip km_continuous_flip _ isTopNil_Q,
    map_qPochhammerInf km_flip km_continuous_flip _ isTopNil_Q, km_flip_Q, km_flip_z, km_flip_z,
    neg_neg]
  ring

lemma km_flip_D (m : ℕ) : km_flip (km_D m : ZR K) = km_D m := by
  rw [km_D, map_mul, IsUnit.map_bInv (km_isUnit _ (by simp) m),
    IsUnit.map_bInv (km_isUnit _ (by simp) m),
    map_qPochhammer, map_qPochhammer, map_mul, map_mul, km_flip_X, km_flip_z, km_flip_z, km_flip_Q,
    neg_neg, mul_comm]

lemma km_flip_S : km_flip (km_S : ZR K) = km_S :=
  km_flip_of_hasSum km_hasSum_S fun n ↦ by
    rw [km_St, map_mul, map_mul, km_flip_ι, km_flip_D, map_pow, km_flip_X]

lemma km_flip_Lsz : km_flip (Lsz : ZR K) = Lszi := by
  refine ((hasSum_Lsz.map km_flip km_continuous_flip).congr_fun fun n ↦ ?_).unique hasSum_Lszi
  simp [km_flip_ι, km_flip_z, km_flip_X]

lemma km_flip_flip (f : ZR K) : km_flip (km_flip f) = f := by
  ext n d
  simp [km_flip, coeff_map]

lemma km_flip_Lszi : km_flip (Lszi : ZR K) = Lsz := by
  rw [← km_flip_Lsz, km_flip_flip]

lemma km_Θ_ne_zero (h2 : (2 : K) ≠ 0) : (Θ : ZR K) ≠ 0 := by
  intro h
  have := μ_zero (K := K)
  rw [μ, h, zero_mul, map_zero] at this
  have h' := congrArg (constantCoeff (R := K)) this
  rw [map_zero, map_ofNat] at h'
  exact h2 h'.symm

/-- **Uniqueness** (v148 §1). For `2 ≠ 0`: a symmetric series `f` with `CT[Θ·H_κ·f] = 0` for every
`κ` is zero. -/
theorem km_unique (h2 : (2 : K) ≠ 0) {f : ZR K} (hf : km_flip f = f)
    (hm : ∀ κ : ℕ, CT (Θ * (H κ * f)) = 0) : f = 0 := by
  set g : ZR K := Θ * f
  have hg : km_flip g = g := by rw [map_mul, km_flip_Θ, hf]
  have hsum : ∀ N : ℕ, CT (g * (z N + z (-N))) = 0 := fun N ↦ by
    rw [expand_z h2, mul_sum, map_sum]
    refine sum_eq_zero fun κ _ ↦ ?_
    rw [show g * (ι (μ N κ * Pinv κ) * H κ) = ι (μ N κ * Pinv κ) * (Θ * (H κ * f)) by ring,
      CT_ι_mul, hm, mul_zero]
  have hsym : ∀ N : ℤ, CT (g * z (-N)) = CT (g * z N) := fun N ↦ by
    rw [← km_CT_flip, map_mul, hg, km_flip_z, neg_neg]
  have h2' : (2 : K⟦X⟧) ≠ 0 := by
    intro h; apply h2
    have h' := congrArg (constantCoeff (R := K)) h
    rwa [map_zero, map_ofNat] at h'
  have hpos : ∀ n : ℕ, CT (g * z n) = 0 ∧ CT (g * z (-n)) = 0 := fun n ↦ by
    have hN := hsum n
    rw [mul_add, map_add, hsym] at hN
    have h0 : CT (g * z n) = 0 :=
      (mul_eq_zero.1 (show (2 : K⟦X⟧) * CT (g * z n) = 0 by rw [two_mul]; exact hN)).resolve_left
        h2'
    exact ⟨h0, by rw [hsym, h0]⟩
  have hz : ∀ N : ℤ, CT (g * z N) = 0 := fun N ↦ by
    rcases Int.natAbs_eq N with h | h
    · rw [h]; exact (hpos _).1
    · rw [h]; exact (hpos _).2
  have hg0 : g = 0 := ext_CT fun d ↦ by rw [hz, zero_mul, map_zero]
  exact (mul_eq_zero.1 hg0).resolve_left (km_Θ_ne_zero h2)

end MockTheta.KM
