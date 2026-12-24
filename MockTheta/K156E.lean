module

public import MockTheta.K156Coef
import Mathlib.Tactic
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v156: the evaluation at `z² = Q⁻¹` on a parity class

For a sequence `F : ℤ → K[[s]]` with `ord_Q F_e ≥ e − C` for `e ≥ 0` and `d ≥ C`, the terms
`Q^{−i}F_{d+2i}` are power series (`km_Ep`, with the exact division `km_dn`), and
`E_d(F) = Σ_i Q^{−i}F_{d+2i}` is `F(±s^{−1})` on the parity class of `d`, times `s^d`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-- Division by `s^m` (exact when `s^m ∣ f`): drop the first `m` coefficients. -/
noncomputable def km_dn (m : ℕ) (f : K⟦X⟧) : K⟦X⟧ := PowerSeries.mk fun n ↦ coeff (n + m) f

lemma km_dn_spec {m : ℕ} {f : K⟦X⟧} (h : (X : K⟦X⟧) ^ m ∣ f) : X ^ m * km_dn m f = f := by
  ext n
  rw [coeff_X_pow_mul', km_dn]
  split_ifs with hn
  · rw [coeff_mk, Nat.sub_add_cancel hn]
  · exact ((PowerSeries.X_pow_dvd_iff.1 h) n (by omega)).symm

lemma km_dn_eq {m : ℕ} {f g : K⟦X⟧} (h : X ^ m * g = f) : km_dn m f = g := by
  ext n
  rw [km_dn, coeff_mk, ← h, coeff_X_pow_mul']
  simp only [show m ≤ n + m by omega, ↓reduceIte, Nat.add_sub_cancel]

lemma km_dn_zero (f : K⟦X⟧) : km_dn 0 f = f := km_dn_eq (by rw [pow_zero, one_mul])

lemma km_dn_dvd {m n : ℕ} {f : K⟦X⟧} (h : (X : K⟦X⟧) ^ (m + n) ∣ f) :
    (X : K⟦X⟧) ^ n ∣ km_dn m f := by
  obtain ⟨g, rfl⟩ := h
  rw [km_dn_eq (g := X ^ n * g) (by ring)]
  exact dvd_mul_right _ _

/-- The term `Q^{−i}F_{d+2i}` (a power series under the bound). -/
noncomputable def km_Ep (F : ℤ → K⟦X⟧) (d i : ℤ) : K⟦X⟧ :=
  km_dn (2 * i.toNat) (X ^ (2 * (-i).toNat) * F (d + 2 * i))

/-- The bound `ord_Q F_e ≥ e − C` for `e ≥ 0`, as `s^{2e} ∣ s^{2C}·F_e`. -/
def km_PB (F : ℤ → K⟦X⟧) (C : ℕ) : Prop :=
  ∀ e : ℤ, 0 ≤ e → (X : K⟦X⟧) ^ (2 * e.toNat) ∣ X ^ (2 * C) * F e

lemma km_PB_dvd {F : ℤ → K⟦X⟧} {C : ℕ} (hF : km_PB F C) {e : ℤ} (he : (C : ℤ) ≤ e) :
    (X : K⟦X⟧) ^ (2 * (e - C).toNat) ∣ F e := by
  have h := hF e (by omega)
  rw [show 2 * e.toNat = 2 * C + 2 * (e - C).toNat by omega, pow_add] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).1 h

lemma km_Ep_spec {F : ℤ → K⟦X⟧} {C : ℕ} (hF : km_PB F C) {d : ℤ} (hd : (C : ℤ) ≤ d) (i : ℤ) :
    X ^ (2 * i.toNat) * km_Ep F d i = X ^ (2 * (-i).toNat) * F (d + 2 * i) := by
  refine km_dn_spec ?_
  rcases le_or_gt 0 i with hi | hi
  · refine dvd_mul_of_dvd_right ((pow_dvd_pow _ ?_).trans (km_PB_dvd hF (by omega))) _
    omega
  · rw [show i.toNat = 0 by omega, mul_zero, pow_zero]; exact one_dvd _

lemma km_Ep_dvd {F : ℤ → K⟦X⟧} {C : ℕ} (hF : km_PB F C) {d : ℤ} (hd : (C : ℤ) ≤ d) (i : ℤ) :
    (X : K⟦X⟧) ^ (2 * i.natAbs) ∣ km_Ep F d i := by
  rcases le_or_gt 0 i with hi | hi
  · refine km_dn_dvd ?_
    refine (pow_dvd_pow _ ?_).trans (dvd_mul_of_dvd_right (km_PB_dvd hF (by omega)) _)
    omega
  · rw [km_Ep, show i.toNat = 0 by omega, mul_zero, km_dn_zero]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

lemma km_summable_Ep {F : ℤ → K⟦X⟧} {C : ℕ} (hF : km_PB F C) {d : ℤ} (hd : (C : ℤ) ≤ d) :
    Summable (km_Ep F d) := by
  refine km_summable (n := fun i : ℤ ↦ 2 * i.natAbs) ?_ (km_Ep_dvd hF hd)
  refine tendsto_atTop.2 fun b ↦ eventually_cofinite.2 ?_
  refine (Set.finite_Icc (-(b : ℤ)) b).subset fun i hi ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hi
  rw [Set.mem_Icc]; omega

/-- If `G_e = F_e − c·F_{e+2}`, then `E_d(G) = (1 − c·Q)·E_d(F)`. -/
lemma km_Ep_rel {F G : ℤ → K⟦X⟧} {C : ℕ} (hF : km_PB F C) (hG : km_PB G C) (c : K⟦X⟧)
    (h : ∀ e, F e - c * F (e + 2) = G e) {d : ℤ} (hd : (C : ℤ) ≤ d) :
    ∑' i, km_Ep G d i = (1 - c * X ^ 2) * ∑' i, km_Ep F d i := by
  have hpt : ∀ i, km_Ep G d i = km_Ep F d i - c * X ^ 2 * km_Ep F d (i + 1) := fun i ↦ by
    refine mul_left_cancel₀ (pow_ne_zero (2 * (i + 1).toNat) (X_ne_zero (R := K))) ?_
    have e1 := km_Ep_spec hG hd i
    have e2 := km_Ep_spec hF hd i
    have e3 := km_Ep_spec hF hd (i + 1)
    rw [← h, show d + 2 * i + 2 = d + 2 * (i + 1) by ring] at e1
    rcases le_or_gt 0 i with hi | hi
    · have t1 : (i + 1).toNat = i.toNat + 1 := by omega
      have t2 : (-i).toNat = 0 := by omega
      have t3 : (-(i + 1)).toNat = 0 := by omega
      rw [t2, mul_zero, pow_zero, one_mul] at e1 e2
      rw [t3, mul_zero, pow_zero, one_mul, t1] at e3
      rw [t1]
      linear_combination X ^ 2 * e1 - X ^ 2 * e2 + c * X ^ 2 * e3
    · have t1 : (i + 1).toNat = 0 := by omega
      have t0 : i.toNat = 0 := by omega
      have t2 : (-i).toNat = (-(i + 1)).toNat + 1 := by omega
      rw [t0, mul_zero, pow_zero, one_mul] at e1 e2
      rw [t1, mul_zero, pow_zero, one_mul] at e3
      rw [t1, mul_zero, pow_zero, one_mul, e1, e2, e3, t2]
      ring
  have hs := (km_summable_Ep hF hd).hasSum
  have hs1 := ((Equiv.addRight (1 : ℤ)).hasSum_iff.2 hs).mul_left (c * X ^ 2)
  have := hs.sub hs1
  have h2 : HasSum (km_Ep G d) _ := this.congr_fun fun i ↦ by simp [hpt]
  rw [h2.tsum_eq]
  ring

end MockTheta.KM
