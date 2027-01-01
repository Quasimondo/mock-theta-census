module

public import MockTheta.K154Uniq
import Mathlib.Tactic
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v154: Corollary 29 (a), (c) and the whole Corollary 29

`Π(z) = Σ_κ H_κ(z)·Q^{−κ/2}π_κ/(Q)_κ` (`km_Pi`, with `s^{−κ}π_κ` as `km_πs κ`) and
`Π = E·(S + L(sz) + L(s/z))`; `E·S = Σ_κ H_κ·s^κ/(Q)_κ·Σ_l (Q)_l Q^{l+1} H_{κ+l}(1)`. Both by
comparing moments and the uniqueness of a symmetric series with given moments (`km_unique`).
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

lemma km_π_dvd (κ : ℕ) : (X : K⟦X⟧) ^ (2 * κ) ∣ km_π κ := by
  induction κ using Nat.twoStepInduction with
  | zero => simp [km_π]
  | one => simp [km_π]
  | more κ h0 h1 =>
    rw [km_π]
    refine dvd_add (dvd_add (dvd_mul_right _ _) ?_) (dvd_mul_right _ _)
    obtain ⟨r, hr⟩ := h1
    exact ⟨r, by rw [hr, ← mul_assoc, ← pow_add]; ring_nf⟩

/-- `s^{−κ}·π_κ`, a power series since `Q^κ ∣ π_κ`. -/
noncomputable def km_πs (κ : ℕ) : K⟦X⟧ := X ^ κ * Classical.choose (km_π_dvd (K := K) κ)

lemma km_πs_spec (κ : ℕ) : X ^ κ * km_πs (K := K) κ = km_π κ := by
  rw [km_πs, ← mul_assoc, ← pow_add, show κ + κ = 2 * κ by ring]
  exact (Classical.choose_spec (km_π_dvd (K := K) κ)).symm

lemma km_summable_ιH {c : ℕ → K⟦X⟧} (hc : ∀ κ, (X : K⟦X⟧) ^ κ ∣ c κ) :
    Summable (fun κ ↦ ι (c κ) * H κ : ℕ → ZR K) :=
  km_summable (n := fun κ ↦ κ) (by rw [Nat.cofinite_eq_atTop]; exact tendsto_id) fun κ ↦ by
    obtain ⟨r, hr⟩ := hc κ
    exact ⟨ι r * H κ, by rw [hr, map_mul, map_pow, ι_X]; ring⟩

/-- The orthogonality: the moments of `Σ_λ c_λ H_λ` are `2(Q)_κ c_κ`. -/
lemma km_mom_Hsum {c : ℕ → K⟦X⟧} {F : ZR K} (h : HasSum (fun l ↦ ι (c l) * H l) F) (κ : ℕ) :
    CT (Θ * (H κ * F)) = 2 * ((X : K⟦X⟧) ^ 2; X ^ 2)_κ * c κ := by
  have h1 := hasSum_CT (h.mul_left (Θ * H κ))
  rw [← mul_assoc]
  refine h1.unique ?_
  convert hasSum_single (f := fun l ↦ CT (Θ * H κ * (ι (c l) * H l))) κ (fun l hl ↦ ?_) using 1
  · rw [show Θ * H κ * (ι (c κ) * H κ) = ι (c κ) * (Θ * (H κ * H κ)) by ring, CT_ι_mul,
      CT_Θ_H_sq]
    ring
  · rw [show Θ * H κ * (ι (c l) * H l) = ι (c l) * (Θ * (H κ * H l)) by ring, CT_ι_mul]
    rcases lt_or_gt_of_ne hl with h' | h'
    · rw [CT_Θ_H_H_lt κ l h', mul_zero]
    · rw [mul_comm (H κ), CT_Θ_H_H_lt l κ h', mul_zero]

lemma km_X_pow_cancel {a b : K⟦X⟧} (κ : ℕ) (h : (X : K⟦X⟧) ^ κ * a = X ^ κ * b) : a = b :=
  mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h

/-- `Π(z) = Σ_κ H_κ(z)·Q^{−κ/2}π_κ/(Q)_κ` (v154). -/
noncomputable def km_Pi : ZR K := ∑' κ, ι (Pinv κ * km_πs κ) * H κ

lemma km_hasSum_Pi : HasSum (fun κ ↦ ι (Pinv κ * km_πs κ) * H κ) (km_Pi : ZR K) :=
  (km_summable_ιH fun _ ↦ Dvd.dvd.mul_left (dvd_mul_right _ _) _).hasSum

lemma km_flip_ιH (c : K⟦X⟧) (κ : ℕ) : km_flip (ι c * H κ : ZR K) = ι c * H κ := by
  rw [map_mul, km_flip_ι, km_flip_H]

/-- The moments of `L(s/z)` are those of `L(sz)`. -/
lemma km_mom_Lszi (κ : ℕ) : CT (Θ * (H κ * (E * Lszi)) : ZR K) = CT (Θ * (H κ * (E * Lsz))) := by
  have e : km_flip (Θ * (H κ * (E * Lsz))) = (Θ * (H κ * (E * Lszi)) : ZR K) := by
    rw [map_mul, map_mul, map_mul, km_flip_Θ, km_flip_H, km_flip_E, km_flip_Lsz]
  rw [← e, km_CT_flip]

/-- **Corollary 29 (a)** (v154). `Π(z) = E(z)·(S(z) + L(sz) + L(s/z))`.

Scope: in `K[z, z⁻¹][[s]]`, `K` a field with `2 ≠ 0`, `Q = s²`; `Π = Σ_κ H_κ·s^{−κ}π_κ/(Q)_κ` is
`km_Pi` (with `s^{−κ}π_κ` as `km_πs`, a power series since `Q^κ ∣ π_κ`), `S` is `km_S`, `L(sz)`,
`L(s/z)` are `Lsz`, `Lszi`. The uniqueness of a symmetric series with given moments (v148 §1) is
`km_unique`.

[formalises: v154 Corollary 29 (a)] -/
theorem corollary29_a (h2 : (2 : K) ≠ 0) :
    HasSum (fun κ ↦ ι (Pinv κ * km_πs κ) * H κ) (E * (km_S + Lsz + Lszi) : ZR K) := by
  convert km_hasSum_Pi (K := K) using 1
  refine (sub_eq_zero.1 (km_unique h2 ?_ fun κ ↦ ?_)).symm
  · rw [map_sub, km_flip_of_hasSum km_hasSum_Pi fun κ ↦ km_flip_ιH _ κ, map_mul, map_add, map_add,
      km_flip_E, km_flip_S, km_flip_Lsz, km_flip_Lszi]
    ring
  · rw [mul_sub, mul_sub, map_sub, km_mom_Hsum km_hasSum_Pi, sub_eq_zero]
    refine km_X_pow_cancel κ ?_
    have hS := km_P146_i (K := K) κ
    rw [km_U, km_mom, km_v_eq h2] at hS
    have h144 := theorem144 (K := K) h2 κ
    have hL : X ^ κ * CT (Θ * (H κ * (E * Lsz))) = -2 * (uK κ : K⟦X⟧) := by
      rw [h144.1, h144.2, show Θ * (E * (H κ * Lsz)) = Θ * (H κ * (E * Lsz)) by ring]
      linear_combination -(X ^ κ * CT (Θ * (H κ * (E * Lsz)))) * two_mul_C_inv (K := K) h2
    rw [show H κ * (E * (km_S + Lsz + Lszi)) = H κ * (E * km_S) + H κ * (E * Lsz) +
      H κ * (E * Lszi) by ring, mul_add, mul_add, map_add, map_add, km_mom_Lszi, mul_add, mul_add,
      hS, hL, ← km_πs_spec, show (2 : K⟦X⟧) * ((X : K⟦X⟧) ^ 2; X ^ 2)_κ * (Pinv κ * km_πs κ) =
        2 * km_πs κ * (((X : K⟦X⟧) ^ 2; X ^ 2)_κ * Pinv κ) by ring, poch_mul_Pinv]
    ring

/-- **Corollary 29 (c)** (v154).
`E(z)·S(z) = Σ_κ H_κ(z)·s^κ/(Q)_κ·Σ_{l≥0} (Q)_l·Q^{l+1}·H_{κ+l}(1)`.

Scope: in `K[z, z⁻¹][[s]]`, `K` a field with `2 ≠ 0`, `Q = s²`; the inner sum is `km_w κ`
(Lemma P146), `S` is `km_S`. From Lemma P146 (i) and the uniqueness (`km_unique`).

[formalises: v154 Corollary 29 (c)] -/
theorem corollary29_c (h2 : (2 : K) ≠ 0) :
    HasSum (fun κ ↦ ι (X ^ κ * Pinv κ * km_w κ) * H κ) (E * km_S : ZR K) := by
  have hW := (km_summable_ιH (K := K) (c := fun κ ↦ X ^ κ * Pinv κ * km_w κ)
    fun κ ↦ Dvd.dvd.mul_right (dvd_mul_right _ _) _).hasSum
  convert hW using 1
  refine (sub_eq_zero.1 (km_unique h2 ?_ fun κ ↦ ?_)).symm
  · rw [map_sub, km_flip_of_hasSum hW fun κ ↦ km_flip_ιH _ κ, map_mul, km_flip_E, km_flip_S]
  · rw [mul_sub, mul_sub, map_sub, km_mom_Hsum hW, sub_eq_zero]
    refine km_X_pow_cancel κ ?_
    have hS := km_P146_i (K := K) κ
    rw [km_U, km_mom, km_v] at hS
    rw [hS, show (2 : K⟦X⟧) * ((X : K⟦X⟧) ^ 2; X ^ 2)_κ * (X ^ κ * Pinv κ * km_w κ) =
      2 * X ^ κ * km_w κ * (((X : K⟦X⟧) ^ 2; X ^ 2)_κ * Pinv κ) by ring, poch_mul_Pinv]
    ring

/-- **Corollary 29** (v154), all three parts: (a) `corollary29_a`, (b) `corollary29_b`,
(c) `corollary29_c`.

Scope: in `K[z, z⁻¹][[s]]` and `K[[s]]`, `K` a field with `2 ≠ 0`, `Q = s²`; as in the parts.

[formalises: v154 Corollary 29] -/
theorem corollary29 (h2 : (2 : K) ≠ 0) :
    HasSum (fun κ ↦ ι (Pinv κ * km_πs κ) * H κ) (E * (km_S + Lsz + Lszi) : ZR K) ∧
    ((∀ κ : ℕ, HasSum (fun l : ℕ ↦ X ^ (2 * κ) * (((X : K⟦X⟧) ^ 2; X ^ 2)_l * X ^ (2 * (l + 1)) *
      km_Hn (κ + l))) (2 * uK κ + km_π κ)) ∧
    HasSum (fun p : ℕ × ℕ ↦ ((X : K⟦X⟧) ^ 2; X ^ 2)_(p.1 + p.2) ^ 2 * X ^ (2 * (p.1 + p.2 + 1)) *
      (Pinv p.1 * Pinv p.2)) (-2 * Nminus 3 1) ∧
    HasSum (fun l : ℕ ↦ ((X : K⟦X⟧) ^ 2; X ^ 2)_l * X ^ (2 * (l + 1)) * km_Hn (l + 1))
      (1 - 2 * Nminus 1 1)) ∧
    HasSum (fun κ ↦ ι (X ^ κ * Pinv κ * km_w κ) * H κ) (E * km_S : ZR K) :=
  ⟨corollary29_a h2, corollary29_b h2, corollary29_c h2⟩

end MockTheta.KM
