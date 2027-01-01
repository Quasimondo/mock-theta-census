module

public import MockTheta.LemmaP130
import Mathlib.Tactic

/-!
# Lemma P125 of v148: the recurrence of the moments `CT[w·H_κ]`
-/

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

@[expose] public section

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-- **Lemma P125 (i)** (v148): for every `w` and `y_κ = CT[w·H_κ]`,
`y_{κ+2} − s·y_{κ+1} − Q^{κ+1}·y_κ = CT[w·((z + z⁻¹ − s)·H_{κ+1} − H_κ)]`.

Scope: in `K[z, z⁻¹][[s]]` (`ZR K`), `Q = s²`, `K` any field; `w` any element. From the
`q`-Hermite recurrence (`H_rec`).

[formalises: v148 Lemma P125 (i)] -/
theorem lemmaP125_i (w : ZR K) (κ : ℕ) :
    CT (w * H (κ + 2)) - X * CT (w * H (κ + 1)) - X ^ (2 * (κ + 1)) * CT (w * H κ) =
      CT (w * ((z 1 + z (-1) - ι X) * H (κ + 1) - H κ)) := by
  rw [← CT_ι_mul, ← CT_ι_mul, ← map_sub, ← map_sub]
  congr 1
  have h := H_rec (K := K) κ
  rw [map_sub, map_one, map_pow] at h
  rw [map_pow]
  linear_combination (-w) * h

lemma kf_two_C (h2 : (2 : K) ≠ 0) (a : K⟦X⟧) : a = C (2⁻¹ : K) * (2 * a) := by
  rw [← mul_assoc, mul_comm (C _), two_mul_C_inv h2, one_mul]

/-- **Lemma P125 (ii)** (v148): Observation M34 (a) holds for every `κ` if and only if
(α) `P₁ = ½·CT[Θ·E·L(sz)]`, (β) `Q·P₃ = ½·s·CT[Θ·E·(z + z⁻¹)·L(sz)]` and
(γ) `CT[Θ·E·L(sz)·((z + z⁻¹ − s)·H_{κ+1} − H_κ)] = 2Q·s^κ` for every `κ ≥ 0`.

Scope: in `K[z, z⁻¹][[s]]`, `Q = s²`, `K` a field with `2 ≠ 0`; `u_{−κ}` is `uK κ`,
`P₁ = 𝒩⁻_{(3,1)}`, `P₃ = 𝒩⁻_{(1,1)}` (`Nminus`), `L(sz)` is `Lsz`. Both sides are proved
(Theorem 144, Lemma P130, Theorem 144 (γ) with (i)), so the equivalence holds as stated.

[formalises: v148 Lemma P125 (ii)] -/
theorem lemmaP125_ii (h2 : (2 : K) ≠ 0) :
    (∀ κ : ℕ, (uK κ : K⟦X⟧) = -(C (2⁻¹ : K) * (X ^ κ * CT (Θ * (E * (H κ * Lsz)))))) ↔
    ((Nminus 3 1 : K⟦X⟧) = C (2⁻¹ : K) * CT (Θ * (E * Lsz)) ∧
      X ^ 2 * (Nminus 1 1 : K⟦X⟧) = C (2⁻¹ : K) * (X * CT (Θ * (E * ((z 1 + z (-1)) * Lsz)))) ∧
      ∀ κ : ℕ, CT (Θ * E * Lsz * ((z 1 + z (-1) - ι X) * H (κ + 1) - H κ)) =
        (2 * X ^ 2 * X ^ κ : K⟦X⟧)) := by
  refine iff_of_true (fun κ ↦ by rw [(theorem144 h2 κ).1, (theorem144 h2 κ).2]) ⟨?_, ?_, ?_⟩
  · have h := (lemmaP130_α (K := K) h2).2
    rw [yt, pow_zero, one_mul, H_zero, one_mul] at h
    rw [h, ← kf_two_C h2]
  · have h := (lemmaP130_β (K := K) h2).2
    rw [yt, pow_one, H_one] at h
    rw [h, mul_assoc, ← kf_two_C h2]
  · intro κ
    have hγ := theorem144_γ (K := K) κ
    have hi := lemmaP125_i (K := K) (Θ * E * Lsz) κ
    simp only [yt] at hγ
    rw [← hi]
    have e : ∀ n, (CT (Θ * E * Lsz * H n) : K⟦X⟧) = CT (Θ * (E * (H n * Lsz))) := fun n ↦ by
      congr 1; ring
    rw [e, e, e]
    refine mul_left_cancel₀ (pow_ne_zero (κ + 2) (X_ne_zero (R := K))) ?_
    linear_combination hγ

/-- **Lemma P125** (v148), (i) and (ii): `lemmaP125_i` and `lemmaP125_ii`.

Scope: as the two parts: in `K[z, z⁻¹][[s]]`, `Q = s²`; (i) over any field, (ii) with `2 ≠ 0`.

[formalises: v148 Lemma P125] -/
theorem lemmaP125 (h2 : (2 : K) ≠ 0) :
    (∀ (w : ZR K) (κ : ℕ),
      CT (w * H (κ + 2)) - X * CT (w * H (κ + 1)) - X ^ (2 * (κ + 1)) * CT (w * H κ) =
        CT (w * ((z 1 + z (-1) - ι X) * H (κ + 1) - H κ))) ∧
    ((∀ κ : ℕ, (uK κ : K⟦X⟧) = -(C (2⁻¹ : K) * (X ^ κ * CT (Θ * (E * (H κ * Lsz)))))) ↔
    ((Nminus 3 1 : K⟦X⟧) = C (2⁻¹ : K) * CT (Θ * (E * Lsz)) ∧
      X ^ 2 * (Nminus 1 1 : K⟦X⟧) = C (2⁻¹ : K) * (X * CT (Θ * (E * ((z 1 + z (-1)) * Lsz)))) ∧
      ∀ κ : ℕ, CT (Θ * E * Lsz * ((z 1 + z (-1) - ι X) * H (κ + 1) - H κ)) =
        (2 * X ^ 2 * X ^ κ : K⟦X⟧))) :=
  ⟨lemmaP125_i, lemmaP125_ii h2⟩

end MockTheta.ZS
