module

public import MockTheta.N75MT181i
import Mathlib.Tactic

/-!
# v178 Theorem 181

`I_g = Σ_{r<N} Σ_{k≥0} (−1)^k g_r(k)` (`n75_m_I_eq`), and Theorem 181 (`n75_m_thm181`), which
discharges the hypothesis `n75_H181` of Theorems 184, 185 and 190.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N69 MockTheta.V189

variable {M : ℕ} {ζ : ℂ} {α δ b : ℤ}

/-- `I_g = Σ_{r<N} Σ_{k≥0} (−1)^k g_r(k)`. -/
lemma n75_m_I_eq (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα1 : 1 ≤ α) (hα : Odd α)
    (hδ : Odd δ) {σ : ℂ} (hσ : σ ^ 2 = 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (g : ℕ) :
    n75_I α δ b σ (ζ * cexp (-(t : ℂ))) g =
      ∑ r ∈ Finset.range (2 * M), ∑' k : ℕ, (-1) ^ k * n75_m_G M ζ α δ b σ t g r k := by
  haveI : NeZero (2 * M) := ⟨by omega⟩
  set q := ζ * cexp (-(t : ℂ)) with hq
  set F : ℕ → ℂ := fun h ↦ σ ^ h * q ^ ((α * h ^ 2 + δ * h) / 2 + b * g * h) /
    qPochhammer (-q) q h with hF
  have hblock : ∀ r k : ℕ, F (r + 2 * M * k) = (-1) ^ k * n75_m_G M ζ α δ b σ t g r k := by
    intro r k
    rw [n75_m_G_nonneg hζ hM hα hδ hσ ht g r k, hF]
    simp only
    rw [show r + 2 * M * k = 2 * M * k + r by ring]
  have hs : ∀ j : ZMod (2 * M), Summable (fun k : ℕ ↦ F (j.val + 2 * M * k)) := by
    intro j
    refine (n75_m_summable (δ := δ) (b := b) hζ hM hα1 hσ ht ht1 g j.val (ZMod.val_lt j)).congr
      fun k ↦ ?_
    rw [hblock]
  set G' : ZMod (2 * M) × ℕ → ℂ := fun p ↦ F (p.1.val + 2 * M * p.2) with hG'
  have hGs : Summable G' := by
    refine Summable.of_norm ?_
    refine (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2 ⟨fun j ↦ (hs j).norm, ?_⟩
    exact Summable.of_finite
  have hFs : Summable F := by
    have := (Nat.residueClassesEquiv (2 * M)).summable_iff.2 hGs
    refine this.congr fun m ↦ ?_
    simp only [hG', Function.comp_apply, Nat.residueClassesEquiv, Equiv.coe_fn_mk,
      ZMod.val_natCast]
    rw [Nat.mod_add_div]
  have hI : n75_I α δ b σ q g = ∑' h : ℕ, F h := rfl
  rw [hI, Nat.sumByResidueClasses hFs (2 * M)]
  refine Finset.sum_nbij' (fun j ↦ j.val) (fun r ↦ (r : ZMod (2 * M))) ?_ ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_range.2 (ZMod.val_lt j)
  · intro r _; exact Finset.mem_univ _
  · intro j _; exact ZMod.natCast_zmod_val j
  · intro r hr; exact ZMod.val_cast_of_lt (Finset.mem_range.1 hr)
  · intro j _
    exact tsum_congr fun k ↦ hblock j.val k

end MockTheta.N75
