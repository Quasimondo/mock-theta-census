module

public import QSeries.Analytic.LaurentEval
public import QSeries.Identities.Expand
import Mathlib.Tactic

/-!
# Evaluation and the substitution `X ↦ X^N`

`f(X^N)` (`QSeries.Identities.expandL N f`) evaluates at `s` exactly when `f` evaluates at `s^N`,
with the same value and the same norm sum (`LEv.expandL_iff`): the coefficients of `f(X^N)` are
those of `f`, placed at the multiples of `N`.
-/

@[expose] public section

namespace QSeries.Analytic

open QSeries.Identities
open scoped LaurentSeries

variable {𝕜 : Type*} [NormedField 𝕜] {N : ℕ} [NeZero N]

/-- `f(X^N)` evaluates at `s` iff `f` evaluates at `s^N`, with the same value and bound. -/
theorem LEv.expandL_iff {f : 𝕜⸨X⸩} {s v : 𝕜} {B : ℝ} :
    LEv (expandL N f) s v B ↔ LEv f (s ^ N) v B := by
  have hN : (0 : ℤ) < N := natCast_pos_of_neZero N
  have hinj : Function.Injective (fun j : ℕ ↦ N * j) := fun a b h ↦ by
    simpa [Nat.pos_of_neZero N |>.ne'] using h
  set g : ℕ → 𝕜 := fun k ↦ (expandL N f).coeff k * s ^ k
  set h : ℕ → 𝕜 := fun j ↦ f.coeff j * (s ^ N) ^ j
  have hgh : g ∘ (fun j : ℕ ↦ N * j) = h := by
    funext j
    simp only [g, h, Function.comp_apply, Nat.cast_mul, coeff_expandL_mul, ← pow_mul]
  have hz : ∀ k ∉ Set.range (fun j : ℕ ↦ N * j), g k = 0 := by
    intro k hk
    have : ¬ (N : ℤ) ∣ (k : ℤ) := by
      rintro ⟨m, hm⟩
      refine hk ⟨m.toNat, ?_⟩
      have h0 : 0 ≤ m := by
        by_contra h1
        have : (N : ℤ) * m < 0 := mul_neg_of_pos_of_neg hN (by omega)
        omega
      simp only
      zify
      rw [Int.toNat_of_nonneg h0]
      omega
    simp only [g, coeff_expandL_of_not_dvd f this, zero_mul]
  have hzn : ∀ k ∉ Set.range (fun j : ℕ ↦ N * j), ‖g k‖ = 0 := fun k hk ↦ by
    rw [hz k hk, norm_zero]
  have hghn : (fun k ↦ ‖g k‖) ∘ (fun j : ℕ ↦ N * j) = fun j ↦ ‖h j‖ := by
    rw [← hgh]; rfl
  have hS : Summable (fun k ↦ ‖g k‖) ↔ Summable (fun j ↦ ‖h j‖) := by
    rw [← hghn, hinj.summable_iff hzn]
  have hT : ∑' k, ‖g k‖ = ∑' j, ‖h j‖ := by
    rw [← hghn]
    exact (hinj.tsum_eq fun k hk ↦ by by_contra h1; exact hk (hzn k h1)).symm
  have hH : HasSum g v ↔ HasSum h v := by
    rw [← hgh, hinj.hasSum_iff hz]
  have hneg : (∀ k : ℤ, k < 0 → (expandL N f).coeff k = 0) ↔ ∀ k : ℤ, k < 0 → f.coeff k = 0 := by
    constructor
    · intro H k hk
      rw [← coeff_expandL_mul (N := N)]
      exact H _ (mul_neg_of_pos_of_neg hN hk)
    · intro H k hk
      rw [coeff_expandL]
      split_ifs with hd
      · obtain ⟨m, rfl⟩ := hd
        rw [Int.mul_ediv_cancel_left _ hN.ne']
        exact H m (by by_contra h1; push Not at h1; nlinarith)
      · rfl
  unfold LEv
  rw [hneg]
  exact and_congr Iff.rfl (and_congr hS (and_congr (by rw [hT]) hH))

end QSeries.Analytic
