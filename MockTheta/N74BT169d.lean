module

public import MockTheta.N74BT169c
import Mathlib.Tactic

/-!
# v174 Theorem 169, part 4: the limit `f/ψ^{(c,e)} → 1/(1 − s₁y_c^b/2)`

`f = Σ_n β_n·Φ(t, −bnt)`; in the window `|nt − v_c| ≤ ε` the inner sum is close to
`L = 1/(1 − s₁e^{−bv_c}/2)`, and outside it Lemma P167 with `sup H_odd < k_c(v_c)` makes the
rest exponentially smaller than `ψ^{(c,e)} ≥ c₁e^{k_c(v_c)/t}`.
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.V189 MockTheta.K159 QSeries.Analytic

/-- The splitting estimate: `|ΣG_n − LΣβ_n| ≤ ηΣβ_n + (1 + |L|)Σ_{n∉W} a_n`. -/
lemma n74_b_split_bound {β a : ℕ → ℝ} {G : ℕ → ℂ} {L : ℂ} {η : ℝ} (W : Set ℕ) (hη : 0 ≤ η)
    (hβ0 : ∀ n, 0 ≤ β n) (hβ : Summable β) (ha : Summable a) (hGa : ∀ n, ‖G n‖ ≤ a n)
    (hβa : ∀ n, β n ≤ a n) (hW : ∀ n ∈ W, ‖G n - L * β n‖ ≤ η * β n) :
    Summable G ∧ ‖∑' n, G n - L * ∑' n, β n‖ ≤
      η * ∑' n, β n + (1 + ‖L‖) * ∑' n, Wᶜ.indicator a n := by
  have hG : Summable G := Summable.of_norm_bounded ha hGa
  have ha0 : ∀ n, 0 ≤ a n := fun n ↦ (norm_nonneg _).trans (hGa n)
  have hβc : Summable (fun n ↦ L * (β n : ℂ)) := (Complex.ofRealCLM.summable hβ).mul_left L
  have hind : Summable (fun n ↦ Wᶜ.indicator a n) :=
    Summable.of_nonneg_of_le (fun n ↦ Set.indicator_nonneg (fun n _ ↦ ha0 n) n)
      (fun n ↦ Set.indicator_le_self' (fun n _ ↦ ha0 n) n) ha
  set B : ℕ → ℝ := fun n ↦ η * β n + (1 + ‖L‖) * Wᶜ.indicator a n
  have hB : Summable B := (hβ.mul_left η).add (hind.mul_left _)
  have hD : ∀ n, ‖G n - L * β n‖ ≤ B n := by
    intro n
    by_cases hn : n ∈ W
    · have : 0 ≤ (1 + ‖L‖) * Wᶜ.indicator a n :=
        mul_nonneg (by positivity) (Set.indicator_nonneg (fun n _ ↦ ha0 n) n)
      simp only [B]; linarith [hW n hn]
    · have hi : Wᶜ.indicator a n = a n := Set.indicator_of_mem (by exact hn) a
      have h1 : ‖G n - L * β n‖ ≤ ‖G n‖ + ‖L‖ * β n := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hβ0 n)]
      have h2 : ‖L‖ * β n ≤ ‖L‖ * a n := mul_le_mul_of_nonneg_left (hβa n) (norm_nonneg _)
      have : 0 ≤ η * β n := mul_nonneg hη (hβ0 n)
      simp only [B, hi]; nlinarith [hGa n]
  have hDs : Summable (fun n ↦ G n - L * β n) := Summable.of_norm_bounded hB hD
  refine ⟨hG, ?_⟩
  have e : ∑' n, G n - L * ∑' n, (β n : ℂ) = ∑' n, (G n - L * β n) := by
    rw [hG.tsum_sub hβc, tsum_mul_left]
  rw [show ((∑' n, β n : ℝ) : ℂ) = ∑' n, (β n : ℂ) from Complex.ofReal_tsum _, e]
  have hDn : Summable (fun n ↦ ‖G n - L * β n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hD hB
  have h1 := norm_tsum_le_tsum_norm hDn
  have h2 := hDn.tsum_le_tsum hD hB
  have h3 : ∑' n, B n = η * ∑' n, β n + (1 + ‖L‖) * ∑' n, Wᶜ.indicator a n := by
    simp only [B]
    rw [(hβ.mul_left η).tsum_add (hind.mul_left _), tsum_mul_left, tsum_mul_left]
  linarith

end MockTheta.N74
