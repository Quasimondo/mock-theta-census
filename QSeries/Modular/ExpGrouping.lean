module

public import Mathlib
import Mathlib.Tactic

/-!
# Grouping equal exponents in an exponential series `Σ_i b_i e^{2πiμ_i w}`

Let `ι` be countable, `b : ι → ℂ`, `μ : ι → ℝ`, with `Σ_i |b_i|e^{−2πμ_i y} < ∞` for every
`y > 0`, and only finitely many `i` with `b_i ≠ 0` and `μ_i ≤ B`, for every `B`. Then on the
upper half-plane either `F(w) = Σ_i b_i e^{2πiμ_i w}` vanishes identically, or
`F(w) = Σ_j A_j e^{2πiν_j w}` with `A₀ ≠ 0` and `ν_j ≥ ν₀ + δ` for `j ≥ 1`, some `δ > 0`, the
new series again absolutely convergent (`expSeries_group`): `ν₀` is the least exponent whose
grouped coefficient `A_λ = Σ_{μ_i = λ} b_i` (`expSeriesCoeff`) is nonzero.
-/

@[expose] public section

noncomputable section

open Complex Finset
open scoped Real

namespace QSeries.Modular

lemma norm_cexp_two_pi_I_real_mul (μ : ℝ) (w : ℂ) :
    ‖cexp (2 * π * I * μ * w)‖ = Real.exp (-(2 * π * μ * w.im)) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]

/-- The grouped coefficient `A_λ = Σ_{μ_i = λ} b_i`. -/
def expSeriesCoeff {ι : Type*} (b : ι → ℂ) (μ : ι → ℝ) (l : ℝ) : ℂ :=
  ∑' i, if μ i = l then b i else 0

lemma expSeriesCoeff_eq_sum {ι : Type*} {b : ι → ℂ} {μ : ι → ℝ} {l : ℝ} {T : Finset ι}
    (hT : ∀ i, b i ≠ 0 → μ i ≤ l → i ∈ T) :
    expSeriesCoeff b μ l = ∑ i ∈ T, if μ i = l then b i else 0 := by
  unfold expSeriesCoeff
  refine tsum_eq_sum fun i hi ↦ ?_
  split_ifs with h
  · by_contra hb; exact hi (hT i hb h.le)
  · rfl

lemma exists_of_expSeriesCoeff_ne {ι : Type*} {b : ι → ℂ} {μ : ι → ℝ} {l : ℝ}
    (h : expSeriesCoeff b μ l ≠ 0) : ∃ i, μ i = l ∧ b i ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  unfold expSeriesCoeff
  have : (fun i ↦ if μ i = l then b i else 0) = fun _ ↦ 0 := by
    funext i; split_ifs with h1
    · exact hc i h1
    · rfl
  rw [this, tsum_zero]

/-- **Grouping of equal exponents.** -/
theorem expSeries_group {ι : Type*} [Denumerable ι] (b : ι → ℂ) (μ : ι → ℝ)
    (hsum : ∀ y : ℝ, 0 < y → Summable fun i ↦ ‖b i‖ * Real.exp (-(2 * π * μ i * y)))
    (hfin : ∀ B : ℝ, {i | b i ≠ 0 ∧ μ i ≤ B}.Finite) :
    (∀ w : ℂ, 0 < w.im → ∑' i, b i * cexp (2 * π * I * μ i * w) = 0) ∨
    ∃ (A : ℕ → ℂ) (ν : ℕ → ℝ) (δ : ℝ), 0 < δ ∧ A 0 ≠ 0 ∧ (∀ j, j ≠ 0 → ν 0 + δ ≤ ν j) ∧
      (∀ y : ℝ, 0 < y → Summable fun j ↦ ‖A j‖ * Real.exp (-(2 * π * ν j * y))) ∧
      ∀ w : ℂ, 0 < w.im → ∑' i, b i * cexp (2 * π * I * μ i * w) =
        ∑' j, A j * cexp (2 * π * I * ν j * w) := by
  set G := expSeriesCoeff b μ
  have hf : ∀ w : ℂ, 0 < w.im → Summable fun i ↦ b i * cexp (2 * π * I * μ i * w) := by
    intro w hw
    refine Summable.of_norm ?_
    simp only [norm_mul, norm_cexp_two_pi_I_real_mul]
    exact hsum _ hw
  by_cases hG : ∀ l, G l = 0
  · left
    intro w hw
    have h := (hf w hw).hasSum.tsum_fiberwise μ
    have h0 : (fun l : ℝ ↦ ∑' i : μ ⁻¹' {l}, b i * cexp (2 * π * I * μ i * w)) = fun _ ↦ 0 := by
      funext l
      have e1 : ∀ i : μ ⁻¹' {l}, b i * cexp (2 * π * I * μ i * w) =
          cexp (2 * π * I * l * w) * b i := by
        rintro ⟨i, hi⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hi
        simp only [hi]; ring
      rw [tsum_congr e1, tsum_mul_left, _root_.tsum_subtype]
      have : (μ ⁻¹' {l}).indicator b = fun i ↦ if μ i = l then b i else 0 := by
        funext i; by_cases h : μ i = l <;> simp [h]
      rw [this]
      have := hG l
      simp only [G, expSeriesCoeff] at this
      rw [this, mul_zero]
    rw [h0] at h
    exact h.unique hasSum_zero
  · right
    push Not at hG
    obtain ⟨l0, hl0⟩ := hG
    set T0 := (hfin l0).toFinset
    set V := (T0.image μ).filter fun l ↦ G l ≠ 0
    have hmemV : ∀ l, G l ≠ 0 → l ≤ l0 → l ∈ V := by
      intro l hl hle
      obtain ⟨i, hi, hb⟩ := exists_of_expSeriesCoeff_ne hl
      simp only [V, Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨i, by simp [T0, hb, hi ▸ hle], hi⟩, hl⟩
    have hVne : V.Nonempty := ⟨l0, hmemV l0 hl0 le_rfl⟩
    set ls := V.min' hVne
    have hls_mem := V.min'_mem hVne
    have hls_le : ls ≤ l0 := V.min'_le _ (hmemV l0 hl0 le_rfl)
    have hGls : G ls ≠ 0 := (Finset.mem_filter.1 hls_mem).2
    have hGlt : ∀ l, l < ls → G l = 0 := by
      intro l hl
      by_contra h
      have := V.min'_le _ (hmemV l h (by linarith))
      linarith
    -- the gap
    obtain ⟨δ, hδ, hgap⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ i, b i ≠ 0 → ls < μ i → ls + δ ≤ μ i := by
      set T1 := (hfin (ls + 1)).toFinset.filter fun i ↦ ls < μ i
      rcases T1.eq_empty_or_nonempty with h1 | h1
      · refine ⟨1, one_pos, fun i hb hi ↦ ?_⟩
        by_contra hc
        have : i ∈ T1 := by simp [T1, hb, hi]; linarith
        simp [h1] at this
      · obtain ⟨i1, hi1, hmin⟩ := T1.exists_min_image μ h1
        have hi1' : ls < μ i1 := (Finset.mem_filter.1 hi1).2
        refine ⟨min 1 (μ i1 - ls), lt_min one_pos (by linarith), fun i hb hi ↦ ?_⟩
        by_cases hle : μ i ≤ ls + 1
        · have : i ∈ T1 := by simp [T1, hb, hi, hle]
          have := hmin i this
          have := min_le_right 1 (μ i1 - ls)
          linarith
        · have := min_le_left 1 (μ i1 - ls)
          linarith
    set e : ℕ ≃ ι := (Denumerable.eqv ι).symm
    set A : ℕ → ℂ := fun j ↦ if j = 0 then G ls else
      if ls < μ (e (j - 1)) then b (e (j - 1)) else 0
    set ν : ℕ → ℝ := fun j ↦ if j = 0 then ls else max (μ (e (j - 1))) (ls + δ)
    have hA0 : A 0 = G ls := by simp [A]
    have hν0 : ν 0 = ls := by simp [ν]
    have hAs : ∀ j, A (j + 1) = if ls < μ (e j) then b (e j) else 0 := fun j ↦ by simp [A]
    have hνs : ∀ j, ν (j + 1) = max (μ (e j)) (ls + δ) := fun j ↦ by simp [ν]
    have hbound : ∀ y : ℝ, ∀ j, ‖A (j + 1)‖ * Real.exp (-(2 * π * ν (j + 1) * y)) ≤
        ‖b (e j)‖ * Real.exp (-(2 * π * μ (e j) * y)) := by
      intro y j
      rw [hAs, hνs]
      split_ifs with h
      · by_cases hb : b (e j) = 0
        · simp [hb]
        · rw [max_eq_left (hgap _ hb h)]
      · simp only [norm_zero, zero_mul]; positivity
    have hsumA : ∀ y : ℝ, 0 < y → Summable fun j ↦ ‖A j‖ * Real.exp (-(2 * π * ν j * y)) := by
      intro y hy
      refine (summable_nat_add_iff 1).1 ?_
      refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (hbound y) ?_
      exact (e.summable_iff.2 (hsum y hy))
    refine ⟨A, ν, δ, hδ, by rw [hA0]; exact hGls, fun j hj ↦ ?_, hsumA, fun w hw ↦ ?_⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [hν0, hνs]; exact le_max_right _ _
    -- the identity
    set f : ι → ℂ := fun i ↦ b i * cexp (2 * π * I * μ i * w)
    have hfs : Summable f := hf w hw
    set Ts := (hfin ls).toFinset
    have hTs : ∀ i, b i ≠ 0 → μ i ≤ ls → i ∈ Ts := fun i hb hi ↦ by simp [Ts, hb, hi]
    set f1 : ι → ℂ := fun i ↦ if ls < μ i then f i else 0
    set f2 : ι → ℂ := fun i ↦ if ls < μ i then 0 else f i
    have hf12 : f = f1 + f2 := by
      funext i; simp only [f1, f2, Pi.add_apply]; split_ifs <;> simp
    have hf1s : Summable f1 := by
      refine Summable.of_norm_bounded hfs.norm fun i ↦ ?_
      simp only [f1]; split_ifs <;> simp
    have hf2 : ∑' i, f2 i = ∑ i ∈ Ts, f2 i := by
      refine tsum_eq_sum fun i hi ↦ ?_
      simp only [f2]
      split_ifs with h
      · rfl
      · by_contra hc
        have hb : b i ≠ 0 := fun hb ↦ hc (by simp [f, hb])
        exact hi (hTs i hb (not_lt.1 h))
    have hf2s : Summable f2 := by
      refine summable_of_ne_finset_zero (s := Ts) fun i hi ↦ ?_
      simp only [f2]
      split_ifs with h
      · rfl
      · by_contra hc
        have hb : b i ≠ 0 := fun hb ↦ hc (by simp [f, hb])
        exact hi (hTs i hb (not_lt.1 h))
    -- the finite part is the leading term
    have hlead : ∑ i ∈ Ts, f2 i = G ls * cexp (2 * π * I * ls * w) := by
      have hTsle : ∀ i ∈ Ts, μ i ≤ ls := fun i hi ↦ ((hfin ls).mem_toFinset.1 hi).2
      have e1 : ∑ i ∈ Ts, f2 i = ∑ i ∈ Ts, f i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [f2, not_lt.2 (hTsle i hi)]
      rw [e1, ← Finset.sum_fiberwise_of_maps_to (g := μ) (t := Ts.image μ)
        (fun i hi ↦ Finset.mem_image_of_mem μ hi)]
      have hfib : ∀ l ∈ Ts.image μ, ∑ i ∈ Ts with μ i = l, f i =
          G l * cexp (2 * π * I * l * w) := by
        intro l hl
        obtain ⟨i0, hi0, rfl⟩ := Finset.mem_image.1 hl
        have hGl : G (μ i0) = ∑ i ∈ Ts with μ i = μ i0, b i := by
          rw [Finset.sum_filter]
          exact expSeriesCoeff_eq_sum fun i hb hi ↦ hTs i hb (hi.trans (hTsle i0 hi0))
        rw [hGl, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [f, (Finset.mem_filter.1 hi).2]
      rw [Finset.sum_congr rfl hfib]
      have hls_im : ls ∈ Ts.image μ := by
        obtain ⟨i, hi, hb⟩ := exists_of_expSeriesCoeff_ne hGls
        exact Finset.mem_image.2 ⟨i, hTs i hb hi.le, hi⟩
      rw [Finset.sum_eq_single ls]
      · intro l hl hne
        have : l ≤ ls := by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hl; exact hTsle i hi
        rw [hGlt l (lt_of_le_of_ne this hne), zero_mul]
      · intro h; exact absurd hls_im h
    -- the remaining part, reindexed by `ℕ`
    have hrest : ∑' i, f1 i = ∑' j, A (j + 1) * cexp (2 * π * I * ν (j + 1) * w) := by
      rw [← e.tsum_eq]
      refine tsum_congr fun j ↦ ?_
      rw [hAs, hνs]
      simp only [f1, f]
      split_ifs with h
      · by_cases hb : b (e j) = 0
        · simp [hb]
        · rw [max_eq_left (hgap _ hb h)]
      · simp
    have hsA : Summable fun j ↦ A j * cexp (2 * π * I * ν j * w) := by
      refine Summable.of_norm ?_
      simp only [norm_mul, norm_cexp_two_pi_I_real_mul]
      exact hsumA _ hw
    change ∑' i, f i = _
    rw [hf12]
    simp only [Pi.add_apply]
    rw [hf1s.tsum_add hf2s, hf2, hlead, hrest, hsA.tsum_eq_zero_add, hA0, hν0]
    ring

end QSeries.Modular
