module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-!
# Taylor's theorem with a local remainder bound

For `f : ℝ → E` of class `Cⁿ` and `r > 0` there is `C` with
`‖f(s) − Σ_{k<n} (sᵏ/k!)·f⁽ᵏ⁾(0)‖ ≤ C|s|ⁿ` for `|s| ≤ r` (`contDiff_taylor_local`), from
`taylor_mean_remainder_bound` on `[0, r]` and, for `s < 0`, on `x ↦ f(−x)`.
-/

@[expose] public section

namespace QSeries.Analytic

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma taylor_local_one_side {f : ℝ → E} {m : ℕ} (hf : ContDiff ℝ (m + 1) f) {r C : ℝ}
    (hr : 0 < r) (hC : ∀ y ∈ Icc 0 r, ‖iteratedDeriv (m + 1) f y‖ ≤ C) {s : ℝ}
    (hs : s ∈ Icc 0 r) :
    ‖f s - ∑ k ∈ Finset.range (m + 1), ((k.factorial : ℝ)⁻¹ * s ^ k) • iteratedDeriv k f 0‖ ≤
      C * s ^ (m + 1) / m.factorial := by
  have hU := uniqueDiffOn_Icc hr
  have h0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr.le⟩
  have h := taylor_mean_remainder_bound (n := m) hf.contDiffOn hs (C := C) fun y hy ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv hU (hf.contDiffAt) hy]; exact hC y hy
  rw [taylor_within_apply, sub_zero] at h
  convert h using 4 with k hk
  rw [iteratedDerivWithin_eq_iteratedDeriv hU _ h0]
  exact (hf.of_le (by exact_mod_cast (Finset.mem_range.1 hk).le)).contDiffAt

/-- **Local Taylor bound**: `‖f(s) − Σ_{k<n} (sᵏ/k!)·f⁽ᵏ⁾(0)‖ ≤ C|s|ⁿ` for `|s| ≤ r`. -/
theorem contDiff_taylor_local {f : ℝ → E} {n : ℕ} (hf : ContDiff ℝ n f) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |s| ≤ r →
      ‖f s - ∑ k ∈ Finset.range n, ((k.factorial : ℝ)⁻¹ * s ^ k) • iteratedDeriv k f 0‖ ≤
        C * |s| ^ n := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    (hf.continuous_iteratedDeriv n le_rfl).continuousOn
  cases n with
  | zero =>
    refine ⟨max B 0, le_max_right _ _, fun s hs ↦ ?_⟩
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one]
    have := hB s ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
    simp only [iteratedDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  | succ m =>
    have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    refine ⟨max B 0 / m.factorial, by positivity, fun s hs ↦ ?_⟩
    rcases le_or_gt 0 s with h0 | h0
    · have h := taylor_local_one_side hf hr (C := max B 0) (fun y hy ↦
        (hB y ⟨by linarith [hy.1], hy.2⟩).trans (le_max_left _ _)) ⟨h0, (le_abs_self s).trans hs⟩
      rw [abs_of_nonneg h0]
      exact h.trans (le_of_eq (by ring))
    · set g : ℝ → E := fun x ↦ f (-x)
      have hg : ContDiff ℝ (m + 1 : ℕ) g := hf.comp contDiff_neg
      have hgd : ∀ k y, iteratedDeriv k g y = (-1 : ℝ) ^ k • iteratedDeriv k f (-y) :=
        fun k y ↦ iteratedDeriv_comp_neg k f y
      have h := taylor_local_one_side (f := g) hg hr (C := max B 0) (fun y hy ↦ by
        rw [hgd, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact (hB (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩).trans (le_max_left _ _))
        (s := -s) ⟨by linarith, by linarith [neg_abs_le s]⟩
      have e : ∑ k ∈ Finset.range (m + 1), ((k.factorial : ℝ)⁻¹ * (-s) ^ k) •
          iteratedDeriv k g 0 = ∑ k ∈ Finset.range (m + 1),
            ((k.factorial : ℝ)⁻¹ * s ^ k) • iteratedDeriv k f 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hgd, neg_zero, smul_smul]
        congr 1
        rw [neg_pow s k]
        ring_nf
        rw [mul_comm k 2, pow_mul]; norm_num
      rw [e] at h
      simp only [g, neg_neg] at h
      rw [abs_of_neg h0]
      refine h.trans (le_of_eq ?_)
      rw [neg_pow s (m + 1)]
      ring_nf

end QSeries.Analytic
