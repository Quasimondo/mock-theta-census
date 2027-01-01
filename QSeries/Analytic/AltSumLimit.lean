module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic

/-!
# Limits of alternating series through second differences

For an absolutely summable `g : ℕ → ℂ`, two Euler transformations give
`Σ_j (−1)^j g_j = g₀/2 + (g₀ − g₁)/4 + ¼·Σ_j (−1)^j Δ²g_j`, `Δ²g_j = g_{j+2} − 2g_{j+1} + g_j`
(`alt_tsum_eq`). Hence (`tendsto_alt_tsum`, Tannery's theorem): if `g_s(0), g_s(1) → L`, every
`Δ²g_s(j) → 0` and `|Δ²g_s(j)| ≤ M_j` with `Σ M_j < ∞`, then `Σ_j (−1)^j g_s(j) → L/2`. This is
the second-order Euler–Maclaurin step for a slowly varying alternating sum. The second
differences are bounded by the second derivative (`norm_second_diff_le`):
`|W(x + 2h) − 2W(x + h) + W(x)| ≤ h²·sup_{[x, x+2h]} |W″|`.
-/

@[expose] public section

open Filter Topology

namespace QSeries.Analytic

/-- `Σ_j (−1)^j g_j = g₀/2 + (g₀ − g₁)/4 + ¼·Σ_j (−1)^j Δ²g_j`. -/
theorem alt_tsum_eq (g : ℕ → ℂ) (hg : Summable fun j ↦ ‖g j‖) :
    ∑' j : ℕ, (-1) ^ j * g j = g 0 / 2 + (g 0 - g 1) / 4 +
      (∑' j : ℕ, (-1) ^ j * (g (j + 2) - 2 * g (j + 1) + g j)) / 4 := by
  have hs : ∀ k : ℕ, Summable fun j : ℕ ↦ (-1 : ℂ) ^ j * g (j + k) := fun k ↦
    Summable.of_norm_bounded ((summable_nat_add_iff k).2 hg) fun j ↦ by simp
  have h1 : ∑' j : ℕ, (-1 : ℂ) ^ j * g (j + 1) = g 0 - ∑' j : ℕ, (-1) ^ j * g j := by
    have := (hs 0).tsum_eq_zero_add
    simp only [add_zero, pow_zero, one_mul, pow_succ, mul_neg_one, neg_mul] at this
    rw [this, tsum_neg]; ring
  have h2 : ∑' j : ℕ, (-1 : ℂ) ^ j * g (j + 2) = g 1 - ∑' j : ℕ, (-1) ^ j * g (j + 1) := by
    have := (hs 1).tsum_eq_zero_add
    simp only [zero_add, pow_zero, one_mul, pow_succ, mul_neg_one, neg_mul] at this
    rw [this, tsum_neg]
    ring_nf
  have e : ∀ j : ℕ, (-1 : ℂ) ^ j * (g (j + 2) - 2 * g (j + 1) + g j) =
      (-1) ^ j * g (j + 2) - 2 * ((-1) ^ j * g (j + 1)) + (-1) ^ j * g (j + 0) := fun j ↦ by
    ring_nf
  simp_rw [e]
  rw [((hs 2).sub ((hs 1).mul_left 2)).tsum_add (hs 0), (hs 2).tsum_sub ((hs 1).mul_left 2),
    tsum_mul_left, h2, h1]
  simp only [add_zero]
  ring

/-- Tannery's theorem for the second differences: `Σ_j (−1)^j g_s(j) → L/2`. -/
theorem tendsto_alt_tsum {ι : Type*} {l : Filter ι} (g : ι → ℕ → ℂ) (L : ℂ) (M : ℕ → ℝ)
    (hsum : ∀ᶠ s in l, Summable fun j ↦ ‖g s j‖) (h0 : Tendsto (fun s ↦ g s 0) l (𝓝 L))
    (h1 : Tendsto (fun s ↦ g s 1) l (𝓝 L))
    (h2 : ∀ j, Tendsto (fun s ↦ g s (j + 2) - 2 * g s (j + 1) + g s j) l (𝓝 0))
    (hM : Summable M) (hb : ∀ᶠ s in l, ∀ j, ‖g s (j + 2) - 2 * g s (j + 1) + g s j‖ ≤ M j) :
    Tendsto (fun s ↦ ∑' j : ℕ, (-1) ^ j * g s j) l (𝓝 (L / 2)) := by
  have hT : Tendsto (fun s ↦ ∑' j : ℕ, (-1 : ℂ) ^ j * (g s (j + 2) - 2 * g s (j + 1) + g s j))
      l (𝓝 (∑' _j : ℕ, (0 : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence hM (fun j ↦ ?_) ?_
    · simpa using (h2 j).const_mul ((-1 : ℂ) ^ j)
    · filter_upwards [hb] with s hs j
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact hs j
  rw [tsum_zero] at hT
  have hlim := ((h0.div_const 2).add ((h0.sub h1).div_const 4)).add (hT.div_const 4)
  rw [show L / 2 + (L - L) / 4 + 0 / 4 = L / 2 by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [hsum] with s hs
  exact (alt_tsum_eq (g s) hs).symm

/-- `|W(x + 2h) − 2W(x + h) + W(x)| ≤ h²·C` if `|W″| ≤ C` on `[x, x + 2h]`. -/
theorem norm_second_diff_le {W W1 W2 : ℝ → ℂ} {x h C : ℝ} (hh : 0 ≤ h)
    (hW : ∀ y ∈ Set.Icc x (x + 2 * h), HasDerivAt W (W1 y) y)
    (hW1 : ∀ y ∈ Set.Icc x (x + 2 * h), HasDerivAt W1 (W2 y) y)
    (hC : ∀ y ∈ Set.Icc x (x + 2 * h), ‖W2 y‖ ≤ C) :
    ‖W (x + 2 * h) - 2 * W (x + h) + W x‖ ≤ h ^ 2 * C := by
  have h1 : ∀ y ∈ Set.Icc x (x + h), ‖W1 (y + h) - W1 y‖ ≤ C * h := by
    intro y hy
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := W1) (f' := W2) (C := C)
      (a := y) (b := y + h) (fun z hz ↦ (hW1 z ⟨by linarith [hy.1, hz.1], by
        linarith [hy.2, hz.2]⟩).hasDerivWithinAt) (fun z hz ↦ hC z ⟨by linarith [hy.1, hz.1],
        by linarith [hy.2, hz.2]⟩) (y + h) ⟨by linarith, le_rfl⟩
    simpa using this
  have hs : ∀ z ∈ Set.Icc x (x + h), HasDerivAt (fun y ↦ W (y + h)) (W1 (z + h)) z := by
    intro z hz
    exact HasDerivAt.comp_add_const z h (hW (z + h) ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun y ↦ W (y + h) - W y)
    (f' := fun y ↦ W1 (y + h) - W1 y) (C := C * h) (a := x) (b := x + h)
    (fun z hz ↦ ((hs z hz).sub (hW z ⟨hz.1, by linarith [hz.2]⟩)).hasDerivWithinAt)
    (fun z hz ↦ h1 z ⟨hz.1, hz.2.le⟩) (x + h) ⟨by linarith, le_rfl⟩
  have e : W (x + 2 * h) - 2 * W (x + h) + W x =
      (W (x + h + h) - W (x + h)) - (W (x + h) - W x) := by
    rw [show x + h + h = x + 2 * h by ring]; ring
  rw [e]
  calc _ ≤ C * h * (x + h - x) := this
    _ = h ^ 2 * C := by ring

end QSeries.Analytic
