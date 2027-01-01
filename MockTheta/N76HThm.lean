module

public import MockTheta.N76HCert
import Mathlib.Tactic

/-!
# v267 Theorem 299, v268 Theorem 300, v269 Theorem 301, v270 Theorem 302

Notation of v267: `b = √x`, `t = −2πix`, `W₀` the root of `W² + W = e^{−2πia}` with `Im W₀ > 0`
(`n46_W a`; for v270 the analytic branch `n76_h_W1 a`), `w₀ = log W₀`, and
`n67_u_M a W x = (2πb)^{−1}·(−i)·(2πt/V″(w₀))^{1/2}·e^{V(w₀)/t}`, `V″(w₀) = −(1 + 2W)/(1 + W)`.

The theorems are formalised in the second ("equivalently") form of v267 Theorem 299:
`|I((a − 1)/b) − n67_u_M a W₀ x| ≤ C·|x|·|n67_u_M a W₀ x|`, uniformly in `a` and `arg x`, for every
`δ ∈ (0, π/3)` in the line of integration of `I`. The first form `|G/T_grow − 1| ≤ C|x|` (with
the closed form of `T_grow`) is not derived. Each theorem takes the certificate lemma it uses as
a hypothesis (`n76_h_P362` etc., see `MockTheta.N76HCert`).

At real `x` (`arg x = 0`) Theorems 299–301 use v22 Theorem 13 uniformly on compact sets of `a`
(`n67_u_thm13a_unif`); Theorem 302 is proved for `0 < arg x ≤ 60°` only (it contains `a = 1`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N49 MockTheta.N51
  MockTheta.N53 MockTheta.N54 MockTheta.N62 MockTheta.N67 QSeries.Analytic

/-- `0 ≤ arg x ≤ 60°`, `x ≠ 0`: either `Im x > 0` or `x` is a positive real. -/
lemma n76_h_upper_or_real {x : ℂ} (hx0 : x ≠ 0) (h0 : 0 ≤ arg x) (h1 : arg x ≤ π / 3) :
    0 < x.im ∨ ∃ r : ℝ, 0 < r ∧ x = r := by
  have hpi := Real.pi_pos
  rcases (arg_nonneg_iff.1 h0).lt_or_eq with h | h
  · exact Or.inl h
  · right
    refine ⟨x.re, ?_, Complex.ext rfl (by simp [← h])⟩
    rcases lt_trichotomy x.re 0 with hr | hr | hr
    · have : arg x = π := arg_eq_pi_iff.2 ⟨hr, h.symm⟩
      linarith
    · exact absurd (Complex.ext hr h.symm) hx0
    · exact hr

/-- Adding real `x` to the theorems at `Im x > 0`, by v22 Theorem 13 (`n67_u_thm13a_unif`). -/
theorem n76_h_with_real {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1) (εm : ℝ → ℝ)
    (hK : ∃ x₁ K : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc a₁ a₂, ∀ x : ℂ, 0 < x.im → arg x ≤ εm a →
      ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        K * ‖x‖ * ‖n67_u_M a (n46_W a) x‖) (hεm : ∀ a, εm a ≤ π / 3) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc a₁ a₂, ∀ x : ℂ, x ≠ 0 → 0 ≤ arg x → arg x ≤ εm a →
      ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n46_W a) x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨x₁, K, hx₁, hK⟩ := hK
  obtain ⟨C, x₂, hx₂, h13⟩ := n67_u_thm13a_unif h0 h1
  refine ⟨max K C, min x₁ x₂, lt_min hx₁ hx₂, fun a ha x hx0 hx0' hxm hxx δ hδ hδ3 ↦ ?_⟩
  have hn := norm_nonneg (n67_u_M a (n46_W a) x)
  rcases n76_h_upper_or_real hx0 hx0' (hxm.trans (hεm a)) with hxi | ⟨r, hr, rfl⟩
  · refine (hK a ha x hxi hxm (hxx.trans (min_le_left _ _)) δ hδ hδ3).trans ?_
    gcongr; exact le_max_left _ _
  · have hW := n46_W_eq a
    have hWi := n46_W_im_pos (by linarith [ha.1]) (by linarith [ha.2] : a < 1)
    have hrn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
    have h := h13 a ha (n46_W a) (by rw [hW]; ring_nf) hWi δ hδ (by linarith) r hr
      (by rw [← hrn]; exact hxx.trans (min_le_right _ _))
    rw [hrn]
    refine le_trans (le_of_eq_of_le (by simp only [n67_u_M]) h) ?_
    simp only [n67_u_M] at hn ⊢
    gcongr; exact le_max_right _ _

/-- **Theorem 299** of v267, given Lemma P362. Uniformly for `0.30 ≤ a ≤ 0.95`,
`0 ≤ arg x ≤ 60°`, `0 < |x| ≤ x₁`: `I((a − 1)/b) = n67_u_M a W₀ x·(1 + O(|x|))`.

Scope: the second ("equivalently") form of the theorem (see the module docstring); Lemma P362
is the hypothesis `n76_h_P362`, in the form of `MockTheta.N76HCert` (with the additions listed
there).
[formalises: v267 Theorem 299 (second form, given Lemma P362)] -/
theorem n76_h_thm299 (hP : n76_h_P362) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.30 : ℝ) 0.95, ∀ x : ℂ, x ≠ 0 → 0 ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n46_W a) x‖ :=
  n76_h_with_real (by norm_num) (by norm_num) (fun _ ↦ π / 3)
    (n76_h_main (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 20) (fun _ ↦ π / 3)
      (fun _ ↦ le_rfl) n46_W (fun a ha ↦ n76_h_W_facts (by linarith [ha.1]) (by linarith [ha.2]))
      hP) (fun _ ↦ le_rfl)

lemma n76_h_eps1_le (a : ℝ) : n76_h_eps1 a ≤ π / 3 := by
  have hpi := Real.pi_pos
  unfold n76_h_eps1
  split_ifs <;> linarith

lemma n76_h_eps1_ge (a : ℝ) : π / 12 ≤ n76_h_eps1 a := by
  have hpi := Real.pi_pos
  unfold n76_h_eps1
  split_ifs <;> linarith

/-- **Theorem 300** of v268, given Lemma P363. Uniformly for `0.05 ≤ a ≤ 0.30`,
`0 ≤ arg x ≤ ε₁(a)` (the staircase `15°, 20°, 30°, 40°, 50°`, `n76_h_eps1`):
`I((a − 1)/b) = n67_u_M a W₀ x·(1 + O(|x|))`.

Scope: the form of `n76_h_thm299`; Lemma P363 is the hypothesis `n76_h_P363`.
[formalises: v268 Theorem 300 (second form, given Lemma P363)] -/
theorem n76_h_thm300 (hP : n76_h_P363) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.05 : ℝ) 0.30, ∀ x : ℂ, x ≠ 0 → 0 ≤ arg x →
      arg x ≤ n76_h_eps1 a → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n46_W a) x‖ :=
  n76_h_with_real (by norm_num) (by norm_num) n76_h_eps1
    (n76_h_main (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 50) n76_h_eps1
      n76_h_eps1_le n46_W
      (fun a ha ↦ n76_h_W_facts (by linarith [ha.1]) (by linarith [ha.2])) hP) n76_h_eps1_le

/-- **Theorem 301 (a)** of v269, given Lemma P364 (b). Uniformly for `0.05 ≤ a ≤ 0.30`,
`15° ≤ arg x ≤ 60°`: `I((a − 1)/b) = n67_u_M a W₀ x·(1 + O(|x|))`.

Scope: the form of `n76_h_thm299`; Lemma P364 (b) is the hypothesis `n76_h_P364b`. The sign is
not carried through the windows by continuity as in the text: the engine fixes the root at every
angle.
[formalises: v269 Theorem 301 (a in the second form, given Lemma P364)] -/
theorem n76_h_thm301a (hP : n76_h_P364b) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.05 : ℝ) 0.30, ∀ x : ℂ, x ≠ 0 → π / 12 ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n46_W a) x‖ := by
  have hpi := Real.pi_pos
  have hWf : ∀ a ∈ Icc (0.05 : ℝ) 0.30, _ := fun a ha ↦
    n76_h_W_facts (by linarith [ha.1] : (0 : ℝ) < a) (by linarith [ha.2] : a < 1)
  obtain ⟨x₁, K₁, hx₁, h1⟩ := n76_h_mainW (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 20) (by positivity) (by linarith : π / 12 < π / 6)
    (by linarith) n46_W hWf (fun a ha ↦ (hP a ha).1)
  obtain ⟨x₂, K₂, hx₂, h2⟩ := n76_h_mainW (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 20) (by positivity) (by linarith : π / 6 < π / 3)
    le_rfl n46_W hWf (fun a ha ↦ (hP a ha).2)
  refine ⟨max K₁ K₂, min x₁ x₂, lt_min hx₁ hx₂, fun a ha x hx0 hx1 hx2 hxx δ hδ hδ3 ↦ ?_⟩
  have hn := norm_nonneg (n67_u_M a (n46_W a) x)
  have hxi : 0 < x.im := by
    rcases n76_h_upper_or_real hx0 (by linarith) hx2 with h | ⟨r, hr, rfl⟩
    · exact h
    · rw [arg_ofReal_of_nonneg hr.le] at hx1; linarith
  rcases le_total (arg x) (π / 6) with h | h
  · refine (h1 a ha x hxi hx1 h (hxx.trans (min_le_left _ _)) δ hδ hδ3).trans ?_
    gcongr; exact le_max_left _ _
  · refine (h2 a ha x hxi h hx2 (hxx.trans (min_le_right _ _)) δ hδ hδ3).trans ?_
    gcongr; exact le_max_right _ _

/-- **Theorem 301 (b)** of v269, given Lemma P364 (c). Uniformly for `0.95 ≤ a ≤ 0.99`,
`0 ≤ arg x ≤ 60°`: `I((a − 1)/b) = n67_u_M a W₀ x·(1 + O(|x|))`.

Scope: the form of `n76_h_thm299`; Lemma P364 (c) is the hypothesis `n76_h_P364c`.
[formalises: v269 Theorem 301 (b in the second form, given Lemma P364)] -/
theorem n76_h_thm301b (hP : n76_h_P364c) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.95 : ℝ) 0.99, ∀ x : ℂ, x ≠ 0 → 0 ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n46_W a) x‖ :=
  n76_h_with_real (by norm_num) (by norm_num) (fun _ ↦ π / 3)
    (n76_h_main (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 20) (fun _ ↦ π / 3)
      (fun _ ↦ le_rfl) n46_W (fun a ha ↦ n76_h_W_facts (by linarith [ha.1]) (by linarith [ha.2]))
      hP) (fun _ ↦ le_rfl)

/-- **Theorem 301** of v269 (with Theorems 299, 300): uniformly for `0.05 ≤ a ≤ 0.99` and
`0 ≤ arg x ≤ 60°`, `I((a − 1)/b) = n67_u_M a W₀ x·(1 + O(|x|))`.

Scope: the form of `n76_h_thm299`; Lemmas P362, P363, P364 (b), (c) are hypotheses.
[formalises: v269 Theorem 301 (second form, given Lemmas P362, P363, P364)] -/
theorem n76_h_thm301 (h362 : n76_h_P362) (h363 : n76_h_P363) (h364b : n76_h_P364b)
    (h364c : n76_h_P364c) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.05 : ℝ) 0.99, ∀ x : ℂ, x ≠ 0 → 0 ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n46_W a) x‖ := by
  obtain ⟨C₁, x₁, hx₁, h1⟩ := n76_h_thm299 h362
  obtain ⟨C₂, x₂, hx₂, h2⟩ := n76_h_thm300 h363
  obtain ⟨C₃, x₃, hx₃, h3⟩ := n76_h_thm301a h364b
  obtain ⟨C₄, x₄, hx₄, h4⟩ := n76_h_thm301b h364c
  refine ⟨max (max C₁ C₂) (max C₃ C₄), min (min x₁ x₂) (min x₃ x₄),
    lt_min (lt_min hx₁ hx₂) (lt_min hx₃ hx₄), fun a ha x hx0 h0 hm hxx δ hδ hδ3 ↦ ?_⟩
  have hn := norm_nonneg (n67_u_M a (n46_W a) x)
  have hxn := norm_nonneg x
  have hx1 : ‖x‖ ≤ x₁ := hxx.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hx2 : ‖x‖ ≤ x₂ := hxx.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hx3 : ‖x‖ ≤ x₃ := hxx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hx4 : ‖x‖ ≤ x₄ := hxx.trans ((min_le_right _ _).trans (min_le_right _ _))
  have m1 : C₁ ≤ max (max C₁ C₂) (max C₃ C₄) := (le_max_left _ _).trans (le_max_left _ _)
  have m2 : C₂ ≤ max (max C₁ C₂) (max C₃ C₄) := (le_max_right _ _).trans (le_max_left _ _)
  have m3 : C₃ ≤ max (max C₁ C₂) (max C₃ C₄) := (le_max_left _ _).trans (le_max_right _ _)
  have m4 : C₄ ≤ max (max C₁ C₂) (max C₃ C₄) := (le_max_right _ _).trans (le_max_right _ _)
  rcases le_or_gt a 0.30 with ha3 | ha3
  · rcases le_or_gt (arg x) (π / 12) with hε | hε
    · refine (h2 a ⟨ha.1, ha3⟩ x hx0 h0 (hε.trans (n76_h_eps1_ge a)) hx2 δ hδ hδ3).trans ?_
      gcongr
    · refine (h3 a ⟨ha.1, ha3⟩ x hx0 hε.le hm hx3 δ hδ hδ3).trans ?_
      gcongr
  · rcases le_or_gt a 0.95 with ha9 | ha9
    · refine (h1 a ⟨ha3.le, ha9⟩ x hx0 h0 hm hx1 δ hδ hδ3).trans ?_
      gcongr
    · refine (h4 a ⟨ha9.le, ha.2⟩ x hx0 h0 hm hx4 δ hδ hδ3).trans ?_
      gcongr

end MockTheta.N76
