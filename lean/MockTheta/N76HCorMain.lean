module

public import MockTheta.N76HCor
import Mathlib.Tactic

/-!
# Corollaries 134–137 (ii), given Theorems 299–302

See `MockTheta.N76HCor` for the notation (`T_g = n76_h_Tg`, `K` as in Corollary 132).
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N45
  MockTheta.N46 MockTheta.N51 MockTheta.N53 MockTheta.N54 MockTheta.N67

/-- `y < arctan(lo/γ)` from `y < (1 − y²/2)·8·lo` (`0 ≤ y ≤ 1`, `γ < 1/8`). -/
lemma n76_h_lt_arctan {y lo : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hlo : 0 < lo)
    (h : y < (1 - y ^ 2 / 2) * (8 * lo)) : y < Real.arctan (lo / n45_gamma) := by
  have hpi3 := Real.pi_gt_three
  have hg := n76_gamma_pos
  have hg8 := n76_gamma_lt
  have hc : 1 - y ^ 2 / 2 ≤ Real.cos y := Real.one_sub_sq_div_two_le_cos
  have hs : Real.sin y ≤ y := Real.sin_le hy0
  have hc0 : 0 < 1 - y ^ 2 / 2 := by nlinarith
  have hu : 8 * lo < lo / n45_gamma := by rw [lt_div_iff₀ hg]; nlinarith
  apply lt_of_not_ge
  intro hge
  rcases hge.lt_or_eq with hlt | heq
  · have := n76_arctan_lt (by linarith) hlt
    nlinarith
  · have h1 := Real.tan_arctan (lo / n45_gamma)
    rw [heq, Real.tan_eq_sin_div_cos, div_eq_iff (by linarith)] at h1
    nlinarith

/-- `60° < arctan(0.30/γ)`. -/
lemma n76_h_arctan_60 : π / 3 < Real.arctan (0.30 / n45_gamma) := by
  have hpi := Real.pi_pos
  have hg := n76_gamma_pos
  have hg8 := n76_gamma_lt
  rw [← Real.arctan_tan (x := π / 3) (by linarith) (by linarith), Real.tan_pi_div_three]
  apply Real.arctan_strictMono
  have h3 : √3 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [lt_div_iff₀ hg]
  nlinarith

lemma n76_h_arctan_mono {a b : ℝ} (h : a ≤ b) :
    Real.arctan (a / n45_gamma) ≤ Real.arctan (b / n45_gamma) :=
  Real.arctan_strictMono.monotone (div_le_div_of_nonneg_right h n76_gamma_pos.le)

/-- A box `[lo, hi] × [ε₀, εb]` below the line `ε = arctan(a/γ)`: Corollary 132 (2) with a
theorem `I((a−1)/b) = n67_u_M·(1 + O(|x|))` on the box inserted. -/
theorem n76_h_box {ε₀ lo hi εb : ℝ} (hε₀ : 0 < ε₀) (hlo : 0 < lo) (hhi : hi < 1)
    (hεb : εb ≤ π / 3) (harc : εb < Real.arctan (lo / n45_gamma))
    (hT : ∃ C₀ x₀ : ℝ, 0 < x₀ ∧ ∀ a ∈ Icc lo hi, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x → arg x ≤ εb →
      ‖x‖ ≤ x₀ → ‖n29_FI (π / 18) x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        C₀ * ‖x‖ * ‖n67_u_M a (n46_W a) x‖) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc lo hi, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x → arg x ≤ εb →
      ‖x‖ ≤ x₁ → ∃ η δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n76_h_Tg a (n46_W a) x * (1 + η) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) *
            (I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)) * (1 + δ₂) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₂‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖ := by
  obtain ⟨C₀, x₀, hx₀, hT⟩ := hT
  obtain ⟨C, x₁, hx₁, h⟩ := n76_h_cor_two (C₀ := C₀) hε₀
    (S := Icc lo hi ×ˢ Icc ε₀ εb) (isCompact_Icc.prod isCompact_Icc)
    (fun p hp ↦ ⟨by linarith [hp.1.1], by linarith [hp.1.2], hp.2.1, hp.2.2.trans hεb,
      hp.2.2.trans_lt (harc.trans_le (n76_h_arctan_mono hp.1.1))⟩) hx₀
    (fun a x hS hx0 hxx ↦ hT a hS.1 x hx0 hS.2.1 hS.2.2 hxx)
  exact ⟨C, x₁, hx₁, fun a ha x hx0 h0 h1 hxx ↦ h a x ⟨ha, h0, h1⟩ hx0 hxx⟩

/-- **Corollary 134** of v267, given Theorem 299 (here: given Lemma P362, through
`n76_h_thm299`) and v265 Corollary 132. For `0.30 ≤ a ≤ 0.95`, `ε₀ ≤ arg x ≤ 60°`, uniformly:
`F = T_g·(1 + O(|x|)) + p·T·K·(1 + δ₂) + 1/(1 − 2z) + O(|x|)`, `δ₂` exponentially small; and on
every compact set of `(a, arg x)` with also `arg x > arctan(a/γ) − 45°`:
`F = T_g·(1 + O(|x|)) + K·(1 + δ₃) + 1/(1 − 2z) + O(|x|)`.

Scope: `T_g` is the growing term with `I((a−1)/b)` replaced by the main term of Theorem 299 (the
closed form `T_grow` is not derived); `K` is not expanded to `T_ker·(1 + O(|x|))` (see the
module docstring of `MockTheta.N76HCor`); the second statement is uniform on compact sets.
[formalises: v267 Corollary 134 (T_g and K unexpanded, given Lemma P362)] -/
theorem n76_h_cor134 (hP : n76_h_P362) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.30 : ℝ) 0.95, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ → ∃ η δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n76_h_Tg a (n46_W a) x * (1 + η) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) *
            (I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)) * (1 + δ₂) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₂‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖) ∧
    ∀ S : Set (ℝ × ℝ), IsCompact S → (∀ p ∈ S, p.1 ∈ Icc (0.30 : ℝ) 0.95 ∧ ε₀ ≤ p.2 ∧
      p.2 ≤ π / 3 ∧ Real.arctan (p.1 / n45_gamma) < p.2 + π / 4) →
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a : ℝ, ∀ x : ℂ, (a, arg x) ∈ S → x ≠ 0 → ‖x‖ ≤ x₁ →
      ∃ η δ₃ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n76_h_Tg a (n46_W a) x * (1 + η) +
          I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x) * (1 + δ₃) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₃‖ ≤ 2 * Real.exp (-(2 * π * (1 - a) * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C₀, x₀, hx₀, h299⟩ := n76_h_thm299 hP
  refine ⟨n76_h_box hε₀ (by norm_num) (by norm_num) le_rfl n76_h_arctan_60
    ⟨C₀, x₀, hx₀, fun a ha x hx0 h0 h1 hxx ↦
      h299 a ha x hx0 (by linarith) h1 hxx (π / 18) (by positivity) (by linarith)⟩,
    fun S hS hSa ↦ ?_⟩
  exact n76_h_cor_one hε₀ hS (fun p hp ↦ by
      obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hSa p hp
      exact ⟨by linarith, by linarith, h3, h4, lt_min h5 (n76_arctan_lt85 (by linarith))⟩) hx₀
    (fun a x haS hx0 hxx ↦ by
      obtain ⟨ha, h3, h4, -⟩ := hSa _ haS
      exact h299 a ha x hx0 (by linarith) h4 hxx (π / 18) (by positivity) (by linarith))

lemma n76_h_eps1_lo {a : ℝ} :
    (0.10 ≤ a → π / 9 ≤ n76_h_eps1 a) ∧ (0.15 ≤ a → π / 6 ≤ n76_h_eps1 a) ∧
      (0.20 ≤ a → 2 * π / 9 ≤ n76_h_eps1 a) ∧ (0.25 ≤ a → 5 * π / 18 ≤ n76_h_eps1 a) := by
  have hpi := Real.pi_pos
  unfold n76_h_eps1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    split_ifs <;> first | linarith | (exfalso; linarith)

lemma n76_h_eps1_hi {a : ℝ} :
    (a < 0.10 → n76_h_eps1 a ≤ π / 12) ∧ (a < 0.15 → n76_h_eps1 a ≤ π / 9) ∧
      (a < 0.20 → n76_h_eps1 a ≤ π / 6) ∧ (a < 0.25 → n76_h_eps1 a ≤ 2 * π / 9) ∧
      n76_h_eps1 a ≤ 5 * π / 18 := by
  have hpi := Real.pi_pos
  unfold n76_h_eps1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, ?_⟩ <;>
    split_ifs <;> first | linarith | (exfalso; linarith)

/-- **Corollary 135** of v268, given Theorems 299 and 300 (here: given Lemmas P362 and P363) and
v265 Corollary 132. For `0.05 ≤ a ≤ 0.95` and `ε₀ ≤ arg x ≤ ε₁(a)` (`ε₁(a) = 60°` for
`a ≥ 0.30`), uniformly: `F = T_g·(1 + O(|x|)) + p·T·K·(1 + δ₂) + 1/(1 − 2z) + O(|x|)`.

Scope: as for `n76_h_cor134`.
[formalises: v268 Corollary 135 (T_g and K unexpanded, given Lemmas P362, P363)] -/
theorem n76_h_cor135 (h362 : n76_h_P362) (h363 : n76_h_P363) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.05 : ℝ) 0.95, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x →
      arg x ≤ (if a < 0.30 then n76_h_eps1 a else π / 3) → ‖x‖ ≤ x₁ →
      ∃ η δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n76_h_Tg a (n46_W a) x * (1 + η) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) *
            (I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)) * (1 + δ₂) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₂‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖ := by
  have hpi := Real.pi_pos
  have hp4 := Real.pi_lt_d2
  have hp3 := Real.pi_gt_three
  obtain ⟨C₀, x₀, hx₀, h300⟩ := n76_h_thm300 h363
  have hT : ∀ lo hi εb : ℝ, 0.05 ≤ lo → hi ≤ 0.30 → (∀ a, lo ≤ a → εb ≤ n76_h_eps1 a) →
      ∃ C₀ x₀ : ℝ, 0 < x₀ ∧ ∀ a ∈ Icc lo hi, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x → arg x ≤ εb →
        ‖x‖ ≤ x₀ → ‖n29_FI (π / 18) x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
          C₀ * ‖x‖ * ‖n67_u_M a (n46_W a) x‖ :=
    fun lo hi εb hlo hhi hε ↦ ⟨C₀, x₀, hx₀, fun a ha x hx0 h0 h1 hxx ↦
      h300 a ⟨by linarith [ha.1], by linarith [ha.2]⟩ x hx0 (by linarith)
        (h1.trans (hε a ha.1)) hxx (π / 18) (by positivity) (by linarith)⟩
  have e1 := n76_h_eps1_lo (a := 0)
  obtain ⟨C₁, y₁, hy₁, b₁⟩ := n76_h_box hε₀ (lo := 0.05) (hi := 0.10) (εb := π / 12)
    (by norm_num) (by norm_num) (by linarith)
    (n76_h_lt_arctan (by positivity) (by linarith) (by norm_num) (by nlinarith))
    (hT _ _ _ le_rfl (by norm_num) fun a _ ↦ n76_h_eps1_ge a)
  obtain ⟨C₂, y₂, hy₂, b₂⟩ := n76_h_box hε₀ (lo := 0.10) (hi := 0.15) (εb := π / 9)
    (by norm_num) (by norm_num) (by linarith)
    (n76_h_lt_arctan (by positivity) (by linarith) (by norm_num) (by nlinarith))
    (hT _ _ _ (by norm_num) (by norm_num) fun a ha ↦ n76_h_eps1_lo.1 ha)
  obtain ⟨C₃, y₃, hy₃, b₃⟩ := n76_h_box hε₀ (lo := 0.15) (hi := 0.20) (εb := π / 6)
    (by norm_num) (by norm_num) (by linarith)
    (n76_h_lt_arctan (by positivity) (by linarith) (by norm_num) (by nlinarith))
    (hT _ _ _ (by norm_num) (by norm_num) fun a ha ↦ n76_h_eps1_lo.2.1 ha)
  obtain ⟨C₄, y₄, hy₄, b₄⟩ := n76_h_box hε₀ (lo := 0.20) (hi := 0.25) (εb := 2 * π / 9)
    (by norm_num) (by norm_num) (by linarith)
    (n76_h_lt_arctan (by positivity) (by linarith) (by norm_num) (by nlinarith))
    (hT _ _ _ (by norm_num) (by norm_num) fun a ha ↦ n76_h_eps1_lo.2.2.1 ha)
  obtain ⟨C₅, y₅, hy₅, b₅⟩ := n76_h_box hε₀ (lo := 0.25) (hi := 0.30) (εb := 5 * π / 18)
    (by norm_num) (by norm_num) (by linarith)
    (n76_h_lt_arctan (by positivity) (by linarith) (by norm_num) (by nlinarith))
    (hT _ _ _ (by norm_num) le_rfl fun a ha ↦ n76_h_eps1_lo.2.2.2 ha)
  obtain ⟨C₆, y₆, hy₆, b₆⟩ := (n76_h_cor134 h362 hε₀).1
  set C := max (max (max C₁ C₂) (max C₃ C₄)) (max C₅ C₆)
  set y := min (min (min y₁ y₂) (min y₃ y₄)) (min y₅ y₆)
  have hC : C₁ ≤ C ∧ C₂ ≤ C ∧ C₃ ≤ C ∧ C₄ ≤ C ∧ C₅ ≤ C ∧ C₆ ≤ C := by
    simp only [C]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [le_max_iff, le_refl, true_or, or_true]
  have hy : y ≤ y₁ ∧ y ≤ y₂ ∧ y ≤ y₃ ∧ y ≤ y₄ ∧ y ≤ y₅ ∧ y ≤ y₆ := by
    simp only [y]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [min_le_iff, le_refl, true_or, or_true]
  refine ⟨C, y, lt_min (lt_min (lt_min hy₁ hy₂) (lt_min hy₃ hy₄)) (lt_min hy₅ hy₆),
    fun a ha x hx0 h0 h1 hxx ↦ ?_⟩
  have hfin : ∀ {Cᵢ : ℝ}, Cᵢ ≤ C → (∃ η δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n76_h_Tg a (n46_W a) x * (1 + η) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) *
            (I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)) * (1 + δ₂) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ Cᵢ * ‖x‖ ∧ ‖δ₂‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ Cᵢ * ‖x‖) → ∃ η δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n76_h_Tg a (n46_W a) x * (1 + η) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) *
            (I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)) * (1 + δ₂) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₂‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖ := by
    intro Cᵢ hCi ⟨η, δ₂, R, he, hη, hδ, hR⟩
    have := norm_nonneg x
    exact ⟨η, δ₂, R, he, hη.trans (by gcongr), hδ, hR.trans (by gcongr)⟩
  obtain ⟨ha1, ha2⟩ := ha
  have E := n76_h_eps1_hi (a := a)
  rcases lt_or_ge a 0.30 with h30 | h30
  · rw [if_pos h30] at h1
    rcases lt_or_ge a 0.10 with h | h10
    · exact hfin hC.1 (b₁ a ⟨ha1, h.le⟩ x hx0 h0 (h1.trans (E.1 h)) (hxx.trans hy.1))
    rcases lt_or_ge a 0.15 with h | h15
    · exact hfin hC.2.1 (b₂ a ⟨h10, h.le⟩ x hx0 h0 (h1.trans (E.2.1 h)) (hxx.trans hy.2.1))
    rcases lt_or_ge a 0.20 with h | h20
    · exact hfin hC.2.2.1
        (b₃ a ⟨h15, h.le⟩ x hx0 h0 (h1.trans (E.2.2.1 h)) (hxx.trans hy.2.2.1))
    rcases lt_or_ge a 0.25 with h | h25
    · exact hfin hC.2.2.2.1
        (b₄ a ⟨h20, h.le⟩ x hx0 h0 (h1.trans (E.2.2.2.1 h)) (hxx.trans hy.2.2.2.1))
    · exact hfin hC.2.2.2.2.1
        (b₅ a ⟨h25, h30.le⟩ x hx0 h0 (h1.trans E.2.2.2.2) (hxx.trans hy.2.2.2.2.1))
  · simp only [not_lt.2 h30, if_false] at h1
    exact hfin hC.2.2.2.2.2 (b₆ a ⟨h30, ha2⟩ x hx0 h0 h1 (hxx.trans hy.2.2.2.2.2))

end MockTheta.N76
