module

public import MockTheta.N76NT239c
import Mathlib.Tactic

/-!
# v229 Corollary 94: the dual factor law with an exponentially small error, given Lemma P297

Corollary 93 (a) of v228 is an exact identity with `𝔰_J = K₊` (`n76_C92a_exact`); with
`K₊ = 𝔰_J(τ, 𝔯_J)` (`n76_nl_Kp_eq`) Theorem 239 (b), (c) give (a), (b); (c) follows with the
bounds of `n76_lx_bounds` for the dual series on `|p| ≤ p₀` and `|K₋e^{−iV/(2τ)}| ≤ Ce^{−γ₀𝗄}`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.V189 MockTheta.N71

/-- `K₊ = 𝔰_J(τ, 𝔯_J)`. -/
lemma n76_nl_Kp_eq (J : ℕ) (τ : ℂ) : n76_Kp τ = n76_lx_s J τ (n76_nl_r J τ) := by
  have hq : ((√(2 / √3) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith [n76_nl_sq_ge])
  have hE0 : cexp (I * Vcl / (2 * τ)) ≠ 0 := Complex.exp_ne_zero _
  rw [n76_lx_s, n76_nl_r]
  field_simp
  ring

lemma n76_nl_re_pos {ρ φ : ℝ} (hρ : 0 < ρ) (hφ2 : φ < π / 2) (hφ1 : n76_nl_psi ≤ φ) :
    0 < ((ρ : ℂ) * cexp (φ * I)).re := by
  rw [re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  exact mul_pos hρ (Real.cos_pos_of_mem_Ioo ⟨by linarith [n76_nl_psi_pos, Real.pi_pos], hφ2⟩)

/-- The three bounds of Corollary 93 (b) from `K₊ = 𝔰_J(τ, ε)`, `|ε| ≤ X`, `|K₋e^{−iV/(2τ)}| ≤ Y`
on `|p| ≤ p₀`. -/
lemma n76_nl_three {τ : ℂ} (hτr : 0 < τ.re) {p₀ : ℝ} (hp₀ : p₀ < 1) (hp : ‖n76_p τ‖ ≤ p₀)
    (J : ℕ) (ε : ℂ) (hK : n76_Kp τ = n76_lx_s J τ ε) {X Y : ℝ} (hε : ‖ε‖ ≤ X)
    (hk : ‖n76_Km τ * cexp (-(I * Vcl) / (2 * τ))‖ ≤ Y) :
    ‖gc 1 (τ - π * I) * cexp (-(I * Vcl) / (2 * τ)) -
        (1 + I) / 2 * ((√(2 / √3) : ℝ) : ℂ) * (n76_e1 τ + I * n76_o1 τ) *
          ∑ j ∈ Finset.range J, V190.bP j * τ ^ j‖ ≤
      2 * (Real.exp (p₀ ^ 2 / (1 - p₀ ^ 2) ^ 2) / (1 - p₀)) * (√(2 / √3) * X + Y) ∧
    ‖gc I τ * cexp (-(I * Vcl) / (2 * τ)) -
        n76_e1 τ * ((√(2 / √3) : ℝ) : ℂ) * ∑ j ∈ Finset.range J, V190.bP j * τ ^ j‖ ≤
      2 * (Real.exp (p₀ ^ 2 / (1 - p₀ ^ 2) ^ 2) / (1 - p₀)) * (√(2 / √3) * X + Y) ∧
    ‖gc (-I) τ * cexp (-(I * Vcl) / (2 * τ)) -
        -n76_o1 τ * ((√(2 / √3) : ℝ) : ℂ) * ∑ j ∈ Finset.range J, V190.bP j * τ ^ j‖ ≤
      2 * (Real.exp (p₀ ^ 2 / (1 - p₀ ^ 2) ^ 2) / (1 - p₀)) * (√(2 / √3) * X + Y) := by
  obtain ⟨-, h1, h2, h3⟩ := n76_C92a_exact hτr
  rw [hK] at h1 h2 h3
  obtain ⟨be1, bo1, be2, bo2⟩ := n76_lx_bounds hτr hp₀ hp
  set B := Real.exp (p₀ ^ 2 / (1 - p₀ ^ 2) ^ 2) / (1 - p₀)
  have hB0 : 0 ≤ B := div_nonneg (Real.exp_pos _).le (by linarith)
  set c := √(2 / √3)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  set E := cexp (I * Vcl / (2 * τ))
  set E' := cexp (-(I * Vcl) / (2 * τ))
  have hEE : E * E' = 1 := n76_lw_EE τ
  set Sb := ∑ j ∈ Finset.range J, V190.bP j * τ ^ j
  have hsE : n76_lx_s J τ ε * E' = (c : ℂ) * Sb + (c : ℂ) * ε := by
    simp only [n76_lx_s]
    linear_combination ((c : ℂ) * (Sb + ε)) * hEE
  have hεn : ‖(c : ℂ) * ε‖ ≤ c * X := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_left hε hc0
  have hY : 0 ≤ Y := (norm_nonneg _).trans hk
  have hX : 0 ≤ X := (norm_nonneg _).trans hε
  have hI2 : ‖(1 + I) / 2‖ ≤ 1 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_one (by norm_num)]
    exact (norm_add_le _ _).trans (by simp; norm_num)
  have hI2' : ‖(1 - I) / 2‖ ≤ 1 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_one (by norm_num)]
    exact (norm_sub_le _ _).trans (by simp; norm_num)
  have hO : ‖n76_e1 τ + I * n76_o1 τ‖ ≤ 2 * B :=
    (norm_add_le _ _).trans (by rw [norm_mul, norm_I, one_mul]; linarith)
  have hA : ‖n76_e2 τ - I * n76_o2 τ‖ ≤ 2 * B :=
    (norm_sub_le _ _).trans (by rw [norm_mul, norm_I, one_mul]; linarith)
  have hcX : 0 ≤ c * X := mul_nonneg hc0 hX
  refine ⟨?_, ?_, ?_⟩
  · rw [h3, show ((1 + I) / 2 * (n76_e1 τ + I * n76_o1 τ) * n76_lx_s J τ ε +
        (1 - I) / 2 * (n76_e2 τ - I * n76_o2 τ) * n76_Km τ) * E' -
        (1 + I) / 2 * (c : ℂ) * (n76_e1 τ + I * n76_o1 τ) * Sb =
        (1 + I) / 2 * (n76_e1 τ + I * n76_o1 τ) * (n76_lx_s J τ ε * E' - (c : ℂ) * Sb) +
        (1 - I) / 2 * (n76_e2 τ - I * n76_o2 τ) * (n76_Km τ * E') by ring, hsE,
      add_sub_cancel_left]
    calc _ ≤ ‖(1 + I) / 2 * (n76_e1 τ + I * n76_o1 τ) * ((c : ℂ) * ε)‖ +
          ‖(1 - I) / 2 * (n76_e2 τ - I * n76_o2 τ) * (n76_Km τ * E')‖ := norm_add_le _ _
      _ ≤ 1 * (2 * B) * (c * X) + 1 * (2 * B) * Y := by
          have hB2 : (0 : ℝ) ≤ 1 * (2 * B) := by linarith
          rw [norm_mul ((1 + I) / 2 * _), norm_mul ((1 - I) / 2 * _)]
          refine add_le_add (mul_le_mul ?_ hεn (norm_nonneg _) hB2)
            (mul_le_mul ?_ hk (norm_nonneg _) hB2)
          · rw [norm_mul]; exact mul_le_mul hI2 hO (norm_nonneg _) zero_le_one
          · rw [norm_mul]; exact mul_le_mul hI2' hA (norm_nonneg _) zero_le_one
      _ = 2 * B * (c * X + Y) := by ring
  · rw [h1, show (n76_e1 τ * n76_lx_s J τ ε - n76_o2 τ * n76_Km τ) * E' -
        n76_e1 τ * (c : ℂ) * Sb = n76_e1 τ * (n76_lx_s J τ ε * E' - (c : ℂ) * Sb) -
          n76_o2 τ * (n76_Km τ * E') by ring, hsE, add_sub_cancel_left]
    calc _ ≤ ‖n76_e1 τ * ((c : ℂ) * ε)‖ + ‖n76_o2 τ * (n76_Km τ * E')‖ := norm_sub_le _ _
      _ ≤ B * (c * X) + B * Y := by
          rw [norm_mul (n76_e1 τ), norm_mul (n76_o2 τ)]
          exact add_le_add (mul_le_mul be1 hεn (norm_nonneg _) hB0)
            (mul_le_mul bo2 hk (norm_nonneg _) hB0)
      _ ≤ 2 * B * (c * X + Y) := by
          have : 0 ≤ B * (c * X + Y) := by positivity
          nlinarith
  · rw [h2, show (-n76_o1 τ * n76_lx_s J τ ε + n76_e2 τ * n76_Km τ) * E' -
        -n76_o1 τ * (c : ℂ) * Sb = -n76_o1 τ * (n76_lx_s J τ ε * E' - (c : ℂ) * Sb) +
          n76_e2 τ * (n76_Km τ * E') by ring, hsE, add_sub_cancel_left]
    calc _ ≤ ‖-n76_o1 τ * ((c : ℂ) * ε)‖ + ‖n76_e2 τ * (n76_Km τ * E')‖ := norm_add_le _ _
      _ ≤ B * (c * X) + B * Y := by
          rw [norm_mul (-n76_o1 τ), norm_mul (n76_e2 τ), norm_neg]
          exact add_le_add (mul_le_mul bo1 hεn (norm_nonneg _) hB0)
            (mul_le_mul be2 hk (norm_nonneg _) hB0)
      _ ≤ 2 * B * (c * X + Y) := by
          have : 0 ≤ B * (c * X + Y) := by positivity
          nlinarith

/-- **Corollary 94 (a)** of v229: for `τ ∈ 𝒰₀` and every `J ≥ 1` the formulas of Corollary 93 (a)
of v228 hold with `𝔰_J = (2/√3)^{1/2}e^{iV/(2τ)}(Σ_{j<J} β_jτ^j + 𝔯_J)`,
`|𝔯_J| ≤ C·J²·Γ(J + ½)·(|τ|/0.3621)^J`, `C` independent of `J`, `τ` and `p`.

Scope: `τ = ρe^{iφ}`, `0 < ρ ≤ 1/2`, `ψ₀ ≤ φ < π/2`; `𝔰_J = n76_lx_s J τ 𝔯_J`,
`𝒪(−q) = gc 1 (τ − πi)`, `𝒪(−p) = e₁ + i·o₁`, `A₃(p) = e₂ − i·o₂`. Lemma P297 is the
hypothesis `n76_nl_P297`.

[formalises: v229 Corollary 94 (a, given Lemma P297)] -/
theorem n76_C94a (hP : n76_nl_P297) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J : ℕ, 1 ≤ J → ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → n76_nl_psi ≤ φ →
      φ < π / 2 → ∃ ε : ℂ,
        ‖ε‖ ≤ C * J ^ 2 * Real.Gamma ((J : ℝ) + 1 / 2) * (ρ / 0.3621) ^ J ∧
        n76_Kp (ρ * cexp (φ * I)) = n76_lx_s J (ρ * cexp (φ * I)) ε ∧
        gc I (ρ * cexp (φ * I)) = n76_e1 (ρ * cexp (φ * I)) * n76_lx_s J (ρ * cexp (φ * I)) ε -
          n76_o2 (ρ * cexp (φ * I)) * n76_Km (ρ * cexp (φ * I)) ∧
        gc (-I) (ρ * cexp (φ * I)) =
          -n76_o1 (ρ * cexp (φ * I)) * n76_lx_s J (ρ * cexp (φ * I)) ε +
          n76_e2 (ρ * cexp (φ * I)) * n76_Km (ρ * cexp (φ * I)) ∧
        gc 1 (ρ * cexp (φ * I) - π * I) = (1 + I) / 2 *
            (n76_e1 (ρ * cexp (φ * I)) + I * n76_o1 (ρ * cexp (φ * I))) *
            n76_lx_s J (ρ * cexp (φ * I)) ε +
          (1 - I) / 2 * (n76_e2 (ρ * cexp (φ * I)) - I * n76_o2 (ρ * cexp (φ * I))) *
            n76_Km (ρ * cexp (φ * I)) := by
  obtain ⟨C, hC0, hC⟩ := n76_T239b hP
  refine ⟨C, hC0, fun J hJ ρ φ hρ hρ2 hφ1 hφ2 ↦ ?_⟩
  obtain ⟨h1, -, h3⟩ := hC ρ φ J hρ hρ2 hφ1 hφ2 hJ
  obtain ⟨-, e1, e2, e3⟩ := n76_C92a_exact (n76_nl_re_pos hρ hφ2 hφ1)
  have hs := n76_nl_Kp_eq J (ρ * cexp (φ * I))
  refine ⟨n76_nl_r J (ρ * cexp (φ * I)), h1.trans h3, hs, ?_, ?_, ?_⟩
  · rw [← hs]; exact e1
  · rw [← hs]; exact e2
  · rw [← hs]; exact e3

/-- **Corollary 94 (b)** of v229: for `τ ∈ 𝒰₀` with `|τ| ≤ 0.3` and `J₀ = ⌊0.9γ₀𝗄⌋`:
`G(i; q) = e₁(p)𝔰 − o₂(p)K₋`, `G(−i; q) = −o₁(p)𝔰 + e₂(p)K₋`,
`𝒪(−q) = ½(1 + i)𝒪(−p)𝔰 + ½(1 − i)A₃(p)K₋` with
`𝔰 = (2/√3)^{1/2}e^{iV/(2τ)}(Σ_{j<J₀} β_jτ^j + ε)`, `|ε| ≤ C·e^{−γ₀𝗄} ≤ C·e^{−0.3621/|τ|}`.

Scope: setting of `n76_C94a`, `J₀ = n76_nl_J0 ρ φ`. Lemma P297 is the hypothesis `n76_nl_P297`.

[formalises: v229 Corollary 94 (b, given Lemma P297)] -/
theorem n76_C94b (hP : n76_nl_P297) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 0.3 → n76_nl_psi ≤ φ → φ < π / 2 → ∃ ε : ℂ,
      ‖ε‖ ≤ C * Real.exp (-(0.39 * n76_nl_k ρ φ)) ∧
      C * Real.exp (-(0.39 * n76_nl_k ρ φ)) ≤ C * Real.exp (-(0.3621 / ρ)) ∧
      gc I (ρ * cexp (φ * I)) =
        n76_e1 (ρ * cexp (φ * I)) * n76_lx_s (n76_nl_J0 ρ φ) (ρ * cexp (φ * I)) ε -
        n76_o2 (ρ * cexp (φ * I)) * n76_Km (ρ * cexp (φ * I)) ∧
      gc (-I) (ρ * cexp (φ * I)) =
        -n76_o1 (ρ * cexp (φ * I)) * n76_lx_s (n76_nl_J0 ρ φ) (ρ * cexp (φ * I)) ε +
        n76_e2 (ρ * cexp (φ * I)) * n76_Km (ρ * cexp (φ * I)) ∧
      gc 1 (ρ * cexp (φ * I) - π * I) = (1 + I) / 2 *
          (n76_e1 (ρ * cexp (φ * I)) + I * n76_o1 (ρ * cexp (φ * I))) *
          n76_lx_s (n76_nl_J0 ρ φ) (ρ * cexp (φ * I)) ε +
        (1 - I) / 2 * (n76_e2 (ρ * cexp (φ * I)) - I * n76_o2 (ρ * cexp (φ * I))) *
          n76_Km (ρ * cexp (φ * I)) := by
  obtain ⟨C, hC0, hC⟩ := n76_T239c hP
  refine ⟨C, hC0, fun ρ φ hρ hρ3 hφ1 hφ2 ↦ ?_⟩
  obtain ⟨-, h1, -, h4⟩ := hC ρ φ hρ hρ3 hφ1 hφ2
  obtain ⟨-, e1, e2, e3⟩ := n76_C92a_exact (n76_nl_re_pos hρ hφ2 hφ1)
  have hs := n76_nl_Kp_eq (n76_nl_J0 ρ φ) (ρ * cexp (φ * I))
  refine ⟨n76_nl_r (n76_nl_J0 ρ φ) (ρ * cexp (φ * I)), h1, h4, ?_, ?_, ?_⟩
  · rw [← hs]; exact e1
  · rw [← hs]; exact e2
  · rw [← hs]; exact e3

/-- **Corollary 94 (c)** of v229 (horocycles): for `p₀ < 1` there is `C(p₀)` with: for `τ ∈ 𝒰₀`,
`|τ| ≤ 0.3`, `|p| ≤ p₀` and `J₀ = ⌊0.9γ₀𝗄⌋`:
`|𝒪(−e^{−τ})e^{−iV/(2τ)} − ½(1 + i)(2/√3)^{1/2}𝒪(−p)Σ_{j<J₀} β_jτ^j| ≤ C(p₀)e^{−0.3621/|τ|}`,
and the same for `G(i; q)` with `e₁(p)` and for `G(−i; q)` with `−o₁(p)`.

Scope: setting of `n76_C94b`; `p₀ > 0` is not needed. Lemma P297 is the hypothesis
`n76_nl_P297`.

[formalises: v229 Corollary 94 (c, given Lemma P297)] -/
theorem n76_C94c (hP : n76_nl_P297) {p₀ : ℝ} (hp₀ : p₀ < 1) :
    ∃ C : ℝ, ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 0.3 → n76_nl_psi ≤ φ → φ < π / 2 →
      ‖n76_p (ρ * cexp (φ * I))‖ ≤ p₀ →
      ‖gc 1 (ρ * cexp (φ * I) - π * I) * cexp (-(I * Vcl) / (2 * (ρ * cexp (φ * I)))) -
          (1 + I) / 2 * ((√(2 / √3) : ℝ) : ℂ) *
            (n76_e1 (ρ * cexp (φ * I)) + I * n76_o1 (ρ * cexp (φ * I))) *
            ∑ j ∈ Finset.range (n76_nl_J0 ρ φ), V190.bP j * (ρ * cexp (φ * I)) ^ j‖ ≤
        C * Real.exp (-(0.3621 / ρ)) ∧
      ‖gc I (ρ * cexp (φ * I)) * cexp (-(I * Vcl) / (2 * (ρ * cexp (φ * I)))) -
          n76_e1 (ρ * cexp (φ * I)) * ((√(2 / √3) : ℝ) : ℂ) *
            ∑ j ∈ Finset.range (n76_nl_J0 ρ φ), V190.bP j * (ρ * cexp (φ * I)) ^ j‖ ≤
        C * Real.exp (-(0.3621 / ρ)) ∧
      ‖gc (-I) (ρ * cexp (φ * I)) * cexp (-(I * Vcl) / (2 * (ρ * cexp (φ * I)))) -
          -n76_o1 (ρ * cexp (φ * I)) * ((√(2 / √3) : ℝ) : ℂ) *
            ∑ j ∈ Finset.range (n76_nl_J0 ρ φ), V190.bP j * (ρ * cexp (φ * I)) ^ j‖ ≤
        C * Real.exp (-(0.3621 / ρ)) := by
  obtain ⟨C, hC0, hC⟩ := n76_T239c hP
  obtain ⟨Cb, hCb0, hCb⟩ := n76_nl_Km_small
  set B := Real.exp (p₀ ^ 2 / (1 - p₀ ^ 2) ^ 2) / (1 - p₀)
  set c := √(2 / √3)
  refine ⟨2 * B * (c * C + Cb), fun ρ φ hρ hρ3 hφ1 hφ2 hp ↦ ?_⟩
  obtain ⟨-, h1, -, h4⟩ := hC ρ φ hρ hρ3 hφ1 hφ2
  set Ep := Real.exp (-(0.3621 / ρ))
  have hle : Real.exp (-(0.39 * n76_nl_k ρ φ)) ≤ Ep :=
    Real.exp_le_exp.2 (by linarith [n76_nl_gk_ge hρ hφ1 hφ2.le])
  have hk : ‖n76_Km (ρ * cexp (φ * I)) * cexp (-(I * Vcl) / (2 * (ρ * cexp (φ * I))))‖ ≤
      Cb * Ep := (hCb ρ φ hρ (by linarith) hφ1 hφ2).trans (mul_le_mul_of_nonneg_left hle hCb0)
  have h := n76_nl_three (n76_nl_re_pos hρ hφ2 hφ1) hp₀ hp (n76_nl_J0 ρ φ) _
    (n76_nl_Kp_eq _ _) (h1.trans h4) hk
  have e : 2 * B * (c * (C * Ep) + Cb * Ep) = 2 * B * (c * C + Cb) * Ep := by ring
  rw [e] at h
  exact h

/-- **Corollary 94** of v229, given Lemma P297: (a), (b) and (c).

Scope: setting of `n76_C94a`, `n76_C94b`, `n76_C94c`; Lemma P297 is the hypothesis `n76_nl_P297`.

[formalises: v229 Corollary 94 (given Lemma P297)] -/
theorem n76_C94 (hP : n76_nl_P297) :
    type_of% (n76_C94a hP) ∧ type_of% (n76_C94b hP) ∧
      (∀ p₀ : ℝ, ∀ hp₀ : p₀ < 1, type_of% (n76_C94c hP hp₀)) :=
  ⟨n76_C94a hP, n76_C94b hP, fun _ hp₀ ↦ n76_C94c hP hp₀⟩

end MockTheta.N76
