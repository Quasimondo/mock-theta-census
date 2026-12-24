module

public import MockTheta.N75B1P276
public import MockTheta.LemmaP280
public import MockTheta.LemmaP256
import Mathlib.Tactic

/-!
# v220 Corollary 86: `v₁` and `θ₄·𝒪` near `q = ±i`, `P` and `θ₄·𝒪` near `q = −1`

Given the identity (L1) of v192, `θ₄(q)·𝒪(q) = v₁(−q) − 2P(q)` for `|q| < 1` (as the hypothesis
`n75_b1_L1`), Lemma P276 of v220 and its sharp bound at `ζ = ±i` (`k = 2`, `ε = −1`) give
(a) `|v₁(−q) − θ₄(q)𝒪(q)| = 2|P(q)| ≤ C·t^{−C}·e^{0.0075/t}` for `q = ±i·e^{−τ}`, and
(b) `|2P(q) + θ₄(q)𝒪(q)| = |v₁(e^{−τ})| ≤ C·t^{−C}·e^{0.03/t}` for `q = −e^{−τ}`, `|σ| ≤ 30`.
-/

@[expose] public section

open Complex Set Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.V210 MockTheta.V189 MockTheta.N52 MockTheta.N69 MockTheta.N48 MockTheta.V215
  MockTheta.V221

/-- The identity (L1) of v192: `θ₄(q)·𝒪(q) = v₁(−q) − 2P(q)` for `|q| < 1`, with `θ₄` =
`V221.th4`, `𝒪` = `V215.oeF`, `v₁` = `n75_b1_v1`, `P` = `n75_b1_P`. -/
def n75_b1_L1 : Prop :=
  ∀ q : ℂ, ‖q‖ < 1 → th4 q * oeF q = n75_b1_v1 (-q) - 2 * n75_b1_P q

lemma n75_b1_norm_lt {ζ : ℂ} (hζ : ‖ζ‖ = 1) {t : ℝ} (ht : 0 < t) (σ : ℝ) :
    ‖ζ * cexp (-(t * (1 + σ * I)))‖ < 1 := by
  rw [n75_b1_norm_q ζ hζ]; exact Real.exp_lt_one_iff.2 (by linarith)

/-- `P` at `ζ = e^{iπh/2}`, `h` odd: the sharp bound with `ε = −1`, `0.03/4 = 0.0075`. -/
lemma n75_b1_P_k2 (h : ℤ) (hh : Odd h) :
    ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ 30 →
      ‖n75_b1_P (cexp (π * I * h / ((2 : ℕ) : ℂ)) * cexp (-(t * (1 + σ * I))))‖ ≤
        C * t ^ (-C) * Real.exp (0.0075 / t) := by
  have hc : IsCoprime h ((2 : ℕ) : ℤ) := by
    obtain ⟨a, rfl⟩ := hh; exact ⟨1, -a, by push_cast; ring⟩
  obtain ⟨hfin, hord, hε⟩ := n48_e_root_hk h 2 (by norm_num) hc
  have hne : (-1 : ℂ) ^ (h + ((2 : ℕ) : ℤ)) ≠ 1 := fun he ↦ by
    obtain ⟨m, hm⟩ := ((n48_e_sign_hk h 2 hc).1 he).2
    omega
  have hε' := hε.trans ((n75_b1_zpow_cases _).resolve_left hne)
  obtain ⟨C, hC⟩ := n75_b1_sharpP _ hfin 30 0.03 {σ | |σ| ≤ 30} (by norm_num)
    (fun σ hσ ↦ hσ) (fun Y σ hY _ ↦ by
      rw [hε', n75_b1_E_neg_one]; exact n69_f_Ep_le hY σ)
  refine ⟨C, fun t σ ht ht2 hσ ↦ ?_⟩
  have := hC t σ ht ht2 hσ
  rwa [hord, show (0.03 : ℝ) / (((2 : ℕ) : ℝ) ^ 2 * t) = 0.0075 / t by
    rw [div_eq_div_iff (by positivity) ht.ne']; push_cast; ring] at this

/-- **Corollary 86 (a)** of v220: given (L1), there is `C` such that for `q = ±i·e^{−τ}`,
`τ = t(1 + iσ)`, `0 < t ≤ ½`, `|σ| ≤ 30`: `|v₁(−q) − θ₄(q)𝒪(q)| = 2|P(q)| ≤ C·t^{−C}·e^{0.0075/t}`.

Scope: (L1) is the hypothesis `n75_b1_L1` (the repository does not prove it as an identity of
functions); `t₀ = ½`. The proof is that of the text (the sharp bound of Lemma P276 (b) at `k = 2`).
[formalises: v220 Corollary 86 (a, given L1)] -/
theorem n75_b1_C86a (hL1 : n75_b1_L1) : ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ 30 →
    ∀ ζ : ℂ, (ζ = I ∨ ζ = -I) →
      ‖n75_b1_v1 (-(ζ * cexp (-(t * (1 + σ * I))))) -
          th4 (ζ * cexp (-(t * (1 + σ * I)))) * oeF (ζ * cexp (-(t * (1 + σ * I))))‖ =
        2 * ‖n75_b1_P (ζ * cexp (-(t * (1 + σ * I))))‖ ∧
      2 * ‖n75_b1_P (ζ * cexp (-(t * (1 + σ * I))))‖ ≤ C * t ^ (-C) * Real.exp (0.0075 / t) := by
  obtain ⟨C₁, hC₁⟩ := n75_b1_P_k2 1 odd_one
  obtain ⟨C₂, hC₂⟩ := n75_b1_P_k2 (-1) (by decide)
  have e1 : cexp (π * I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ)) = I := by
    rw [show π * I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) = π / 2 * I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  have e2 : cexp (π * I * ((-1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ)) = -I := by
    rw [show π * I * ((-1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) = -(π / 2 * I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [e1] at hC₁
  rw [e2] at hC₂
  set D := max (2 * |C₁|) (2 * |C₂|)
  refine ⟨D, fun t σ ht ht2 hσ ζ hζ ↦ ⟨?_, ?_⟩⟩
  · have hn : ‖ζ‖ = 1 := by rcases hζ with rfl | rfl <;> simp
    have h := hL1 _ (n75_b1_norm_lt hn ht σ)
    rw [show n75_b1_v1 (-(ζ * cexp (-(t * (1 + σ * I))))) -
        th4 (ζ * cexp (-(t * (1 + σ * I)))) * oeF (ζ * cexp (-(t * (1 + σ * I)))) =
        2 * n75_b1_P (ζ * cexp (-(t * (1 + σ * I)))) by rw [h]; ring, norm_mul]
    norm_num
  · have key : ∀ C, 2 * |C| ≤ D → ‖n75_b1_P (ζ * cexp (-(t * (1 + σ * I))))‖ ≤
        C * t ^ (-C) * Real.exp (0.0075 / t) →
        2 * ‖n75_b1_P (ζ * cexp (-(t * (1 + σ * I))))‖ ≤ D * t ^ (-D) * Real.exp (0.0075 / t) := by
      intro C hC h
      have h1 := n75_b1_fin_mono ht (by linarith) le_rfl h
      have h2 : (2 * |C|) * t ^ (-|C|) ≤ D * t ^ (-D) :=
        n75_b1_rpow_le ht (by linarith) (by positivity) hC (by linarith [abs_nonneg C])
      calc 2 * ‖n75_b1_P (ζ * cexp (-(t * (1 + σ * I))))‖
          ≤ 2 * (|C| * t ^ (-|C|) * Real.exp (0.0075 / t)) := by linarith
        _ = (2 * |C|) * t ^ (-|C|) * Real.exp (0.0075 / t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    rcases hζ with rfl | rfl
    · exact key C₁ (le_max_left _ _) (hC₁ t σ ht ht2 hσ)
    · exact key C₂ (le_max_right _ _) (hC₂ t σ ht ht2 hσ)

/-- **Corollary 86 (b)** of v220: given (L1), there is `C` such that for `q = −e^{−τ}`,
`0 < t ≤ ½`, `|σ| ≤ 30`: `|2P(q) + θ₄(q)𝒪(q)| = |v₁(e^{−τ})| ≤ C·t^{−C}·e^{0.03/t}`.

Scope: (L1) is the hypothesis `n75_b1_L1`; `t₀ = ½`. The proof is that of the text (Lemma P276 (a)).
[formalises: v220 Corollary 86 (b, given L1)] -/
theorem n75_b1_C86b (hL1 : n75_b1_L1) : ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ 30 →
    ‖2 * n75_b1_P (-cexp (-(t * (1 + σ * I)))) +
        th4 (-cexp (-(t * (1 + σ * I)))) * oeF (-cexp (-(t * (1 + σ * I))))‖ =
      ‖n75_b1_v1 (cexp (-(t * (1 + σ * I))))‖ ∧
    ‖n75_b1_v1 (cexp (-(t * (1 + σ * I))))‖ ≤ C * t ^ (-C) * Real.exp (0.03 / t) := by
  obtain ⟨C, hC⟩ := n75_b1_P276a
  refine ⟨C, fun t σ ht ht2 hσ ↦ ⟨?_, hC t σ ht ht2 hσ⟩⟩
  have hq : ‖-cexp (-(t * (1 + σ * I)))‖ < 1 := by
    rw [show -cexp (-(t * (1 + σ * I))) = (-1) * cexp (-(t * (1 + σ * I))) by ring]
    exact n75_b1_norm_lt (by simp) ht σ
  have h := hL1 _ hq
  rw [neg_neg] at h
  rw [h]; congr 1; ring

/-- **Corollary 86** of v220, both parts, given (L1) (see `n75_b1_C86a`, `n75_b1_C86b`).

Scope: (L1) of v192 is the hypothesis `n75_b1_L1`; `t₀ = ½`; nothing else is left out.
[formalises: v220 Corollary 86 (given L1)] -/
theorem n75_b1_C86 (hL1 : n75_b1_L1) :
    (∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ 30 →
      ∀ ζ : ℂ, (ζ = I ∨ ζ = -I) →
        ‖n75_b1_v1 (-(ζ * cexp (-(t * (1 + σ * I))))) -
            th4 (ζ * cexp (-(t * (1 + σ * I)))) * oeF (ζ * cexp (-(t * (1 + σ * I))))‖ =
          2 * ‖n75_b1_P (ζ * cexp (-(t * (1 + σ * I))))‖ ∧
        2 * ‖n75_b1_P (ζ * cexp (-(t * (1 + σ * I))))‖ ≤
          C * t ^ (-C) * Real.exp (0.0075 / t)) ∧
    (∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ 30 →
      ‖2 * n75_b1_P (-cexp (-(t * (1 + σ * I)))) +
          th4 (-cexp (-(t * (1 + σ * I)))) * oeF (-cexp (-(t * (1 + σ * I))))‖ =
        ‖n75_b1_v1 (cexp (-(t * (1 + σ * I))))‖ ∧
      ‖n75_b1_v1 (cexp (-(t * (1 + σ * I))))‖ ≤ C * t ^ (-C) * Real.exp (0.03 / t)) :=
  ⟨n75_b1_C86a hL1, n75_b1_C86b hL1⟩

end MockTheta.N75
