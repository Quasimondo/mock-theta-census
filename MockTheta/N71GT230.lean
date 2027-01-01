module

public import MockTheta.N71DC81
public import MockTheta.N71AP267
public import MockTheta.N71A2P267
import Mathlib.Tactic

/-!
# v217 Theorem 230 and Corollary 81 without hypotheses

The three hypotheses `n71_d_HypP267b1`, `n71_d_HypP267b2`, `n71_d_HypP267c2` of
`N71DT230cd.lean` (Lemma P267 (b), (c) of v217 at `Λ = √224`) are discharged by
`n71_a_P267b1_224` (`t₀ = 1/75`), `n71_a2_P267b2_224` and `n71_a2_P267c2_224` (`t₀ = 1/2`, power
`t^{−2}`, which is the real power `t^{(2:ℝ)}`).
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N71

open V189

lemma n71_g_HypP267b1 : n71_d_HypP267b1 := fun J _ ↦ by
  obtain ⟨C, hC⟩ := n71_a_P267b1_224 J
  exact ⟨1 / 75, by norm_num, C, hC⟩

lemma n71_g_HypP267b2 : n71_d_HypP267b2 := by
  obtain ⟨C, hC⟩ := n71_a2_P267b2_224
  refine ⟨1 / 2, by norm_num, C, 2, fun t σ ht ht2 h1 h2 ↦ ?_⟩
  rw [show t ^ (2 : ℝ) = t ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast t 2]
  exact hC t σ ht ht2 h1 h2

lemma n71_g_HypP267c2 : n71_d_HypP267c2 := by
  obtain ⟨C, hC⟩ := n71_a2_P267c2_224
  refine ⟨1 / 2, by norm_num, C, 2, fun t σ ht ht2 h1 ↦ ?_⟩
  rw [show t ^ (2 : ℝ) = t ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast t 2]
  exact hC t σ ht ht2 h1

/-- **Theorem 230 (c)** of v217 (`𝒪` near `q = −1`): the statement of `n71_d_T230c` with its two
hypotheses discharged.

Scope: as `n71_d_T230c`, with Lemma P267 (b) of v217 supplied by `n71_a_P267b1_224` and
`n71_a2_P267b2_224`.
[formalises: v217 Theorem 230 (c)] -/
theorem n71_g_T230c : type_of% (n71_d_T230c n71_g_HypP267b1 n71_g_HypP267b2) :=
  n71_d_T230c n71_g_HypP267b1 n71_g_HypP267b2

/-- **Theorem 230 (d)** of v217 (`𝒪` near `q = 1`): the statement of `n71_d_T230d` with its
hypothesis discharged.

Scope: as `n71_d_T230d`, with Lemma P267 (c) of v217 supplied by `n71_a2_P267c2_224`.
[formalises: v217 Theorem 230 (d)] -/
theorem n71_g_T230d : type_of% (n71_d_T230d n71_g_HypP267c2) :=
  n71_d_T230d n71_g_HypP267c2

/-- **Theorem 230** of v217, all four parts: (a) `n71_d_T230a`, (b) `n71_d_T230b`, (c)
`n71_g_T230c`, (d) `n71_g_T230d`.

Scope: the conjunction of the four parts with their scopes (`Λ = √224`, `λ = √15`).
[formalises: v217 Theorem 230] -/
theorem n71_g_T230 :
    type_of% n71_d_T230a ∧ type_of% n71_d_T230b ∧ type_of% n71_g_T230c ∧
      type_of% n71_g_T230d :=
  ⟨n71_d_T230a, n71_d_T230b, n71_g_T230c, n71_g_T230d⟩

/-- **Corollary 81** of v217: there are `t₀`, `C` such that for `0 < t ≤ t₀` and `q = e^{−t+iθ}`
with `θ` at the distance at least `Λt` from `π` and at least `λt` from `±π/2` (modulo `2π`):
`|θ₄(q)·𝒪(q)| ≤ exp(π²/(180t) + C·t^{−1/2}·log(1/t))`.

Scope: `Λ = √224`, `λ = √15`; `θ₄(q) = N14.n14_phi (−q)`, `𝒪(q) = g₁(t − iθ)` as in
`N60.n60d_F`; the distances are hypotheses for all integers `k`; `t^{−1/2}` is `(√t)⁻¹`; the proof
is `n71_d_C81` with Lemma P267 (c) supplied by `n71_a2_P267c2_224`.
[formalises: v217 Corollary 81] -/
theorem n71_g_C81 :
    ∃ t₀ > 0, ∃ C : ℝ, ∀ t θ : ℝ, 0 < t → t ≤ t₀ →
      (∀ k : ℤ, √224 * t ≤ |θ - π - 2 * π * k|) → (∀ k : ℤ, √15 * t ≤ |θ - π / 2 - π * k|) →
      ‖N14.n14_phi (-cexp (-((t : ℂ) - θ * I))) * gc 1 ((t : ℂ) - θ * I)‖ ≤
        Real.exp (π ^ 2 / (180 * t) + C * (√t)⁻¹ * Real.log (1 / t)) :=
  n71_d_C81 n71_g_HypP267c2

end MockTheta.N71
