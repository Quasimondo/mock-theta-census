module

public import MockTheta.IrrV243Thm262
public import MockTheta.IrrV243Thm262Chi
public import MockTheta.IrrV243Thm261
import Mathlib.Tactic

/-!
# v243 Theorem 262 and Corollary 105: the seven third-order mock theta functions at `q = ±1/b`

Theorem 262 collects `f`, `ω` (`IrrV243Thm262.lean`) and `χ`, `ρ` (`IrrV243Thm262Chi.lean`).
Corollary 105 adds `φ`, `ψ`, `ν` (v240 Theorem 255, for every `|b| ≥ 2` in
`theorem261c`): all seven of Ramanujan's third-order mock theta functions at `1/b`, for every
integer `b` with `|b| ≥ 2`, are irrational, with `μ ≤ 3` for `f, φ, ψ, ν, ω` and
`μ ≤ 168/53` for `χ, ρ`.
-/

@[expose] public section

namespace MockTheta.V243

open MockTheta.V239

/-- **v243 Theorem 262**: for every integer `b` with `|b| ≥ 2`, `f(1/b)`, `ω(1/b)` are irrational
with `μ ≤ 3`, and `χ(1/b)`, `ρ(1/b)` are irrational with `μ ≤ 168/53`.
[formalises: v243 Theorem 262] -/
theorem theorem262 {b : ℤ} (hb : 2 ≤ |b|) :
    (Irrational (mtf (b : ℝ)⁻¹) ∧ IrrExpLe (mtf (b : ℝ)⁻¹) 3) ∧
    (Irrational (mtω (b : ℝ)⁻¹) ∧ IrrExpLe (mtω (b : ℝ)⁻¹) 3) ∧
    (Irrational (mtχ (b : ℝ)⁻¹) ∧ IrrExpLe (mtχ (b : ℝ)⁻¹) (168 / 53)) ∧
    (Irrational (mtρ (b : ℝ)⁻¹) ∧ IrrExpLe (mtρ (b : ℝ)⁻¹) (168 / 53)) :=
  ⟨(theorem262_f_ω hb).1, (theorem262_f_ω hb).2, (theorem262_χ_ρ hb).1, (theorem262_χ_ρ hb).2⟩

/-- **v243 Corollary 105**: all seven third-order mock theta functions `f, φ, ψ, ν, ω, χ, ρ` at
`q = 1/b`, for every integer `b` with `|b| ≥ 2`, are irrational, with irrationality exponent at
most `3` for `f, φ, ψ, ν, ω` and at most `168/53` for `χ, ρ`.
[formalises: v243 Corollary 105] -/
theorem corollary105 {b : ℤ} (hb : 2 ≤ |b|) :
    (Irrational (mtf (b : ℝ)⁻¹) ∧ IrrExpLe (mtf (b : ℝ)⁻¹) 3) ∧
    (Irrational (phi3 (b : ℝ)⁻¹) ∧ IrrExpLe (phi3 (b : ℝ)⁻¹) 3) ∧
    (Irrational (psi3 (b : ℝ)⁻¹) ∧ IrrExpLe (psi3 (b : ℝ)⁻¹) 3) ∧
    (Irrational (nu3 (b : ℝ)⁻¹) ∧ IrrExpLe (nu3 (b : ℝ)⁻¹) 3) ∧
    (Irrational (mtω (b : ℝ)⁻¹) ∧ IrrExpLe (mtω (b : ℝ)⁻¹) 3) ∧
    (Irrational (mtχ (b : ℝ)⁻¹) ∧ IrrExpLe (mtχ (b : ℝ)⁻¹) (168 / 53)) ∧
    (Irrational (mtρ (b : ℝ)⁻¹) ∧ IrrExpLe (mtρ (b : ℝ)⁻¹) (168 / 53)) := by
  obtain ⟨hf, hω, hχ, hρ⟩ := theorem262 hb
  obtain ⟨hψ, hφ, hν⟩ := theorem261c.1 b hb
  exact ⟨hf, hφ, hψ, hν, hω, hχ, hρ⟩

end MockTheta.V243
