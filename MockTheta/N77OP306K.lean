module

public import MockTheta.N77OP306L
import Mathlib.Tactic

/-!
# v275 Theorem 306 (iii): the full `SL₂(ℤ)` cocycle property

For words `ĝ₁, ĝ₂, ĝ₁₂` with `g₁g₂ = g₁₂`: the comparison identity holds at every point whose
`x` has a neighbourhood on which (for `c₀` nearby) all factors are given by their formulas. Near
a point of `ℍ⁺` this is Theorem 306 (ii); near a point with `Im x ≤ 0` the neighbourhood meets
`ℍ⁻` and Theorem 306 (i) applies.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N34 MockTheta.N37 MockTheta.N39 MockTheta.N54 QSeries.Analytic

lemma n77_oo_wmat_append (u v : List n77_oo_Gen) :
    n77_oo_wmat (u ++ v) = n77_oo_wmat v * n77_oo_wmat u := by
  induction u with
  | nil => simp [n77_oo_wmat]
  | cons g u ih => simp only [List.cons_append, n77_oo_wmat, ih, Matrix.mul_assoc]

lemma n77_oo_wLam_append (u v : List n77_oo_Gen) :
    ∀ p, n77_oo_wLam (u ++ v) p = n77_oo_wLam v (n77_oo_wact u p) * n77_oo_wLam u p := by
  induction u with
  | nil => intro p; simp [n77_oo_wLam, n77_oo_wact]
  | cons g u ih =>
    intro p
    simp only [List.cons_append, n77_oo_wLam, n77_oo_wact, ih, Matrix.mul_assoc]

/-- The comparison identity at a point with a neighbourhood of good points (any `Im x`). -/
theorem n77_oo_T306_loc {w₁ w₂ : List n77_oo_Gen} (hw : n77_oo_wmat w₁ = n77_oo_wmat w₂)
    {r₀ s₀ : ℤ} (hrel : ∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact w₁ p = n77_oo_lam 0 0 r₀ s₀ (n77_oo_wact w₂ p))
    {x c₀ : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hU : ∀ᶠ c in 𝓝 c₀, ∀ x' ∈ ball x ε, n77_oo_Tfine w₁ w₂ s₀ x' c) (a : ℂ) :
    n77_oo_wOm w₁ (x, a, c₀) = n77_oo_wOm w₂ (x, a, c₀) *
      n77_oo_MP 0 s₀ (n77_oo_wact w₂ (x, a, c₀)).1 (n77_oo_wact w₂ (x, a, c₀)).2.1
        (n77_oo_wact w₂ (x, a, c₀)).2.2 := by
  rcases lt_or_ge 0 x.im with hx | hx
  · obtain ⟨h1, h2, h3⟩ := n77_oo_Tfine_a (hU.self_of_nhds x (mem_ball_self hε)) a
    exact ((n77_oo_T306_ii hw).2 r₀ s₀ hrel x a c₀ hx h1 h2).1 h3
  · refine (n77_oo_T306_i hw).2 r₀ s₀ hrel (ball x ε) c₀ isOpen_ball
      (convex_ball x ε).isPreconnected ⟨x - (ε / 2 : ℝ) * I, ?_, ?_⟩ hU x (mem_ball_self hε) a
    · rw [mem_ball, dist_eq, sub_sub_cancel_left, norm_neg, norm_mul, norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith
    · simp only [sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
      linarith

/-- **v275 Theorem 306 (iii)** (full `SL₂(ℤ)` cocycle property). Let `ĝ₁, ĝ₂, ĝ₁₂` be words in
`S^{±1}, T^{±1}` with matrices `g₁, g₂, g₁g₂`. Then `ĝ₁(ĝ₂·P) = τ₁^{r₀}τ_x^{s₀}(ĝ₁₂·P)` for a
unique `(r₀, s₀) ∈ ℤ²`, and
`Ω_{ĝ₂}(P)·Ω_{ĝ₁}(ĝ₂·P) = Ω_{ĝ₁₂}(P)·𝐌_{0,s₀}(ĝ₁₂·P)` at every point of the domain (in `ℍ⁺`,
`ℍ⁻` and on real intervals alike); on `ℍ⁺`,
`Λ_{ĝ₁}(ĝ₂·P)·Λ_{ĝ₂}(P) = Π^{r₀}·Λ_{τ_x^{s₀}}(ĝ₁₂·P)·Λ_{ĝ₁₂}(P)`.

Scope: Lean coordinates `P = (x, a, c₀)`, words as lists of letters in the order in which they
act (so `ĝ₁ ∘ ĝ₂` is `ĝ₂ ++ ĝ₁`). The words are arbitrary (the canonical words of Lemma W2 and
Lemma P374 (i) are a special case; the exclusion `gᵢ ≠ −Tⁿ` is not needed). "Meromorphic on
`ℂ × ℂ × U`" is replaced, as in `n77_oo_T306_i`, by: `x` has a disc on which, for all `c` near
`c₀`, all `W` of both sides are given by their formulas and invertible and the denominators of
`𝐌_{0,s₀}` do not vanish (`n77_oo_Tfine`). The `Λ` identity is stated at points of `ℍ⁺` where
the formulas hold and `y(ĝ₁₂·P) ∉ q^ℤ`.
[formalises: v275 Theorem 306 (iii)] -/
theorem n77_oo_T306_iii {u₁ u₂ u₁₂ : List n77_oo_Gen}
    (hw : n77_oo_wmat u₁ * n77_oo_wmat u₂ = n77_oo_wmat u₁₂) :
    (∃! rs : ℤ × ℤ, ∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact u₁ (n77_oo_wact u₂ p) = n77_oo_lam 0 0 rs.1 rs.2 (n77_oo_wact u₁₂ p)) ∧
    ∀ r₀ s₀ : ℤ, (∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact u₁ (n77_oo_wact u₂ p) = n77_oo_lam 0 0 r₀ s₀ (n77_oo_wact u₁₂ p)) →
    (∀ (x c₀ : ℂ) (ε : ℝ), 0 < ε →
      (∀ᶠ c in 𝓝 c₀, ∀ x' ∈ ball x ε, n77_oo_Tfine (u₂ ++ u₁) u₁₂ s₀ x' c) → ∀ a : ℂ,
      n77_oo_wOm u₂ (x, a, c₀) * n77_oo_wOm u₁ (n77_oo_wact u₂ (x, a, c₀)) =
        n77_oo_wOm u₁₂ (x, a, c₀) *
          n77_oo_MP 0 s₀ (n77_oo_wact u₁₂ (x, a, c₀)).1 (n77_oo_wact u₁₂ (x, a, c₀)).2.1
            (n77_oo_wact u₁₂ (x, a, c₀)).2.2) ∧
    (∀ x a c : ℂ, 0 < x.im → n77_oo_wfine (u₂ ++ u₁) (x, a, c) → n77_oo_wfine u₁₂ (x, a, c) →
      n77_oo_goodP (n77_oo_wact u₁₂ (x, a, c)).1 (n77_oo_wact u₁₂ (x, a, c)).2.2 →
      n77_oo_wLam u₁ (n77_oo_wact u₂ (x, a, c)) * n77_oo_wLam u₂ (x, a, c) =
        n77_oo_Pi ^ r₀ * n77_oo_LtS s₀ (n77_oo_wact u₁₂ (x, a, c)) *
          n77_oo_wLam u₁₂ (x, a, c)) := by
  have hw' : n77_oo_wmat (u₂ ++ u₁) = n77_oo_wmat u₁₂ := by rw [n77_oo_wmat_append, hw]
  have hrw : ∀ p, n77_oo_wact (u₂ ++ u₁) p = n77_oo_wact u₁ (n77_oo_wact u₂ p) :=
    n77_oo_wact_append u₂ u₁
  refine ⟨by simpa only [hrw] using n77_oo_wrel hw', fun r₀ s₀ hrel ↦ ⟨?_, ?_⟩⟩
  · intro x c₀ ε hε hU a
    rw [← n77_oo_wOm_append]
    exact n77_oo_T306_loc hw' (fun p hp ↦ by rw [hrw]; exact hrel p hp) hε hU a
  · intro x a c hx h₁ h₂ hg
    rw [← n77_oo_wLam_append]
    exact ((n77_oo_T306_ii hw').2 r₀ s₀ (fun p hp ↦ by rw [hrw]; exact hrel p hp) x a c hx h₁
      h₂).2 hg

end MockTheta.N77
