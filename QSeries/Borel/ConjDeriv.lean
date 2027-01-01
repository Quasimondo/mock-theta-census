module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic

/-!
# Iterated derivatives of functions that commute with conjugation

If `f` is holomorphic on an open conjugation-invariant set `U` and `f(ū) = conj f(u)` on `U`, then
every iterated derivative has the same symmetry (`iteratedDeriv_conj_symm`); in particular the
Taylor coefficients of `f` at a real point of `U` are real (`iteratedDeriv_real_of_conj_symm`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace QSeries.Borel

/-- The symmetry `g(ū) = conj g(u)` passes to `g'` (`g` holomorphic on an open invariant set). -/
lemma deriv_conj_symm {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hUc : ∀ u ∈ U, conj u ∈ U)
    (hg : DifferentiableOn ℂ g U) (hc : ∀ u ∈ U, g (conj u) = conj (g u)) :
    ∀ u ∈ U, deriv g (conj u) = conj (deriv g u) := by
  intro u hu
  have hu' := hUc u hu
  have h1 : HasDerivAt g (deriv g (conj u)) (conj u) :=
    ((hg _ hu').differentiableAt (hU.mem_nhds hu')).hasDerivAt
  have h2 := h1.conj_conj
  rw [Complex.conj_conj] at h2
  have h3 : HasDerivAt g (deriv g u) u := ((hg _ hu).differentiableAt (hU.mem_nhds hu)).hasDerivAt
  have heq : (conj ∘ g ∘ conj) =ᶠ[𝓝 u] g := by
    filter_upwards [hU.mem_nhds hu] with v hv
    simp only [Function.comp_apply, hc v hv, Complex.conj_conj]
  have h4 := h2.congr_of_eventuallyEq heq.symm
  have h5 : conj (deriv g (conj u)) = deriv g u := h4.unique h3
  have := congrArg conj h5
  rwa [Complex.conj_conj] at this

/-- **`f^{(k)}(ū) = conj f^{(k)}(u)`** on an open invariant set where `f` is holomorphic and
`f(ū) = conj f(u)`. -/
theorem iteratedDeriv_conj_symm {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUc : ∀ u ∈ U, conj u ∈ U) (hf : DifferentiableOn ℂ f U)
    (hc : ∀ u ∈ U, f (conj u) = conj (f u)) (k : ℕ) :
    ∀ u ∈ U, iteratedDeriv k f (conj u) = conj (iteratedDeriv k f u) := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hd : DifferentiableOn ℂ (iteratedDeriv k f) U := by
      rw [iteratedDeriv_eq_iterate]
      exact ((hf.analyticOnNhd hU).iterated_deriv k).differentiableOn
    exact deriv_conj_symm hU hUc hd ih

/-- **Real Taylor coefficients**: at a real point `u ∈ U`, `f^{(k)}(u)` is real. -/
theorem iteratedDeriv_real_of_conj_symm {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUc : ∀ u ∈ U, conj u ∈ U) (hf : DifferentiableOn ℂ f U)
    (hc : ∀ u ∈ U, f (conj u) = conj (f u)) (k : ℕ) {u : ℂ} (hu : u ∈ U) (hr : conj u = u) :
    conj (iteratedDeriv k f u) = iteratedDeriv k f u := by
  have h := iteratedDeriv_conj_symm hU hUc hf hc k u hu
  rw [hr] at h
  exact h.symm

end QSeries.Borel
