module

public import MockTheta.N77PV274D
import Mathlib.Tactic

/-!
# v274 §1: completed forms of depth `d`, canonical holomorphic parts, Theorem 305 (a)

* `n77_pp_dbar f τ = (Df(τ)·1 + i·Df(τ)·i)/2` (with `Df` the real derivative): `∂f/∂τ̄`.
* `n77_pp_Comp d F`: `F` is a component of a completed mock modular form of depth `≤ d` (§1):
  depth `0`: holomorphic on `ℍ` with linear exponential growth at every cusp (condition (2));
  depth `d + 1`: real differentiable on `ℍ`, condition (2), and condition (3)
  `∂F/∂τ̄ = Σ_j y^{−ℓ_j} \overline{g_j} H_j` with `g_j` components (in an eigenbasis of `ρ(T^h)`)
  of holomorphic modular forms (`n77_pp_HolMF`) and `H_j` of depth `≤ d`.
* `n77_pp_Can d f`: `f` is a canonical holomorphic part of depth `≤ d` (§1, with the
  decomposition of Lemma P371 (i)): `F = f + Σ_ν h_ν K_ν(τ; y)` with `F` of depth `≤ d`, `f`
  holomorphic, `h_ν` canonical holomorphic parts of depth `≤ d − 1`, `K_ν` kernels.
* `n77_pp_theorem305a` (tagged).
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.N67

/-- The Wirtinger derivative `∂f/∂τ̄ = (D f(τ)·1 + i·D f(τ)·i)/2`. -/
def n77_pp_dbar (f : ℂ → ℂ) (τ : ℂ) : ℂ := (fderiv ℝ f τ 1 + I * fderiv ℝ f τ I) / 2

/-- Components of completed mock modular forms of depth `≤ d` (§1). -/
inductive n77_pp_Comp : ℕ → (ℂ → ℂ) → Prop
  | zero {F : ℂ → ℂ} {k : ℝ} : DifferentiableOn ℂ F {τ | 0 < τ.im} → n77_nn_cuspGrowth k F →
      n77_pp_Comp 0 F
  | lift {d : ℕ} {F : ℂ → ℂ} : n77_pp_Comp d F → n77_pp_Comp (d + 1) F
  | step {d N : ℕ} {F : ℂ → ℂ} {k : ℝ} (ℓ r : Fin N → ℝ) (g H : Fin N → ℂ → ℂ) :
      (∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℝ F τ) → n77_nn_cuspGrowth k F →
      (∀ j, n77_pp_HolMF (g j) (r j)) → (∀ j, n77_pp_Comp d (H j)) →
      (∀ τ : ℂ, 0 < τ.im →
        n77_pp_dbar F τ = ∑ j, ((τ.im ^ (-ℓ j) : ℝ) : ℂ) * conj (g j τ) * H j τ) →
      n77_pp_Comp (d + 1) F

/-- Canonical holomorphic parts of depth `≤ d` (§1 with Lemma P371 (i)). -/
inductive n77_pp_Can : ℕ → (ℂ → ℂ) → Prop
  | zero {F : ℂ → ℂ} : n77_pp_Comp 0 F → n77_pp_Can 0 F
  | lift {d : ℕ} {f : ℂ → ℂ} : n77_pp_Can d f → n77_pp_Can (d + 1) f
  | step {d M : ℕ} {F f : ℂ → ℂ} (h : Fin M → ℂ → ℂ) (K : Fin M → ℂ → ℝ → ℂ) :
      n77_pp_Comp (d + 1) F → DifferentiableOn ℂ f {τ | 0 < τ.im} →
      (∀ i, n77_pp_Can d (h i)) → (∀ i, K i ∈ n77_pp_Ker) →
      (∀ τ : ℂ, 0 < τ.im → F τ = f τ + ∑ i, h i τ * K i τ τ.im) → n77_pp_Can (d + 1) f

lemma n77_pp_comp_props {d : ℕ} {F : ℂ → ℂ} (hF : n77_pp_Comp d F) :
    ContinuousOn F {τ | 0 < τ.im} ∧ ∃ k, n77_nn_cuspGrowth k F := by
  induction hF with
  | zero hd hg => exact ⟨hd.continuousOn, _, hg⟩
  | lift _ ih => exact ih
  | step ℓ r g H hd hg _ _ _ _ =>
    exact ⟨fun τ hτ ↦ (hd τ hτ).continuousAt.continuousWithinAt, _, hg⟩

lemma n77_pp_can_mockD {d : ℕ} {f : ℂ → ℂ} (hf : n77_pp_Can d f) : n77_pp_MockD d f := by
  induction hf with
  | zero hF =>
    obtain ⟨hc, k, hg⟩ := n77_pp_comp_props hF
    exact .zero hc hg
  | lift _ ih => exact .lift ih
  | step h K hF _ _ hK hfx ih =>
    obtain ⟨hc, k, hg⟩ := n77_pp_comp_props hF
    exact .step h K hc hg ih hK fun τ hτ ↦ by rw [hfx τ hτ]; ring

/-- **Theorem 305 (a)** (v274). Let `α ∈ ℚ` be a rational cusp. Every canonical holomorphic part
`f` of a component of a completed mock modular form of depth `≤ d` has modular growth at `α`:
there is `D ≥ 0` such that for every `ε ∈ (0, π/2)` there are `C`, `B` with
`|f(α + X)| ≤ C |X|^{−B} e^{D sin(arg X)/|X|}` on `𝒞_ε`. The class of functions with modular
growth at `α` is closed under finite sums and products and contains weakly holomorphic modular
forms, the canonical holomorphic parts of every finite depth, and partial and false theta
functions; so does the class they generate.

Scope: completed forms are `n77_pp_Comp` (componentwise, in an eigenbasis of `ρ(T^h)`; the
modularity condition (1) is not assumed and real analyticity is weakened to real
differentiability, which only enlarges the class); canonical holomorphic parts are `n77_pp_Can`:
holomorphic `f` with `F = f + Σ_ν h_ν K_ν(τ; y)` as in Lemma P371 (i) (`h_ν` canonical parts of
lower depth, `K_ν` in the span `n77_pp_Ker` of the kernels, which contains `𝒦_+^d`). Their
existence is Lemma P371 (i), their uniqueness Lemma P371 (ii); neither is used here.

[formalises: v274 Theorem 305 (a)] -/
theorem n77_pp_theorem305a :
    (∀ (d : ℕ) (f : ℂ → ℂ), n77_pp_Can d f → ∀ α : ℚ, n77_pp_MGat α f) ∧
    (∀ (α : ℝ) (f g : ℂ → ℂ), n77_pp_MGat α f → n77_pp_MGat α g →
      n77_pp_MGat α (fun x ↦ f x + g x) ∧ n77_pp_MGat α (fun x ↦ f x * g x)) ∧
    (∀ f : ℂ → ℂ, n77_nn_WHF f → ∀ α : ℚ, n77_pp_MGat α f) ∧
    (∀ f : ℂ → ℂ, n67_c_falseTheta f → ∀ α : ℝ, n77_pp_MGat α f) ∧
    (∀ f : ℂ → ℂ, n77_pp_ClassD f → ∀ α : ℚ, n77_pp_MGat α f) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := n77_pp_theorem305a_decomp
  exact ⟨fun d f hf α ↦ h1 d f (n77_pp_can_mockD hf) α, h2, h3, h4, h5⟩

end MockTheta.N77

end
