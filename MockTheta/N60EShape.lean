module

public import QSeries.Modular.ProjLevelOne
public import QSeries.Modular.Weber
public import QSeries.Modular.RogersRamanujanCusp
public import QSeries.Modular.ThetaSign
import Mathlib.Tactic

/-!
# Functions of the shape `q^λ·ps(q^{1/m})` on the upper half-plane

For `λ ∈ ℝ` and `m ≥ 1`, `y : ℂ → ℂ` has the shape `q^λ·ps(q^{1/m})` (`q = e^{2πiτ}`) if
`y(τ) = e^{2πiλτ}·F(e^{2πiτ/m})` on `Im τ > 0` with `F` holomorphic on the unit disc
(`n60e_Shape`; "ps(x) is a power series in x that converges for |x| < 1", v68).

* `n60e_Shape.differentiableOn`, `n60e_Shape.mdiff`: such `y` are holomorphic on `Im τ > 0`;
* `n60e_Shape.add_period`: `y(τ + m) = e^{2πiλm}·y(τ)`;
* `n60e_Shape.bound`: `|y(τ)| ≤ M·e^{−2πλ Im τ}` for `Im τ ≥ 1`;
* `n60e_Shape.sub`: shapes are closed under differences;
* `n60e_mul_eq_zero`: if `f·g = 0` on the upper half-plane for holomorphic `f`, `g`, one of them
  vanishes there (identity theorem).
-/

@[expose] public section

open Complex Set Filter Metric Asymptotics
open scoped Real Manifold Topology

noncomputable section

namespace MockTheta.N60

/-- `y` has the shape `q^λ·ps(q^{1/m})`, `q = e^{2πiτ}`, on the upper half-plane. -/
def n60e_Shape (l : ℝ) (m : ℕ) (y : ℂ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
    ∀ τ : ℂ, 0 < τ.im → y τ = cexp (2 * π * I * l * τ) * F (cexp (2 * π * I * τ / m))

lemma n60e_norm_cexp_two_pi (a : ℝ) (τ : ℂ) :
    ‖cexp (2 * π * I * a * τ)‖ = Real.exp (-(2 * π * a * τ.im)) := by
  rw [Complex.norm_exp]; congr 1; simp [mul_re, mul_im]

lemma n60e_norm_q {m : ℕ} (_hm : 0 < m) (τ : ℂ) :
    ‖cexp (2 * π * I * τ / m)‖ = Real.exp (-(2 * π * τ.im / m)) := by
  rw [Complex.norm_exp]; congr 1
  rw [show 2 * π * I * τ / (m : ℂ) = ((2 * π / m : ℝ) : ℂ) * (I * τ) by push_cast; ring,
    re_ofReal_mul]
  simp; ring

lemma n60e_q_mem_ball {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) :
    cexp (2 * π * I * τ / m) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, n60e_norm_q hm]
  refine Real.exp_lt_one_iff.2 ?_
  have : (0 : ℝ) < m := by exact_mod_cast hm
  have : 0 < 2 * π * τ.im / m := by positivity
  linarith

namespace n60e_Shape

variable {l : ℝ} {m : ℕ} {y : ℂ → ℂ}

lemma differentiableOn (hm : 0 < m) (hy : n60e_Shape l m y) :
    DifferentiableOn ℂ y {z : ℂ | 0 < z.im} := by
  obtain ⟨F, hF, hy⟩ := hy
  refine DifferentiableOn.congr (f := fun z ↦ cexp (2 * π * I * l * z) *
    F (cexp (2 * π * I * z / m))) ?_ fun z hz ↦ hy z hz
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  refine (by fun_prop : DifferentiableAt ℂ (fun z ↦ cexp (2 * π * I * l * z)) z).mul ?_
  refine DifferentiableAt.comp (g := F) z ?_ (by fun_prop)
  exact hF.differentiableAt (isOpen_ball.mem_nhds (n60e_q_mem_ball hm hz))

/-- A function holomorphic on `Im z > 0`, restricted to `ℍ`, is `MDifferentiable`. -/
lemma _root_.MockTheta.N60.n60e_mdiff_of {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im}) :
    MDiff (fun τ : UpperHalfPlane ↦ f (τ : ℂ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine hf.congr fun z hz ↦ ?_
  simp [Function.comp, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

lemma add_period (hm : 0 < m) (hy : n60e_Shape l m y) {τ : ℂ} (hτ : 0 < τ.im) :
    y (τ + m) = cexp (2 * π * I * l * m) * y τ := by
  obtain ⟨F, -, hy⟩ := hy
  have hτ' : 0 < (τ + m).im := by simpa using hτ
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [hy _ hτ', hy _ hτ]
  have e : cexp (2 * π * I * (τ + m) / m) = cexp (2 * π * I * τ / m) := by
    rw [show 2 * π * I * (τ + m) / m = 2 * π * I * τ / m + 2 * π * I by
      field_simp, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [e, mul_add, Complex.exp_add]
  ring

lemma bound (hm : 0 < m) (hy : n60e_Shape l m y) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℂ, 1 ≤ τ.im → ‖y τ‖ ≤ M * Real.exp (-(2 * π * l * τ.im)) := by
  obtain ⟨F, hF, hy⟩ := hy
  set r := Real.exp (-(2 * π / m)) with hr
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by
    have : 0 < 2 * π / m := (by positivity)
    linarith)
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hF.continuousOn.mono hsub)
  refine ⟨max M 0, le_max_right _ _, fun τ hτ ↦ ?_⟩
  have hτ0 : 0 < τ.im := by linarith
  rw [hy τ hτ0, norm_mul, n60e_norm_cexp_two_pi, mul_comm]
  refine mul_le_mul_of_nonneg_right ((hM _ ?_).trans (le_max_left _ _)) (Real.exp_pos _).le
  rw [mem_closedBall_zero_iff, n60e_norm_q hm, hr]
  refine Real.exp_le_exp.2 ?_
  have : 2 * π / m ≤ 2 * π * τ.im / m := by
    rw [div_le_div_iff_of_pos_right hmr]; nlinarith [Real.pi_pos]
  linarith

lemma sub {y₁ y₂ : ℂ → ℂ} (h₁ : n60e_Shape l m y₁) (h₂ : n60e_Shape l m y₂) :
    n60e_Shape l m (fun τ ↦ y₁ τ - y₂ τ) := by
  obtain ⟨F₁, hF₁, e₁⟩ := h₁
  obtain ⟨F₂, hF₂, e₂⟩ := h₂
  exact ⟨fun x ↦ F₁ x - F₂ x, hF₁.sub hF₂, fun τ hτ ↦ by
    change y₁ τ - y₂ τ = _
    rw [e₁ τ hτ, e₂ τ hτ]; ring⟩

lemma mul {l₁ l₂ : ℝ} {y₁ y₂ : ℂ → ℂ} (h₁ : n60e_Shape l₁ m y₁) (h₂ : n60e_Shape l₂ m y₂) :
    n60e_Shape (l₁ + l₂) m (fun τ ↦ y₁ τ * y₂ τ) := by
  obtain ⟨F₁, hF₁, e₁⟩ := h₁
  obtain ⟨F₂, hF₂, e₂⟩ := h₂
  refine ⟨fun x ↦ F₁ x * F₂ x, hF₁.mul hF₂, fun τ hτ ↦ ?_⟩
  change y₁ τ * y₂ τ = _
  rw [e₁ τ hτ, e₂ τ hτ]
  have : cexp (2 * π * I * ((l₁ + l₂ : ℝ) : ℂ) * τ) =
      cexp (2 * π * I * l₁ * τ) * cexp (2 * π * I * l₂ * τ) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  rw [this]; ring

lemma congr_l {l₁ l₂ : ℝ} (h : l₁ = l₂) (hy : n60e_Shape l₁ m y) : n60e_Shape l₂ m y := h ▸ hy

/-- The derivative of a function of the shape `q^λ·ps(q^{1/m})` has the same shape. -/
lemma deriv (hm : 0 < m) (hy : n60e_Shape l m y) : n60e_Shape l m (deriv y) := by
  obtain ⟨F, hF, e⟩ := hy
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨fun x ↦ 2 * π * I * l * F x + 2 * π * I / m * x * _root_.deriv F x, ?_, ?_⟩
  · exact ((hF.const_mul _).add ((differentiableOn_id.const_mul _).mul
      (hF.deriv isOpen_ball)))
  intro τ hτ
  have hq := n60e_q_mem_ball hm hτ
  have hFd : DifferentiableAt ℂ F (cexp (2 * π * I * τ / m)) :=
    hF.differentiableAt (isOpen_ball.mem_nhds hq)
  have hev : y =ᶠ[𝓝 τ] fun z ↦ cexp (2 * π * I * l * z) * F (cexp (2 * π * I * z / m)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hτ] with z hz
    exact e z hz
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun z ↦ cexp (2 * π * I * l * z))
      (cexp (2 * π * I * l * τ) * (2 * π * I * l)) τ := by
    have := ((hasDerivAt_id τ).const_mul (2 * π * I * l)).cexp
    simpa using this
  have h2 : HasDerivAt (fun z ↦ cexp (2 * π * I * z / m))
      (cexp (2 * π * I * τ / m) * (2 * π * I / m)) τ := by
    have := (((hasDerivAt_id τ).const_mul (2 * π * I)).div_const (m : ℂ)).cexp
    convert this using 2 <;> simp
  have h3 : HasDerivAt (fun z ↦ cexp (2 * π * I * l * z) * F (cexp (2 * π * I * z / m)))
      (cexp (2 * π * I * l * τ) * (2 * π * I * l) * F (cexp (2 * π * I * τ / m)) +
        cexp (2 * π * I * l * τ) * (_root_.deriv F (cexp (2 * π * I * τ / m)) *
          (cexp (2 * π * I * τ / m) * (2 * π * I / m)))) τ :=
    h1.mul (hFd.hasDerivAt.comp τ h2)
  rw [h3.deriv]
  ring

end n60e_Shape

lemma n60e_isPreconnected_upper : IsPreconnected {z : ℂ | 0 < z.im} :=
  (convex_halfSpace_im_gt 0).isPreconnected

lemma n60e_isOpen_upper : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

/-- If `f·g = 0` on the upper half-plane for holomorphic `f`, `g`, then `f = 0` or `g = 0`
there. -/
lemma n60e_mul_eq_zero {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hg : DifferentiableOn ℂ g {z : ℂ | 0 < z.im})
    (h : ∀ z : ℂ, 0 < z.im → f z * g z = 0) :
    (∀ z : ℂ, 0 < z.im → f z = 0) ∨ (∀ z : ℂ, 0 < z.im → g z = 0) := by
  by_cases hf0 : ∀ z : ℂ, 0 < z.im → f z = 0
  · exact Or.inl hf0
  right
  push Not at hf0
  obtain ⟨z₀, hz₀, hfz₀⟩ := hf0
  have hcont : ContinuousAt f z₀ :=
    (hf.differentiableAt (n60e_isOpen_upper.mem_nhds hz₀)).continuousAt
  have hev : g =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [hcont.eventually_ne hfz₀, n60e_isOpen_upper.mem_nhds hz₀] with z hz hzU
    exact (mul_eq_zero.1 (h z hzU)).resolve_left hz
  have hga : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.im} := hg.analyticOnNhd n60e_isOpen_upper
  have := hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero n60e_isPreconnected_upper hz₀ hev
  exact fun z hz ↦ this hz

end MockTheta.N60
