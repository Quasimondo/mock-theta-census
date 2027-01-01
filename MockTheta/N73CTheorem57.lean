module

public import MockTheta.N73CP29
public import MockTheta.N60EShape
public import QSeries.Analytic.QuotientLaw
public import QSeries.Analytic.FactorThrough
public import QSeries.Modular.RogersRamanujanRep
import Mathlib.Tactic

/-!
# v69 Theorem 57: all solutions of the law (H) of `(φ₀, φ₁)`

A pair `v` has the shape of `Φ̃` if `v₁ = r^{−1/120}·ps(r)`, `v₂ = r^{71/120}·ps(r)`
(`n73c_PhiShape`). `n73c_theorem57`: such a `v` satisfies (H) if and only if
`v = E₁(Z)·u + E₂(Z)·Z·ũ` with entire `E₁`, `E₂`.

Proof as in the text: `A = det(v, v⁽¹⁾)/det(v⁽⁰⁾, v⁽¹⁾)` and `B = det(v⁽⁰⁾, v)/det(v⁽⁰⁾, v⁽¹⁾)`
are quotients of two functions with the same law under `S` and `T²`, holomorphic because the
numerators vanish on `Γ_θ·i` (the eigenline of `𝒮` at `τ = i`), so they are entire functions of
`Z` (Lemma P25); `E_A(0) = c₁(0)/12`, `E_B(0) = 60·E_A(0)` from the expansions at `r = 0`.
-/

@[expose] public section

open Complex QSeries.Modular Set Metric Filter Topology MockTheta.N65
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

/-- `v` has the shape of `Φ̃`: `v₁ = r^{−1/120}c₁(r)`, `v₂ = r^{71/120}c₂(r)` with `c₁`, `c₂`
holomorphic on `|r| < 1`, `r = e^{πiτ}`. -/
def n73c_PhiShape (v : ℂ → Fin 2 → ℂ) : Prop :=
  ∃ c₁ c₂ : ℂ → ℂ, DifferentiableOn ℂ c₁ (ball 0 1) ∧ DifferentiableOn ℂ c₂ (ball 0 1) ∧
    ∀ τ : ℂ, 0 < τ.im → v τ 0 = cexp (π * I * (-1 / 120 : ℝ) * τ) * c₁ (cexp (π * I * τ)) ∧
      v τ 1 = cexp (π * I * (71 / 120 : ℝ) * τ) * c₂ (cexp (π * I * τ))

/-! ### Consequences of the law -/

lemma n73c_HLaw_neg_inv {x : ℂ → Fin 2 → ℂ} (hx : n73c_HLaw x) {τ : ℂ} (hτ : 0 < τ.im) :
    x (-1 / τ) 0 = (-I * τ) ^ (1 / 2 : ℂ) * (rrCosA * x τ 0 + rrCosB * x τ 1) ∧
      x (-1 / τ) 1 = (-I * τ) ^ (1 / 2 : ℂ) * (rrCosB * x τ 0 - rrCosA * x τ 1) := by
  obtain ⟨h0, h1⟩ := (n73c_HLaw_iff x).1 hx τ hτ
  have hs := n73c_sqrt_ne_zero hτ
  have hA := rrCos_sq_complex
  rw [n73c_neg_half hτ] at h0 h1
  rw [h0, h1]
  generalize x (-1 / τ) 0 = X0
  generalize x (-1 / τ) 1 = X1
  generalize (-I * τ) ^ (1 / 2 : ℂ) = s at hs ⊢
  constructor
  · field_simp; linear_combination (-X0) * hA
  · field_simp; linear_combination (-X1) * hA

lemma n73c_det_neg_inv {x y : ℂ → Fin 2 → ℂ} (hx : n73c_HLaw x) (hy : n73c_HLaw y) {τ : ℂ}
    (hτ : 0 < τ.im) :
    n73c_det (x (-1 / τ)) (y (-1 / τ)) = -(-I * τ) * n73c_det (x τ) (y τ) := by
  obtain ⟨x0, x1⟩ := n73c_HLaw_neg_inv hx hτ
  obtain ⟨y0, y1⟩ := n73c_HLaw_neg_inv hy hτ
  have hA := rrCos_sq_complex
  have hs := n73c_sqrt_sq (τ := τ)
  rw [n73c_det, n73c_det, x0, x1, y0, y1]
  linear_combination (-((-I * τ) ^ (1 / 2 : ℂ)) ^ 2 * (x τ 0 * y τ 1 - x τ 1 * y τ 0)) * hA +
    (-(x τ 0 * y τ 1 - x τ 1 * y τ 0)) * hs

lemma n73c_neg_one_div_I : -1 / I = I := by rw [div_I]; simp

lemma n73c_det_I {x y : ℂ → Fin 2 → ℂ} (hx : n73c_HLaw x) (hy : n73c_HLaw y) :
    n73c_det (x I) (y I) = 0 := by
  have hI : (0 : ℝ) < I.im := by simp
  obtain ⟨x0, x1⟩ := (n73c_HLaw_iff x).1 hx I hI
  obtain ⟨y0, y1⟩ := (n73c_HLaw_iff y).1 hy I hI
  have e : (-I * I) ^ (-(1 / 2) : ℂ) = 1 := by
    rw [show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg], one_cpow]
  rw [e, n73c_neg_one_div_I, one_mul] at x0 x1 y0 y1
  have hB : (rrCosB : ℂ) ≠ 0 := by exact_mod_cast rrCosB_pos.ne'
  have : (rrCosB : ℂ) * n73c_det (x I) (y I) = 0 := by
    rw [n73c_det]; linear_combination (-(x I 0)) * y0 + (y I 0) * x0
  exact (mul_eq_zero.1 this).resolve_left hB

/-- A linear combination `f·x + g·y` of solutions of (H) with `S`-invariant coefficients
solves (H). -/
lemma n73c_HLaw_comb {x y : ℂ → Fin 2 → ℂ} (hx : n73c_HLaw x) (hy : n73c_HLaw y) {f g : ℂ → ℂ}
    (hf : ∀ τ : ℂ, 0 < τ.im → f (-1 / τ) = f τ) (hg : ∀ τ : ℂ, 0 < τ.im → g (-1 / τ) = g τ) :
    n73c_HLaw (fun τ ↦ f τ • x τ + g τ • y τ) := by
  rw [n73c_HLaw_iff] at hx hy ⊢
  intro τ hτ
  obtain ⟨x0, x1⟩ := hx τ hτ
  obtain ⟨y0, y1⟩ := hy τ hτ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hf τ hτ, hg τ hτ, x0, x1, y0, y1]
  constructor <;> ring

lemma n73c_u_HLaw : n73c_HLaw n73c_u := by
  have := n73c_HLaw_comb n73c_v0_HLaw n73c_v1_HLaw (f := fun _ ↦ 1) (g := fun _ ↦ 60)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  convert this using 2 with τ; simp [n73c_u]

lemma n73c_ut_HLaw : n73c_HLaw n73c_ut := by
  have := n73c_HLaw_comb n73c_v0_HLaw n73c_v1_HLaw (f := fun _ ↦ -(1 / 2)) (g := fun _ ↦ 60)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  convert this using 2 with τ; simp [n73c_ut]

/-! ### Holomorphy and the shift `τ ↦ τ + 2` from an expansion -/

lemma n73c_diff_of_exp {y F : ℂ → ℂ} {l : ℝ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hyF : ∀ τ : ℂ, 0 < τ.im → y τ = cexp (π * I * l * τ) * F (cexp (π * I * τ))) :
    DifferentiableOn ℂ y {u : ℂ | 0 < u.im} := fun u hu ↦ by
  have hu' : 0 < u.im := hu
  have heq : (fun τ ↦ cexp (π * I * l * τ) * F (cexp (π * I * τ))) =ᶠ[𝓝 u] y := by
    filter_upwards [upper_isOpen.mem_nhds hu'] with τ hτ using (hyF τ hτ).symm
  refine (DifferentiableAt.congr_of_eventuallyEq ?_ heq.symm).differentiableWithinAt
  exact (by fun_prop : DifferentiableAt ℂ (fun τ : ℂ ↦ cexp (π * I * l * τ)) u).mul
    ((hF.differentiableAt (isOpen_ball.mem_nhds (cexp_pi_mem_ball hu'))).comp u (by fun_prop))

lemma n73c_phase_eq : cexp (2 * π * I * ((71 / 120 : ℝ) : ℂ)) =
    cexp (2 * π * I * ((-49 / 120 : ℝ) : ℂ)) := by
  rw [show 2 * π * I * ((71 / 120 : ℝ) : ℂ) = 2 * π * I * ((-49 / 120 : ℝ) : ℂ) + 2 * π * I by
    push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The common factor of all determinants under `τ ↦ τ + 2`. -/
def n73c_e2 : ℂ :=
  cexp (2 * π * I * ((-1 / 120 : ℝ) : ℂ)) * cexp (2 * π * I * ((-49 / 120 : ℝ) : ℂ))

lemma n73c_e2_ne_zero : n73c_e2 ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

lemma n73c_det_add_two {x y : ℂ → Fin 2 → ℂ} {τ : ℂ}
    (hx0 : x (τ + 2) 0 = cexp (2 * π * I * ((-1 / 120 : ℝ) : ℂ)) * x τ 0)
    (hx1 : x (τ + 2) 1 = cexp (2 * π * I * ((-49 / 120 : ℝ) : ℂ)) * x τ 1)
    (hy0 : y (τ + 2) 0 = cexp (2 * π * I * ((-1 / 120 : ℝ) : ℂ)) * y τ 0)
    (hy1 : y (τ + 2) 1 = cexp (2 * π * I * ((-49 / 120 : ℝ) : ℂ)) * y τ 1) :
    n73c_det (x (τ + 2)) (y (τ + 2)) = n73c_e2 * n73c_det (x τ) (y τ) := by
  rw [n73c_det, n73c_det, hx0, hx1, hy0, hy1, n73c_e2]; ring

lemma n73c_v0_add_two {τ : ℂ} (hτ : 0 < τ.im) :
    n73c_v0 (τ + 2) 0 = cexp (2 * π * I * ((-1 / 120 : ℝ) : ℂ)) * n73c_v0 τ 0 ∧
      n73c_v0 (τ + 2) 1 = cexp (2 * π * I * ((-49 / 120 : ℝ) : ℂ)) * n73c_v0 τ 1 :=
  ⟨n65a_shape_add_two (fun τ hτ ↦ (n73c_v_expansions hτ).1) hτ,
    n65a_shape_add_two (fun τ hτ ↦ (n73c_v_expansions hτ).2.1) hτ⟩

lemma n73c_v1_add_two {τ : ℂ} (hτ : 0 < τ.im) :
    n73c_v1 (τ + 2) 0 = cexp (2 * π * I * ((-1 / 120 : ℝ) : ℂ)) * n73c_v1 τ 0 ∧
      n73c_v1 (τ + 2) 1 = cexp (2 * π * I * ((-49 / 120 : ℝ) : ℂ)) * n73c_v1 τ 1 :=
  ⟨n65a_shape_add_two (fun τ hτ ↦ (n73c_v_expansions hτ).2.2.1) hτ,
    n65a_shape_add_two (fun τ hτ ↦ (n73c_v_expansions hτ).2.2.2) hτ⟩

lemma n73c_shape_add_two {v : ℂ → Fin 2 → ℂ} {c₁ c₂ : ℂ → ℂ}
    (hcv : ∀ τ : ℂ, 0 < τ.im → v τ 0 = cexp (π * I * (-1 / 120 : ℝ) * τ) * c₁ (cexp (π * I * τ)) ∧
      v τ 1 = cexp (π * I * (71 / 120 : ℝ) * τ) * c₂ (cexp (π * I * τ))) {τ : ℂ}
    (hτ : 0 < τ.im) :
    v (τ + 2) 0 = cexp (2 * π * I * ((-1 / 120 : ℝ) : ℂ)) * v τ 0 ∧
      v (τ + 2) 1 = cexp (2 * π * I * ((-49 / 120 : ℝ) : ℂ)) * v τ 1 := by
  refine ⟨n65a_shape_add_two (fun τ hτ ↦ (hcv τ hτ).1) hτ, ?_⟩
  rw [← n73c_phase_eq]
  exact n65a_shape_add_two (fun τ hτ ↦ (hcv τ hτ).2) hτ

/-- `det(v⁽⁰⁾, v⁽¹⁾)` and `n73c_detF` agree on the upper half-plane. -/
lemma n73c_detF_eq {τ : ℂ} (hτ : 0 < τ.im) :
    n73c_detF τ = n73c_det (n73c_v0 τ) (n73c_v1 τ) := (n73c_det_split hτ).symm

lemma n73c_differentiableOn_detF : DifferentiableOn ℂ n73c_detF {u : ℂ | 0 < u.im} :=
  fun _ hu ↦ (n73c_differentiableAt_detF hu).differentiableWithinAt

lemma n73c_v0_diff (i : Fin 2) : DifferentiableOn ℂ (fun τ ↦ n73c_v0 τ i) {u : ℂ | 0 < u.im} := by
  fin_cases i
  · exact n73c_diff_of_exp n73c_differentiableOn_a1 fun τ hτ ↦ (n73c_v_expansions hτ).1
  · exact n73c_diff_of_exp n73c_differentiableOn_a2 fun τ hτ ↦ (n73c_v_expansions hτ).2.1

lemma n73c_v1_diff (i : Fin 2) : DifferentiableOn ℂ (fun τ ↦ n73c_v1 τ i) {u : ℂ | 0 < u.im} := by
  fin_cases i
  · exact n73c_diff_of_exp n73c_differentiableOn_b1 fun τ hτ ↦ (n73c_v_expansions hτ).2.2.1
  · exact n73c_diff_of_exp n73c_differentiableOn_b2 fun τ hτ ↦ (n73c_v_expansions hτ).2.2.2

/-- `det(v⁽⁰⁾, v⁽¹⁾)` is not identically zero: it has a simple zero at `i`. -/
lemma n73c_exists_detF_ne_zero : ∃ z₀ : ℂ, 0 < z₀.im ∧ n73c_detF z₀ ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have hI : (0 : ℝ) < I.im := by simp
  have hev : n73c_detF =ᶠ[𝓝 I] fun _ ↦ 0 := by
    filter_upwards [upper_isOpen.mem_nhds hI] with z hz using hcon z hz
  have h := (n73c_detF_zero ⟨I, hI⟩).2 (hcon I hI)
  exact h (by change deriv n73c_detF I = 0; rw [hev.deriv_eq]; simp)

/-! ### The value at `Z = 0` -/

lemma n73c_cexp_tI (t : ℝ) : cexp (π * I * (t * I)) = ((Real.exp (-(π * t)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]; congr 1; push_cast; ring_nf; rw [I_sq]; ring

lemma n73c_tendsto_exp : Tendsto (fun t : ℝ ↦ ((Real.exp (-(π * t)) : ℝ) : ℂ)) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ ↦ Real.exp (-(π * t))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop Real.pi_pos)
  have := (Complex.continuous_ofReal.tendsto 0).comp h
  rwa [Complex.ofReal_zero] at this

/-- If `E(Z(u)) = f(r)` for large `Im u` with `E` entire and `f` continuous at `0`,
then `E(0) = f(0)`. -/
lemma n73c_value_zero {E f : ℂ → ℂ} (hE : Differentiable ℂ E) (hf : ContinuousAt f 0) {T : ℝ}
    (hEf : ∀ u : ℂ, T < u.im → E (weberZ u) = f (cexp (π * I * u))) : E 0 = f 0 := by
  have hZ : ContinuousAt (fun r ↦ E (weberZR r)) 0 :=
    (hE _).continuousAt.comp (differentiableAt_weberZR (by simp)).continuousAt
  have h1 := hZ.tendsto.comp n73c_tendsto_exp
  have h2 := hf.tendsto.comp n73c_tendsto_exp
  have hw0 : weberZR 0 = 0 := by simp [weberZR]
  rw [hw0] at h1
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_gt_atTop T] with t ht
  have := hEf (t * I) (by simpa using ht)
  rw [weberZ_eq_weberZR, n65a_qOf_half, n73c_cexp_tI] at this
  simp only [Function.comp]; exact this.symm

/-! ### The direction (→) -/

lemma n73c_exp50 (τ : ℂ) : cexp (π * I * (-1 / 120 : ℝ) * τ) * cexp (π * I * (-49 / 120 : ℝ) * τ) =
    cexp (π * I * (-50 / 120 : ℝ) * τ) := by rw [n73c_cexp_mul]; norm_num

lemma n73c_exp70 (τ : ℂ) : cexp (π * I * (71 / 120 : ℝ) * τ) * cexp (π * I * (-1 / 120 : ℝ) * τ) =
    cexp (π * I * (-50 / 120 : ℝ) * τ) * cexp (π * I * τ) := by
  rw [n73c_cexp_mul, ← Complex.exp_add]; congr 1; push_cast; ring

/-- A zero of `det(v⁽⁰⁾, v⁽¹⁾)` is a zero of every `N` with the same law that vanishes at `i`. -/
lemma n73c_zero_of_law {N : ℂ → ℂ}
    (h2 : ∀ u : ℂ, 0 < u.im → N (u + 2) = n73c_e2 * N u)
    (hS : ∀ u : ℂ, 0 < u.im → N (-1 / u) = -(-I * u) * N u) (hI : N I = 0) :
    ∀ u ∈ {u : ℂ | 0 < u.im}, n73c_detF u = 0 → N u = 0 ∧ deriv n73c_detF u ≠ 0 := by
  intro u hu h0
  obtain ⟨hiff, hder⟩ := n73c_detF_zero ⟨u, hu⟩
  obtain ⟨γ, hγ, hγu⟩ := hiff.1 h0
  refine ⟨?_, hder h0⟩
  have h2' : ∀ u : ℂ, 0 < u.im → (N (u + 2) = 0) = (N u = 0) := fun u hu ↦ by
    rw [h2 u hu]; simp [n73c_e2_ne_zero]
  have hS' : ∀ u : ℂ, 0 < u.im → (N (-1 / u) = 0) = (N u = 0) := fun u hu ↦ by
    rw [hS u hu]; simp [n73c_ne_zero hu]
  have := smul_thetaGroup_of (F := fun u ↦ N u = 0) h2' hS' γ hγ UpperHalfPlane.I
  rw [hγu] at this
  have hI' : N ((UpperHalfPlane.I : UpperHalfPlane) : ℂ) = 0 := by simpa using hI
  exact Eq.mpr this hI'

theorem n73c_theorem57_mp {v : ℂ → Fin 2 → ℂ} (hs : n73c_PhiShape v) (hv : n73c_HLaw v) :
    ∃ E₁ E₂ : ℂ → ℂ, Differentiable ℂ E₁ ∧ Differentiable ℂ E₂ ∧ ∀ τ : ℂ, 0 < τ.im →
      v τ = E₁ (weberZ τ) • n73c_u τ + (E₂ (weberZ τ) * weberZ τ) • n73c_ut τ := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hcv⟩ := hs
  set U : Set ℂ := {u : ℂ | 0 < u.im} with hU
  have hUo : IsOpen U := upper_isOpen
  have hUc : IsPreconnected U := MockTheta.N60.n60e_isPreconnected_upper
  have hvd : ∀ i : Fin 2, DifferentiableOn ℂ (fun τ ↦ v τ i) U := by
    intro i; fin_cases i
    · exact n73c_diff_of_exp hc₁ fun τ hτ ↦ (hcv τ hτ).1
    · exact n73c_diff_of_exp hc₂ fun τ hτ ↦ (hcv τ hτ).2
  set D := n73c_detF with hDdef
  set NA : ℂ → ℂ := fun τ ↦ n73c_det (v τ) (n73c_v1 τ) with hNAdef
  set NB : ℂ → ℂ := fun τ ↦ n73c_det (n73c_v0 τ) (v τ) with hNBdef
  have hNAd : DifferentiableOn ℂ NA U :=
    ((hvd 0).mul (n73c_v1_diff 1)).sub ((hvd 1).mul (n73c_v1_diff 0))
  have hNBd : DifferentiableOn ℂ NB U :=
    ((n73c_v0_diff 0).mul (hvd 1)).sub ((n73c_v0_diff 1).mul (hvd 0))
  have hDd : DifferentiableOn ℂ D U := n73c_differentiableOn_detF
  have hu2 : ∀ u ∈ U, 0 < (u + 2).im := fun u (hu : 0 < u.im) ↦ by simpa using hu
  have hNA2 : ∀ u ∈ U, NA (u + 2) = n73c_e2 * NA u := fun u hu ↦ by
    obtain ⟨a0, a1⟩ := n73c_shape_add_two hcv hu
    obtain ⟨b0, b1⟩ := n73c_v1_add_two hu
    exact n73c_det_add_two a0 a1 b0 b1
  have hNB2 : ∀ u ∈ U, NB (u + 2) = n73c_e2 * NB u := fun u hu ↦ by
    obtain ⟨a0, a1⟩ := n73c_v0_add_two hu
    obtain ⟨b0, b1⟩ := n73c_shape_add_two hcv hu
    exact n73c_det_add_two a0 a1 b0 b1
  have hD2 : ∀ u ∈ U, D (u + 2) = n73c_e2 * D u := fun u hu ↦ by
    obtain ⟨a0, a1⟩ := n73c_v0_add_two hu
    obtain ⟨b0, b1⟩ := n73c_v1_add_two hu
    rw [hDdef, n73c_detF_eq (hu2 u hu), n73c_detF_eq hu]
    exact n73c_det_add_two a0 a1 b0 b1
  have hNAS : ∀ u ∈ U, NA (-1 / u) = -(-I * u) * NA u := fun u hu ↦
    n73c_det_neg_inv hv n73c_v1_HLaw hu
  have hNBS : ∀ u ∈ U, NB (-1 / u) = -(-I * u) * NB u := fun u hu ↦
    n73c_det_neg_inv n73c_v0_HLaw hv hu
  have hDS : ∀ u ∈ U, D (-1 / u) = -(-I * u) * D u := fun u hu ↦ by
    rw [hDdef, n73c_detF_eq (im_neg_inv_pos hu), n73c_detF_eq hu]
    exact n73c_det_neg_inv n73c_v0_HLaw n73c_v1_HLaw hu
  have hzA := n73c_zero_of_law (N := NA) hNA2 hNAS (n73c_det_I hv n73c_v1_HLaw)
  have hzB := n73c_zero_of_law (N := NB) hNB2 hNBS (n73c_det_I n73c_v0_HLaw hv)
  obtain ⟨hΦAd, hNAΦ⟩ := QSeries.Analytic.differentiableOn_div_of_simple_zeros hUo hNAd hDd hzA
  obtain ⟨hΦBd, hNBΦ⟩ := QSeries.Analytic.differentiableOn_div_of_simple_zeros hUo hNBd hDd hzB
  set ΦA : ℂ → ℂ := fun u ↦ if D u = 0 then deriv NA u / deriv D u else NA u / D u with hΦA
  set ΦB : ℂ → ℂ := fun u ↦ if D u = 0 then deriv NB u / deriv D u else NB u / D u with hΦB
  obtain ⟨z₀, hz₀, hDz₀⟩ := n73c_exists_detF_ne_zero
  have hadd : DifferentiableOn ℂ (fun u : ℂ ↦ u + 2) U := by fun_prop
  have hinv : DifferentiableOn ℂ (fun u : ℂ ↦ -1 / u) U := fun u hu ↦
    ((differentiableAt_const _).div differentiableAt_id (n73c_ne_zero hu)).differentiableWithinAt
  have hinvU : MapsTo (fun u : ℂ ↦ -1 / u) U U := fun u hu ↦ im_neg_inv_pos hu
  have hm : ∀ u ∈ U, -(-I * u) ≠ 0 := fun u hu ↦ neg_ne_zero.2 (n65a_neg_I_ne_zero hu)
  have hΦA2 := QSeries.Analytic.comp_eq_of_quotient_law hUo hUc hΦAd hadd hu2 hNAΦ hDd.continuousOn
    (m := fun _ ↦ n73c_e2) (fun _ _ ↦ n73c_e2_ne_zero) hNA2 hD2 hz₀ hDz₀
  have hΦAS := QSeries.Analytic.comp_eq_of_quotient_law hUo hUc hΦAd hinv hinvU hNAΦ
    hDd.continuousOn hm hNAS hDS hz₀ hDz₀
  have hΦB2 := QSeries.Analytic.comp_eq_of_quotient_law hUo hUc hΦBd hadd hu2 hNBΦ hDd.continuousOn
    (m := fun _ ↦ n73c_e2) (fun _ _ ↦ n73c_e2_ne_zero) hNB2 hD2 hz₀ hDz₀
  have hΦBS := QSeries.Analytic.comp_eq_of_quotient_law hUo hUc hΦBd hinv hinvU hNBΦ
    hDd.continuousOn hm hNBS hDS hz₀ hDz₀
  -- the expansions at `r = 0`
  set den : ℂ → ℂ := fun r ↦ n73c_a1 r * n73c_b2 r - n73c_a2 r * n73c_b1 r with hden
  set numA : ℂ → ℂ := fun r ↦ c₁ r * n73c_b2 r - r * c₂ r * n73c_b1 r with hnumA
  set numB : ℂ → ℂ := fun r ↦ r * n73c_a1 r * c₂ r - n73c_a2 r * c₁ r with hnumB
  have hdend : DifferentiableOn ℂ den (ball 0 1) :=
    (n73c_differentiableOn_a1.mul n73c_differentiableOn_b2).sub
      (n73c_differentiableOn_a2.mul n73c_differentiableOn_b1)
  have hden0 : den 0 = 1 / 5 := by
    simp only [hden, n73c_a1_zero, n73c_a2_zero, n73c_b1_zero, n73c_b2_zero]; norm_num
  have hnumAd : DifferentiableOn ℂ numA (ball 0 1) :=
    (hc₁.mul n73c_differentiableOn_b2).sub ((differentiableOn_id.mul hc₂).mul
      n73c_differentiableOn_b1)
  have hnumBd : DifferentiableOn ℂ numB (ball 0 1) :=
    ((differentiableOn_id.mul n73c_differentiableOn_a1).mul hc₂).sub
      (n73c_differentiableOn_a2.mul hc₁)
  have hDexp : ∀ τ ∈ U, D τ = cexp (π * I * (-50 / 120 : ℝ) * τ) * den (cexp (π * I * τ)) :=
    fun τ hτ ↦ by
    obtain ⟨e1, e2, e3, e4⟩ := n73c_v_expansions hτ
    rw [hDdef, n73c_detF_eq hτ, n73c_det, e1, e2, e3, e4, hden, ← n73c_exp50]; ring
  have hNAexp : ∀ τ ∈ U, NA τ = cexp (π * I * (-50 / 120 : ℝ) * τ) * numA (cexp (π * I * τ)) :=
    fun τ hτ ↦ by
    obtain ⟨-, -, e3, e4⟩ := n73c_v_expansions hτ
    obtain ⟨f1, f2⟩ := hcv τ hτ
    have := n73c_exp70 τ
    rw [hNAdef]; simp only [n73c_det]
    rw [e3, e4, f1, f2, hnumA]
    linear_combination (-(c₂ (cexp (π * I * τ)) * n73c_b1 (cexp (π * I * τ)))) * this +
      (c₁ (cexp (π * I * τ)) * n73c_b2 (cexp (π * I * τ))) * n73c_exp50 τ
  have hNBexp : ∀ τ ∈ U, NB τ = cexp (π * I * (-50 / 120 : ℝ) * τ) * numB (cexp (π * I * τ)) :=
    fun τ hτ ↦ by
    obtain ⟨e1, e2, -, -⟩ := n73c_v_expansions hτ
    obtain ⟨f1, f2⟩ := hcv τ hτ
    rw [hNBdef]; simp only [n73c_det]
    rw [e1, e2, f1, f2, hnumB]
    have h1 : cexp (π * I * (-1 / 120 : ℝ) * τ) * cexp (π * I * (71 / 120 : ℝ) * τ) =
        cexp (π * I * (-50 / 120 : ℝ) * τ) * cexp (π * I * τ) := by
      rw [mul_comm]; exact n73c_exp70 τ
    have h2 : cexp (π * I * (-49 / 120 : ℝ) * τ) * cexp (π * I * (-1 / 120 : ℝ) * τ) =
        cexp (π * I * (-50 / 120 : ℝ) * τ) := by rw [mul_comm]; exact n73c_exp50 τ
    linear_combination (n73c_a1 (cexp (π * I * τ)) * c₂ (cexp (π * I * τ))) * h1 -
      (n73c_a2 (cexp (π * I * τ)) * c₁ (cexp (π * I * τ))) * h2
  -- `den ≠ 0` near `0`
  have hdc : ContinuousAt den 0 := hdend.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)
  obtain ⟨ρ, hρ, hρd⟩ := Metric.eventually_nhds_iff.1
    (hdc.eventually_ne (show den 0 ≠ 0 by rw [hden0]; norm_num))
  have hρ' : 0 < min ρ 1 := lt_min hρ one_pos
  have hdne : ∀ r ∈ ball (0 : ℂ) (min ρ 1), den r ≠ 0 := fun r hr ↦
    hρd (lt_of_lt_of_le hr (min_le_left _ _))
  have hsub : ball (0 : ℂ) (min ρ 1) ⊆ ball 0 1 := ball_subset_ball (min_le_right _ _)
  set T : ℝ := max 0 (-Real.log (min ρ 1) / π) with hT
  have hrball : ∀ u : ℂ, T < u.im → 0 < u.im ∧ cexp (π * I * u) ∈ ball (0 : ℂ) (min ρ 1) := by
    intro u hu
    have hu0 : 0 < u.im := lt_of_le_of_lt (le_max_left _ _) hu
    refine ⟨hu0, ?_⟩
    rw [mem_ball_zero_iff, Complex.norm_exp]
    have : (π * I * u).re = -(π * u.im) := by simp
    rw [this]
    have h1 : -Real.log (min ρ 1) / π < u.im := lt_of_le_of_lt (le_max_right _ _) hu
    have h2 : -Real.log (min ρ 1) < π * u.im := by
      rwa [div_lt_iff₀ Real.pi_pos, mul_comm] at h1
    calc Real.exp (-(π * u.im)) < Real.exp (Real.log (min ρ 1)) :=
          Real.exp_lt_exp.2 (by linarith)
      _ = min ρ 1 := Real.exp_log hρ'
  have hquot : ∀ {N num : ℂ → ℂ} {Φ : ℂ → ℂ}, (∀ u ∈ U, N u = Φ u * D u) →
      (∀ τ ∈ U, N τ = cexp (π * I * (-50 / 120 : ℝ) * τ) * num (cexp (π * I * τ))) →
      ∀ u : ℂ, T < u.im → Φ u = (fun r ↦ num r / den r) (cexp (π * I * u)) := by
    intro N num Φ hNΦ hNexp u hu
    obtain ⟨hu0, hr⟩ := hrball u hu
    have hD0 : D u ≠ 0 := by
      rw [hDexp u hu0]; exact mul_ne_zero (Complex.exp_ne_zero _) (hdne _ hr)
    have h1 := hNΦ u hu0
    rw [hNexp u hu0, hDexp u hu0] at h1
    have hd := hdne _ hr
    have he := Complex.exp_ne_zero (π * I * (-50 / 120 : ℝ) * u)
    rw [eq_div_iff hd]
    apply mul_left_cancel₀ he
    linear_combination -h1
  have hfAd : DifferentiableOn ℂ (fun r ↦ numA r / den r) (ball 0 (min ρ 1)) :=
    (hnumAd.mono hsub).div (hdend.mono hsub) hdne
  have hfBd : DifferentiableOn ℂ (fun r ↦ numB r / den r) (ball 0 (min ρ 1)) :=
    (hnumBd.mono hsub).div (hdend.mono hsub) hdne
  obtain ⟨EA, hEA, hΦEA⟩ := exists_entire_comp_weberZ hΦAd (fun u hu ↦ hΦA2 u hu)
    (fun u hu ↦ hΦAS u hu) hρ' hfAd (hquot hNAΦ hNAexp)
  obtain ⟨EB, hEB, hΦEB⟩ := exists_entire_comp_weberZ hΦBd (fun u hu ↦ hΦB2 u hu)
    (fun u hu ↦ hΦBS u hu) hρ' hfBd (hquot hNBΦ hNBexp)
  -- the values at `0`
  have hcont : ∀ {num : ℂ → ℂ}, DifferentiableOn ℂ num (ball 0 1) →
      ContinuousAt (fun r ↦ num r / den r) 0 := fun hn ↦
    (hn.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)).div hdc (by rw [hden0]; norm_num)
  have hEA0 : EA 0 = c₁ 0 / 12 := by
    rw [n73c_value_zero hEA (hcont hnumAd) (T := T) fun u hu ↦ by
      rw [← hΦEA u (hrball u hu).1]; exact hquot hNAΦ hNAexp u hu]
    simp only [hnumA, hden0, n73c_b2_zero]; ring
  have hEB0 : EB 0 = 5 * c₁ 0 := by
    rw [n73c_value_zero hEB (hcont hnumBd) (T := T) fun u hu ↦ by
      rw [← hΦEB u (hrball u hu).1]; exact hquot hNBΦ hNBexp u hu]
    simp only [hnumB, hden0, n73c_a2_zero]; ring
  -- Cramer: `v = Φ_A·v⁽⁰⁾ + Φ_B·v⁽¹⁾`
  have hcr : ∀ i : Fin 2, ∀ τ ∈ U, v τ i = ΦA τ * n73c_v0 τ i + ΦB τ * n73c_v1 τ i := by
    intro i
    have hb : DifferentiableOn ℂ (fun τ ↦ v τ i - (ΦA τ * n73c_v0 τ i + ΦB τ * n73c_v1 τ i)) U :=
      (hvd i).sub ((hΦAd.mul (n73c_v0_diff i)).add (hΦBd.mul (n73c_v1_diff i)))
    have hprod : ∀ z : ℂ, 0 < z.im →
        D z * (v z i - (ΦA z * n73c_v0 z i + ΦB z * n73c_v1 z i)) = 0 := by
      intro z hz
      have key : ∀ a b : ℂ, NA z = a * D z → NB z = b * D z →
          D z * (v z i - (a * n73c_v0 z i + b * n73c_v1 z i)) = 0 := by
        intro a b h1 h2
        have hDz : D z = n73c_det (n73c_v0 z) (n73c_v1 z) := n73c_detF_eq hz
        rw [hDz] at h1 h2 ⊢
        simp only [hNAdef, hNBdef, n73c_det] at h1 h2 ⊢
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue]
          linear_combination (n73c_v0 z 0) * h1 + (n73c_v1 z 0) * h2
        · simp only [Fin.mk_one, Fin.isValue]
          linear_combination (n73c_v0 z 1) * h1 + (n73c_v1 z 1) * h2
      exact key _ _ (hNAΦ z hz) (hNBΦ z hz)
    rcases MockTheta.N60.n60e_mul_eq_zero hDd hb hprod with h | h
    · exact absurd (h z₀ hz₀) hDz₀
    · exact fun τ hτ ↦ sub_eq_zero.1 (h τ hτ)
  -- the final form
  set F : ℂ → ℂ := fun z ↦ -(2 / 3) * EA z + EB z / 90 with hF
  have hFd : Differentiable ℂ F := ((hEA.const_mul _).add (hEB.div_const _))
  have hF0 : F 0 = 0 := by simp only [hF, hEA0, hEB0]; ring
  set E₂ : ℂ → ℂ := dslope F 0 with hE₂
  have hE₂d : Differentiable ℂ E₂ := by
    have := (Complex.differentiableOn_dslope (c := 0) (s := univ) Filter.univ_mem).2
      hFd.differentiableOn
    exact fun z ↦ (this z (mem_univ z)).differentiableAt (Filter.univ_mem)
  have hFE : ∀ z, F z = z * E₂ z := fun z ↦ by
    have := sub_smul_dslope F 0 z
    rw [hF0, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  refine ⟨fun z ↦ 2 / 3 * EA z + EB z / 180, E₂, (hEA.const_mul _).add (hEB.div_const _), hE₂d,
    fun τ hτ ↦ ?_⟩
  have hFZ := hFE (weberZ τ)
  simp only [hF] at hFZ
  funext i
  rw [hcr i τ hτ, hΦEA τ hτ, hΦEB τ hτ]
  simp only [n73c_u, n73c_ut, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-(1 / 2) * n73c_v0 τ i + 60 * n73c_v1 τ i) * hFZ

/-! ### The direction (←) -/

lemma n73c_weberZ_eq (τ : ℂ) : weberZ τ = weberZR (cexp (π * I * τ)) := by
  rw [weberZ_eq_weberZR, n65a_qOf_half]

lemma n73c_dslope_eq {f : ℂ → ℂ} (hf : f 0 = 0) (r : ℂ) : f r = r * dslope f 0 r := by
  have := sub_smul_dslope f 0 r
  rw [hf, sub_zero, sub_zero, smul_eq_mul] at this
  exact this.symm

lemma n73c_differentiableOn_dslope {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    DifferentiableOn ℂ (dslope f 0) (ball 0 1) :=
  (Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hf

lemma n73c_differentiableOn_weberZR : DifferentiableOn ℂ weberZR (ball 0 1) := fun _ hr ↦
  (differentiableAt_weberZR (mem_ball_zero_iff.1 hr)).differentiableWithinAt

lemma n73c_differentiableOn_compZ {E : ℂ → ℂ} (hE : Differentiable ℂ E) :
    DifferentiableOn ℂ (fun r ↦ E (weberZR r)) (ball 0 1) := fun _ hr ↦
  ((hE _).comp _ (differentiableAt_weberZR (mem_ball_zero_iff.1 hr))).differentiableWithinAt

lemma n73c_exp71 (τ : ℂ) : cexp (π * I * (-49 / 120 : ℝ) * τ) * cexp (π * I * τ) =
    cexp (π * I * (71 / 120 : ℝ) * τ) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem n73c_theorem57_mpr {E₁ E₂ : ℂ → ℂ} (hE₁ : Differentiable ℂ E₁)
    (hE₂ : Differentiable ℂ E₂) :
    n73c_PhiShape (fun τ ↦ E₁ (weberZ τ) • n73c_u τ + (E₂ (weberZ τ) * weberZ τ) • n73c_ut τ) ∧
      n73c_HLaw (fun τ ↦ E₁ (weberZ τ) • n73c_u τ + (E₂ (weberZ τ) * weberZ τ) • n73c_ut τ) := by
  refine ⟨?_, n73c_HLaw_comb n73c_u_HLaw n73c_ut_HLaw (fun τ hτ ↦ by rw [weberZ_neg_inv hτ])
    (fun τ hτ ↦ by rw [weberZ_neg_inv hτ])⟩
  set p : ℂ → ℂ := fun r ↦ n73c_a2 r + 60 * n73c_b2 r with hp
  have hp0 : p 0 = 0 := by simp only [hp, n73c_a2_zero, n73c_b2_zero]; norm_num
  have hpd : DifferentiableOn ℂ p (ball 0 1) :=
    n73c_differentiableOn_a2.add (n73c_differentiableOn_b2.const_mul _)
  have hZ0 : weberZR 0 = 0 := by simp [weberZR]
  refine ⟨fun r ↦ E₁ (weberZR r) * (n73c_a1 r + 60 * n73c_b1 r) +
      E₂ (weberZR r) * weberZR r * (-(1 / 2) * n73c_a1 r + 60 * n73c_b1 r),
    fun r ↦ E₁ (weberZR r) * dslope p 0 r +
      E₂ (weberZR r) * dslope weberZR 0 r * (-(1 / 2) * n73c_a2 r + 60 * n73c_b2 r),
    ?_, ?_, fun τ hτ ↦ ?_⟩
  · exact ((n73c_differentiableOn_compZ hE₁).mul (n73c_differentiableOn_a1.add
      (n73c_differentiableOn_b1.const_mul _))).add (((n73c_differentiableOn_compZ hE₂).mul
      n73c_differentiableOn_weberZR).mul ((n73c_differentiableOn_a1.const_mul _).add
      (n73c_differentiableOn_b1.const_mul _)))
  · exact ((n73c_differentiableOn_compZ hE₁).mul (n73c_differentiableOn_dslope hpd)).add
      (((n73c_differentiableOn_compZ hE₂).mul (n73c_differentiableOn_dslope
      n73c_differentiableOn_weberZR)).mul ((n73c_differentiableOn_a2.const_mul _).add
      (n73c_differentiableOn_b2.const_mul _)))
  obtain ⟨e1, e2, e3, e4⟩ := n73c_v_expansions hτ
  have hpr := n73c_dslope_eq hp0 (cexp (π * I * τ))
  have hZr := n73c_dslope_eq hZ0 (cexp (π * I * τ))
  simp only [hp] at hpr
  have h71 := n73c_exp71 τ
  simp only [n73c_u, n73c_ut, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [n73c_weberZ_eq, e1, e2, e3, e4]
  constructor
  · ring
  · rw [← h71]
    linear_combination (cexp (π * I * (-49 / 120 : ℝ) * τ) * E₁ (weberZR (cexp (π * I * τ)))) *
      hpr + (cexp (π * I * (-49 / 120 : ℝ) * τ) * E₂ (weberZR (cexp (π * I * τ))) *
      (-(1 / 2) * n73c_a2 (cexp (π * I * τ)) + 60 * n73c_b2 (cexp (π * I * τ)))) * hZr

/-- **Theorem 57.** A pair `v` of the shape of `Φ̃` satisfies (H) if and only if
`v = E₁(Z)·u + E₂(Z)·Z·ũ` with entire functions `E₁`, `E₂`; here
`v⁽⁰⁾ = θ₃χ₀𝔣⁹g̃`, `v⁽¹⁾ = θ₃⁻³𝔣⁹Dg̃`, `u = v⁽⁰⁾ + 60v⁽¹⁾`, `ũ = −½v⁽⁰⁾ + 60v⁽¹⁾`.

Scope: "shape of `Φ̃`" is `n73c_PhiShape` (`v₁ = r^{−1/120}c₁(r)`, `v₂ = r^{71/120}c₂(r)` with
`c₁`, `c₂` holomorphic on `|r| < 1`); (RR), (W), (Γ) and Lemma P25 are proved in the library, not
assumed. In the direction (←) the shape of `E₁(Z)u + E₂(Z)Zũ` is proved too. The leading
coefficients of `u`, `Zũ` stated in the summary are not part of this theorem.
[formalises: v69 Theorem 57] -/
theorem n73c_theorem57 (v : ℂ → Fin 2 → ℂ) (hs : n73c_PhiShape v) :
    n73c_HLaw v ↔ ∃ E₁ E₂ : ℂ → ℂ, Differentiable ℂ E₁ ∧ Differentiable ℂ E₂ ∧
      ∀ τ : ℂ, 0 < τ.im →
        v τ = E₁ (weberZ τ) • n73c_u τ + (E₂ (weberZ τ) * weberZ τ) • n73c_ut τ := by
  refine ⟨n73c_theorem57_mp hs, fun ⟨E₁, E₂, hE₁, hE₂, hv⟩ ↦ ?_⟩
  have h := (n73c_theorem57_mpr hE₁ hE₂).2
  rw [n73c_HLaw] at h ⊢
  intro τ hτ
  rw [hv τ hτ, hv _ (im_neg_inv_pos hτ)]
  exact h τ hτ

end MockTheta.N73
