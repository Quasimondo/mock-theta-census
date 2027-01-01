module

public import QSeries.Analytic.MaassPeriodMellin
import Mathlib.Tactic

/-!
# Decay of the L-functions of Maass forms at any angle below `π/2`

`QSeries.Analytic.mellin_props` bounds the Mellin transforms `L₀`, `L₁` of a vector of
K-Bessel sums with a functional equation by `O(e^{−|Im ρ|/4})` in vertical strips. Rotating the
path of integration by any angle `β < π/2` instead of `1/4` gives `O(e^{−β|Im ρ|})`:

* `two_sided_of_funcEq_angle`, `mellin_bound_of_two_sided_angle`: the statements of
  `two_sided_of_funcEq` and `mellin_bound_of_two_sided` for the rays `|arg t| ≤ β`;
* `mellin_decay_angle`: the bound for Mellin transforms under `f_k(1/y) = ε y Σ_j W_{kj} f_j(y)`;
* `maassL_decay_angle`: `‖L₀(ρ)‖, ‖L₁(ρ)‖ ≤ K e^{−β|Im ρ|}` for `|Re ρ| ≤ X`, every `β < π/2`.
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory
open scoped Real Interval

/-- **Two-sided decay from a functional equation**, along the rays `|arg t| ≤ β`, `β < π/2`
(`two_sided_of_funcEq` with `1/4` replaced by `β`). -/
theorem two_sided_of_funcEq_angle {ι : Type*} [Fintype ι] (f : ι → ℂ → ℂ) (W : Matrix ι ι ℂ)
    {β : ℝ} (hβ0 : 0 < β) (hβ : β < π / 2) {ε : ℂ} (hε : ‖ε‖ = 1)
    (hfe : ∀ k t, 0 < t.re → f k t⁻¹ = ε * t * ∑ j, W k j * f j t)
    {A c : ℝ} (hc : 0 < c)
    (hdec : ∀ k t, Real.cos (β) * ‖t‖ ≤ t.re → 1 ≤ ‖t‖ →
      ‖f k t‖ ≤ A * (1 + ‖t‖) * Real.exp (-(c * ‖t‖))) (X : ℝ) :
    ∃ C : ℝ, ∀ k (u α x : ℝ), |α| ≤ β → |x| ≤ X →
      ‖f k (cexp (u + α * I))‖ * Real.exp (x * u) ≤ C * Real.exp (-|u|) := by
  set Wn : ℝ := ∑ k, ∑ j, ‖W k j‖
  set A' := max A 0
  set N₁ := ⌈X + 1⌉₊ + 1
  set N₂ := ⌈X + 2⌉₊ + 1
  set C : ℝ := 2 * A' * (1 + Wn) * ((N₁.factorial / c ^ N₁) + (N₂.factorial / c ^ N₂))
  have hWn : 0 ≤ Wn := by positivity
  have hF1 : 0 ≤ (N₁.factorial / c ^ N₁ : ℝ) := by positivity
  have hF2 : 0 ≤ (N₂.factorial / c ^ N₂ : ℝ) := by positivity
  refine ⟨C, fun k u α x hα hx ↦ ?_⟩
  have hcos : Real.cos (β) ≤ Real.cos α := by
    rw [← Real.cos_abs α]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hα
  have hsec : ∀ u' α' : ℝ, |α'| ≤ β → Real.cos (β) * ‖cexp (u' + α' * I)‖ ≤
      (cexp (u' + α' * I)).re := by
    intro u' α' hα'
    rw [norm_cexp_add_mul_I, re_cexp_add_mul_I]
    have : Real.cos (β) ≤ Real.cos α' := by
      rw [← Real.cos_abs α']
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
        hα'
    nlinarith [Real.exp_pos u']
  have hdec' : ∀ k t, Real.cos (β) * ‖t‖ ≤ t.re → 1 ≤ ‖t‖ →
      ‖f k t‖ ≤ A' * (1 + ‖t‖) * Real.exp (-(c * ‖t‖)) := fun k t h1 h2 ↦
    (hdec k t h1 h2).trans (by gcongr; exact le_max_left _ _)
  have hxu : Real.exp (x * u) ≤ Real.exp (X * |u|) := by
    refine Real.exp_le_exp.2 ?_
    calc x * u ≤ |x * u| := le_abs_self _
      _ = |x| * |u| := abs_mul _ _
      _ ≤ X * |u| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  rcases le_total 0 u with hu | hu
  · -- `|t| ≥ 1`
    have h1 : 1 ≤ ‖cexp (u + α * I)‖ := by
      rw [norm_cexp_add_mul_I]; exact Real.one_le_exp hu
    have hb := hdec' k _ (hsec u α hα) h1
    rw [norm_cexp_add_mul_I] at hb
    have hE : 1 + Real.exp u ≤ 2 * Real.exp u := by linarith [Real.one_le_exp hu]
    have key := exp_neg_mul_exp_mul_le (X := X + 1) hc hu
    calc ‖f k (cexp (u + α * I))‖ * Real.exp (x * u)
        ≤ (A' * (1 + Real.exp u) * Real.exp (-(c * Real.exp u))) * Real.exp (X * |u|) := by
          gcongr
      _ ≤ (A' * (2 * Real.exp u) * Real.exp (-(c * Real.exp u))) * Real.exp (X * u) := by
          rw [abs_of_nonneg hu]; gcongr
      _ = 2 * A' * (Real.exp (-(c * Real.exp u)) * Real.exp ((X + 1) * u)) := by
          rw [show (X + 1) * u = X * u + u by ring, Real.exp_add]; ring
      _ ≤ 2 * A' * ((N₁.factorial / c ^ N₁) * Real.exp (-u)) := by
          gcongr
      _ ≤ C * Real.exp (-|u|) := by
          rw [abs_of_nonneg hu]
          have : 2 * A' * (N₁.factorial / c ^ N₁) ≤ C := by
            simp only [C]
            have hA : 0 ≤ 2 * A' := by have := le_max_right A 0; positivity
            nlinarith [mul_nonneg hA hF1, mul_nonneg hA hF2, mul_nonneg (mul_nonneg hA hF1) hWn,
              mul_nonneg (mul_nonneg hA hF2) hWn]
          nlinarith [Real.exp_pos (-u)]
  · -- `|t| ≤ 1`: use the functional equation at `1/t`
    set t' := cexp ((-u : ℝ) + (-α : ℝ) * I)
    have ht' : cexp (u + α * I) = t'⁻¹ := by
      simp only [t', ← Complex.exp_neg]; congr 1; push_cast; ring
    have hα' : |(-α)| ≤ β := by rwa [abs_neg]
    have hre : 0 < t'.re := by
      rw [re_cexp_add_mul_I]
      have : 0 < Real.cos (-α) := by
        rw [Real.cos_neg]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_le.1 hα, Real.pi_pos],
          by linarith [abs_le.1 hα, Real.pi_pos]⟩
      positivity
    have hn' : ‖t'‖ = Real.exp (-u) := norm_cexp_add_mul_I _ _
    have h1 : 1 ≤ ‖t'‖ := by rw [hn']; exact Real.one_le_exp (by linarith)
    rw [ht', hfe k t' hre]
    have hsum : ‖∑ j, W k j * f j t'‖ ≤
        Wn * (A' * (1 + ‖t'‖) * Real.exp (-(c * ‖t'‖))) := by
      refine (norm_sum_le _ _).trans ?_
      have hrow : ∑ j, ‖W k j‖ ≤ Wn := by
        have := Finset.single_le_sum (f := fun k ↦ ∑ j, ‖W k j‖)
          (fun i _ ↦ by positivity) (Finset.mem_univ k)
        exact this
      calc ∑ j, ‖W k j * f j t'‖ ≤ ∑ j, ‖W k j‖ * (A' * (1 + ‖t'‖) *
            Real.exp (-(c * ‖t'‖))) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hdec' j t' (hsec _ _ hα') h1) (norm_nonneg _)
        _ = (∑ j, ‖W k j‖) * (A' * (1 + ‖t'‖) * Real.exp (-(c * ‖t'‖))) := by
            rw [Finset.sum_mul]
        _ ≤ Wn * (A' * (1 + ‖t'‖) * Real.exp (-(c * ‖t'‖))) :=
            mul_le_mul_of_nonneg_right hrow (by have := le_max_right A 0; positivity)
    rw [hn'] at hsum
    have hu' : 0 ≤ -u := by linarith
    have key := exp_neg_mul_exp_mul_le (X := X + 2) hc hu'
    have hE : 1 + Real.exp (-u) ≤ 2 * Real.exp (-u) := by linarith [Real.one_le_exp hu']
    have hA : 0 ≤ A' := le_max_right A 0
    calc ‖ε * t' * ∑ j, W k j * f j t'‖ * Real.exp (x * u)
        = Real.exp (-u) * ‖∑ j, W k j * f j t'‖ * Real.exp (x * u) := by
          rw [norm_mul, norm_mul, hε, hn', one_mul]
      _ ≤ Real.exp (-u) * (Wn * (A' * (2 * Real.exp (-u)) * Real.exp (-(c * Real.exp (-u))))) *
          Real.exp (X * (-u)) := by
          rw [abs_of_nonpos hu] at hxu
          have hsum' : ‖∑ j, W k j * f j t'‖ ≤
              Wn * (A' * (2 * Real.exp (-u)) * Real.exp (-(c * Real.exp (-u)))) :=
            hsum.trans (by gcongr)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsum' (Real.exp_pos _).le) hxu
            (Real.exp_pos _).le (by positivity)
      _ = 2 * A' * Wn * (Real.exp (-(c * Real.exp (-u))) * Real.exp ((X + 2) * (-u))) := by
          rw [show (X + 2) * -u = X * -u + -u + -u by ring, Real.exp_add, Real.exp_add]; ring
      _ ≤ 2 * A' * Wn * ((N₂.factorial / c ^ N₂) * Real.exp (-(-u))) := by gcongr
      _ ≤ C * Real.exp (-|u|) := by
          rw [abs_of_nonpos hu]
          have : 2 * A' * Wn * (N₂.factorial / c ^ N₂) ≤ C := by
            simp only [C]
            have hA2 : 0 ≤ 2 * A' := by positivity
            nlinarith [mul_nonneg hA2 hF1, mul_nonneg hA2 hF2, mul_nonneg (mul_nonneg hA2 hF1) hWn,
              mul_nonneg (mul_nonneg hA2 hF2) hWn]
          nlinarith [Real.exp_pos (-(-u))]

/-- **Vertical decay of Mellin transforms**: as `mellin_bound_of_two_sided`, with the rays
`|arg t| ≤ β` and the bound `Ke^{−β|Im ρ|}`. -/
theorem mellin_bound_of_two_sided_angle {f : ℂ → ℂ} {β : ℝ} (hβ0 : 0 < β) (hβ : β < π / 2)
    (hd : DifferentiableOn ℂ f {t | 0 < t.re})
    (h2 : ∀ X, ∃ C : ℝ, ∀ (u α x : ℝ), |α| ≤ β → |x| ≤ X →
      ‖f (cexp (u + α * I))‖ * Real.exp (x * u) ≤ C * Real.exp (-|u|)) (X : ℝ) :
    ∃ K : ℝ, ∀ ρ : ℂ, |ρ.re| ≤ X →
      ‖mellin (fun t : ℝ ↦ f t) ρ‖ ≤ K * Real.exp (-(β * |ρ.im|)) := by
  obtain ⟨C, hC⟩ := h2 X
  refine ⟨2 * C, fun ρ hρ ↦ ?_⟩
  have hdiff : ∀ θ : ℝ, |θ| ≤ β → ∀ w : ℂ, w.im ∈ [[0, θ]] →
      DifferentiableAt ℂ f (cexp w) := by
    intro θ hθ w hw
    have hw' : |w.im| ≤ β := by
      rcases le_total 0 θ with h0 | h0
      · rw [uIcc_of_le h0] at hw; rw [abs_le]; constructor <;> linarith [hw.1, hw.2,
          abs_le.1 hθ]
      · rw [uIcc_of_ge h0] at hw; rw [abs_le]; constructor <;> linarith [hw.1, hw.2,
          abs_le.1 hθ]
    refine hd.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds ?_)
    simp only [mem_setOf_eq, Complex.exp_re]
    have : 0 < Real.cos w.im := Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_le.1 hw',
      Real.pi_pos], by linarith [abs_le.1 hw', Real.pi_pos]⟩
    positivity
  have hbd : ∀ θ : ℝ, |θ| ≤ β → ∀ u : ℝ, ∀ α ∈ [[0, θ]],
      ‖f (cexp (u + α * I))‖ * Real.exp (ρ.re * u) ≤ C * Real.exp (-(1 * |u|)) := by
    intro θ hθ u α hα
    have hα' : |α| ≤ β := by
      rcases le_total 0 θ with h0 | h0
      · rw [uIcc_of_le h0] at hα; rw [abs_le]; constructor <;> linarith [hα.1, hα.2,
          abs_le.1 hθ]
      · rw [uIcc_of_ge h0] at hα; rw [abs_le]; constructor <;> linarith [hα.1, hα.2,
          abs_le.1 hθ]
    rw [one_mul]; exact hC u α ρ.re hα' hρ
  rcases le_total 0 ρ.im with him | him
  · have := norm_mellin_le_of_rotate one_pos (hdiff β (by rw [abs_of_pos hβ0]))
      (hbd β (by rw [abs_of_pos hβ0]))
    rw [abs_of_nonneg him]
    calc _ ≤ Real.exp (-(β * ρ.im)) * (2 * C / 1) := this
      _ = _ := by ring_nf
  · have := norm_mellin_le_of_rotate one_pos (hdiff (-β) (by rw [abs_neg, abs_of_pos hβ0]))
      (hbd (-β) (by rw [abs_neg, abs_of_pos hβ0]))
    rw [abs_of_nonpos him]
    calc _ ≤ Real.exp (-(-β * ρ.im)) * (2 * C / 1) := this
      _ = _ := by ring_nf

/-- **Vertical decay of Mellin transforms at angle `β`** under a functional equation. -/
theorem mellin_decay_angle {ι : Type*} [Fintype ι] (f : ι → ℂ → ℂ) (W : Matrix ι ι ℂ) {ε : ℂ}
    (hε : ‖ε‖ = 1) {β : ℝ} (hβ0 : 0 < β) (hβ : β < π / 2)
    (hd : ∀ k, DifferentiableOn ℂ (f k) {t | 0 < t.re})
    (hdec : ∀ k, ∃ A c : ℝ, 0 < c ∧ ∀ t : ℂ, Real.cos β * ‖t‖ ≤ t.re → 1 ≤ ‖t‖ →
      ‖f k t‖ ≤ A * (1 + ‖t‖) * Real.exp (-(c * ‖t‖)))
    (hfe : ∀ k (y : ℝ), 0 < y → f k ((y : ℂ)⁻¹) = ε * y * ∑ j, W k j * f j y) (X : ℝ) :
    ∃ K : ℝ, ∀ k ρ, |ρ.re| ≤ X →
      ‖mellin (fun t : ℝ ↦ f k t) ρ‖ ≤ K * Real.exp (-(β * |ρ.im|)) := by
  have hU : IsOpen {t : ℂ | 0 < t.re} := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected {t : ℂ | 0 < t.re} :=
    (convex_halfSpace_re_gt 0).isPreconnected
  have hfe' : ∀ k t, 0 < t.re → f k t⁻¹ = ε * t * ∑ j, W k j * f j t := by
    intro k
    have hinv : DifferentiableOn ℂ (fun t ↦ f k t⁻¹) {t | 0 < t.re} := by
      refine (hd k).comp (differentiableOn_inv.mono fun t (ht : 0 < t.re) ↦ ?_) fun t ht ↦ ?_
      · exact fun h ↦ by simp [h] at ht
      · simp only [mem_setOf_eq, inv_re] at ht ⊢
        exact div_pos ht (normSq_pos.2 fun h ↦ by simp [h] at ht)
    have hrhs : DifferentiableOn ℂ (fun t ↦ ε * t * ∑ j, W k j * f j t) {t | 0 < t.re} :=
      ((differentiableOn_const ε).mul differentiableOn_id).mul
        (DifferentiableOn.fun_sum fun j _ ↦ (differentiableOn_const _).mul (hd j))
    have := eqOn_of_seq hU hUc hinv hrhs (z₀ := 1) (v := 1) (by simp) one_ne_zero
      (fun n ↦ by
        have hy : (0 : ℝ) < 1 + 1 / (n + 1) := by positivity
        have := hfe k (1 + 1 / (n + 1)) hy
        push_cast at this
        simpa using this)
    exact fun t ht ↦ this ht
  obtain ⟨A, c, hc, hb⟩ := exists_common_decay
    (P := fun t ↦ Real.cos β * ‖t‖ ≤ t.re ∧ 1 ≤ ‖t‖) (fun k ↦ by
      obtain ⟨A, c, hc, h⟩ := hdec k; exact ⟨A, c, hc, fun t ht ↦ h t ht.1 ht.2⟩)
  have h2 := fun X ↦ two_sided_of_funcEq_angle f W hβ0 hβ hε hfe' hc
    (fun k t h1 h2 ↦ hb k t ⟨h1, h2⟩) X
  have hK : ∀ k, ∃ K : ℝ, ∀ ρ : ℂ, |ρ.re| ≤ X →
      ‖mellin (fun t : ℝ ↦ f k t) ρ‖ ≤ K * Real.exp (-(β * |ρ.im|)) := fun k ↦
    mellin_bound_of_two_sided_angle hβ0 hβ (hd k) (fun X ↦ by
      obtain ⟨C, hC⟩ := h2 X; exact ⟨C, fun u α x hα hx ↦ hC k u α x hα hx⟩) X
  choose K hK using hK
  refine ⟨∑ k, max (K k) 0, fun k ρ hρ ↦ (hK k ρ hρ).trans ?_⟩
  gcongr
  exact (le_max_left _ _).trans (Finset.single_le_sum (f := fun k ↦ max (K k) 0)
    (fun i _ ↦ le_max_right _ _) (Finset.mem_univ k))

section L

variable {ι J : Type*} [Fintype ι] [Countable J] [DecidableEq ι] {D : ι → MaassCoeffs J}
  {s : ℂ} {W : Matrix ι ι ℂ}

lemma cos_pos_of_angle {β : ℝ} (hβ0 : 0 < β) (hβ : β < π / 2) : 0 < Real.cos β :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith, hβ⟩

theorem decay_maassPhi0_angle (D : ι → MaassCoeffs J) (ν : ℂ) {β : ℝ} (hβ0 : 0 < β)
    (hβ : β < π / 2) (k : ι) : ∃ A c : ℝ, 0 < c ∧ ∀ t : ℂ,
    Real.cos β * ‖t‖ ≤ t.re → 1 ≤ ‖t‖ →
      ‖maassPhi0 D ν k t‖ ≤ A * (1 + ‖t‖) * Real.exp (-(c * ‖t‖)) := by
  have hκ := cos_pos_of_angle hβ0 hβ
  obtain ⟨A, hA, h⟩ := (D k).norm_besselSum_le _ (weight_one_le (D k)) ν hκ
  refine ⟨A, π * Real.cos β * (D k).δ, by have := (D k).hδ; positivity,
    fun t ht h1 ↦ (h t ht h1).trans ?_⟩
  have : A ≤ A * (1 + ‖t‖) := le_mul_of_one_le_right hA (by linarith [norm_nonneg t])
  exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le

theorem decay_maassPhi1_angle (D : ι → MaassCoeffs J) (ν : ℂ) {β : ℝ} (hβ0 : 0 < β)
    (hβ : β < π / 2) (k : ι) : ∃ A c : ℝ, 0 < c ∧ ∀ t : ℂ,
    Real.cos β * ‖t‖ ≤ t.re → 1 ≤ ‖t‖ →
      ‖maassPhi1 D ν k t‖ ≤ A * (1 + ‖t‖) * Real.exp (-(c * ‖t‖)) := by
  have hκ := cos_pos_of_angle hβ0 hβ
  obtain ⟨A, hA, h⟩ := (D k).norm_besselSum_le _ (weight_lam_le (D k)) ν hκ
  refine ⟨A, π * Real.cos β * (D k).δ, by have := (D k).hδ; positivity,
    fun t ht h1 ↦ ?_⟩
  rw [maassPhi1, norm_mul]
  calc ‖t‖ * ‖(D k).besselSum _ ν t‖
      ≤ ‖t‖ * (A * Real.exp (-(π * Real.cos β * (D k).δ * ‖t‖))) := by
        gcongr; exact h t ht h1
    _ ≤ (1 + ‖t‖) * (A * Real.exp (-(π * Real.cos β * (D k).δ * ‖t‖))) := by
        gcongr; linarith
    _ = _ := by ring

/-- **`L₀`, `L₁` decay like `e^{−β|Im ρ|}`** in vertical strips, for every `β < π/2`. -/
theorem maassL_decay_angle (h : MaassFE D s W) {β : ℝ} (hβ0 : 0 < β) (hβ : β < π / 2)
    (X : ℝ) : ∃ K : ℝ, ∀ k ρ, |ρ.re| ≤ X →
      ‖maassL0 D s k ρ‖ ≤ K * Real.exp (-(β * |ρ.im|)) ∧
      ‖maassL1 D s k ρ‖ ≤ K * Real.exp (-(β * |ρ.im|)) := by
  obtain ⟨K0, h0⟩ := mellin_decay_angle (maassPhi0 D (s - 1 / 2)) W (by simp) hβ0 hβ
    (differentiableOn_maassPhi0 D _) (decay_maassPhi0_angle D _ hβ0 hβ) h.1 X
  obtain ⟨K1, h1⟩ := mellin_decay_angle (maassPhi1 D (s - 1 / 2)) W (by simp) hβ0 hβ
    (differentiableOn_maassPhi1 D _) (decay_maassPhi1_angle D _ hβ0 hβ) h.2 X
  refine ⟨max K0 K1, fun k ρ hρ ↦ ⟨(h0 k ρ hρ).trans ?_, (h1 k ρ hρ).trans ?_⟩⟩ <;>
    exact mul_le_mul_of_nonneg_right (by simp) (Real.exp_pos _).le

end L

end QSeries.Analytic
