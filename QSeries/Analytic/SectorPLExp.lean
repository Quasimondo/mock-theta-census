module

public import QSeries.Analytic.SectorStripPL
public import QSeries.Analytic.RaySectorExp
import Mathlib.Tactic

/-!
# Exponential decay in a sector from exponential decay on its two rays

* `sector_exp_of_rays`: let `f` be holomorphic on the closed sector
  `{g + re^{iθ} : r ≥ 0, α ≤ θ ≤ α + β}` of opening `0 < β < π/2`, with `‖f‖ ≤ A·e^{B(1+r)²}` there
  and `‖f‖ ≤ C·e^{−κr}` on the two boundary rays (`κ > 0`). Then
  `‖f(g + ae^{iα} + ce^{i(α+β)})‖ ≤ C·e^{−κ'(a+c)}`, `κ′ = κ·cos(β/2)/2`, for all `a, c ≥ 0`
  (the form of the hypothesis of `ray_rotate_of_sector_bound_exp`). Proof: `sector_phragmen`
  for `f(z)·exp(κ(z − g)e^{−i(α+β/2)})`.
* `ray_rotate_of_rays`: the two ray integrals `∫₀^∞ f(g + re^{iα})e^{iα} dr` and
  `∫₀^∞ f(g + re^{i(α+β)})e^{i(α+β)} dr` exist and are equal under the same hypotheses, with the
  growth hypothesis as `‖f(z)‖ ≤ A·e^{B(1+‖z‖)²}` (`ray_rotate_of_sector_bound_exp`).
* `sector_coords`: `ae^{iα} + ce^{i(α+β)} = re^{iθ}` with `α ≤ θ ≤ α + β` and `r ≥ (a + c)/2`
  (`a, c ≥ 0`, `0 < β ≤ π/2`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace QSeries.Analytic

/-- The point `ae^{iα} + ce^{i(α+β)}` in polar form. -/
theorem sector_coords {α β a c : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ π / 2) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∃ r θ : ℝ, θ ∈ Icc α (α + β) ∧ (a + c) / 2 ≤ r ∧
      (a : ℂ) * cexp (α * I) + c * cexp ((α + β : ℝ) * I) = r * cexp (θ * I) := by
  have hpi := Real.pi_pos
  set x : ℂ := (a : ℂ) + c * cexp (β * I)
  have hxre : x.re = a + c * Real.cos β := by simp [x, exp_ofReal_mul_I_re]
  have hxim : x.im = c * Real.sin β := by simp [x, exp_ofReal_mul_I_im]
  have hs : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith)
  have hcb : 0 ≤ Real.cos β := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hβ1⟩
  have hnx : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hsc := Real.sin_sq_add_cos_sq β
  have hψ0 : 0 ≤ Complex.arg x := Complex.arg_nonneg_iff.2 (by rw [hxim]; positivity)
  have hψβ : Complex.arg x ≤ β := by
    by_cases hx0 : x = 0
    · rw [hx0, Complex.arg_zero]; exact hβ0.le
    rw [Complex.arg_of_im_nonneg_of_ne_zero (by rw [hxim]; positivity) hx0]
    have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have h1 : Real.cos β ≤ x.re / ‖x‖ := by
      rw [le_div_iff₀ hxp]
      have hre0 : 0 ≤ x.re := by rw [hxre]; positivity
      refine (pow_le_pow_iff_left₀ (by positivity) hre0 (by norm_num : 2 ≠ 0)).1 ?_
      rw [mul_pow, hnx, hxre, hxim]
      have key : (a + c * Real.cos β) ^ 2 - Real.cos β ^ 2 * ((a + c * Real.cos β) ^ 2 +
          (c * Real.sin β) ^ 2) = Real.sin β ^ 2 * (a ^ 2 + 2 * a * c * Real.cos β) := by
        linear_combination (-(a + c * Real.cos β) ^ 2) * hsc
      have : 0 ≤ Real.sin β ^ 2 * (a ^ 2 + 2 * a * c * Real.cos β) := by positivity
      linarith
    calc Real.arccos (x.re / ‖x‖) ≤ Real.arccos (Real.cos β) := Real.arccos_le_arccos h1
      _ = β := Real.arccos_cos hβ0.le (by linarith)
  have hr : (a + c) / 2 ≤ ‖x‖ := by
    refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by norm_num : 2 ≠ 0)).1 ?_
    rw [hnx, hxre, hxim]
    have e2 : (a + c * Real.cos β) ^ 2 + (c * Real.sin β) ^ 2 =
        a ^ 2 + 2 * a * c * Real.cos β + c ^ 2 := by linear_combination c ^ 2 * hsc
    rw [e2]
    nlinarith [mul_nonneg (mul_nonneg ha hc) hcb, sq_nonneg (a - c)]
  refine ⟨‖x‖, α + Complex.arg x, ⟨by linarith, by linarith⟩, hr, ?_⟩
  have e : (a : ℂ) * cexp (α * I) + c * cexp ((α + β : ℝ) * I) = cexp (α * I) * x := by
    simp only [x]; push_cast; rw [add_mul, Complex.exp_add]; ring
  rw [e]
  nth_rewrite 1 [← Complex.norm_mul_exp_arg_mul_I x]
  push_cast
  rw [add_mul, Complex.exp_add]; ring

/-- **Exponential decay in a sector** of opening `β < π/2` from exponential decay on its two
boundary rays and growth `A·e^{B(1+r)²}` inside. -/
theorem sector_exp_of_rays {f : ℂ → ℂ} {g : ℂ} {α β A B C κ : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2)
    (hκ : 0 < κ) (hB : 0 ≤ B)
    (hd : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc α (α + β), DifferentiableAt ℂ f (g + r * cexp (θ * I)))
    (hgrow : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc α (α + β),
      ‖f (g + r * cexp (θ * I))‖ ≤ A * Real.exp (B * (1 + r) ^ 2))
    (h1 : ∀ r : ℝ, 0 ≤ r → ‖f (g + r * cexp (α * I))‖ ≤ C * Real.exp (-(κ * r)))
    (h2 : ∀ r : ℝ, 0 ≤ r → ‖f (g + r * cexp ((α + β : ℝ) * I))‖ ≤ C * Real.exp (-(κ * r))) :
    ∀ a c : ℝ, 0 ≤ a → 0 ≤ c →
      ‖f (g + a * cexp (α * I) + c * cexp ((α + β : ℝ) * I))‖ ≤
        C * Real.exp (-(κ * Real.cos (β / 2) / 2 * (a + c))) := by
  have hpi := Real.pi_pos
  set m : ℝ := α + β / 2
  set fac : ℂ → ℂ := fun z ↦ cexp (κ * ((z - g) * cexp (-((m : ℂ) * I))))
  set h : ℂ → ℂ := fun z ↦ f z * fac z
  have hfac : ∀ r θ : ℝ, ‖fac (g + r * cexp (θ * I))‖ = Real.exp (κ * (r * Real.cos (θ - m))) := by
    intro r θ
    simp only [fac]
    have e1 : cexp (θ * I) * cexp (-((m : ℂ) * I)) = cexp (((θ - m : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [norm_exp, add_sub_cancel_left, mul_assoc (r : ℂ), e1,
      show (κ : ℂ) * ((r : ℂ) * cexp (((θ - m : ℝ) : ℂ) * I)) =
        ((κ * r : ℝ) : ℂ) * cexp (((θ - m : ℝ) : ℂ) * I) by push_cast; ring, re_ofReal_mul,
      exp_ofReal_mul_I_re]
    ring
  have hcos : ∀ θ ∈ Icc α (α + β), Real.cos (β / 2) ≤ Real.cos (θ - m) := by
    intro θ hθ
    rw [← Real.cos_abs (θ - m)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
      (abs_le.2 ⟨by simp only [m]; linarith [hθ.1], by simp only [m]; linarith [hθ.2]⟩)
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (h1 0 le_rfl); simp at this; linarith
  have hdh : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc α (α + β), DifferentiableAt ℂ h (g + r * cexp (θ * I)) :=
    fun r hr θ hθ ↦ (hd r hr θ hθ).mul (by simp only [fac]; fun_prop)
  have hgr : ∀ r : ℝ, 0 < r → ∀ θ ∈ Icc α (α + β),
      ‖h (g + r * cexp (θ * I))‖ ≤
        A * Real.exp (2 * B + κ) * Real.exp ((2 * B + κ) * r ^ (2 : ℝ)) := by
    intro r hr θ hθ
    rw [Real.rpow_two]
    simp only [h]
    rw [norm_mul, hfac]
    have hA0 : 0 ≤ A := by
      have := (norm_nonneg _).trans (hgrow r hr.le θ hθ)
      by_contra hA; push_neg at hA
      have : A * Real.exp (B * (1 + r) ^ 2) < 0 := mul_neg_of_neg_of_pos hA (Real.exp_pos _)
      linarith
    have e1 : κ * (r * Real.cos (θ - m)) ≤ κ + κ * r ^ 2 := by
      have : r * Real.cos (θ - m) ≤ r := by nlinarith [Real.cos_le_one (θ - m)]
      nlinarith [sq_nonneg (r - 1 / 2)]
    have e2 : B * (1 + r) ^ 2 ≤ 2 * B + 2 * B * r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
    calc ‖f (g + r * cexp (θ * I))‖ * Real.exp (κ * (r * Real.cos (θ - m)))
        ≤ A * Real.exp (B * (1 + r) ^ 2) * Real.exp (κ + κ * r ^ 2) := by
          gcongr; exact hgrow r hr.le θ hθ
      _ ≤ A * Real.exp (2 * B + 2 * B * r ^ 2) * Real.exp (κ + κ * r ^ 2) := by gcongr
      _ = A * Real.exp (2 * B + κ) * Real.exp ((2 * B + κ) * r ^ 2) := by
          simp only [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hb1 : ∀ r : ℝ, 0 ≤ r → ‖h (g + r * cexp (α * I))‖ ≤ C := by
    intro r hr
    simp only [h]
    rw [norm_mul, hfac]
    have : Real.cos (α - m) ≤ 1 := Real.cos_le_one _
    calc ‖f (g + r * cexp (α * I))‖ * Real.exp (κ * (r * Real.cos (α - m)))
        ≤ C * Real.exp (-(κ * r)) * Real.exp (κ * r) := by
          gcongr
          · exact h1 r hr
          · nlinarith
      _ = C := by rw [mul_assoc, ← Real.exp_add]; simp
  have hb2 : ∀ r : ℝ, 0 ≤ r → ‖h (g + r * cexp ((α + β : ℝ) * I))‖ ≤ C := by
    intro r hr
    simp only [h]
    rw [norm_mul, hfac]
    have : Real.cos (α + β - m) ≤ 1 := Real.cos_le_one _
    calc ‖f (g + r * cexp ((α + β : ℝ) * I))‖ * Real.exp (κ * (r * Real.cos (α + β - m)))
        ≤ C * Real.exp (-(κ * r)) * Real.exp (κ * r) := by
          gcongr
          · exact h2 r hr
          · nlinarith
      _ = C := by rw [mul_assoc, ← Real.exp_add]; simp
  have hPL := sector_phragmen (f := h) (z₀ := g) (α := α) (β := α + β) (c := 2)
    (by linarith) (by norm_num)
    (by rw [show α + β - α = β by ring, lt_div_iff₀ hβ0]; linarith) hdh hgr hb1
    (by simpa using hb2)
  intro a c ha hc
  obtain ⟨r, θ, hθ, hr, he⟩ := sector_coords (α := α) hβ0 hβ1.le ha hc
  have hr0 : 0 ≤ r := le_trans (by linarith) hr
  rw [add_assoc, he]
  have hg := hPL r hr0 θ hθ
  simp only [h] at hg
  rw [norm_mul, hfac] at hg
  have hpos := Real.exp_pos (κ * (r * Real.cos (θ - m)))
  have hF : ‖f (g + r * cexp (θ * I))‖ ≤ C * Real.exp (-(κ * (r * Real.cos (θ - m)))) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hpos]; exact hg
  refine hF.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0)
  have hc1 := hcos θ hθ
  have hc2 : 0 ≤ Real.cos (β / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have : κ * Real.cos (β / 2) / 2 * (a + c) ≤ κ * (r * Real.cos (θ - m)) := by
    have h3 : (a + c) / 2 * Real.cos (β / 2) ≤ r * Real.cos (θ - m) :=
      mul_le_mul hr hc1 hc2 hr0
    nlinarith
  linarith

/-- **Rotating a ray** through a sector of opening `β < π/2`, given exponential decay on the two
rays and growth `A·e^{B(1+‖z‖)²}` in the sector. -/
theorem ray_rotate_of_rays {f : ℂ → ℂ} {g : ℂ} {α β A B C κ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < π / 2) (hκ : 0 < κ) (hB : 0 ≤ B)
    (hd : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc α (α + β), DifferentiableAt ℂ f (g + r * cexp (θ * I)))
    (hgrow : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc α (α + β),
      ‖f (g + r * cexp (θ * I))‖ ≤ A * Real.exp (B * (1 + ‖g + r * cexp (θ * I)‖) ^ 2))
    (h1 : ∀ r : ℝ, 0 ≤ r → ‖f (g + r * cexp (α * I))‖ ≤ C * Real.exp (-(κ * r)))
    (h2 : ∀ r : ℝ, 0 ≤ r → ‖f (g + r * cexp ((α + β : ℝ) * I))‖ ≤ C * Real.exp (-(κ * r))) :
    IntegrableOn (fun r : ℝ ↦ f (g + r * cexp (α * I)) * cexp (α * I)) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ f (g + r * cexp ((α + β : ℝ) * I)) * cexp ((α + β : ℝ) * I))
        (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), f (g + r * cexp (α * I)) * cexp (α * I) =
        ∫ r in Ioi (0 : ℝ), f (g + r * cexp ((α + β : ℝ) * I)) * cexp ((α + β : ℝ) * I) := by
  have hpi := Real.pi_pos
  have hg : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc α (α + β),
      ‖f (g + r * cexp (θ * I))‖ ≤ A * Real.exp (B * (1 + ‖g‖) ^ 2 * (1 + r) ^ 2) := by
    intro r hr θ hθ
    refine (hgrow r hr θ hθ).trans ?_
    have hA : 0 ≤ A := by
      have := (norm_nonneg _).trans (hgrow r hr θ hθ)
      by_contra hA; push_neg at hA
      have : A * Real.exp (B * (1 + ‖g + r * cexp (θ * I)‖) ^ 2) < 0 :=
        mul_neg_of_neg_of_pos hA (Real.exp_pos _)
      linarith
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA
    have hn : ‖g + r * cexp (θ * I)‖ ≤ ‖g‖ + r := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, norm_exp_ofReal_mul_I, mul_one]
    have h3 : 1 + ‖g + r * cexp (θ * I)‖ ≤ (1 + ‖g‖) * (1 + r) := by
      nlinarith [norm_nonneg g]
    have h4 : (1 + ‖g + r * cexp (θ * I)‖) ^ 2 ≤ ((1 + ‖g‖) * (1 + r)) ^ 2 := by
      gcongr
    calc B * (1 + ‖g + r * cexp (θ * I)‖) ^ 2 ≤ B * ((1 + ‖g‖) * (1 + r)) ^ 2 := by gcongr
      _ = _ := by ring
  have hs := sector_exp_of_rays hβ0 hβ1 hκ (by positivity) hd hg h1 h2
  have hc2 : 0 < Real.cos (β / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  exact ray_rotate_of_sector_bound_exp (R₀ := 0) (fun a ha c hc ↦ by
      obtain ⟨r, θ, hθ, hr, he⟩ := sector_coords (α := α) hβ0 hβ1.le ha hc
      rw [add_assoc, he]; exact hd r (le_trans (by linarith) hr) θ hθ)
    (by positivity : 0 < κ * Real.cos (β / 2) / 2) fun a c ha hc _ ↦ hs a c ha hc

end QSeries.Analytic
