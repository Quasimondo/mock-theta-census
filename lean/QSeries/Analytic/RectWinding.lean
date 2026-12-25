module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic

/-!
# Winding numbers along the boundary of a rectangle

* `loopWinding γ`: the winding number around `0` of a closed continuous curve `γ : [0, 1] → ℂ∖{0}`,
  defined as `AddCircle.windingNumber` (Mathlib's fundamental group of the circle) of the loop
  `t ↦ arg γ(t)` in `Real.Angle = ℝ/2πℤ`; `loopWinding_eq_of_exp`: it is `(Im L(1) − Im L(0))/2π`
  for every continuous logarithm `L` of `γ`.
* `Rect`: a closed rectangle `[x₁, x₂] × [y₁, y₂]` with a marked interior point `c`; `Rect.loop`:
  its boundary traversed once counterclockwise, `t ↦ c + e^{2πit}/m(2πt)` with
  `m(θ) = max(cos θ/(x₂ − Re c), sin θ/(y₂ − Im c), −cos θ/(Re c − x₁), −sin θ/(Im c − y₁))`
  (`Rect.range_loop`: its range is exactly the boundary `Rect.bdry`).
* `rectWinding f R`: the winding number of `f` along `∂R` (`0` if `f` is not continuous or has a
  zero on `∂R`).
* `rectWinding_eq`: if `f = (u − c)ⁿ·g` on `∂R` with `g` continuous and zero-free on a simply
  connected open `U ⊇ R`, then `rectWinding f R = n`; `rectWinding_of_factor`: the same if
  `f = (u − c)ⁿ·g` with `f`, `g` continuous on an open `V ⊇ R`, `g(c) ≠ 0`, and `c` the only zero
  of `f` in `R` (a zero-free open rectangle `U` slightly larger than `R` is found by compactness).
-/

@[expose] public section

open Complex Set Metric Filter Topology
open scoped Real

noncomputable section

namespace QSeries.Analytic

local instance instFactTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The loop `t ↦ arg γ(t)` in `ℝ/2πℤ` of a closed curve `γ` in `ℂ∖{0}`. -/
def argLoop (γ : C(unitInterval, ℂ)) (hl : γ 0 = γ 1) (h0 : ∀ t, γ t ≠ 0) :
    Path ((arg (γ 0) : ℝ) : AddCircle (2 * π)) ((arg (γ 0) : ℝ) : AddCircle (2 * π)) where
  toFun t := ((arg (γ t) : ℝ) : AddCircle (2 * π))
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (Complex.continuousAt_arg_coe_angle (h0 t)).comp γ.continuous.continuousAt
  source' := rfl
  target' := by simp only [hl]

/-- **The winding number around `0`** of a closed continuous curve `γ : [0, 1] → ℂ∖{0}`. -/
def loopWinding (γ : C(unitInterval, ℂ)) (hl : γ 0 = γ 1) (h0 : ∀ t, γ t ≠ 0) : ℤ :=
  AddCircle.windingNumber (.of (.mk (argLoop γ hl h0)))

/-- The winding number is the change of the imaginary part of a continuous logarithm, over `2π`. -/
theorem loopWinding_eq_of_exp (γ : C(unitInterval, ℂ)) (hl : γ 0 = γ 1) (h0 : ∀ t, γ t ≠ 0)
    (L : unitInterval → ℂ) (hL : Continuous L) (hexp : ∀ t, cexp (L t) = γ t) :
    (loopWinding γ hl h0 : ℝ) = ((L 1).im - (L 0).im) / (2 * π) := by
  refine AddCircle.windingNumber_eq_div (argLoop γ hl h0)
    ⟨fun t ↦ (L t).im, Complex.continuous_im.comp hL⟩ ?_
  funext t
  change ((L t).im : AddCircle (2 * π)) = ((arg (γ t) : ℝ) : AddCircle (2 * π))
  rw [← hexp t, Complex.arg_exp]
  exact (Real.Angle.coe_toIocMod _ _).symm

/-! ### Rectangles -/

/-- A closed rectangle `[x₁, x₂] × [y₁, y₂]` with a marked interior point `c`. -/
structure Rect where
  x₁ : ℝ
  x₂ : ℝ
  y₁ : ℝ
  y₂ : ℝ
  c : ℂ
  h₁ : x₁ < c.re
  h₂ : c.re < x₂
  h₃ : y₁ < c.im
  h₄ : c.im < y₂

namespace Rect

variable (R : Rect)

/-- The closed rectangle. -/
def closed : Set ℂ := {u | R.x₁ ≤ u.re ∧ u.re ≤ R.x₂ ∧ R.y₁ ≤ u.im ∧ u.im ≤ R.y₂}

/-- The open rectangle. -/
def interior : Set ℂ := {u | R.x₁ < u.re ∧ u.re < R.x₂ ∧ R.y₁ < u.im ∧ u.im < R.y₂}

/-- The boundary. -/
def bdry : Set ℂ := R.closed \ R.interior

/-- The reciprocal radius of the boundary in the direction `θ` seen from `c`. -/
def m (θ : ℝ) : ℝ :=
  max (max (Real.cos θ / (R.x₂ - R.c.re)) (Real.sin θ / (R.y₂ - R.c.im)))
    (max (-Real.cos θ / (R.c.re - R.x₁)) (-Real.sin θ / (R.c.im - R.y₁)))

lemma m_pos (θ : ℝ) : 0 < R.m θ := by
  have a1 : 0 < R.x₂ - R.c.re := by linarith [R.h₂]
  have a2 : 0 < R.y₂ - R.c.im := by linarith [R.h₄]
  have a3 : 0 < R.c.re - R.x₁ := by linarith [R.h₁]
  have a4 : 0 < R.c.im - R.y₁ := by linarith [R.h₃]
  unfold m
  rcases lt_trichotomy (Real.cos θ) 0 with h | h | h
  · exact lt_of_lt_of_le (div_pos (by linarith) a3) ((le_max_left _ _).trans (le_max_right _ _))
  · have hs := Real.sin_sq_add_cos_sq θ
    rw [h] at hs
    rcases lt_or_gt_of_ne (show Real.sin θ ≠ 0 by intro h0; rw [h0] at hs; norm_num at hs)
      with h' | h'
    · exact lt_of_lt_of_le (div_pos (by linarith) a4)
        ((le_max_right _ _).trans (le_max_right _ _))
    · exact lt_of_lt_of_le (div_pos h' a2) ((le_max_right _ _).trans (le_max_left _ _))
  · exact lt_of_lt_of_le (div_pos h a1) ((le_max_left _ _).trans (le_max_left _ _))

lemma continuous_m : Continuous R.m := by
  unfold m; fun_prop

/-- The boundary point in the direction `θ`. -/
def pt (θ : ℝ) : ℂ := R.c + cexp (θ * I) / (R.m θ : ℂ)

lemma pt_re (θ : ℝ) : (R.pt θ).re = R.c.re + Real.cos θ / R.m θ := by
  simp [pt, Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]

lemma pt_im (θ : ℝ) : (R.pt θ).im = R.c.im + Real.sin θ / R.m θ := by
  simp [pt, Complex.div_ofReal_im, Complex.exp_ofReal_mul_I_im]

lemma pt_mem_bdry (θ : ℝ) : R.pt θ ∈ R.bdry := by
  have hm := R.m_pos θ
  have a1 : 0 < R.x₂ - R.c.re := by linarith [R.h₂]
  have a2 : 0 < R.y₂ - R.c.im := by linarith [R.h₄]
  have a3 : 0 < R.c.re - R.x₁ := by linarith [R.h₁]
  have a4 : 0 < R.c.im - R.y₁ := by linarith [R.h₃]
  have k1 : Real.cos θ / (R.x₂ - R.c.re) ≤ R.m θ := (le_max_left _ _).trans (le_max_left _ _)
  have k2 : Real.sin θ / (R.y₂ - R.c.im) ≤ R.m θ := (le_max_right _ _).trans (le_max_left _ _)
  have k3 : -Real.cos θ / (R.c.re - R.x₁) ≤ R.m θ := (le_max_left _ _).trans (le_max_right _ _)
  have k4 : -Real.sin θ / (R.c.im - R.y₁) ≤ R.m θ := (le_max_right _ _).trans (le_max_right _ _)
  rw [div_le_iff₀ a1] at k1
  rw [div_le_iff₀ a2] at k2
  rw [div_le_iff₀ a3] at k3
  rw [div_le_iff₀ a4] at k4
  have e1 : Real.cos θ / R.m θ ≤ R.x₂ - R.c.re := by rw [div_le_iff₀ hm]; linarith
  have e2 : Real.sin θ / R.m θ ≤ R.y₂ - R.c.im := by rw [div_le_iff₀ hm]; linarith
  have e3 : -(R.c.re - R.x₁) ≤ Real.cos θ / R.m θ := by rw [le_div_iff₀ hm]; linarith
  have e4 : -(R.c.im - R.y₁) ≤ Real.sin θ / R.m θ := by rw [le_div_iff₀ hm]; linarith
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [pt_re]; linarith
  · rw [pt_re]; linarith
  · rw [pt_im]; linarith
  · rw [pt_im]; linarith
  · rintro ⟨i1, i2, i3, i4⟩
    rw [pt_re] at i1 i2
    rw [pt_im] at i3 i4
    have hc : R.m θ = Real.cos θ / (R.x₂ - R.c.re) ∨ R.m θ = Real.sin θ / (R.y₂ - R.c.im) ∨
        R.m θ = -Real.cos θ / (R.c.re - R.x₁) ∨ R.m θ = -Real.sin θ / (R.c.im - R.y₁) := by
      unfold m
      rcases max_choice (max (Real.cos θ / (R.x₂ - R.c.re)) (Real.sin θ / (R.y₂ - R.c.im)))
        (max (-Real.cos θ / (R.c.re - R.x₁)) (-Real.sin θ / (R.c.im - R.y₁))) with h | h
      · rcases max_choice (Real.cos θ / (R.x₂ - R.c.re)) (Real.sin θ / (R.y₂ - R.c.im))
          with h' | h'
        · exact Or.inl (h.trans h')
        · exact Or.inr (Or.inl (h.trans h'))
      · rcases max_choice (-Real.cos θ / (R.c.re - R.x₁)) (-Real.sin θ / (R.c.im - R.y₁))
          with h' | h'
        · exact Or.inr (Or.inr (Or.inl (h.trans h')))
        · exact Or.inr (Or.inr (Or.inr (h.trans h')))
    rcases hc with h | h | h | h
    · have : Real.cos θ / R.m θ = R.x₂ - R.c.re := by
        rw [div_eq_iff hm.ne', h]; field_simp
      linarith
    · have : Real.sin θ / R.m θ = R.y₂ - R.c.im := by
        rw [div_eq_iff hm.ne', h]; field_simp
      linarith
    · have : Real.cos θ / R.m θ = -(R.c.re - R.x₁) := by
        rw [div_eq_iff hm.ne', h]; field_simp
      linarith
    · have : Real.sin θ / R.m θ = -(R.c.im - R.y₁) := by
        rw [div_eq_iff hm.ne', h]; field_simp
      linarith

lemma pt_two_pi : R.pt (2 * π) = R.pt 0 := by
  have hm : R.m (2 * π) = R.m 0 := by simp [m]
  simp only [pt, hm]
  push_cast
  rw [Complex.exp_two_pi_mul_I, zero_mul, Complex.exp_zero]

lemma pt_ne (θ : ℝ) : R.pt θ ≠ R.c := by
  intro h
  have := congrArg (fun z ↦ z - R.c) h
  simp only [pt, add_sub_cancel_left, sub_self, div_eq_zero_iff, Complex.exp_ne_zero,
    false_or, Complex.ofReal_eq_zero] at this
  exact (R.m_pos θ).ne' this

/-- The boundary traversed once counterclockwise, as a map on `[0, 1]`. -/
def loop : C(unitInterval, ℂ) where
  toFun t := R.pt (2 * π * t)
  continuous_toFun := by
    have hm : Continuous fun t : unitInterval ↦ ((R.m (2 * π * t) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (R.continuous_m.comp (by fun_prop))
    unfold pt
    exact continuous_const.add ((by fun_prop : Continuous fun t : unitInterval ↦
      cexp (((2 * π * (t : ℝ) : ℝ) : ℂ) * I)).div hm fun t ↦ by
        exact_mod_cast (R.m_pos _).ne')

lemma loop_apply (t : unitInterval) : R.loop t = R.pt (2 * π * t) := rfl

lemma loop_closed : R.loop 0 = R.loop 1 := by
  simp only [loop_apply, Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one]
  exact R.pt_two_pi.symm

lemma loop_mem_bdry (t : unitInterval) : R.loop t ∈ R.bdry := R.pt_mem_bdry _

/-- The range of the loop is exactly the boundary of the rectangle. -/
theorem range_loop : range R.loop = R.bdry := by
  refine Subset.antisymm (range_subset_iff.2 R.loop_mem_bdry) ?_
  rintro w ⟨⟨w1, w2, w3, w4⟩, hwi⟩
  have a1 : 0 < R.x₂ - R.c.re := by linarith [R.h₂]
  have a2 : 0 < R.y₂ - R.c.im := by linarith [R.h₄]
  have a3 : 0 < R.c.re - R.x₁ := by linarith [R.h₁]
  have a4 : 0 < R.c.im - R.y₁ := by linarith [R.h₃]
  have hwc : w - R.c ≠ 0 := by
    intro h
    apply hwi
    rw [sub_eq_zero] at h
    rw [h]; exact ⟨R.h₁, R.h₂, R.h₃, R.h₄⟩
  set ρ := ‖w - R.c‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hwc
  set θ0 := arg (w - R.c)
  set θ := toIcoMod Real.two_pi_pos 0 θ0 with hθ
  have hθm := toIcoMod_mem_Ico Real.two_pi_pos 0 θ0
  rw [zero_add] at hθm
  have hθe : cexp (θ * I) = cexp (θ0 * I) := by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, θ = θ0 - n • (2 * π) :=
      ⟨toIcoDiv Real.two_pi_pos 0 θ0, by rw [hθ, toIcoMod]⟩
    rw [hn, zsmul_eq_mul]
    push_cast
    rw [sub_mul, Complex.exp_sub, show (n : ℂ) * (2 * π) * I = n * (2 * π * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, div_one]
  have hpol : w - R.c = (ρ : ℂ) * cexp (θ * I) := by
    rw [hθe, hρ]; exact (Complex.norm_mul_exp_arg_mul_I _).symm
  have hre : (w - R.c).re = ρ * Real.cos θ := by
    rw [hpol, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : (w - R.c).im = ρ * Real.sin θ := by
    rw [hpol, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  simp only [sub_re, sub_im] at hre him
  -- `m(θ) = 1/ρ`
  have hm : R.m θ = 1 / ρ := by
    have b1 : Real.cos θ / (R.x₂ - R.c.re) ≤ 1 / ρ := by
      rw [div_le_div_iff₀ a1 hρ0]; nlinarith
    have b2 : Real.sin θ / (R.y₂ - R.c.im) ≤ 1 / ρ := by
      rw [div_le_div_iff₀ a2 hρ0]; nlinarith
    have b3 : -Real.cos θ / (R.c.re - R.x₁) ≤ 1 / ρ := by
      rw [div_le_div_iff₀ a3 hρ0]; nlinarith
    have b4 : -Real.sin θ / (R.c.im - R.y₁) ≤ 1 / ρ := by
      rw [div_le_div_iff₀ a4 hρ0]; nlinarith
    refine le_antisymm (max_le (max_le b1 b2) (max_le b3 b4)) ?_
    simp only [Rect.interior, mem_setOf_eq, not_and_or, not_lt] at hwi
    rcases hwi with h | h | h | h
    · refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
      rw [div_le_div_iff₀ hρ0 a3]; nlinarith
    · refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _))
      rw [div_le_div_iff₀ hρ0 a1]; nlinarith
    · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
      rw [div_le_div_iff₀ hρ0 a4]; nlinarith
    · refine le_trans ?_ ((le_max_right _ _).trans (le_max_left _ _))
      rw [div_le_div_iff₀ hρ0 a2]; nlinarith
  refine ⟨⟨θ / (2 * π), div_nonneg hθm.1 Real.two_pi_pos.le,
    (div_le_one Real.two_pi_pos).2 hθm.2.le⟩, ?_⟩
  rw [loop_apply]
  change R.pt (2 * π * (θ / (2 * π))) = w
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', pt, hm]
  rw [show w = R.c + (ρ : ℂ) * cexp (θ * I) by rw [← hpol]; ring]
  push_cast
  field_simp

end Rect

/-- **The winding number of `f` along the boundary of `R`** (`0` if `f` is not continuous on
`∂R` or has a zero there). -/
def rectWinding (f : ℂ → ℂ) (R : Rect) : ℤ := by
  classical
  exact if h : ContinuousOn f R.bdry ∧ ∀ u ∈ R.bdry, f u ≠ 0 then
    loopWinding ⟨fun t ↦ f (R.loop t),
      h.1.comp_continuous R.loop.continuous R.loop_mem_bdry⟩
      (by simp only [ContinuousMap.coe_mk]; rw [R.loop_closed])
      (fun t ↦ h.2 _ (R.loop_mem_bdry t))
  else 0

/-- `f = (u − c)ⁿ·g` on `∂R` with `g` continuous and zero-free on a simply connected open set
`U ⊇ ∂R`: the winding number of `f` along `∂R` is `n`. -/
theorem rectWinding_eq {f g : ℂ → ℂ} (R : Rect) {U : Set ℂ} (n : ℕ) (hUo : IsOpen U)
    (hUs : IsSimplyConnected U) (hRU : R.bdry ⊆ U) (hgc : ContinuousOn g U)
    (hg0 : ∀ u ∈ U, g u ≠ 0) (hf : ∀ u ∈ R.bdry, f u = (u - R.c) ^ n * g u) :
    (ContinuousOn f R.bdry ∧ ∀ u ∈ R.bdry, f u ≠ 0) ∧ rectWinding f R = n := by
  have hcont : ContinuousOn f R.bdry := by
    refine ContinuousOn.congr (f := fun u ↦ (u - R.c) ^ n * g u) ?_ hf
    exact ((continuousOn_id.sub continuousOn_const).pow n).mul (hgc.mono hRU)
  have hne : ∀ u ∈ R.bdry, u ≠ R.c := by
    intro u hu h
    apply hu.2; rw [h]; exact ⟨R.h₁, R.h₂, R.h₃, R.h₄⟩
  have hnz : ∀ u ∈ R.bdry, f u ≠ 0 := by
    intro u hu
    rw [hf u hu]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 (hne u hu))) (hg0 u (hRU hu))
  refine ⟨⟨hcont, hnz⟩, ?_⟩
  unfold rectWinding
  rw [dif_pos ⟨hcont, hnz⟩]
  obtain ⟨Lg, hLc, hLe⟩ := Complex.exists_continuousOn_eqOn_exp_comp hUs hUo hgc
    (fun ⟨u, hu, h0⟩ ↦ hg0 u hu h0)
  set L : unitInterval → ℂ := fun t ↦ (n : ℂ) * (((2 * π * (t : ℝ) : ℝ) : ℂ) * I -
    ((Real.log (R.m (2 * π * t)) : ℝ) : ℂ)) + Lg (R.loop t)
  have hLcont : Continuous L := by
    have h1 : Continuous fun t : unitInterval ↦ Real.log (R.m (2 * π * t)) :=
      (R.continuous_m.comp (by fun_prop)).log fun t ↦ (R.m_pos _).ne'
    have h2 : Continuous fun t : unitInterval ↦ Lg (R.loop t) :=
      hLc.comp_continuous R.loop.continuous fun t ↦ hRU (R.loop_mem_bdry t)
    have h3 : Continuous fun t : unitInterval ↦ (((2 * π * (t : ℝ) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (by fun_prop)
    exact (continuous_const.mul ((h3.mul continuous_const).sub
      (Complex.continuous_ofReal.comp h1))).add h2
  have hexp : ∀ t, cexp (L t) = f (R.loop t) := by
    intro t
    have hm := R.m_pos (2 * π * t)
    rw [hf _ (R.loop_mem_bdry t)]
    simp only [L]
    have hg := hLe (hRU (R.loop_mem_bdry t))
    simp only [Function.comp_apply] at hg
    rw [Complex.exp_add, hg, R.loop_apply]
    congr 1
    rw [Rect.pt, add_sub_cancel_left, Complex.exp_nat_mul, Complex.exp_sub, ← Complex.ofReal_exp,
      Real.exp_log hm]
  set γ0 : C(unitInterval, ℂ) := ⟨fun t ↦ f (R.loop t),
    hcont.comp_continuous R.loop.continuous R.loop_mem_bdry⟩
  have hw := loopWinding_eq_of_exp γ0
    (by simp only [γ0, ContinuousMap.coe_mk]; rw [R.loop_closed])
    (fun t ↦ hnz _ (R.loop_mem_bdry t)) L hLcont hexp
  have hL1 : L 1 = (n : ℂ) * (((2 * π : ℝ) : ℂ) * I - ((Real.log (R.m (2 * π)) : ℝ) : ℂ)) +
      Lg (R.loop 0) := by
    simp only [L, Set.Icc.coe_one, mul_one]; rw [R.loop_closed]
  have hL0 : L 0 = (n : ℂ) * (0 - ((Real.log (R.m 0) : ℝ) : ℂ)) + Lg (R.loop 0) := by
    simp only [L, Set.Icc.coe_zero, mul_zero]; push_cast; ring
  have hm2 : R.m (2 * π) = R.m 0 := by simp [Rect.m]
  rw [hL1, hL0, hm2] at hw
  simp only [add_im, mul_im, natCast_re, natCast_im, sub_im, mul_im, ofReal_re, ofReal_im, I_re,
    I_im, zero_mul, sub_zero, zero_add, mul_one, zero_sub, neg_im, mul_zero, add_zero,
    zero_im] at hw
  have : ((n : ℝ) * (2 * π) + (Lg (R.loop 0)).im - ((n : ℝ) * -0 + (Lg (R.loop 0)).im)) /
      (2 * π) = n := by
    field_simp; ring
  rw [this] at hw
  exact_mod_cast hw

/-- **The winding number from the zero count.** `f = (u − c)ⁿ·g` on an open `V ⊇ R` with `f`, `g`
continuous on `V`, `g(c) ≠ 0`, and `c` the only zero of `f` in the closed rectangle: the winding
number of `f` along `∂R` is `n`. -/
theorem rectWinding_of_factor {f g : ℂ → ℂ} (R : Rect) {V : Set ℂ} (n : ℕ) (hV : IsOpen V)
    (hRV : R.closed ⊆ V) (hfc : ContinuousOn f V) (hgc : ContinuousOn g V)
    (hfg : ∀ u ∈ V, f u = (u - R.c) ^ n * g u) (hz : ∀ u ∈ R.closed, f u = 0 → u = R.c)
    (hgc0 : g R.c ≠ 0) :
    (ContinuousOn f R.bdry ∧ ∀ u ∈ R.bdry, f u ≠ 0) ∧ rectWinding f R = n := by
  -- a neighbourhood of `∂R` without zeros
  set W := V ∩ f ⁻¹' {0}ᶜ
  have hWo : IsOpen W := hfc.isOpen_inter_preimage hV isOpen_compl_singleton
  have hclosed : IsClosed R.closed :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const)))
  have hopen : IsOpen R.interior :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hcompact : IsCompact R.closed := by
    refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := |R.x₁| + |R.x₂| + |R.y₁| + |R.y₂|)).subset
      fun u hu ↦ ?_
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
    obtain ⟨h1, h2, h3, h4⟩ := hu
    have e1 : |u.re| ≤ |R.x₁| + |R.x₂| := by
      rw [abs_le]; constructor <;>
        cases abs_cases R.x₁ <;> cases abs_cases R.x₂ <;> linarith
    have e2 : |u.im| ≤ |R.y₁| + |R.y₂| := by
      rw [abs_le]; constructor <;>
        cases abs_cases R.y₁ <;> cases abs_cases R.y₂ <;> linarith
    linarith
  have hbc : IsCompact R.bdry := hcompact.diff hopen
  have hcin : R.c ∈ R.interior := ⟨R.h₁, R.h₂, R.h₃, R.h₄⟩
  have hbW : R.bdry ⊆ W := by
    intro u hu
    refine ⟨hRV hu.1, fun h0 ↦ ?_⟩
    have := hz u hu.1 h0
    exact hu.2 (this ▸ hcin)
  obtain ⟨δ, hδ, hth⟩ := hbc.exists_thickening_subset_open hWo hbW
  set ε := δ / 2
  have hε : 0 < ε := by positivity
  set U : Set ℂ := {u | R.x₁ - ε < u.re ∧ u.re < R.x₂ + ε ∧ R.y₁ - ε < u.im ∧ u.im < R.y₂ + ε}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hUc : Convex ℝ U :=
    (convex_halfSpace_re_gt _).inter ((convex_halfSpace_re_lt _).inter
      ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)))
  have hcU : R.c ∈ U := ⟨by linarith [R.h₁], by linarith [R.h₂], by linarith [R.h₃],
    by linarith [R.h₄]⟩
  have hUs : IsSimplyConnected U := by
    have := hUc.contractibleSpace ⟨R.c, hcU⟩
    change SimplyConnectedSpace U
    infer_instance
  -- every point of `U` off `R` is near `∂R`
  have hnear : ∀ u ∈ U, u ∉ R.closed → u ∈ W := by
    intro u hu hnot
    obtain ⟨u1, u2, u3, u4⟩ := hu
    set v : ℂ := ⟨max R.x₁ (min R.x₂ u.re), max R.y₁ (min R.y₂ u.im)⟩
    have hx12 : R.x₁ < R.x₂ := R.h₁.trans R.h₂
    have hy12 : R.y₁ < R.y₂ := R.h₃.trans R.h₄
    have hvc : v ∈ R.closed := by
      refine ⟨le_max_left _ _, max_le hx12.le (min_le_left _ _), le_max_left _ _,
        max_le hy12.le (min_le_left _ _)⟩
    have hvb : v ∈ R.bdry := by
      refine ⟨hvc, ?_⟩
      rintro ⟨i1, i2, i3, i4⟩
      apply hnot
      simp only [v] at i1 i2 i3 i4
      refine ⟨?_, ?_, ?_, ?_⟩
      · by_contra h; push_neg at h
        have : min R.x₂ u.re ≤ R.x₁ := (min_le_right _ _).trans h.le
        rw [max_eq_left this] at i1; linarith
      · by_contra h; push_neg at h
        rw [min_eq_left h.le, max_eq_right hx12.le] at i2; linarith
      · by_contra h; push_neg at h
        have : min R.y₂ u.im ≤ R.y₁ := (min_le_right _ _).trans h.le
        rw [max_eq_left this] at i3; linarith
      · by_contra h; push_neg at h
        rw [min_eq_left h.le, max_eq_right hy12.le] at i4; linarith
    have d1 : |u.re - v.re| < ε := by
      simp only [v]; rw [abs_lt]
      constructor
      · rcases le_total R.x₁ (min R.x₂ u.re) with h | h
        · rw [max_eq_right h]; have := min_le_right R.x₂ u.re; linarith
        · rw [max_eq_left h]; linarith
      · rcases le_total R.x₁ (min R.x₂ u.re) with h | h
        · rw [max_eq_right h]
          rcases le_total R.x₂ u.re with h' | h'
          · rw [min_eq_left h']; linarith
          · rw [min_eq_right h']; linarith
        · rw [max_eq_left h]
          have : u.re ≤ R.x₁ ∨ R.x₂ ≤ R.x₁ := by
            rcases le_total R.x₂ u.re with h' | h'
            · rw [min_eq_left h'] at h; right; exact h
            · rw [min_eq_right h'] at h; left; exact h
          rcases this with h'' | h''
          · linarith
          · linarith
    have d2 : |u.im - v.im| < ε := by
      simp only [v]; rw [abs_lt]
      constructor
      · rcases le_total R.y₁ (min R.y₂ u.im) with h | h
        · rw [max_eq_right h]; have := min_le_right R.y₂ u.im; linarith
        · rw [max_eq_left h]; linarith
      · rcases le_total R.y₁ (min R.y₂ u.im) with h | h
        · rw [max_eq_right h]
          rcases le_total R.y₂ u.im with h' | h'
          · rw [min_eq_left h']; linarith
          · rw [min_eq_right h']; linarith
        · rw [max_eq_left h]
          have : u.im ≤ R.y₁ ∨ R.y₂ ≤ R.y₁ := by
            rcases le_total R.y₂ u.im with h' | h'
            · rw [min_eq_left h'] at h; right; exact h
            · rw [min_eq_right h'] at h; left; exact h
          rcases this with h'' | h''
          · linarith
          · linarith
    have hd : dist u v < δ := by
      rw [Complex.dist_eq]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      simp only [sub_re, sub_im]
      have : 2 * ε = δ := by simp only [ε]; ring
      linarith
    exact hth (Metric.mem_thickening_iff.2 ⟨v, hvb, hd⟩)
  have hUV : U ⊆ V := by
    intro u hu
    by_cases h : u ∈ R.closed
    · exact hRV h
    · exact (hnear u hu h).1
  have hg0 : ∀ u ∈ U, g u ≠ 0 := by
    intro u hu h0
    have hf0 : f u = 0 := by rw [hfg u (hUV hu), h0, mul_zero]
    by_cases h : u ∈ R.closed
    · have := hz u h hf0
      rw [this] at h0; exact hgc0 h0
    · exact (hnear u hu h).2 hf0
  have hRU : R.bdry ⊆ U := by
    intro u hu
    obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := hu
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  exact rectWinding_eq R n hUo hUs hRU (hgc.mono hUV) hg0
    (fun u hu ↦ hfg u (hUV (hRU hu)))

end QSeries.Analytic
