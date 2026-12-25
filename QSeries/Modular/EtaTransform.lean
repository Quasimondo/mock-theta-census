module

public import QSeries.Modular.ThetaBounds
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.Tactic

/-!
# The transformation of Dedekind's `η` under `SL₂(ℤ)`

* `eta_pow_24_transform`: `η(γτ)²⁴ = (cτ + d)¹² η(τ)²⁴` (Mathlib's `Δ` is a level-1 form);
* `eta_transform`: for every `γ ∈ SL₂(ℤ)` there is `κ` with `κ²⁴ = 1` and
  `η(γτ) = κ (cτ + d)^{1/2} η(τ)` on `ℍ` (principal branch of the square root). The quotient
  `η(γτ)/((cτ + d)^{1/2} η(τ))` is holomorphic on `ℍ` with 24th power `1`, so it is constant;
* `eta_eq_qPochhammerInf`: `η(τ) = e^{2πiτ/24} (q; q)_∞`;
* `norm_eta_ge`: `‖η(w)‖ ≥ e^{−2} e^{−π Im w/12}` for `Im w ≥ 1`;
* `thetaD_eq_eta_cube`, `thetaLaw_multiplier`: `thetaD = −2πη³`, and the multiplier `J_γ` of
  `ϑ` is `ζ (cτ + d)^{1/2}` with `ζ⁸ = 1`.
-/

@[expose] public section

open Complex
open UpperHalfPlane hiding I
open scoped MatrixGroups Real

noncomputable section

namespace QSeries.Modular

/-- `η(γτ)²⁴ = (cτ + d)¹² η(τ)²⁴`. -/
theorem eta_pow_24_transform (γ : SL(2, ℤ)) (τ : ℍ) :
    ModularForm.eta ((γ • τ : ℍ) : ℂ) ^ 24 = dnm γ τ ^ 12 * ModularForm.eta τ ^ 24 := by
  have h := congrFun (SlashInvariantForm.slash_action_generators_SL2Z
    ModularForm.discriminant_S_invariant ModularForm.discriminant_T_invariant γ) τ
  rw [ModularForm.SL_slash_def] at h
  simp only [ModularForm.discriminant] at h
  have hd : UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ = dnm γ τ := by
    simp [UpperHalfPlane.denom, dnm]
  rw [hd] at h
  have hne := dnm_ne_zero γ τ
  rw [← h, zpow_neg, show dnm γ τ ^ 12 = dnm γ τ ^ (12 : ℤ) by norm_cast]
  field_simp

/-- The Möbius map as a function on `ℂ`. -/
def moeb (γ : SL(2, ℤ)) (z : ℂ) : ℂ := ((γ 0 0 : ℂ) * z + γ 0 1) / dnm γ z

lemma moeb_coe (γ : SL(2, ℤ)) (τ : ℍ) : moeb γ τ = ((γ • τ : ℍ) : ℂ) := (coe_smul_eq γ τ).symm

lemma differentiableAt_sqrt_dnm (γ : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (fun w ↦ dnm γ w ^ (1 / 2 : ℂ)) z := by
  by_cases hc : γ 1 0 = 0
  · simp only [dnm, hc, Int.cast_zero, zero_mul, zero_add]
    exact differentiableAt_const _
  · refine DifferentiableAt.cpow_const (by unfold dnm; fun_prop) ?_
    refine Or.inr ?_
    have hc' : ((γ 1 0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hc
    simp [dnm, hc', hz.ne']

lemma sqrt_dnm_sq (γ : SL(2, ℤ)) (z : ℂ) : (dnm γ z ^ (1 / 2 : ℂ)) ^ 2 = dnm γ z := by
  rw [one_div, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num]
  exact cpow_nat_inv_pow _ two_ne_zero

/-- **Transformation of `η`**: `η(γτ) = κ (cτ + d)^{1/2} η(τ)` with `κ²⁴ = 1`. -/
theorem eta_transform (γ : SL(2, ℤ)) : ∃ κ : ℂ, κ ^ 24 = 1 ∧ ∀ τ : ℍ,
    ModularForm.eta ((γ • τ : ℍ) : ℂ) = κ * dnm γ τ ^ (1 / 2 : ℂ) * ModularForm.eta τ := by
  set U := {z : ℂ | 0 < z.im}
  have hU : IsOpen U := isOpen_im_pos
  set r : ℂ → ℂ := fun z ↦
    ModularForm.eta (moeb γ z) / (dnm γ z ^ (1 / 2 : ℂ) * ModularForm.eta z)
  have hmoeb : ∀ z ∈ U, 0 < (moeb γ z).im := fun z hz ↦ by
    have h := moeb_coe γ ⟨z, hz⟩
    change moeb γ z = _ at h
    rw [h]; exact (γ • (⟨z, hz⟩ : ℍ)).im_pos
  have hsq0 : ∀ z ∈ U, dnm γ z ^ (1 / 2 : ℂ) ≠ 0 := fun z hz h0 ↦ by
    have := sqrt_dnm_sq γ z
    rw [h0, zero_pow two_ne_zero] at this
    exact dnm_ne_zero γ ⟨z, hz⟩ this.symm
  have hdiff : DifferentiableOn ℂ r U := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    have h1 : DifferentiableAt ℂ (moeb γ) z := by
      unfold moeb dnm
      refine DifferentiableAt.div (by fun_prop) (by fun_prop) ?_
      exact dnm_ne_zero γ ⟨z, hz⟩
    have h2 := (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (hmoeb z hz)).comp z h1
    exact h2.div ((differentiableAt_sqrt_dnm γ hz).mul
      (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz))
      (mul_ne_zero (hsq0 z hz) (ModularForm.eta_ne_zero hz))
  have hr24 : ∀ z ∈ U, r z ^ 24 = 1 := by
    intro z hz
    have h := eta_pow_24_transform γ ⟨z, hz⟩
    rw [← moeb_coe] at h
    have he := ModularForm.eta_ne_zero (show z ∈ UpperHalfPlane.upperHalfPlaneSet from hz)
    have hs : (dnm γ z ^ (1 / 2 : ℂ)) ^ 24 = dnm γ z ^ 12 := by
      rw [show 24 = 2 * 12 by norm_num, pow_mul, sqrt_dnm_sq]
    simp only [r]
    rw [div_pow, mul_pow, hs]
    change ModularForm.eta (moeb γ z) ^ 24 / _ = 1
    rw [h, div_self (mul_ne_zero (pow_ne_zero _ (dnm_ne_zero γ ⟨z, hz⟩)) (pow_ne_zero _ he))]
  have hderiv : U.EqOn (deriv r) 0 := by
    intro z hz
    have hr : HasDerivAt r (deriv r z) z := (hdiff.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have hp := hr.pow 24
    have hc : HasDerivAt (fun w ↦ r w ^ 24) 0 z := by
      refine (hasDerivAt_const z (1 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hz] with w hw
      exact hr24 w hw
    have := hp.unique hc
    have hrz : r z ≠ 0 := fun h0 ↦ by
      have := hr24 z hz; rw [h0, zero_pow (by norm_num)] at this; exact zero_ne_one this
    simpa [hrz] using this
  obtain ⟨κ, hκ⟩ := hU.exists_is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hdiff hderiv
  refine ⟨κ, ?_, fun τ ↦ ?_⟩
  · rw [← hκ (UpperHalfPlane.I : ℂ) (by simp [U])]
    exact hr24 _ (by simp [U])
  · have h := hκ τ τ.im_pos
    have he := ModularForm.eta_ne_zero τ.im_pos
    simp only [r, moeb_coe] at h
    rw [div_eq_iff (mul_ne_zero (hsq0 τ τ.im_pos) he)] at h
    rw [h]; ring

/-- `η(τ) = e^{2πiτ/24} (q; q)_∞`. -/
lemma eta_eq_qPochhammerInf {w : ℂ} (hw : 0 < w.im) :
    ModularForm.eta w = cexp (2 * π * I * w / 24) * qPochhammerInf (qOf w) (qOf w) := by
  rw [qPochhammerInf_qOf_eq_tprod hw, ModularForm.eta, Function.Periodic.qParam]
  push_cast; rfl

/-- `‖η(w)‖ ≥ e^{−2} e^{−π Im w/12}` for `Im w ≥ 1`. -/
lemma norm_eta_ge {w : ℂ} (hw : 1 ≤ w.im) :
    Real.exp (-2) * Real.exp (-(π * w.im / 12)) ≤ ‖ModularForm.eta w‖ := by
  rw [eta_eq_qPochhammerInf (by linarith), norm_mul, mul_comm (Real.exp (-2))]
  have hq := norm_qOf_le_half hw
  have h1 := exp_neg_two_le_norm_qPochhammerInf (z := qOf w) hq hq
  have h2 : ‖cexp (2 * π * I * w / 24)‖ = Real.exp (-(π * w.im / 12)) := by
    rw [Complex.norm_exp]; congr 1; simp [mul_re, mul_im]; ring
  rw [h2]
  gcongr

/-- `thetaD = −2πη³` on `ℍ`. -/
lemma thetaD_eq_eta_cube {w : ℂ} (hw : 0 < w.im) :
    thetaD w = -2 * π * ModularForm.eta w ^ 3 := by
  rw [thetaD, eta_eq_qPochhammerInf hw, mul_pow, ← Complex.exp_nat_mul]
  ring_nf

/-- **The theta multiplier is an 8th root of unity times `(cτ + d)^{1/2}`**: if `ϑ` satisfies
the law with multiplier `J` for `γ`, then `J(τ) = ζ (cτ + d)^{1/2}` with `ζ⁸ = 1`. -/
theorem thetaLaw_multiplier {γ : SL(2, ℤ)} {J : ℍ → ℂ} (h : ThetaLaw γ J) :
    ∃ ζ : ℂ, ζ ^ 8 = 1 ∧ ∀ τ : ℍ, J τ = ζ * dnm γ τ ^ (1 / 2 : ℂ) := by
  obtain ⟨κ, hκ, hη⟩ := eta_transform γ
  refine ⟨κ ^ 3, by rw [← pow_mul, hκ], fun τ ↦ ?_⟩
  have hD := thetaD_transform h τ
  rw [thetaD_eq_eta_cube (γ • τ).im_pos, thetaD_eq_eta_cube τ.im_pos, hη τ] at hD
  have he := ModularForm.eta_ne_zero τ.im_pos
  have hsq := sqrt_dnm_sq γ τ
  set r := dnm γ τ ^ (1 / 2 : ℂ)
  have hr : r ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hsq; exact dnm_ne_zero γ τ hsq.symm
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [← hsq] at hD
  have : r ^ 2 * (J τ - κ ^ 3 * r) * (2 * π * ModularForm.eta τ ^ 3) = 0 := by
    linear_combination hD
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h2) hr
    · exact sub_eq_zero.1 h2
  · exfalso
    have : (2 * π * ModularForm.eta τ ^ 3 : ℂ) ≠ 0 := by
      have := pow_ne_zero 3 he
      simp [hπ, this]
    exact this h1

end QSeries.Modular
