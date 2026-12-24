module

public import MockTheta.N51GrowThm
public import MockTheta.N53V280B
public import MockTheta.N62GMain
import Mathlib.Tactic

/-!
# v22 Theorem 13 (b): the tilted contour `C′` of v22 §3, parametrised

Notation of v22 §1–§3: `w₀ = r₀ + iη₀` the growing saddle, `T = tan φ₁ > 0`,
`P = −πT + 2πi`. The contour `C′ = C₁′ ∪ C₂′ ∪ C₃ ∪ C₄ ∪ C₅` is parametrised by `s ∈ ℝ` with
the saddle at `s = 0` (`s₃ = η₀ − 2π − 1`, `s₂ = η₀ − π − 1`, `s₁ = η₀ − π`):

* `C₁′`: `P + (s − s₃)` for `s ≤ s₃` (the ray `r + 2πi`, `r ≤ −πT`);
* `C₂′`: `−(η − π)T + iη`, `η = η₀ − 1 − s`, on `[s₃, s₂]` (the segment from `P` to `iπ`);
* `C₃`: `iπ + r₀(s − s₂)` on `[s₂, s₁]`; `C₄`: `r₀ + i(η₀ − s)` on `[s₁, η₀]`;
  `C₅`: `r₀ + (s − η₀)` for `s ≥ η₀` (as in `N51.n51_gGam`).

* `n62_v_split`: the integral along `C′` as `−∫_{C₁′ reversed} + segInt f P (iπ) +
  segInt f (iπ) (iπ + r₀) + segInt f (iπ + r₀) r₀ + ∫_{r₀ + ℝ₊}`;
* `n62_v_mem`: at `r₀ = n46_r0 a`, `η₀ = n46_eta0 a`, `T = n53_vc_T a`, `γ(s) ∈ C′ = n53_vc_C a`;
* `n62_v_dist`: `|γ(s) − w₀| ≥ κ·|s|` for some `κ > 0`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real Interval

noncomputable section

namespace MockTheta.N62

open MockTheta.V189 MockTheta.N46 MockTheta.N51 MockTheta.N53 QSeries.Analytic

/-- The corner `P = −πT + 2πi`. -/
def n62_v_P (T : ℝ) : ℂ := ((-(π * T) : ℝ) : ℂ) + 2 * π * I

/-- The tilted contour `C′` of v22 §3, saddle `r₀ + iη₀` at `s = 0`. -/
def n62_v_gam (r₀ η₀ T : ℝ) (s : ℝ) : ℂ :=
  if s ≤ η₀ - 2 * π - 1 then ((-(π * T) + (s - (η₀ - 2 * π - 1)) : ℝ) : ℂ) + 2 * π * I
  else if s ≤ η₀ - π - 1 then ((-((η₀ - 1 - s - π) * T) : ℝ) : ℂ) + ((η₀ - 1 - s : ℝ) : ℂ) * I
  else if s ≤ η₀ - π then π * I + ((r₀ * (s - (η₀ - π - 1)) : ℝ) : ℂ)
  else if s ≤ η₀ then (r₀ : ℂ) + ((η₀ - s : ℝ) : ℂ) * I
  else (r₀ : ℂ) + ((s - η₀ : ℝ) : ℂ)

/-- The derivative of `n62_v_gam` (piecewise constant). -/
def n62_v_dgam (r₀ η₀ T : ℝ) (s : ℝ) : ℂ :=
  if s ≤ η₀ - 2 * π - 1 then 1
  else if s ≤ η₀ - π - 1 then (T : ℂ) - I
  else if s ≤ η₀ - π then (r₀ : ℂ)
  else if s ≤ η₀ then -I
  else 1

/-! ### The five pieces -/

section pieces

variable {r₀ η₀ T s : ℝ}

lemma n62_v_gam_C1 (h : s ≤ η₀ - 2 * π - 1) :
    n62_v_gam r₀ η₀ T s = ((-(π * T) + (s - (η₀ - 2 * π - 1)) : ℝ) : ℂ) + 2 * π * I ∧
      n62_v_dgam r₀ η₀ T s = 1 := by
  simp only [n62_v_gam, n62_v_dgam, h, ite_true, and_self]

lemma n62_v_gam_C2 (h1 : η₀ - 2 * π - 1 < s) (h2 : s ≤ η₀ - π - 1) :
    n62_v_gam r₀ η₀ T s =
      ((-((η₀ - 1 - s - π) * T) : ℝ) : ℂ) + ((η₀ - 1 - s : ℝ) : ℂ) * I ∧
      n62_v_dgam r₀ η₀ T s = (T : ℂ) - I := by
  simp only [n62_v_gam, n62_v_dgam, not_le.2 h1, h2, ite_true, ite_false, and_self]

lemma n62_v_gam_C3 (h1 : η₀ - π - 1 < s) (h2 : s ≤ η₀ - π) :
    n62_v_gam r₀ η₀ T s = π * I + ((r₀ * (s - (η₀ - π - 1)) : ℝ) : ℂ) ∧
      n62_v_dgam r₀ η₀ T s = (r₀ : ℂ) := by
  have h0 : ¬ s ≤ η₀ - 2 * π - 1 := fun h ↦ by linarith [Real.pi_pos]
  simp only [n62_v_gam, n62_v_dgam, h0, not_le.2 h1, h2, ite_true, ite_false, and_self]

lemma n62_v_gam_C4 (h1 : η₀ - π < s) (h2 : s ≤ η₀) :
    n62_v_gam r₀ η₀ T s = (r₀ : ℂ) + ((η₀ - s : ℝ) : ℂ) * I ∧ n62_v_dgam r₀ η₀ T s = -I := by
  have h0 : ¬ s ≤ η₀ - 2 * π - 1 := fun h ↦ by linarith [Real.pi_pos]
  have h0' : ¬ s ≤ η₀ - π - 1 := fun h ↦ by linarith
  simp only [n62_v_gam, n62_v_dgam, h0, h0', not_le.2 h1, h2, ite_true, ite_false, and_self]

lemma n62_v_gam_C5 (h : η₀ < s) :
    n62_v_gam r₀ η₀ T s = (r₀ : ℂ) + ((s - η₀ : ℝ) : ℂ) ∧ n62_v_dgam r₀ η₀ T s = 1 := by
  have hpi := Real.pi_pos
  have h0 : ¬ s ≤ η₀ - 2 * π - 1 := fun h' ↦ by linarith
  have h0' : ¬ s ≤ η₀ - π - 1 := fun h' ↦ by linarith
  have h0'' : ¬ s ≤ η₀ - π := fun h' ↦ by linarith
  simp only [n62_v_gam, n62_v_dgam, h0, h0', h0'', not_le.2 h, ite_false, and_self]

/-- Near the saddle: `γ(s) = r₀ + iη₀ − is`, `γ′ = −i` for `|s| ≤ η₀`, `|s| < π − η₀`. -/
lemma n62_v_gam_near (hs : |s| ≤ η₀) (hs' : |s| < π - η₀) :
    n62_v_gam r₀ η₀ T s = (r₀ : ℂ) + (η₀ : ℂ) * I - I * s ∧ n62_v_dgam r₀ η₀ T s = -I := by
  rw [abs_le] at hs
  rw [abs_lt] at hs'
  obtain ⟨e1, e2⟩ := n62_v_gam_C4 (r₀ := r₀) (η₀ := η₀) (T := T) (s := s) (by linarith)
    (by linarith)
  refine ⟨?_, e2⟩
  rw [e1]; push_cast; ring

end pieces

/-! ### Continuity, measurability, position -/

lemma n62_v_gam_cont (r₀ η₀ T : ℝ) : Continuous (n62_v_gam r₀ η₀ T) := by
  have hpi := Real.pi_pos
  unfold n62_v_gam
  refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (Continuous.if_le
    (by fun_prop) (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    ?_) continuous_id continuous_const ?_) continuous_id continuous_const ?_) continuous_id
    continuous_const ?_
  all_goals
    intro s hs; rw [hs]
    (try split_ifs) <;> first | (exfalso; linarith) | (push_cast; ring)

lemma n62_v_dgam_meas (r₀ η₀ T : ℝ) : Measurable (n62_v_dgam r₀ η₀ T) := by
  unfold n62_v_dgam
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    measurable_const)))

lemma n62_v_dgam_norm (r₀ η₀ T s : ℝ) : ‖n62_v_dgam r₀ η₀ T s‖ ≤ 1 + |r₀| + |T| := by
  have h1 : ‖(T : ℂ) - I‖ ≤ 1 + |T| := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Complex.norm_I, Real.norm_eq_abs]; linarith
  have hr := abs_nonneg r₀
  have hT := abs_nonneg T
  unfold n62_v_dgam
  split_ifs
  · rw [norm_one]; linarith
  · linarith
  · rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  · rw [norm_neg, Complex.norm_I]; linarith
  · rw [norm_one]; linarith

lemma n62_v_gam_im_nonneg {r₀ η₀ T : ℝ} (hη0 : 0 < η₀) (hη1 : η₀ < π) (s : ℝ) :
    0 ≤ (n62_v_gam r₀ η₀ T s).im := by
  have hpi := Real.pi_pos
  unfold n62_v_gam
  split_ifs with h1 h2 h3 h4
  all_goals simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, re_ofNat, im_ofNat,
    mul_re, mul_zero, mul_one, zero_mul, add_zero, zero_add, sub_zero, le_refl]
  all_goals first | positivity | linarith

/-! ### The contour integral split into its pieces -/

/-- **The integral along `C′`** split into the rays `C₁′`, `C₅` and the segments `C₂′`, `C₃`,
`C₄`, for `f` continuous on the closed upper half-plane with integrable rays. -/
theorem n62_v_split {f : ℂ → ℂ} {r₀ η₀ T : ℝ} (hη0 : 0 < η₀) (hη1 : η₀ < π)
    (hc : ∀ w : ℂ, 0 ≤ w.im → ContinuousAt f w)
    (h1 : IntegrableOn (fun r : ℝ ↦ f (n62_v_P T + r * (-1)) * (-1)) (Ioi 0))
    (h5 : IntegrableOn (fun r : ℝ ↦ f (r₀ + r * 1) * 1) (Ioi 0)) :
    Integrable (fun s : ℝ ↦ f (n62_v_gam r₀ η₀ T s) * n62_v_dgam r₀ η₀ T s) ∧
    ∫ s : ℝ, f (n62_v_gam r₀ η₀ T s) * n62_v_dgam r₀ η₀ T s =
      -(∫ r in Ioi (0 : ℝ), f (n62_v_P T + r * (-1)) * (-1)) + segInt f (n62_v_P T) (π * I) +
        segInt f (π * I) (π * I + r₀) + segInt f (π * I + r₀) r₀ +
        ∫ r in Ioi (0 : ℝ), f (r₀ + r * 1) * 1 := by
  have hpi := Real.pi_pos
  set H : ℝ → ℂ := fun s ↦ f (n62_v_gam r₀ η₀ T s) * n62_v_dgam r₀ η₀ T s with hH
  set s₃ := η₀ - 2 * π - 1 with hs₃
  set s₂ := η₀ - π - 1 with hs₂
  set s₁ := η₀ - π with hs₁
  set P := n62_v_P T with hP
  have b1 : ∀ s, s ≤ s₃ → H s = f (((-(π * T) + (s - s₃) : ℝ) : ℂ) + 2 * π * I) := fun s h ↦ by
    simp only [hH, (n62_v_gam_C1 h).1, (n62_v_gam_C1 h).2, mul_one]; rfl
  have b2 : ∀ s, s₃ < s → s ≤ s₂ → H s =
      f (((-((η₀ - 1 - s - π) * T) : ℝ) : ℂ) + ((η₀ - 1 - s : ℝ) : ℂ) * I) * ((T : ℂ) - I) :=
    fun s h h' ↦ by simp only [hH, (n62_v_gam_C2 h h').1, (n62_v_gam_C2 h h').2]
  have b3 : ∀ s, s₂ < s → s ≤ s₁ →
      H s = f (π * I + ((r₀ * (s - s₂) : ℝ) : ℂ)) * r₀ := fun s h h' ↦ by
    simp only [hH, (n62_v_gam_C3 h h').1, (n62_v_gam_C3 h h').2]; rfl
  have b4 : ∀ s, s₁ < s → s ≤ η₀ →
      H s = f (r₀ + ((η₀ - s : ℝ) : ℂ) * I) * (-I) := fun s h h' ↦ by
    simp only [hH, (n62_v_gam_C4 h h').1, (n62_v_gam_C4 h h').2]
  have b5 : ∀ s, η₀ < s → H s = f (r₀ + ((s - η₀ : ℝ) : ℂ)) := fun s h ↦ by
    simp only [hH, (n62_v_gam_C5 h).1, (n62_v_gam_C5 h).2, mul_one]
  -- the left ray `C₁′`
  have eL : ∀ r : ℝ, f (((-(π * T) + (s₃ - r - s₃) : ℝ) : ℂ) + 2 * π * I) =
      -(f (P + r * (-1)) * (-1)) := fun r ↦ by
    rw [show (((-(π * T) + (s₃ - r - s₃) : ℝ) : ℂ) + 2 * π * I) = P + r * (-1) by
      rw [hP, n62_v_P]; push_cast; ring]
    ring
  have iL : IntegrableOn H (Iic s₃) := by
    have : IntegrableOn (fun s : ℝ ↦ f (((-(π * T) + (s - s₃) : ℝ) : ℂ) + 2 * π * I))
        (Iic s₃) := by
      refine integrableOn_Iic_of_comp_sub ?_
      simp only [eL]; exact h1.neg
    exact this.congr_fun (fun s hs ↦ (b1 s hs).symm) measurableSet_Iic
  have jL : ∫ s in Iic s₃, H s = -∫ r in Ioi (0 : ℝ), f (P + r * (-1)) * (-1) := by
    rw [setIntegral_congr_fun measurableSet_Iic (fun s hs ↦ b1 s hs),
      setIntegral_Iic_eq_comp_sub, ← integral_neg]
    simp only [eL]
  -- the right ray `C₅`
  have eR : ∀ r : ℝ, f (r₀ + ((η₀ + r - η₀ : ℝ) : ℂ)) = f (r₀ + r * 1) * 1 := fun r ↦ by
    rw [show ((η₀ + r - η₀ : ℝ) : ℂ) = r * 1 by push_cast; ring, mul_one, mul_one]
  have iR : IntegrableOn H (Ioi η₀) := by
    have : IntegrableOn (fun s : ℝ ↦ f (r₀ + ((s - η₀ : ℝ) : ℂ))) (Ioi η₀) := by
      refine integrableOn_Ioi_of_comp_add ?_
      simp only [eR]; exact h5
    exact this.congr_fun (fun s hs ↦ (b5 s hs).symm) measurableSet_Ioi
  have jR : ∫ s in Ioi η₀, H s = ∫ r in Ioi (0 : ℝ), f (r₀ + r * 1) * 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs ↦ b5 s hs),
      setIntegral_Ioi_eq_comp_add]
    simp only [eR]
  -- the three segments
  have ae_eq : ∀ {a c : ℝ} {k : ℝ → ℂ}, a ≤ c → (∀ s, a < s → s ≤ c → H s = k s) →
      (∀ s ∈ Icc a c, ContinuousAt k s) →
      IntervalIntegrable H volume a c ∧ ∫ s in a..c, H s = ∫ s in a..c, k s := by
    intro a c k hac hk hkc
    have hae : ∀ᵐ s ∂volume, s ∈ Ι a c → H s = k s := Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le hac] at hs; exact hk s hs.1 hs.2
    refine ⟨?_, intervalIntegral.integral_congr_ae hae⟩
    have hki : IntervalIntegrable k volume a c := by
      refine ContinuousOn.intervalIntegrable fun s hs ↦ (hkc s ?_).continuousWithinAt
      rwa [uIcc_of_le hac] at hs
    refine hki.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    refine Eventually.of_forall fun s hs ↦ ?_
    rw [uIoc_of_le hac] at hs; exact (hk s hs.1 hs.2).symm
  obtain ⟨I2, J2⟩ := ae_eq (a := s₃) (c := s₂)
    (k := fun s ↦ f (((-((η₀ - 1 - s - π) * T) : ℝ) : ℂ) + ((η₀ - 1 - s : ℝ) : ℂ) * I) *
      ((T : ℂ) - I)) (by linarith) b2 fun s hs ↦
      (ContinuousAt.comp (f := fun s : ℝ ↦
        ((-((η₀ - 1 - s - π) * T) : ℝ) : ℂ) + ((η₀ - 1 - s : ℝ) : ℂ) * I)
        (hc _ (by simp; linarith [hs.2])) (by fun_prop)).mul continuousAt_const
  obtain ⟨I3, J3⟩ := ae_eq (a := s₂) (c := s₁)
    (k := fun s ↦ f (π * I + ((r₀ * (s - s₂) : ℝ) : ℂ)) * r₀) (by linarith) b3 fun s hs ↦
      (ContinuousAt.comp (f := fun s : ℝ ↦ π * I + ((r₀ * (s - s₂) : ℝ) : ℂ))
        (hc _ (by simp; linarith)) (by fun_prop)).mul continuousAt_const
  obtain ⟨I4, J4⟩ := ae_eq (a := s₁) (c := η₀)
    (k := fun s ↦ f (r₀ + ((η₀ - s : ℝ) : ℂ) * I) * (-I)) (by linarith) b4 fun s hs ↦
      (ContinuousAt.comp (f := fun s : ℝ ↦ r₀ + ((η₀ - s : ℝ) : ℂ) * I)
        (hc _ (by simp; linarith [hs.2])) (by fun_prop)).mul continuousAt_const
  have K2 : ∫ s in s₃..s₂, f (((-((η₀ - 1 - s - π) * T) : ℝ) : ℂ) +
      ((η₀ - 1 - s : ℝ) : ℂ) * I) * ((T : ℂ) - I) = segInt f P (π * I) := by
    rw [show s₂ = s₃ + π by linarith,
      n51_gc_piece (f := f) (a := P) (e := (T : ℂ) - I) _ fun σ ↦ ?_]
    · rw [show (P + (π : ℂ) * ((T : ℂ) - I)) = π * I by rw [hP, n62_v_P]; push_cast; ring]
    · congr 2
      rw [hP, n62_v_P, show η₀ - 1 - (s₃ + σ) = 2 * π - σ by linarith]
      push_cast; ring
  have K3 : ∫ s in s₂..s₁, f (π * I + ((r₀ * (s - s₂) : ℝ) : ℂ)) * r₀ =
      segInt f (π * I) (π * I + r₀) := by
    rw [show s₁ = s₂ + 1 by linarith, n51_gc_piece (f := f) (a := π * I) (e := r₀) _ fun σ ↦ ?_]
    · push_cast; ring_nf
    · rw [show r₀ * (s₂ + σ - s₂) = σ * r₀ by ring]; push_cast; ring_nf
  have K4 : ∫ s in s₁..η₀, f (r₀ + ((η₀ - s : ℝ) : ℂ) * I) * (-I) =
      segInt f (π * I + r₀) r₀ := by
    rw [show η₀ = s₁ + π by linarith,
      n51_gc_piece (f := f) (a := π * I + r₀) (e := -I) _ fun σ ↦ ?_]
    · rw [show (π * I + r₀ + (π : ℂ) * (-I)) = r₀ by ring]
    · rw [show s₁ + π - (s₁ + σ) = π - σ by ring]; push_cast; ring_nf
  have hI : IntervalIntegrable H volume s₃ η₀ := (I2.trans I3).trans I4
  have J : ∫ s in s₃..η₀, H s = segInt f P (π * I) + segInt f (π * I) (π * I + r₀) +
      segInt f (π * I + r₀) r₀ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (I2.trans I3) I4,
      ← intervalIntegral.integral_add_adjacent_intervals I2 I3, J2, J3, J4, K2, K3, K4]
  have h3e : s₃ ≤ η₀ := by linarith
  have iM : IntegrableOn H (Ioi s₃) := by
    rw [← Ioc_union_Ioi_eq_Ioi h3e]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h3e).1 hI).union iR
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_univ, ← Iic_union_Ioi (a := s₃)]; exact iL.union iM
  · rw [← intervalIntegral.integral_Iic_add_Ioi iL iM,
      ← intervalIntegral.integral_interval_add_Ioi' hI iR, jL, J, jR]
    ring

end MockTheta.N62
