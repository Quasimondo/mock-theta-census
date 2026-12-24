module

public import MockTheta.N74FC123b
public import MockTheta.N74FT1M
import Mathlib.Tactic

/-!
# v120 Theorem 123: the integrand on the line `Im w = π`

Notation of `MockTheta.N74FC123b` and `MockTheta.N74FT1`. On the line `w = iπ + s` of the contour
of `MockTheta.N74FC123a`, `v = w − 2πi = s − iπ`, and off the (countably many) zeros of `D`,
`F̂₂(s) = e^{2πic − π²/t}·E₀(s − iπ)/(1 + e^{s/x})` (`n74_f_Fhat2_line`): the shift
`P(v) = P(w)(1 − a_D(w))`, `a_D(iπ + s) = −e^{s/x}`, and `−w²/(4t) + iπw/t + cw =
−v²/(4t) + cv + 2πic − π²/t`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C

variable {x : ℂ}

lemma n74_f_aD_line (hx0 : x ≠ 0) (s : ℝ) : n74_f_aD x (n74_f_wv + s) = -cexp (s / x) := by
  rw [n74_f_aD, neg_mul, ← Complex.exp_add, n74_f_wv]
  congr 2
  field_simp
  ring

lemma n74_f_wv_sub (s : ℝ) :
    (s : ℂ) + ((-π : ℝ) : ℂ) * I = n74_f_wv + s - 2 * π * I := by
  rw [n74_f_wv]; push_cast; ring

/-- **The integrand on the line** off the zeros of `D`. -/
lemma n74_f_Fhat2_line (hxi : 0 < x.im) (hx4 : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re) (c : ℝ)
    {s : ℝ} (hs : s ≤ 2) (hD1 : fadD x (n74_f_wv + s) ≠ 0)
    (hD2 : fadD x ((s : ℂ) + ((-π : ℝ) : ℂ) * I) ≠ 0) :
    n74_f_Fhat2 x (n74_f_u2 x c) s = cexp (2 * π * I * c - π ^ 2 / (-2 * π * I * x)) *
      (n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I) / (1 + cexp (s / x))) := by
  have hx0 := z9_ne_zero hxi
  have ht : (-2 * π * I * x) ≠ 0 := by simp [hx0, Real.pi_ne_zero]
  simp only [n74_f_Fhat2, hs, ↓reduceIte]
  rw [n74_f_F2_eq hxi]
  set w := n74_f_wv + (s : ℂ)
  set v := (s : ℂ) + ((-π : ℝ) : ℂ) * I
  have hvw : v = w - 2 * π * I := n74_f_wv_sub s
  have hsh := n74_f_P_shift hxi hD1
  rw [← hvw, n74_f_aD_line hx0] at hsh
  have hne : 1 + cexp (s / x) ≠ 0 := by
    intro h
    have h2 := n74_f_fadD_shift hxi w
    rw [n74_f_aD_line hx0, sub_neg_eq_add, h, zero_mul] at h2
    exact hD1 h2
  have hPw : n74_f_P x w = n74_f_P x v / (1 + cexp (s / x)) := by
    rw [hsh, sub_neg_eq_add]; field_simp
  have hvim : |v.im| ≤ π := by simp [v, abs_of_pos Real.pi_pos]
  have hPv : n74_f_P x v = cexp (fadInt x v (1 / 2)) :=
    n74_f_P_eq_exp hxi hx4 hcone hvim (by rw [n74_f_D_eq hxi]; exact hD2)
  have key : -(w ^ 2 / (4 * (-2 * π * I * x))) + c * w + π * I * w / (-2 * π * I * x) =
      2 * π * I * c - π ^ 2 / (-2 * π * I * x) + (-(v ^ 2 / (4 * (-2 * π * I * x))) + c * v) := by
    have hw : w = v + 2 * π * I := by rw [hvw]; ring
    rw [hw]
    field_simp
    ring_nf
    simp only [I_sq, show I ^ 3 = -I by rw [pow_succ, I_sq]; ring]
    ring
  have e1 : cexp (-(w ^ 2 / (4 * (-2 * π * I * x)))) * cexp (c * w) *
      cexp (π * I * w / (-2 * π * I * x)) = cexp (2 * π * I * c - π ^ 2 / (-2 * π * I * x)) *
        (cexp (-(v ^ 2 / (4 * (-2 * π * I * x)))) * cexp (c * v)) := by
    simp only [← Complex.exp_add]; rw [key]
  rw [hPw, hPv, n74_f_E0]
  calc cexp (fadInt x v (1 / 2)) / (1 + cexp (s / x)) * cexp (-(w ^ 2 / (4 * (-2 * π * I * x)))) *
        cexp (c * w) * cexp (π * I * w / (-2 * π * I * x)) =
      cexp (fadInt x v (1 / 2)) / (1 + cexp (s / x)) *
        (cexp (-(w ^ 2 / (4 * (-2 * π * I * x)))) * cexp (c * w) *
          cexp (π * I * w / (-2 * π * I * x))) := by ring
    _ = _ := by rw [e1]; ring

/-- The zeros of `D` on a horizontal line form a null set. -/
lemma n74_f_exc_null_gen (hxi : 0 < x.im) (hxr : 0 < x.re) (a : ℂ) :
    volume {s : ℝ | fadD x (a + s) = 0} = 0 := by
  refine Set.Countable.measure_zero ((Set.countable_range (fun n : ℕ ↦
    (2 * π * x.im * (n + 1 / 2) - a.im * x.im) / x.re - a.re)).mono ?_) _
  intro s hs
  simp only [Set.mem_ofPred_eq] at hs
  rw [← n74_f_D_eq hxi, n74_f_D, ← z9_pt_coord hxi ((a + s) / (2 * π * z9_b x))] at hs
  obtain ⟨n, k, hn, -⟩ := z9_D_eq_zero hxi hs
  rw [n74_f_cN_eq hxi] at hn
  simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero] at hn
  refine ⟨n, ?_⟩
  have hpi := Real.pi_pos
  rw [div_eq_iff (by positivity)] at hn
  simp only
  rw [sub_eq_iff_eq_add, div_eq_iff hxr.ne']
  linarith

lemma n74_f_measurable_Fhat2 (hxi : 0 < x.im) (u : ℂ) : Measurable (n74_f_Fhat2 x u) := by
  unfold n74_f_Fhat2
  refine Measurable.ite measurableSet_Iic ?_ ?_
  · exact (n74_f_measurable_F hxi u).comp (by fun_prop)
  · exact ((n74_f_measurable_F hxi u).comp (by fun_prop)).mul_const _

/-- On `s ≤ 2`, `F̂₂ = e^{2πic − π²/t}E₀(s − iπ)/(1 + e^{s/x})` almost everywhere. -/
lemma n74_f_Fhat2_ae (hxi : 0 < x.im) (hx4 : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re) (c : ℝ) :
    ∀ᵐ s ∂(volume.restrict (Iic (2 : ℝ))), n74_f_Fhat2 x (n74_f_u2 x c) s =
      cexp (2 * π * I * c - π ^ 2 / (-2 * π * I * x)) *
        (n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I) / (1 + cexp (s / x))) := by
  have hxr : 0 < x.re := MockTheta.N49.n49_re_pos (z9_ne_zero hxi) hcone
  have h1 := n74_f_exc_null_gen hxi hxr n74_f_wv
  have h2 := n74_f_exc_null_gen hxi hxr (((-π : ℝ) : ℂ) * I)
  rw [ae_restrict_iff' measurableSet_Iic]
  have hn : ∀ᵐ s : ℝ ∂volume, fadD x (n74_f_wv + s) ≠ 0 ∧
      fadD x ((s : ℂ) + ((-π : ℝ) : ℂ) * I) ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun s hs ↦ ?_) (measure_union_null h1 h2)
    simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hs
    rcases hs with hs | hs
    · exact Or.inl hs
    · exact Or.inr (by simp only [Set.mem_ofPred_eq]; rw [add_comm]; exact hs)
  filter_upwards [hn] with s hs hs2
  exact n74_f_Fhat2_line hxi hx4 hcone c hs2 hs.1 hs.2

end MockTheta.N74
