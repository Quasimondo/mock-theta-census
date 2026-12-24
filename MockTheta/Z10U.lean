module

public import MockTheta.Z8Lap
import Mathlib.Tactic

/-!
# v231 Lemma P302 (c), (d): the potential `U` on the strip `|Im X| < π`

`U(X) = −X²/2 + Li₂(−e^{−X}) + π²/12` (`z8_U`) is holomorphic on `|Im X| < π` (there
`1 + e^{−X}` is never a non-positive real), with `U′ = z8_U1`, `U″ = z8_U2`. Here:

* Lemma P302 (d) (the `α`-free form): `Re U(s + iy) ≤ U(s) + 3y²/4` for `s ≥ 0`, `|y| < π`
  (`z10_re_U_le`), from `∂_y Re U(s + iy) = y − arg(1 + e^{−s}e^{−iy})` and
  `|arg(1 + λe^{−iy})| ≤ |y|/2` for `0 ≤ λ ≤ 1`; and the equality `Re U(iy) = 3y²/4`
  (`z10_re_U_I`, from `Re Li₂(e^{ix}) = π²/6 − x(2π − x)/4`).
* Lemma P302 (c): `Re U″(s + iy) ≤ −4/5` for `s ≥ 0`, `cos y ≥ −½` (`z10_re_U2_le`), and the
  resulting concavity along horizontal lines: `Re U(s + iy) ≤ Re U(s₀ + iy) − (2/5)(s − s₀)²`
  for `s, s₀ ≥ 0` when `Re U′(s₀ + iy) = 0` (`z10_concave`).
* `U(s) ≤ s` for real `s ≥ 0` (`z10_U_le_self`), a weak form of Lemma P302 (e).
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.Z10

open MockTheta.V189 MockTheta.Z8

/-- The strip `|Im X| < π`. -/
def z10_St : Set ℂ := {X | |X.im| < π}

lemma z10_isOpen_St : IsOpen z10_St :=
  isOpen_lt (continuous_abs.comp continuous_im) continuous_const

lemma z10_sin_ne {y : ℝ} (hy : |y| < π) (hy0 : y ≠ 0) : Real.sin y ≠ 0 := by
  have h := abs_lt.1 hy
  rcases lt_or_gt_of_ne hy0 with h1 | h1
  · have := Real.sin_pos_of_pos_of_lt_pi (x := -y) (by linarith) (by linarith)
    rw [Real.sin_neg] at this
    intro h0; rw [h0] at this; linarith
  · exact (Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)).ne'

/-- Mean value inequality: `g′ ≤ 0` on `(a, b)` gives `g b ≤ g a`. -/
lemma z10_mvt_le {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (hneg : ∀ x ∈ Ioo a b, g' x ≤ 0) :
    g b ≤ g a := by
  rcases hab.lt_or_eq with hlt | heq
  · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hd x (Ioo_subset_Icc_self hx))
    have := hneg c hc
    rw [hc', div_le_iff₀ (by linarith), zero_mul] at this
    linarith
  · rw [heq]

/-- Mean value inequality: `g′ ≥ 0` on `(a, b)` gives `g a ≤ g b`. -/
lemma z10_mvt_ge {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (hpos : ∀ x ∈ Ioo a b, 0 ≤ g' x) :
    g a ≤ g b := by
  have := z10_mvt_le (g := fun x ↦ -g x) (g' := fun x ↦ -g' x) hab
    (fun x hx ↦ (hd x hx).neg) (fun x hx ↦ by linarith [hpos x hx])
  linarith

lemma z10_slit {X : ℂ} (hX : X ∈ z10_St) : 1 + cexp (-X) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases hy : X.im = 0
  · left
    simp only [add_re, one_re, Complex.exp_re, neg_re, neg_im, hy, neg_zero, Real.cos_zero,
      mul_one]
    positivity
  · right
    simp only [add_im, one_im, Complex.exp_im, neg_re, neg_im, zero_add, Real.sin_neg, mul_neg,
      neg_ne_zero]
    exact mul_ne_zero (Real.exp_pos _).ne' (z10_sin_ne hX hy)

lemma z10_one_add_ne {X : ℂ} (hX : X ∈ z10_St) : 1 + cexp (-X) ≠ 0 :=
  slitPlane_ne_zero (z10_slit hX)

lemma z10_mem_Uslit {X : ℂ} (hX : X ∈ z10_St) : -cexp (-X) ∈ Uslit := by
  change 1 - -cexp (-X) ∈ slitPlane
  rw [sub_neg_eq_add]; exact z10_slit hX

theorem z10_hasDerivAt_U {X : ℂ} (hX : X ∈ z10_St) : HasDerivAt z8_U (z8_U1 X) X := by
  have h1 : HasDerivAt (fun X : ℂ ↦ -cexp (-X)) (cexp (-X)) X := by
    have := ((hasDerivAt_id X).fun_neg.cexp).fun_neg
    simpa using this
  have h2 := (hasDerivAt_Li2c (z10_mem_Uslit hX)).comp X h1
  have h3 : HasDerivAt (fun X : ℂ ↦ -X ^ 2 / 2) (-X) X := by
    have := ((hasDerivAt_pow 2 X).div_const 2).fun_neg
    convert this using 1
    · ext; ring
    · norm_num
  have h4 := (h3.add h2).add_const ((π : ℂ) ^ 2 / 12)
  refine h4.congr_deriv ?_
  have he : -cexp (-X) ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  rw [fL_eq he, z8_U1, sub_neg_eq_add]
  field_simp

theorem z10_hasDerivAt_U1 {X : ℂ} (hX : X ∈ z10_St) : HasDerivAt z8_U1 (z8_U2 X) X := by
  have h1 : HasDerivAt (fun X : ℂ ↦ 1 + cexp (-X)) (-cexp (-X)) X := by
    have := ((hasDerivAt_id X).fun_neg.cexp).const_add 1
    simpa using this
  have h2 := h1.clog (z10_slit hX)
  have h3 := (hasDerivAt_id X).neg.add h2
  refine h3.congr_deriv ?_
  rw [z8_U2]
  field_simp
  ring

lemma z10_mem_St {s y : ℝ} (hy : |y| < π) : (s : ℂ) + y * I ∈ z10_St := by
  change |((s : ℂ) + y * I).im| < π; simpa using hy

/-! ### Lemma P302 (d) -/

/-- `λ sin y ≤ sin(y/2)·|1 + λe^{−iy}|` for `0 ≤ y < π`, `0 ≤ λ ≤ 1`. -/
lemma z10_sin_le (l y : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hy0 : 0 ≤ y) (hy : y < π) :
    l * Real.sin y ≤ Real.sin (y / 2) * √(1 + 2 * l * Real.cos y + l ^ 2) := by
  set S := Real.sin (y / 2)
  set C := Real.cos (y / 2)
  have hS : 0 ≤ S := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hC : 0 ≤ C := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hSC : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hsin : Real.sin y = 2 * S * C := by
    rw [show y = 2 * (y / 2) by ring, Real.sin_two_mul]
  have hcos : Real.cos y = 2 * C ^ 2 - 1 := by
    rw [show y = 2 * (y / 2) by ring, Real.cos_two_mul]
  have hq : 0 ≤ 1 + 2 * l * Real.cos y + l ^ 2 := by
    rw [hcos]; nlinarith [sq_nonneg (1 - l), sq_nonneg C]
  rw [← sq_le_sq₀ (by rw [hsin]; positivity) (by positivity)]
  have e : (S * √(1 + 2 * l * Real.cos y + l ^ 2)) ^ 2 = S ^ 2 * (1 + 2 * l * Real.cos y + l ^ 2) :=
    by rw [mul_pow, Real.sq_sqrt hq]
  rw [e, hsin, hcos]
  have : 0 ≤ S ^ 2 * ((1 - l) ^ 2 + 4 * l * C ^ 2 * (1 - l)) := by
    have : 0 ≤ 1 - l := by linarith
    positivity
  nlinarith

/-- `w = 1 + λe^{−iy}`: real part, imaginary part, norm. -/
lemma z10_w_parts (l y : ℝ) :
    (1 + (l : ℂ) * cexp (-(y * I))).re = 1 + l * Real.cos y ∧
      (1 + (l : ℂ) * cexp (-(y * I))).im = -(l * Real.sin y) ∧
      ‖1 + (l : ℂ) * cexp (-(y * I))‖ = √(1 + 2 * l * Real.cos y + l ^ 2) := by
  have hre : (1 + (l : ℂ) * cexp (-(y * I))).re = 1 + l * Real.cos y := by
    rw [show -(y * I) = ((-y : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have him : (1 + (l : ℂ) * cexp (-(y * I))).im = -(l * Real.sin y) := by
    rw [show -(y * I) = ((-y : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  refine ⟨hre, him, ?_⟩
  rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him]
  congr 1
  nlinarith [Real.sin_sq_add_cos_sq y]

/-- `|arg(1 + λe^{−iy})| ≤ |y|/2`, with the sign: `arg ≥ −y/2` for `y ≥ 0`, `arg ≤ −y/2` for
`y ≤ 0` (`0 ≤ λ ≤ 1`, `|y| < π`). -/
lemma z10_arg_bounds (l y : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hy : |y| < π) :
    (0 ≤ y → -(y / 2) ≤ arg (1 + (l : ℂ) * cexp (-(y * I)))) ∧
      (y ≤ 0 → arg (1 + (l : ℂ) * cexp (-(y * I))) ≤ -(y / 2)) := by
  obtain ⟨hre, him, hn⟩ := z10_w_parts l y
  set w := 1 + (l : ℂ) * cexp (-(y * I))
  have hcos : -1 < Real.cos y := by
    have h1 : Real.cos (y + π) ≠ 1 := fun h ↦ by
      rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith [abs_lt.1 hy])
        (by linarith [abs_lt.1 hy])] at h
      linarith [abs_lt.1 hy]
    have h2 := Real.cos_le_one (y + π)
    rw [Real.cos_add_pi] at h1 h2
    rcases (Real.neg_one_le_cos y).lt_or_eq with h | h
    · exact h
    · exact absurd (by linarith) h1
  have hre0 : 0 < w.re := by
    rw [hre]
    rcases hl0.lt_or_eq with h | h
    · nlinarith
    · rw [← h]; norm_num
  have hn0 : 0 < ‖w‖ := norm_pos_iff.2 fun h ↦ by rw [h] at hre0; simp at hre0
  have harg := arg_of_re_nonneg hre0.le
  have hq : (w.im / ‖w‖) ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hn0, div_le_one hn0]
    exact Complex.abs_im_le_norm w
  constructor
  · intro hy0
    rw [harg, Real.le_arcsin_iff_sin_le ⟨by linarith [abs_lt.1 hy], by linarith [Real.pi_pos]⟩ hq,
      le_div_iff₀ hn0, him, hn, show -(y / 2) = -(y / 2) by rfl, Real.sin_neg]
    have := z10_sin_le l y hl0 hl1 hy0 (by linarith [le_abs_self y])
    linarith
  · intro hy0
    rw [harg, Real.arcsin_le_iff_le_sin hq ⟨by linarith [abs_lt.1 hy], by
      linarith [abs_lt.1 hy]⟩,
      div_le_iff₀ hn0, him, hn]
    have := z10_sin_le l (-y) hl0 hl1 (by linarith) (by linarith [neg_abs_le y])
    rw [Real.sin_neg, Real.cos_neg, show -y / 2 = -(y / 2) by ring, Real.sin_neg, mul_neg]
      at this
    rw [Real.sin_neg]
    linarith

/-- `∂_y Re U(s + iy) = y − arg(1 + e^{−s}e^{−iy})`. -/
lemma z10_hasDerivAt_reU (s : ℝ) {y : ℝ} (hy : |y| < π) :
    HasDerivAt (fun y : ℝ ↦ (z8_U ((s : ℂ) + y * I)).re)
      (y - arg (1 + ((Real.exp (-s) : ℝ) : ℂ) * cexp (-(y * I)))) y := by
  have h1 : HasDerivAt (fun Z : ℂ ↦ (s : ℂ) + Z * I) I (y : ℂ) := by
    simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (s : ℂ)
  have h2 := (z10_hasDerivAt_U (z10_mem_St (s := s) hy)).comp (y : ℂ) h1
  have h3 := h2.real_of_complex
  refine h3.congr_deriv ?_
  rw [z8_U1]
  have he : 1 + cexp (-((s : ℂ) + y * I)) = 1 + ((Real.exp (-s) : ℝ) : ℂ) * cexp (-(y * I)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [he]
  simp [Complex.log_im]
  ring

/-- **Lemma P302 (d)** (`α`-free form): `Re U(s + iy) ≤ U(s) + 3y²/4` for `s ≥ 0`, `|y| < π`. -/
theorem z10_re_U_le {s : ℝ} (hs : 0 ≤ s) {y : ℝ} (hy : |y| < π) :
    (z8_U ((s : ℂ) + y * I)).re ≤ (z8_U s).re + 3 * y ^ 2 / 4 := by
  set g : ℝ → ℝ := fun y ↦ (z8_U ((s : ℂ) + y * I)).re - 3 * y ^ 2 / 4 with hg
  set g' : ℝ → ℝ := fun y ↦ y - arg (1 + ((Real.exp (-s) : ℝ) : ℂ) * cexp (-(y * I))) -
    3 * y / 2 with hg'
  have hgd : ∀ u : ℝ, |u| < π → HasDerivAt g (g' u) u := fun u hu ↦ by
    have := (z10_hasDerivAt_reU s hu).fun_sub ((hasDerivAt_pow 2 u).const_mul (3 / 4 : ℝ))
    convert this using 1
    · funext v; simp only [hg]; ring
    · simp only [hg']; push_cast; ring
  have hl0 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  have hl1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hπ := abs_lt.1 hy
  have hin : ∀ u ∈ Icc (min y 0) (max y 0), |u| < π := fun u hu ↦ by
    rw [abs_lt]
    have h1 := hu.1; have h2 := hu.2
    rw [min_le_iff] at h1; rw [le_max_iff] at h2
    constructor
    · rcases h1 with h1 | h1 <;> linarith
    · rcases h2 with h2 | h2 <;> linarith
  have key : g y ≤ g 0 := by
    rcases le_total y 0 with hle | hge
    · refine z10_mvt_ge hle (fun u hu ↦ hgd u (hin u ?_)) fun c hc ↦ ?_
      · rw [min_eq_left hle, max_eq_right hle]; exact hu
      · have hcπ : |c| < π := hin c (by
          rw [min_eq_left hle, max_eq_right hle]; exact Ioo_subset_Icc_self hc)
        have := (z10_arg_bounds _ c hl0 hl1 hcπ).2 hc.2.le
        simp only [hg']; linarith [hc.2]
    · refine z10_mvt_le hge (fun u hu ↦ hgd u (hin u ?_)) fun c hc ↦ ?_
      · rw [min_eq_right hge, max_eq_left hge]; exact hu
      · have hcπ : |c| < π := hin c (by
          rw [min_eq_right hge, max_eq_left hge]; exact Ioo_subset_Icc_self hc)
        have := (z10_arg_bounds _ c hl0 hl1 hcπ).1 hc.1.le
        simp only [hg']; linarith [hc.1]
  simp only [hg] at key
  simp at key
  linarith

/-- `Re U(iy) = 3y²/4` for `|y| < π` (equality in Lemma P302 (d) at `s = 0`). -/
theorem z10_re_U_I {y : ℝ} (hy : |y| < π) : (z8_U (y * I)).re = 3 * y ^ 2 / 4 := by
  have he : -cexp (-(y * I)) = cexp (((π - y : ℝ) : ℂ) * I) := by
    rw [show ((π - y : ℝ) : ℂ) * I = π * I + -(y * I) by push_cast; ring, Complex.exp_add,
      Complex.exp_pi_mul_I]; ring
  have hn : ‖-cexp (-(y * I))‖ ≤ 1 := by
    rw [he, Complex.norm_exp_ofReal_mul_I]
  have h1 : -cexp (-(y * I)) ≠ 1 := by
    rw [he]; intro h
    have := congrArg Complex.re h
    rw [Complex.exp_ofReal_mul_I_re, one_re] at this
    rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith [abs_lt.1 hy, Real.pi_pos])
      (by linarith [abs_lt.1 hy, Real.pi_pos])] at this
    linarith [abs_lt.1 hy]
  rw [z8_U, Li2c_eq_Li2 hn h1, he, Li2_exp]
  rw [Cc2_eq (by linarith [abs_lt.1 hy]) (by linarith [abs_lt.1 hy])]
  have : ((y : ℂ) * I) ^ 2 = -((y ^ 2 : ℝ) : ℂ) := by push_cast; ring_nf; rw [I_sq]; ring
  simp only [neg_div, add_re, neg_re, div_re, this]
  simp [pow_two]
  ring

/-! ### Lemma P302 (c) -/

/-- **Lemma P302 (c)**: `Re U″(s + iy) ≤ −4/5` for `s ≥ 0`, `cos y ≥ −½`. -/
theorem z10_re_U2_le {s y : ℝ} (hs : 0 ≤ s) (hy : -(1 / 2) ≤ Real.cos y) :
    (z8_U2 ((s : ℂ) + y * I)).re ≤ -(4 / 5) := by
  set u := cexp (-((s : ℂ) + y * I)) with hu
  have hl0 : 0 < Real.exp (-s) := Real.exp_pos _
  have hl1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hure : u.re = Real.exp (-s) * Real.cos y := by
    rw [hu, Complex.exp_re]; simp
  have huim : u.im = -(Real.exp (-s) * Real.sin y) := by
    rw [hu, Complex.exp_im]; simp
  have hsq : 25 / 36 ≤ ‖1 + u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add, hure, huim]
    have hsc := Real.sin_sq_add_cos_sq y
    have e : (1 + Real.exp (-s) * Real.cos y) * (1 + Real.exp (-s) * Real.cos y) +
        -(Real.exp (-s) * Real.sin y) * -(Real.exp (-s) * Real.sin y) =
        1 + 2 * (Real.exp (-s) * Real.cos y) + Real.exp (-s) ^ 2 := by
      linear_combination (Real.exp (-s)) ^ 2 * hsc
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hy hl0.le, sq_nonneg (Real.exp (-s) - 1 / 2)]
  have hn : 5 / 6 ≤ ‖1 + u‖ := by
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _)]; nlinarith
  have hne : 1 + u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hn; norm_num at hn
  have e : z8_U2 ((s : ℂ) + y * I) = -2 + (1 + u)⁻¹ := by
    rw [z8_U2, ← hu]; field_simp; ring
  rw [e, add_re]
  have h1 : (1 + u)⁻¹.re ≤ 6 / 5 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  simp only [re_ofNat, neg_re] at *
  linarith

/-- Concavity from a second-derivative bound: if `h″ ≤ −2κ` on `[0, ∞)` and `h′(s₀) = 0`,
`s₀ ≥ 0`, then `h(s) ≤ h(s₀) − κ(s − s₀)²` for `s ≥ 0`. -/
lemma z10_concave_aux {h h1 h2 : ℝ → ℝ} {s₀ κ : ℝ}
    (hd : ∀ s, 0 ≤ s → HasDerivAt h (h1 s) s) (hd1 : ∀ s, 0 ≤ s → HasDerivAt h1 (h2 s) s)
    (hb : ∀ s, 0 ≤ s → h2 s ≤ -(2 * κ)) (hs0 : 0 ≤ s₀) (hc : h1 s₀ = 0) {s : ℝ} (hs : 0 ≤ s) :
    h s ≤ h s₀ - κ * (s - s₀) ^ 2 := by
  set k : ℝ → ℝ := fun s ↦ h s + κ * (s - s₀) ^ 2
  set k1 : ℝ → ℝ := fun s ↦ h1 s + 2 * κ * (s - s₀)
  have hkd : ∀ s, 0 ≤ s → HasDerivAt k (k1 s) s := fun s hs ↦ by
    have := (hd s hs).add (((hasDerivAt_id s).sub_const s₀).pow 2 |>.const_mul κ)
    refine this.congr_deriv ?_
    simp [k1]; ring
  have hk1d : ∀ s, 0 ≤ s → HasDerivAt k1 (h2 s + 2 * κ) s := fun s hs ↦ by
    refine ((hd1 s hs).fun_add (((hasDerivAt_id s).sub_const s₀).const_mul (2 * κ))).congr_deriv
      ?_
    simp
  -- `k1` is antitone on `[0, ∞)`
  have hanti : ∀ a b, 0 ≤ a → a ≤ b → k1 b ≤ k1 a := by
    intro a b ha hab
    rcases hab.lt_or_eq with hlt | heq
    · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope k1 (fun s ↦ h2 s + 2 * κ) hlt
        (fun x hx ↦ (hk1d x (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx ↦ hk1d x (by linarith [hx.1]))
      have := hb c (by linarith [hc.1])
      rw [eq_div_iff (by linarith)] at hc'
      nlinarith
    · rw [heq]
  have hk1s : k1 s₀ = 0 := by simp [k1, hc]
  have key : k s ≤ k s₀ := by
    rcases lt_trichotomy s s₀ with hlt | heq | hgt
    · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope k k1 hlt
        (fun x hx ↦ (hkd x (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx ↦ hkd x (by linarith [hx.1]))
      have := hanti c s₀ (by linarith [hc.1]) hc.2.le
      rw [hk1s, eq_div_iff (by linarith)] at *
      nlinarith
    · rw [heq]
    · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope k k1 hgt
        (fun x hx ↦ (hkd x (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx ↦ hkd x (by linarith [hx.1]))
      have := hanti s₀ c hs0 hc.1.le
      rw [hk1s, eq_div_iff (by linarith)] at *
      nlinarith
  simp only [k, sub_self] at key
  linarith

/-- **Concavity along horizontal lines** (Lemma P302 (c)): for `|y| < π` with `cos y ≥ −½` and
`Re U′(s₀ + iy) = 0`, `s₀ ≥ 0`: `Re U(s + iy) ≤ Re U(s₀ + iy) − (2/5)(s − s₀)²` for `s ≥ 0`. -/
theorem z10_concave {y : ℝ} (hy : |y| < π) (hcos : -(1 / 2) ≤ Real.cos y) {s₀ : ℝ}
    (hs₀ : 0 ≤ s₀) (hc : (z8_U1 ((s₀ : ℂ) + y * I)).re = 0) {s : ℝ} (hs : 0 ≤ s) :
    (z8_U ((s : ℂ) + y * I)).re ≤ (z8_U ((s₀ : ℂ) + y * I)).re - 2 / 5 * (s - s₀) ^ 2 := by
  have hline : ∀ {F F' : ℂ → ℂ}, (∀ X ∈ z10_St, HasDerivAt F (F' X) X) → ∀ u : ℝ,
      HasDerivAt (fun u : ℝ ↦ (F ((u : ℂ) + y * I)).re) (F' ((u : ℂ) + y * I)).re u := by
    intro F F' hF u
    have h1 : HasDerivAt (fun Z : ℂ ↦ Z + y * I) 1 (u : ℂ) := (hasDerivAt_id _).add_const _
    have := ((hF _ (z10_mem_St (s := u) hy)).comp (u : ℂ) h1).real_of_complex
    simpa using this
  exact z10_concave_aux (h := fun u : ℝ ↦ (z8_U ((u : ℂ) + y * I)).re)
    (h1 := fun u : ℝ ↦ (z8_U1 ((u : ℂ) + y * I)).re)
    (h2 := fun u : ℝ ↦ (z8_U2 ((u : ℂ) + y * I)).re) (κ := 2 / 5)
    (fun u _ ↦ hline (fun X hX ↦ z10_hasDerivAt_U hX) u)
    (fun u _ ↦ hline (fun X hX ↦ z10_hasDerivAt_U1 hX) u)
    (fun u hu ↦ by have := z10_re_U2_le hu hcos; linarith) hs₀ hc hs

/-! ### `U(s) ≤ s` -/

/-- `U(s) ≤ s` for real `s ≥ 0`. -/
theorem z10_U_le_self {s : ℝ} (hs : 0 ≤ s) : (z8_U s).re ≤ s := by
  set g : ℝ → ℝ := fun s ↦ (z8_U s).re - s
  have hd : ∀ u : ℝ, HasDerivAt g (Real.log (1 + Real.exp (-u)) - u - 1) u := fun u ↦ by
    have := (z8_hasDerivAt_h u).fun_sub ((hasDerivAt_pow 2 u).div_const 2) |>.fun_sub
      (hasDerivAt_id u)
    convert this using 1
    · funext v; simp only [g, id]; ring
    · simp
  have h0 : g 0 = 0 := by simp [g, z8_U_zero]
  rcases hs.lt_or_eq with hlt | heq
  · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope g _ hlt
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ hd x)
    have hlog : Real.log (1 + Real.exp (-c)) ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      have : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hc.1])
      linarith [Real.add_one_le_exp 1]
    rw [h0, sub_zero, eq_div_iff (by linarith)] at hc'
    have : g s ≤ 0 := by nlinarith [hc.1]
    simp only [g] at this; linarith
  · rw [← heq]; simp [z8_U_zero]

end MockTheta.Z10
