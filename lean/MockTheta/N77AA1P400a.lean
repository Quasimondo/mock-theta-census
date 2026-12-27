module

public import QSeries.Analytic.SumPathFormula
import Mathlib.Tactic

/-!
# v284 Lemma P400 (a): the bilateral summation formula on a horizontal strip

For `f` holomorphic on a neighbourhood of `{|Im x| ≤ η}` with `|f(x)| ≤ C/(1 + (Re x)²)` there:
`Σ_{j∈ℤ} f(j) = ∫_{Im x = η₀} f + ∫_{Im x = η₊} f·e^{2πix}/(1 − e^{2πix})
+ ∫_{Im x = −η₋} f·e^{−2πix}/(1 − e^{−2πix})`.

Proof: the one-sided formula of v231 Lemma P301 (`sumPath_hasSum`) for `x ↦ f(x − 1)` (the sum
over `j ≥ 0`) and for `x ↦ f(−x)` (the sum over `j ≤ −1`); both start at `Re x = −½` for `f`,
the vertical segments cancel, and the horizontal half-lines join to full lines.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic

/-- Translating and reflecting the paths: the two one-sided path integrals starting at
`Re x = −½` add up to the full horizontal line. -/
theorem n77_aa1_sumPath_pair (h : ℂ → ℂ) (c : ℝ)
    (hi : Integrable (fun x : ℝ ↦ h ((x : ℂ) + c * I))) :
    sumPath_int (fun x ↦ h (x - 1)) c + sumPath_int (fun x ↦ h (-x)) (-c) =
      ∫ x : ℝ, h ((x : ℂ) + c * I) := by
  set φ : ℝ → ℂ := fun x ↦ h ((x : ℂ) + c * I) with hφ
  -- the vertical parts cancel
  have hv1 : (∫ y : ℝ in (0 : ℝ)..c, h ((((1 / 2 : ℝ) : ℂ) + y * I) - 1)) =
      ∫ y : ℝ in (0 : ℝ)..c, h ((((-(1 / 2) : ℝ) : ℂ) + y * I)) := by
    congr 1; funext y; congr 1; push_cast; ring
  have hv2 : (∫ y : ℝ in (0 : ℝ)..(-c), h (-(((1 / 2 : ℝ) : ℂ) + y * I))) =
      -∫ y : ℝ in (0 : ℝ)..c, h ((((-(1 / 2) : ℝ) : ℂ) + y * I)) := by
    have e : (fun y : ℝ ↦ h (-(((1 / 2 : ℝ) : ℂ) + y * I))) =
        fun y : ℝ ↦ (fun u : ℝ ↦ h ((((-(1 / 2) : ℝ) : ℂ) + u * I))) (-y) := by
      funext y; congr 1; push_cast; ring
    rw [e, intervalIntegral.integral_comp_neg (fun u : ℝ ↦ h ((((-(1 / 2) : ℝ) : ℂ) + u * I))),
      neg_neg, neg_zero, integral_symm]
  -- the horizontal parts
  have hh1 : (∫ x : ℝ in Ioi (1 / 2 : ℝ), h ((x : ℂ) + c * I - 1)) =
      ∫ x : ℝ in Ioi (-(1 / 2) : ℝ), φ x := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    rw [← integral_sub_right_eq_self (μ := volume)
      ((Ioi (-(1 / 2) : ℝ)).indicator φ) 1]
    congr 1; funext x
    by_cases hx : x ∈ Ioi (1 / 2 : ℝ)
    · have hx' : x - 1 ∈ Ioi (-(1 / 2) : ℝ) := by simp only [mem_Ioi] at *; linarith
      rw [indicator_of_mem hx, indicator_of_mem hx', hφ]
      congr 1; push_cast; ring
    · have hx' : x - 1 ∉ Ioi (-(1 / 2) : ℝ) := by simp only [mem_Ioi, not_lt] at *; linarith
      rw [indicator_of_notMem hx, indicator_of_notMem hx']
  have hh2 : (∫ x : ℝ in Ioi (1 / 2 : ℝ), h (-((x : ℂ) + ((-c : ℝ) : ℂ) * I))) =
      ∫ x : ℝ in Iic (-(1 / 2) : ℝ), φ x := by
    rw [← integral_comp_neg_Ioi]
    congr 1; funext x; rw [hφ]; congr 1; push_cast; ring
  have hsplit := integral_Iic_add_Ioi (b := -(1 / 2 : ℝ)) (μ := volume) (f := φ)
    hi.integrableOn hi.integrableOn
  simp only [sumPath_int]
  rw [hv1, hv2, hh2]
  rw [show (fun x : ℝ ↦ h ((x : ℂ) + c * I - 1)) = fun x : ℝ ↦ h ((x : ℂ) + c * I - 1) from rfl]
  rw [hh1, ← hsplit]
  ring

lemma n77_aa1_kerP_sub_one (x : ℂ) : sumPath_kerP (x - 1) = sumPath_kerP x := by
  have : cexp (2 * π * I * (x - 1)) = cexp (2 * π * I * x) := by
    rw [show 2 * π * I * (x - 1) = 2 * π * I * x - 2 * π * I by ring, Complex.exp_sub,
      Complex.exp_two_pi_mul_I, div_one]
  simp only [sumPath_kerP, this]

lemma n77_aa1_kerM_sub_one (x : ℂ) : sumPath_kerM (x - 1) = sumPath_kerM x := by
  have : cexp (-(2 * π * I * (x - 1))) = cexp (-(2 * π * I * x)) := by
    rw [show -(2 * π * I * (x - 1)) = -(2 * π * I * x) + 2 * π * I by ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  simp only [sumPath_kerM, this]

lemma n77_aa1_kerP_neg (x : ℂ) : sumPath_kerP (-x) = sumPath_kerM x := by
  simp only [sumPath_kerP, sumPath_kerM, mul_neg]

lemma n77_aa1_kerM_neg (x : ℂ) : sumPath_kerM (-x) = sumPath_kerP x := by
  simp only [sumPath_kerP, sumPath_kerM, mul_neg, neg_neg]

/-- `|e^{2πix}| = e^{−2π Im x}`. -/
lemma n77_aa1_norm_exp (x : ℂ) : ‖cexp (2 * π * I * x)‖ = Real.exp (-(2 * π * x.im)) := by
  rw [Complex.norm_exp]; congr 1; simp

/-- `|e^{2πix}/(1 − e^{2πix})| ≤ 1/(1 − e^{−2πc})` on `Im x = c > 0`. -/
lemma n77_aa1_norm_kerP_le {x : ℂ} (hx : 0 < x.im) :
    ‖sumPath_kerP x‖ ≤ 1 / (1 - Real.exp (-(2 * π * x.im))) := by
  have ha : Real.exp (-(2 * π * x.im)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  have hn := n77_aa1_norm_exp x
  rw [sumPath_kerP, norm_div]
  have h1 : 1 - Real.exp (-(2 * π * x.im)) ≤ ‖1 - cexp (2 * π * I * x)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (cexp (2 * π * I * x))
    rw [norm_one, hn] at this; exact this
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  rw [hn, one_mul]
  nlinarith [Real.exp_pos (-(2 * π * x.im))]

/-- `|e^{−2πix}/(1 − e^{−2πix})| ≤ 1/(1 − e^{2πc})` on `Im x = c < 0`. -/
lemma n77_aa1_norm_kerM_le {x : ℂ} (hx : x.im < 0) :
    ‖sumPath_kerM x‖ ≤ 1 / (1 - Real.exp (2 * π * x.im)) := by
  have h := n77_aa1_norm_kerP_le (x := -x) (by simp; linarith)
  rw [n77_aa1_kerP_neg] at h
  simpa using h

/-- Integrability on a horizontal line of a continuous function bounded by `K/(1 + x²)`. -/
lemma n77_aa1_integrable_line {g : ℂ → ℂ} {c K : ℝ}
    (hc : ∀ x : ℝ, ContinuousAt g ((x : ℂ) + c * I))
    (hb : ∀ x : ℝ, ‖g ((x : ℂ) + c * I)‖ ≤ K / (1 + x ^ 2)) :
    Integrable (fun x : ℝ ↦ g ((x : ℂ) + c * I)) := by
  have hcont : Continuous fun x : ℝ ↦ g ((x : ℂ) + c * I) :=
    continuous_iff_continuousAt.2 fun x ↦ ContinuousAt.comp (g := g)
      (f := fun y : ℝ ↦ (y : ℂ) + c * I) (x := x) (hc x) (by fun_prop)
  refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul K)
    hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  refine (hb x).trans_eq ?_
  rw [div_eq_mul_inv]

/-- **Lemma P400 (a)** of v284 (bilateral 3-integral summation formula). Let `η > 0` and `f`
holomorphic on an open set containing the closed strip `{|Im x| ≤ η}` with
`|f(x)| ≤ C/(1 + (Re x)²)` there. Then for `0 < η₊, η₋ ≤ η` and `−η ≤ η₀ ≤ η`:
`Σ_{j∈ℤ} f(j) = ∫_ℝ f(x + iη₀) dx + ∫_ℝ f(x + iη₊)·e^{2πi(x+iη₊)}/(1 − e^{2πi(x+iη₊)}) dx
+ ∫_ℝ f(x − iη₋)·e^{−2πi(x−iη₋)}/(1 − e^{−2πi(x−iη₋)}) dx`.

Scope: "holomorphic on a neighbourhood" is `DifferentiableOn ℂ f U`, `U` open containing the
closed strip; the sum over `ℤ` is a `HasSum`; the integrals are Lebesgue integrals over `ℝ`;
`η₀` may be any height in `[−η, η]` (the text: `[−η₋, η₊]`).
[formalises: v284 Lemma P400 (a)] -/
theorem n77_aa1_P400a {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {η C : ℝ} (hS : ∀ x : ℂ, |x.im| ≤ η → x ∈ U)
    (hb : ∀ x : ℂ, |x.im| ≤ η → ‖f x‖ ≤ C / (1 + x.re ^ 2))
    {η₀ ηp ηm : ℝ} (hp : 0 < ηp) (hp' : ηp ≤ η) (hm : 0 < ηm) (hm' : ηm ≤ η)
    (h0 : -η ≤ η₀) (h0' : η₀ ≤ η) :
    HasSum (fun j : ℤ ↦ f j)
      ((∫ x : ℝ, f ((x : ℂ) + η₀ * I)) +
        (∫ x : ℝ, f ((x : ℂ) + ηp * I) * (cexp (2 * π * I * ((x : ℂ) + ηp * I)) /
          (1 - cexp (2 * π * I * ((x : ℂ) + ηp * I))))) +
        ∫ x : ℝ, f ((x : ℂ) + ((-ηm : ℝ) : ℂ) * I) *
          (cexp (-(2 * π * I * ((x : ℂ) + ((-ηm : ℝ) : ℂ) * I))) /
            (1 - cexp (-(2 * π * I * ((x : ℂ) + ((-ηm : ℝ) : ℂ) * I)))))) := by
  have hη : 0 < η := lt_of_lt_of_le hp hp'
  have hC : 0 ≤ C := by
    have h := hb 0 (by simp [hη.le])
    have h2 : 0 ≤ C / (1 + (0 : ℂ).re ^ 2) := (norm_nonneg _).trans h
    simpa using h2
  have hcf : ∀ x : ℂ, |x.im| ≤ η → ContinuousAt f x := fun x hx ↦
    (hf.differentiableAt (hU.mem_nhds (hS x hx))).continuousAt
  -- the two shifted functions
  set g : ℂ → ℂ := fun x ↦ f (x - 1) with hg
  set k : ℂ → ℂ := fun x ↦ f (-x) with hk
  have hgd : DifferentiableOn ℂ g ((fun x ↦ x - 1) ⁻¹' U) :=
    hf.comp (by fun_prop) (fun x hx ↦ hx)
  have hkd : DifferentiableOn ℂ k ((fun x ↦ -x) ⁻¹' U) :=
    hf.comp (by fun_prop) (fun x hx ↦ hx)
  have hgU : IsOpen ((fun x : ℂ ↦ x - 1) ⁻¹' U) := hU.preimage (by fun_prop)
  have hkU : IsOpen ((fun x : ℂ ↦ -x) ⁻¹' U) := hU.preimage (by fun_prop)
  set K := C * (3 + η ^ 2) with hK
  have hgb : ∀ x : ℂ, 1 / 2 ≤ x.re → |x.im| ≤ η → ‖g x‖ ≤ K / (1 + ‖x‖ ^ 2) := by
    intro x hx1 hx2
    have him : |(x - 1).im| ≤ η := by simpa using hx2
    refine (hb _ him).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), hK]
    have hn : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hy : x.im ^ 2 ≤ η ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx2 2
    simp only [sub_re, one_re]
    rw [hn]
    have : C * (1 + x.re ^ 2 + x.im ^ 2) ≤ C * ((3 + η ^ 2) * (1 + (x.re - 1) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      nlinarith [sq_nonneg (x.re - 2), sq_nonneg (x.re - 1), sq_nonneg η]
    nlinarith
  have hkb : ∀ x : ℂ, 1 / 2 ≤ x.re → |x.im| ≤ η → ‖k x‖ ≤ K / (1 + ‖x‖ ^ 2) := by
    intro x hx1 hx2
    have him : |(-x).im| ≤ η := by simpa using hx2
    refine (hb _ him).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), hK]
    have hn : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hy : x.im ^ 2 ≤ η ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx2 2
    simp only [neg_re, neg_sq]
    rw [hn]
    have : C * (1 + x.re ^ 2 + x.im ^ 2) ≤ C * ((3 + η ^ 2) * (1 + x.re ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      nlinarith [sq_nonneg x.re, sq_nonneg η]
    nlinarith
  have hsg := sumPath_hasSum hgU hgd (fun x _ hx ↦ show x - 1 ∈ U from hS _ (by simpa using hx))
    hgb hp hp' hm hm' (abs_le.2 ⟨h0, h0'⟩)
  have hsk := sumPath_hasSum hkU hkd (fun x _ hx ↦ show -x ∈ U from hS _ (by simpa using hx))
    hkb hm hm' hp hp' (η₀ := -η₀) (abs_le.2 ⟨by linarith, by linarith⟩)
  have hsum := HasSum.of_nat_of_neg_add_one (f := fun j : ℤ ↦ f j)
    (m := sumPath_int g η₀ + sumPath_int (fun x ↦ g x * sumPath_kerP x) ηp +
      sumPath_int (fun x ↦ g x * sumPath_kerM x) (-ηm))
    (m' := sumPath_int k (-η₀) + sumPath_int (fun x ↦ k x * sumPath_kerP x) ηm +
      sumPath_int (fun x ↦ k x * sumPath_kerM x) (-ηp))
    (by convert hsg using 2 with j; simp [hg])
    (by convert hsk using 2 with j; simp [hk])
  -- rewrite the six path integrals as three line integrals
  have e1 : (fun x ↦ g x * sumPath_kerP x) = fun x ↦ f (x - 1) * sumPath_kerP (x - 1) := by
    funext x; simp only [hg, n77_aa1_kerP_sub_one]
  have e2 : (fun x ↦ g x * sumPath_kerM x) = fun x ↦ f (x - 1) * sumPath_kerM (x - 1) := by
    funext x; simp only [hg, n77_aa1_kerM_sub_one]
  have e3 : (fun x ↦ k x * sumPath_kerP x) = fun x ↦ f (-x) * sumPath_kerM (-x) := by
    funext x; simp only [hk, n77_aa1_kerM_neg]
  have e4 : (fun x ↦ k x * sumPath_kerM x) = fun x ↦ f (-x) * sumPath_kerP (-x) := by
    funext x; simp only [hk, n77_aa1_kerP_neg]
  rw [e1, e2, e3, e4] at hsum
  -- integrability on the three lines
  have i0 : Integrable (fun x : ℝ ↦ f ((x : ℂ) + η₀ * I)) := by
    refine n77_aa1_integrable_line (K := C) (fun x ↦ hcf _ ?_) (fun x ↦ ?_)
    · simpa using abs_le.2 ⟨h0, h0'⟩
    · have := hb ((x : ℂ) + η₀ * I) (by simpa using abs_le.2 ⟨h0, h0'⟩); simpa using this
  have hap : Real.exp (-(2 * π * ηp)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  have ham : Real.exp (2 * π * -ηm) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  have ip : Integrable (fun x : ℝ ↦ (fun z ↦ f z * sumPath_kerP z) ((x : ℂ) + ηp * I)) := by
    refine n77_aa1_integrable_line (g := fun z ↦ f z * sumPath_kerP z)
      (K := C * (1 / (1 - Real.exp (-(2 * π * ηp)))))
      (fun x ↦ ?_) (fun x ↦ ?_)
    · refine (hcf _ (by simpa [abs_of_pos hp] using hp')).mul ?_
      have hne := sumPath_exp_ne_one_of_im (x := (x : ℂ) + ηp * I) (by simp; linarith)
      have hne' : 1 - cexp (2 * π * I * ((x : ℂ) + ηp * I)) ≠ 0 :=
        fun h ↦ hne (by linear_combination -h)
      unfold sumPath_kerP
      exact (by fun_prop : ContinuousAt (fun z : ℂ ↦ cexp (2 * π * I * z)) _).div
        (by fun_prop) hne'
    · rw [norm_mul]
      have h1 := hb ((x : ℂ) + ηp * I) (by simpa [abs_of_pos hp] using hp')
      have h2 := n77_aa1_norm_kerP_le (x := (x : ℂ) + ηp * I) (by simpa using hp)
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
        sub_zero, add_zero, add_im, ofReal_im, mul_im, zero_add] at h1 h2
      have hpos : 0 ≤ 1 / (1 - Real.exp (-(2 * π * ηp))) := by
        have := sub_pos.2 hap; positivity
      calc ‖f ((x : ℂ) + ηp * I)‖ * ‖sumPath_kerP ((x : ℂ) + ηp * I)‖
          ≤ C / (1 + x ^ 2) * (1 / (1 - Real.exp (-(2 * π * ηp)))) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = C * (1 / (1 - Real.exp (-(2 * π * ηp)))) / (1 + x ^ 2) := by ring
  have im : Integrable (fun x : ℝ ↦
      (fun z ↦ f z * sumPath_kerM z) ((x : ℂ) + ((-ηm : ℝ) : ℂ) * I)) := by
    refine n77_aa1_integrable_line (g := fun z ↦ f z * sumPath_kerM z)
      (K := C * (1 / (1 - Real.exp (2 * π * -ηm))))
      (fun x ↦ ?_) (fun x ↦ ?_)
    · refine (hcf _ (by simpa [abs_of_pos hm] using hm')).mul ?_
      have hne := sumPath_exp_ne_one_of_im (x := (x : ℂ) + ((-ηm : ℝ) : ℂ) * I)
        (by simp; linarith)
      have hne0 : cexp (2 * π * I * ((x : ℂ) + ((-ηm : ℝ) : ℂ) * I)) ≠ 0 :=
        Complex.exp_ne_zero _
      have hne' : 1 - cexp (-(2 * π * I * ((x : ℂ) + ((-ηm : ℝ) : ℂ) * I))) ≠ 0 := by
        rw [Complex.exp_neg, sub_ne_zero]; intro h
        apply hne; rw [eq_comm, inv_eq_one] at h; exact h
      unfold sumPath_kerM
      exact (by fun_prop : ContinuousAt (fun z : ℂ ↦ cexp (-(2 * π * I * z))) _).div
        (by fun_prop) hne'
    · rw [norm_mul]
      have h1 := hb ((x : ℂ) + ((-ηm : ℝ) : ℂ) * I) (by simpa [abs_of_pos hm] using hm')
      have h2 := n77_aa1_norm_kerM_le (x := (x : ℂ) + ((-ηm : ℝ) : ℂ) * I) (by simpa using hm)
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
        sub_zero, add_zero, add_im, mul_im, zero_add] at h1 h2
      have hpos : 0 ≤ 1 / (1 - Real.exp (2 * π * -ηm)) := by
        have := sub_pos.2 ham; positivity
      calc ‖f ((x : ℂ) + ((-ηm : ℝ) : ℂ) * I)‖ *
            ‖sumPath_kerM ((x : ℂ) + ((-ηm : ℝ) : ℂ) * I)‖
          ≤ C / (1 + x ^ 2) * (1 / (1 - Real.exp (2 * π * -ηm))) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = C * (1 / (1 - Real.exp (2 * π * -ηm))) / (1 + x ^ 2) := by ring
  have p0 := n77_aa1_sumPath_pair f η₀ i0
  have pp := n77_aa1_sumPath_pair (fun z ↦ f z * sumPath_kerP z) ηp ip
  have pm := n77_aa1_sumPath_pair (fun z ↦ f z * sumPath_kerM z) (-ηm) im
  beta_reduce at pp pm
  try rw [neg_neg] at pm
  have key : HasSum (fun j : ℤ ↦ f j) ((∫ x : ℝ, f ((x : ℂ) + η₀ * I)) +
      (∫ x : ℝ, f ((x : ℂ) + ηp * I) * sumPath_kerP ((x : ℂ) + ηp * I)) +
      ∫ x : ℝ, f ((x : ℂ) + ((-ηm : ℝ) : ℂ) * I) *
        sumPath_kerM ((x : ℂ) + ((-ηm : ℝ) : ℂ) * I)) := by
    convert hsum using 1
    rw [← p0, ← pp, ← pm]
    simp only [hg, hk]
    ring
  simpa only [sumPath_kerP, sumPath_kerM] using key

end MockTheta.N77
