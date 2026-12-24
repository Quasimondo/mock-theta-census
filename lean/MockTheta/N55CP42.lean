module

public import MockTheta.Clausen
public import QSeries.Analytic.ConvexMidpoint
public import QSeries.Analytic.QPochhammerInf
import Mathlib.Tactic

/-!
# v74 Lemma P42: `log(−Pw; P²)_∞` against `Li₂(−w)/(2ε)`

For `w > 0`, `ε > 0`, `P = e^{−ε}`:
`Li₂(−w)/(2ε) ≤ −log(−Pw; P²)_∞ ≤ Li₂(−w)/(2ε) + (ε/2)·w/(1 + w)`.

`g(t) = log(1 + w e^{−t})` is convex (`g′(t) = −w/(e^t + w)` increases), it has the primitive
`F(t) = Re Li₂(−w e^{−t})` (`V189.Li2c`, the dilogarithm on `ℂ ∖ [1, ∞)`), and `F(t) → 0` as
`t → ∞`. `log(−Pw; P²)_∞ = Σ_k g((2k + 1)ε)` is a midpoint sum with step `2ε`; the convex midpoint
bounds of `QSeries.Analytic.convex_midpoint_sum_bounds` telescope, and `g′(0) = −w/(1 + w)`.
-/

@[expose] public section

open Real Filter Topology
open MockTheta.V189 QSeries.Analytic

noncomputable section

namespace MockTheta.N55

/-- `g(t) = log(1 + w e^{−t})`. -/
def n55c_g (w t : ℝ) : ℝ := Real.log (1 + w * rexp (-t))

/-- `g′(t) = −w/(e^t + w)`. -/
def n55c_dg (w t : ℝ) : ℝ := -(w / (rexp t + w))

/-- The primitive `F(t) = Re Li₂(−w e^{−t})` of `g`. -/
def n55c_F (w t : ℝ) : ℝ := (Li2c (-((w * rexp (-t) : ℝ) : ℂ))).re

lemma n55c_one_add_pos {w : ℝ} (hw : 0 ≤ w) (t : ℝ) : 0 < 1 + w * rexp (-t) := by positivity

lemma n55c_hasDerivAt_g {w : ℝ} (hw : 0 ≤ w) (t : ℝ) :
    HasDerivAt (n55c_g w) (n55c_dg w t) t := by
  have h := (((hasDerivAt_neg t).exp).const_mul w).const_add 1 |>.log
    (n55c_one_add_pos hw t).ne'
  refine h.congr_deriv ?_
  simp only [n55c_dg]
  have he : rexp (-t) = (rexp t)⁻¹ := Real.exp_neg t
  have hp := Real.exp_pos t
  rw [he]
  field_simp

lemma n55c_dg_mono {w : ℝ} (hw : 0 ≤ w) : Monotone (n55c_dg w) := by
  intro a b hab
  simp only [n55c_dg, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left hw (by positivity)
    (by linarith [Real.exp_le_exp.2 hab])

lemma n55c_dg_nonpos {w : ℝ} (hw : 0 ≤ w) (t : ℝ) : n55c_dg w t ≤ 0 := by
  simp only [n55c_dg, neg_nonpos]; positivity

lemma n55c_dg_zero (w : ℝ) : n55c_dg w 0 = -(w / (1 + w)) := by simp [n55c_dg]

lemma n55c_hasDerivAt_F {w : ℝ} (hw : 0 ≤ w) (t : ℝ) :
    HasDerivAt (n55c_F w) (n55c_g w t) t := by
  set E : ℂ → ℂ := fun u ↦ Li2c (-(w : ℂ) * Complex.exp (-u))
  have hmem : -(w : ℂ) * Complex.exp (-(t : ℂ)) ∈ Uslit := by
    have : -(w : ℂ) * Complex.exp (-(t : ℂ)) = ((-(w * rexp (-t)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, mem_Ud]; left
    rw [Complex.ofReal_re]
    have : 0 ≤ w * rexp (-t) := by positivity
    linarith
  have hE : HasDerivAt E (fL (-(w : ℂ) * Complex.exp (-(t : ℂ))) *
      (-(w : ℂ) * (Complex.exp (-(t : ℂ)) * -1))) (t : ℂ) :=
    HasDerivAt.comp (t : ℂ) (hasDerivAt_Li2c hmem)
      (((Complex.hasDerivAt_exp (-(t : ℂ))).comp (t : ℂ) (hasDerivAt_neg _)).const_mul (-(w : ℂ)))
  have hF := hE.real_of_complex
  have hfun : (fun x : ℝ ↦ (E x).re) = n55c_F w := by
    funext x
    simp only [E, n55c_F]
    congr 2
    push_cast
    ring
  rw [hfun] at hF
  refine hF.congr_deriv ?_
  set z : ℝ := w * rexp (-t)
  have hz : -(w : ℂ) * Complex.exp (-(t : ℂ)) = ((-z : ℝ) : ℂ) := by
    simp only [z]; push_cast; ring
  rw [hz]
  have hzr : (-(w : ℂ) * (Complex.exp (-(t : ℂ)) * -1)) = ((z : ℝ) : ℂ) := by
    simp only [z]; push_cast; ring
  rw [hzr]
  rcases eq_or_lt_of_le (show 0 ≤ z by positivity) with h0 | h0
  · rw [← h0]; simp [n55c_g, z, ← h0]
  rw [fL_eq (by exact_mod_cast (neg_ne_zero.2 h0.ne'))]
  have : ((1 : ℂ) - ((-z : ℝ) : ℂ)) = ((1 + z : ℝ) : ℂ) := by push_cast; ring
  rw [this, ← Complex.ofReal_log (by positivity)]
  have hz0 : (z : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  rw [show -((Real.log (1 + z) : ℝ) : ℂ) / ((-z : ℝ) : ℂ) * (z : ℂ) =
      ((Real.log (1 + z) : ℝ) : ℂ) by push_cast; field_simp]
  simp [n55c_g, z]

lemma n55c_tendsto_F (w : ℝ) : Tendsto (n55c_F w) atTop (𝓝 0) := by
  have hc : ContinuousAt Li2c 0 := (hasDerivAt_Li2c zero_mem_Ud).continuousAt
  have h1 : Tendsto (fun t : ℝ ↦ w * rexp (-t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul w)
  have h2 : Tendsto (fun t : ℝ ↦ -((w * rexp (-t) : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp h1).neg
  have h3 := (Complex.continuous_re.tendsto _).comp ((hc.tendsto).comp h2)
  rw [Li2c_zero, Complex.zero_re] at h3
  exact h3

/-- The midpoint sum bounds, at `c = 0`, step `2ε`, after `N → ∞`. -/
lemma n55c_sum_bounds {w ε : ℝ} (hw : 0 ≤ w) (hε : 0 < ε) :
    Summable (fun k : ℕ ↦ n55c_g w ((2 * k + 1) * ε)) ∧
    2 * ε * ∑' k : ℕ, n55c_g w ((2 * k + 1) * ε) ≤ -n55c_F w 0 ∧
    -n55c_F w 0 ≤ 2 * ε * ∑' k : ℕ, n55c_g w ((2 * k + 1) * ε) + ε ^ 2 * (w / (1 + w)) := by
  have hsum : Summable (fun k : ℕ ↦ n55c_g w ((2 * k + 1) * ε)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ Real.log_nonneg (by
        have : 0 ≤ w * rexp (-((2 * k + 1) * ε)) := by positivity
        linarith)) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (Real.exp_pos (-(2 * ε))).le
        (Real.exp_lt_one_iff.2 (by linarith))).mul_left (w * rexp (-ε)))
    simp only [n55c_g]
    refine (Real.log_le_sub_one_of_pos (n55c_one_add_pos hw _)).trans (le_of_eq ?_)
    have : rexp (-((2 * k + 1) * ε)) = rexp (-ε) * rexp (-(2 * ε)) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    rw [this]; ring
  have hT := hsum.hasSum.tendsto_sum_nat
  have hB := fun N : ℕ ↦ convex_midpoint_sum_bounds (n55c_hasDerivAt_F hw) (n55c_hasDerivAt_g hw)
    (n55c_dg_mono hw) 0 hε.le N
  have hlim : Tendsto (fun N : ℕ ↦ n55c_F w (0 + 2 * N * ε)) atTop (𝓝 0) := by
    refine (n55c_tendsto_F w).comp ?_
    refine tendsto_atTop_add_const_left _ _ ?_
    refine Tendsto.atTop_mul_const hε ?_
    exact (tendsto_natCast_atTop_atTop).const_mul_atTop two_pos
  simp only [zero_add] at hB hlim
  refine ⟨hsum, ?_, ?_⟩
  · refine le_of_tendsto_of_tendsto ((hT.const_mul (2 * ε))) (hlim.sub_const (n55c_F w 0) |>.congr
      (fun _ ↦ rfl)) (Eventually.of_forall fun N ↦ ?_) |>.trans_eq (by ring)
    exact (hB N).1
  · have hup : ∀ N : ℕ, n55c_F w (2 * N * ε) - n55c_F w 0 ≤
        2 * ε * ∑ k ∈ Finset.range N, n55c_g w ((2 * k + 1) * ε) + ε ^ 2 * (w / (1 + w)) := by
      intro N
      refine (hB N).2.trans ?_
      have := n55c_dg_nonpos hw (2 * N * ε)
      rw [n55c_dg_zero]
      nlinarith [sq_nonneg ε]
    have := le_of_tendsto_of_tendsto (hlim.sub_const (n55c_F w 0))
      ((hT.const_mul (2 * ε)).add_const (ε ^ 2 * (w / (1 + w)))) (Eventually.of_forall hup)
    linarith

/-- `log(−Pw; P²)_∞ = Σ_k log(1 + w e^{−(2k+1)ε})` for `P = e^{−ε}`. -/
lemma n55c_log_qPoch {w ε : ℝ} (hw : 0 ≤ w) (hε : 0 < ε) :
    Real.log (qPochhammerInf (-(rexp (-ε) * w)) (rexp (-ε) ^ 2)) =
      ∑' k : ℕ, n55c_g w ((2 * k + 1) * ε) := by
  have hsum := (n55c_sum_bounds hw hε).1
  have hq : ‖rexp (-ε) ^ 2‖ < 1 := by
    rw [norm_pow, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith)) two_ne_zero
  have hterm : ∀ k : ℕ, 1 - -(rexp (-ε) * w) * (rexp (-ε) ^ 2) ^ k =
      1 + w * rexp (-((2 * k + 1) * ε)) := by
    intro k
    have e1 : rexp (-ε) * (rexp (-ε) ^ 2) ^ k = rexp (-((2 * k + 1) * ε)) := by
      rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
    linear_combination w * e1
  have hP := hasProd_qPochhammerInf (-(rexp (-ε) * w)) hq
  simp_rw [hterm] at hP
  have hP2 := hasProd_of_hasSum_log (fun k ↦ n55c_one_add_pos hw _) hsum.hasSum
  rw [hP.unique hP2, Real.log_exp]

/-- [formalises: v74 Lemma P42]

`Li₂(−w)/(2ε) ≤ −log(−Pw; P²)_∞ ≤ Li₂(−w)/(2ε) + (ε/2)·w/(1 + w)` for `w > 0`, `ε > 0`,
`P = e^{−ε}`.

Scope: `Li₂(−w)` is `Re Li2c(−w)`, the real part of the principal dilogarithm `V189.Li2c` on
`ℂ ∖ [1, ∞)` (`Li₂(−w)` is real for `w > 0`; only the real part is used); `(−Pw; P²)_∞` is
RogersRamanujan's `qPochhammerInf (−Pw) (P²)` over `ℝ`. Also holds for `w = 0`. -/
theorem n55c_lemmaP42 {w ε : ℝ} (hw : 0 ≤ w) (hε : 0 < ε) :
    (Li2c (-(w : ℂ))).re / (2 * ε) ≤
        -Real.log (qPochhammerInf (-(rexp (-ε) * w)) (rexp (-ε) ^ 2)) ∧
      -Real.log (qPochhammerInf (-(rexp (-ε) * w)) (rexp (-ε) ^ 2)) ≤
        (Li2c (-(w : ℂ))).re / (2 * ε) + ε / 2 * (w / (1 + w)) := by
  obtain ⟨-, h1, h2⟩ := n55c_sum_bounds hw hε
  rw [n55c_log_qPoch hw hε]
  have hF0 : n55c_F w 0 = (Li2c (-(w : ℂ))).re := by simp [n55c_F]
  rw [hF0] at h1 h2
  constructor
  · rw [div_le_iff₀ (by positivity)]; linarith
  · set S := ∑' k : ℕ, n55c_g w ((2 * k + 1) * ε)
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).2
      (show (-S - ε / 2 * (w / (1 + w))) * (2 * ε) ≤ (Li2c (-(w : ℂ))).re by nlinarith)
    linarith

end MockTheta.N55
