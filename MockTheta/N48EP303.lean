module

public import MockTheta.N48EP266
public import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic

/-!
# Lemma P303 (a) and (e) of v232: the zero set of `Im Φ` over `(0, π)`, and the exit

`Φ(u) = −u²/2 + ½Li₂(e^{iu})` (`V210.Phi`, the series of `Li₂`, for `Im u ≥ 0`). On the
half-strip `0 < Re u < π`, `Im u ≥ 0`, `Φ` agrees with `Φ_c(u) = −u²/2 + ½Li₂(e^{iu})` built from
the continuation `Li2c` of `Li₂` to `ℂ ∖ [1, ∞)`, which is analytic on the whole vertical strip
`0 < Re u < π` (there `Im e^{iu} > 0`) with `Φ_c′(u) = −u − (i/2)·log(1 − e^{iu})`. So
`y ↦ Im Φ_c(x + iy)` has the derivative `Re Φ′ = −x + ½·arg(1 − e^{iu}) < −x` on all of `ℝ`:
it is strictly decreasing and lies below `½Cl₂(x) − xy` for `y ≥ 0`, which gives exactly one zero
`y(x) > 0` and `y(x) ≤ Cl₂(x)/(2x) ≤ (π − x)·log 2/(2x)`.

Part (e): `y₃ = y(14/5) < 0.0424` by (a); on the line `ℝ + iy₃` the bounds `|Li₂| ≤ π²/6` and
`|Im Li₂| ≤ V` on the closed disc (the latter from `Im Li₂(e^{iθ}) = Cl₂(θ)` and the maximum
principle for `e^{∓i·Li₂}`) give `Re Φ ≤ −x²/2 + y₃²/2 + π²/12`, `|Im Φ| ≤ x·y₃ + V/2`, hence
`H ≤ (Im Φ)²/(4|Re Φ|) ≤ h(x)`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N48

open MockTheta.V189

/-- `Φ′(u) = −u − (i/2)·log(1 − e^{iu})`. -/
def n48_ePhiD (u : ℂ) : ℂ := -u - I / 2 * Complex.log (1 - cexp (I * u))

/-- `Φ` with the continuation `Li2c` of `Li₂` to `ℂ ∖ [1, ∞)`. -/
def n48_ePhic (u : ℂ) : ℂ := -u ^ 2 / 2 + Li2c (cexp (I * u)) / 2

lemma n48_e_exp_line (x y : ℝ) :
    (cexp (I * (x + y * I))).im = Real.exp (-y) * Real.sin x ∧
      ‖cexp (I * (x + y * I))‖ = Real.exp (-y) := by
  have h : I * ((x : ℂ) + y * I) = ((-y : ℝ) : ℂ) + (x : ℝ) * I := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [h, Complex.exp_im, Complex.norm_exp]
  simp

lemma n48_e_line_im_pos {x : ℝ} (hx0 : 0 < x) (hxπ : x < π) (y : ℝ) :
    0 < (cexp (I * (x + y * I))).im := by
  rw [(n48_e_exp_line x y).1]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hx0 hxπ)

lemma n48_e_mem_Uslit {x : ℝ} (hx0 : 0 < x) (hxπ : x < π) (y : ℝ) :
    cexp (I * (x + y * I)) ∈ Uslit :=
  mem_Ud.2 (Or.inr (n48_e_line_im_pos hx0 hxπ y).ne')

lemma n48_e_Phic_eq {x y : ℝ} (hx0 : 0 < x) (hxπ : x < π) (hy : 0 ≤ y) :
    n48_ePhic (x + y * I) = V210.Phi (x + y * I) := by
  have hn : ‖cexp (I * (x + y * I))‖ ≤ 1 := by
    rw [(n48_e_exp_line x y).2, Real.exp_le_one_iff]; linarith
  have h1 : cexp (I * (x + y * I)) ≠ 1 := fun h ↦ by
    have := n48_e_line_im_pos hx0 hxπ y
    rw [h, one_im] at this; exact lt_irrefl _ this
  rw [n48_ePhic, V210.Phi, Li2c_eq_Li2 hn h1]

lemma n48_e_hasDerivAt_Phic {u : ℂ} (hu : cexp (I * u) ∈ Uslit) :
    HasDerivAt n48_ePhic (n48_ePhiD u) u := by
  set w := cexp (I * u)
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hin : HasDerivAt (fun z : ℂ ↦ cexp (I * z)) (w * I) u := by
    have := ((hasDerivAt_id u).const_mul I).cexp
    refine this.congr_deriv ?_; simp only [w, id]; ring
  have h := ((hasDerivAt_pow 2 u).neg.div_const 2).add
    (((hasDerivAt_Li2c hu).comp u hin).div_const 2)
  refine h.congr_deriv ?_
  rw [fL_eq hw0, n48_ePhiD]
  field_simp
  ring

/-- `y ↦ Im Φ_c(x + iy)` has the derivative `Re Φ′(x + iy)` (`0 < x < π`, every real `y`). -/
lemma n48_e_hasDerivAt_line {x : ℝ} (hx0 : 0 < x) (hxπ : x < π) (y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ (n48_ePhic (x + y' * I)).im) (n48_ePhiD (x + y * I)).re y := by
  have hin : HasDerivAt (fun w : ℂ ↦ (x : ℂ) + w * I) I (y : ℂ) := by
    have := ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (x : ℂ)
    simpa using this
  have hc := ((n48_e_hasDerivAt_Phic (n48_e_mem_Uslit hx0 hxπ y)).comp (y : ℂ) hin).comp_ofReal
  have him := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt y hc
  refine him.congr_deriv ?_
  simp [Complex.imCLM_apply]

lemma n48_e_PhiD_re (x y : ℝ) :
    (n48_ePhiD (x + y * I)).re = -x + Complex.arg (1 - cexp (I * (x + y * I))) / 2 := by
  simp only [n48_ePhiD, sub_re, neg_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
    mul_zero, mul_one, sub_zero, zero_mul, div_re, div_im, Complex.log_re, Complex.log_im]
  simp
  ring

lemma n48_e_PhiD_re_lt {x : ℝ} (hx0 : 0 < x) (hxπ : x < π) (y : ℝ) :
    (n48_ePhiD (x + y * I)).re < -x := by
  rw [n48_e_PhiD_re]
  have : Complex.arg (1 - cexp (I * (x + y * I))) < 0 := by
    rw [Complex.arg_neg_iff, sub_im, one_im]
    linarith [n48_e_line_im_pos hx0 hxπ y]
  linarith

/-- `Cl₂(x) > 0` for `0 < x < π`. -/
lemma n48_e_Cl2_pos {x : ℝ} (hx0 : 0 < x) (hxπ : x < π) : 0 < Cl2 x := by
  have hp := Real.pi_pos
  rcases le_total x (π / 3) with h | h
  · have hmono : StrictMonoOn Cl2 (Icc 0 (π / 3)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_Cl2.continuousOn
        (fun z hz ↦ ?_)
      rw [interior_Icc] at hz
      rw [(hasDerivAt_Cl2 hz.1 (by linarith [hz.2])).deriv, neg_pos]
      apply Real.log_neg (two_sin_half_pos hz.1 (by linarith [hz.2]))
      have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := z / 2) (y := π / 6)
        (by linarith [hz.1]) (by linarith) (by linarith [hz.2])
      rw [Real.sin_pi_div_six] at this; linarith
    have := hmono ⟨le_rfl, by linarith⟩ ⟨hx0.le, h⟩ hx0
    rwa [Cl2_zero] at this
  · have hanti : StrictAntiOn Cl2 (Icc (π / 3) π) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_Cl2.continuousOn
        (fun z hz ↦ ?_)
      rw [interior_Icc] at hz
      rw [(hasDerivAt_Cl2 (by linarith [hz.1]) (by linarith [hz.2])).deriv, neg_lt_zero]
      apply Real.log_pos
      have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := π / 6) (y := z / 2)
        (by linarith) (by linarith [hz.2]) (by linarith [hz.1])
      rw [Real.sin_pi_div_six] at this; linarith
    have := hanti ⟨h, hxπ.le⟩ ⟨by linarith, le_rfl⟩ hxπ
    rwa [Cl2_pi] at this

/-- **Lemma P303 (a)** of v232: for `u = x + iy`, `0 < x < π`, `y ≥ 0`:
`∂ Im Φ/∂y = Re Φ′(u) = −x + ½·arg(1 − e^{iu}) ≤ −x`; for every `0 < x < π` there is exactly
one `y = y(x) > 0` with `Im Φ(x + iy) = 0`, and `0 < y(x) ≤ Cl₂(x)/(2x) ≤ (π − x)·log 2/(2x)`.

[formalises: v232 Lemma P303 (a)]

Scope: `Φ(u) = −u²/2 + ½Li₂(e^{iu})` with the series of `Li₂` (`V210.Phi`), `Φ′(u) =
−u − (i/2)·log(1 − e^{iu})` with the principal logarithm (`n48_ePhiD`). The derivative in `y` is
stated within `y ≥ 0` (the series is not defined below the real axis; at `y = 0` it is the
one-sided derivative); the inequality `Re Φ′ ≤ −x` is proved strictly. Part (e) is
`n48_eP303_e`; parts (b)–(d) are in N52P303.lean (`N52.n52_ift_P303_whole`). -/
theorem n48_eP303_a :
    (∀ x y : ℝ, 0 < x → x < π → 0 ≤ y →
      HasDerivWithinAt (fun y' : ℝ ↦ (V210.Phi (x + y' * I)).im)
        (n48_ePhiD (x + y * I)).re (Ici 0) y ∧
      (n48_ePhiD (x + y * I)).re = -x + Complex.arg (1 - cexp (I * (x + y * I))) / 2 ∧
      (n48_ePhiD (x + y * I)).re < -x) ∧
    (∀ x : ℝ, 0 < x → x < π → ∃! y : ℝ, 0 < y ∧ (V210.Phi (x + y * I)).im = 0) ∧
    (∀ x y : ℝ, 0 < x → x < π → 0 < y → (V210.Phi (x + y * I)).im = 0 →
      y ≤ Cl2 x / (2 * x) ∧ Cl2 x / (2 * x) ≤ (π - x) * Real.log 2 / (2 * x)) := by
  -- the function `g(y) = Im Φ_c(x + iy)`
  have hg0 : ∀ x : ℝ, 0 < x → x < π → (n48_ePhic (x + (0 : ℝ) * I)).im = Cl2 x / 2 := by
    intro x hx0 hxπ
    rw [n48_e_Phic_eq hx0 hxπ le_rfl]
    have := (Phi_re_im x).2
    simpa using this
  have hbelow : ∀ x : ℝ, 0 < x → x < π → ∀ y : ℝ, 0 ≤ y →
      (n48_ePhic (x + y * I)).im ≤ Cl2 x / 2 - x * y := by
    intro x hx0 hxπ y hy
    have hanti : Antitone (fun y' : ℝ ↦ (n48_ePhic (x + y' * I)).im + x * y') := by
      have hd : ∀ z : ℝ, HasDerivAt (fun y' : ℝ ↦ (n48_ePhic (x + y' * I)).im + x * y')
          ((n48_ePhiD (x + z * I)).re + x) z := fun z ↦
        ((n48_e_hasDerivAt_line hx0 hxπ z).add ((hasDerivAt_id' z).const_mul x)).congr_deriv
          (by ring)
      refine antitone_of_deriv_nonpos (fun z ↦ (hd z).differentiableAt) (fun z ↦ ?_)
      rw [(hd z).deriv]
      linarith [n48_e_PhiD_re_lt hx0 hxπ z]
    have := hanti hy
    simp only [mul_zero, add_zero] at this
    rw [hg0 x hx0 hxπ] at this
    linarith
  have hstrict : ∀ x : ℝ, 0 < x → x < π →
      StrictAnti (fun y' : ℝ ↦ (n48_ePhic (x + y' * I)).im) := by
    intro x hx0 hxπ
    refine strictAnti_of_deriv_neg (fun z ↦ ?_)
    rw [(n48_e_hasDerivAt_line hx0 hxπ z).deriv]
    linarith [n48_e_PhiD_re_lt hx0 hxπ z]
  refine ⟨fun x y hx0 hxπ hy ↦ ⟨?_, n48_e_PhiD_re x y, n48_e_PhiD_re_lt hx0 hxπ y⟩,
    fun x hx0 hxπ ↦ ?_, fun x y hx0 hxπ hy h ↦ ?_⟩
  · refine (n48_e_hasDerivAt_line hx0 hxπ y).hasDerivWithinAt.congr (fun z hz ↦ ?_) ?_
    · rw [n48_e_Phic_eq hx0 hxπ hz]
    · rw [n48_e_Phic_eq hx0 hxπ hy]
  · have hC := n48_e_Cl2_pos hx0 hxπ
    set Y := Cl2 x / (2 * x)
    have hY : 0 < Y := by positivity
    have hgY : (n48_ePhic (x + Y * I)).im ≤ 0 := by
      have := hbelow x hx0 hxπ Y hY.le
      have e : x * Y = Cl2 x / 2 := by simp only [Y]; field_simp
      linarith
    have hcont : ContinuousOn (fun y' : ℝ ↦ (n48_ePhic (x + y' * I)).im) (Icc 0 Y) :=
      fun z _ ↦ (n48_e_hasDerivAt_line hx0 hxπ z).continuousAt.continuousWithinAt
    obtain ⟨y, hyI, hy0⟩ := intermediate_value_Icc' hY.le hcont
      ⟨hgY, by rw [hg0 x hx0 hxπ]; linarith⟩
    have hypos : 0 < y := by
      rcases eq_or_lt_of_le hyI.1 with h | h
      · rw [← h] at hy0
        have := hg0 x hx0 hxπ
        simp only at hy0
        rw [hy0] at this; linarith
      · exact h
    refine ⟨y, ⟨hypos, ?_⟩, fun y' ⟨hy'0, hy'⟩ ↦ ?_⟩
    · rw [← n48_e_Phic_eq hx0 hxπ hypos.le]; exact hy0
    · rw [← n48_e_Phic_eq hx0 hxπ hy'0.le] at hy'
      exact (hstrict x hx0 hxπ).injective (hy'.trans hy0.symm)
  · rw [← n48_e_Phic_eq hx0 hxπ hy.le] at h
    have h1 := hbelow x hx0 hxπ y hy.le
    rw [h] at h1
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ (by positivity)]; linarith
    · exact div_le_div_of_nonneg_right
        (n48_eP266_Cl2_le_log2 hx0.le hxπ.le) (by positivity)

/-! ### Part (e) -/

lemma n48_e_norm_Li2_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖V210.Li2 z‖ ≤ π ^ 2 / 6 := by
  have h : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 1] at this
    simpa using this
  have hb : ∀ k : ℕ, ‖z ^ (k + 1) / ((k : ℂ) + 1) ^ 2‖ ≤ 1 / ((k : ℝ) + 1) ^ 2 := fun k ↦ by
    rw [norm_div, norm_pow, norm_pow, show ((k : ℂ) + 1) = ((k + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz) (by positivity)
  have hs : Summable fun k : ℕ ↦ ‖z ^ (k + 1) / ((k : ℂ) + 1) ^ 2‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb h.summable
  unfold V210.Li2
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hb h.summable).trans h.tsum_eq.le)

/-- `|Im Li₂(z)| ≤ V` on the closed unit disc: `Im Li₂ = Cl₂` on the circle, and the maximum
principle for `e^{∓i·Li₂}`. -/
lemma n48_e_abs_im_Li2_le {z : ℂ} (hz : ‖z‖ ≤ 1) : |(V210.Li2 z).im| ≤ V210.Vcl := by
  have hd : ∀ c : ℂ, DiffContOnCl ℂ (fun w ↦ cexp (c * V210.Li2 w)) (Metric.ball 0 1) :=
    fun c ↦ ⟨fun w hw ↦ ((((hasDerivAt_Li2_series
      (mem_ball_zero_iff.1 hw)).differentiableAt).const_mul c).cexp).differentiableWithinAt, by
        rw [closure_ball _ one_ne_zero]; exact (continuousOn_const.mul continuousOn_Li2).cexp⟩
  have hb : ∀ w ∈ frontier (Metric.ball (0 : ℂ) 1), |(V210.Li2 w).im| ≤ V210.Vcl := by
    intro w hw
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hw
    have e := norm_mul_exp_arg_mul_I w
    rw [hw, ofReal_one, one_mul] at e
    rw [← e, Li2_exp, V210.Vcl_eq]
    simpa using abs_Cl2_le (arg w)
  have hz' : z ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 hz
  have hn : ∀ (c : ℂ) (w : ℂ), ‖cexp (c * V210.Li2 w)‖ = Real.exp ((c * V210.Li2 w).re) :=
    fun c w ↦ Complex.norm_exp _
  have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball (hd (-I))
    (C := Real.exp V210.Vcl) (fun w hw ↦ by
      rw [hn, Real.exp_le_exp]; simp; linarith [(abs_le.1 (hb w hw)).2]) hz'
  have h2 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball (hd I)
    (C := Real.exp V210.Vcl) (fun w hw ↦ by
      rw [hn, Real.exp_le_exp]; simp; linarith [(abs_le.1 (hb w hw)).1]) hz'
  rw [hn, Real.exp_le_exp] at h1 h2
  have e1 : (-I * V210.Li2 z).re = (V210.Li2 z).im := by simp
  have e2 : (I * V210.Li2 z).re = -(V210.Li2 z).im := by simp
  rw [e1] at h1
  rw [e2] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- `h(x) = (x·y₃ + V/2)²/(4·(x²/2 − y₃²/2 − π²/12))`. -/
def n48_e_h (y₃ x : ℝ) : ℝ :=
  (x * y₃ + V210.Vcl / 2) ^ 2 / (4 * (x ^ 2 / 2 - y₃ ^ 2 / 2 - π ^ 2 / 12))

lemma n48_e_Phi_line (x y : ℝ) (hy : 0 ≤ y) :
    (V210.Phi (x + y * I)).re ≤ -x ^ 2 / 2 + y ^ 2 / 2 + π ^ 2 / 12 ∧
      |(V210.Phi (x + y * I)).im| ≤ |x| * y + V210.Vcl / 2 := by
  have hz : ‖cexp (I * (x + y * I))‖ ≤ 1 := by
    rw [(n48_e_exp_line x y).2, Real.exp_le_one_iff]; linarith
  have hL := n48_e_norm_Li2_le hz
  have hI := n48_e_abs_im_Li2_le hz
  have hre : (V210.Phi (x + y * I)).re =
      -(x ^ 2 - y ^ 2) / 2 + (V210.Li2 (cexp (I * (x + y * I)))).re / 2 := by
    simp [V210.Phi, sq]
  have him : (V210.Phi (x + y * I)).im =
      -(x * y) + (V210.Li2 (cexp (I * (x + y * I)))).im / 2 := by
    simp [V210.Phi, sq]; ring
  have h1 := Complex.re_le_norm (V210.Li2 (cexp (I * (x + y * I))))
  refine ⟨by rw [hre]; linarith, ?_⟩
  rw [him]
  have := abs_add_le (-(x * y)) ((V210.Li2 (cexp (I * (x + y * I)))).im / 2)
  rw [abs_neg, abs_mul, abs_of_nonneg hy, abs_div, abs_two] at this
  linarith

/-- `H ≤ B²/(4D)` when `Re Φ ≤ −D < 0` and `|Im Φ| ≤ B`. -/
lemma n48_e_H_le {Φ : ℂ} {B D : ℝ} (hD : 0 < D) (hre : Φ.re ≤ -D) (him : |Φ.im| ≤ B) :
    (‖Φ‖ + Φ.re) / 2 ≤ B ^ 2 / (4 * D) := by
  have hn : ‖Φ‖ ^ 2 = Φ.re ^ 2 + Φ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hge : -Φ.re ≤ ‖Φ‖ := by
    have := Complex.abs_re_le_norm Φ; rw [abs_le] at this; linarith
  have hb2 : Φ.im ^ 2 ≤ B ^ 2 := by
    have := sq_abs Φ.im; nlinarith [abs_nonneg Φ.im]
  have hpos : 0 < ‖Φ‖ - Φ.re := by linarith
  have key : (‖Φ‖ + Φ.re) * (‖Φ‖ - Φ.re) = Φ.im ^ 2 := by nlinarith
  rw [div_le_div_iff₀ two_pos (by positivity)]
  have h2 : (‖Φ‖ + Φ.re) * (2 * D) ≤ (‖Φ‖ + Φ.re) * (‖Φ‖ - Φ.re) := by
    apply mul_le_mul_of_nonneg_left (by linarith)
    have : 0 ≤ (‖Φ‖ + Φ.re) * (‖Φ‖ - Φ.re) := by rw [key]; positivity
    exact nonneg_of_mul_nonneg_left this hpos |> fun h ↦ by nlinarith
  nlinarith

/-- **Lemma P303 (e)** of v232 (the exit): `y₃ = y(14/5) < 0.0424`; for `u = x + iy₃`,
`x ≥ 14/5`: `Re Φ(u) < 0` and `H(u) ≤ h(x) ≤ h(14/5) < 0.032`, `h(x) = (x·y₃ + V/2)²/(4·(x²/2 −
y₃²/2 − π²/12))`; and for every `Λ`, `x ≥ X_Λ = 4Λ + 4` and `|σ| ≤ Λ`:
`t·Re(Φ(x + iy₃)/τ) ≤ −x²/(4(1 + Λ²))`, `τ = t(1 + iσ)`.

[formalises: v232 Lemma P303 (e)]

Scope: `y₃` is any `y > 0` with `Im Φ(14/5 + iy) = 0` (by part (a) there is exactly one, the
`y(x₃)` of the text); `H = (|Φ| + Re Φ)/2` (`V210.Hf`), `V = Cl₂(π/3)` (`V210.Vcl`); `X_Λ` is the
explicit `4Λ + 4` of the proof; `t > 0` arbitrary. -/
theorem n48_eP303_e (y₃ : ℝ) (hy₃ : 0 < y₃) (hz : (V210.Phi ((14 / 5 : ℝ) + y₃ * I)).im = 0) :
    y₃ < 0.0424 ∧
    (∀ x : ℝ, 14 / 5 ≤ x → (V210.Phi (x + y₃ * I)).re < 0 ∧
      V210.Hf (x + y₃ * I) ≤ n48_e_h y₃ x ∧ n48_e_h y₃ x ≤ n48_e_h y₃ (14 / 5)) ∧
    n48_e_h y₃ (14 / 5) < 0.032 ∧
    (∀ Λ x : ℝ, 4 * Λ + 4 ≤ x → ∀ t σ : ℝ, 0 < t → |σ| ≤ Λ →
      t * (V210.Phi (x + y₃ * I) / (t * (1 + σ * I))).re ≤ -x ^ 2 / (4 * (1 + Λ ^ 2))) := by
  have hp3 := Real.pi_gt_d6
  have hp4 := Real.pi_lt_d6
  have hV1 := V210.Vcl_ge
  have hV2 := V210.Vcl_le'
  obtain ⟨-, -, hbd⟩ := n48_eP303_a
  obtain ⟨hb1, hb2⟩ := hbd (14 / 5) y₃ (by norm_num) (by linarith) hy₃ hz
  have hl2 := Real.log_two_lt_d9
  have hy₃b : y₃ < 0.0424 := by
    have h := hb1.trans hb2
    rw [le_div_iff₀ (by norm_num)] at h
    have : (π - 14 / 5) * Real.log 2 ≤ 0.341593 * 0.6931471808 := by
      apply mul_le_mul (by linarith) hl2.le (Real.log_nonneg (by norm_num)) (by norm_num)
    nlinarith
  have hπ2 : π ^ 2 / 12 ≤ 0.822468 := by nlinarith
  have hπ2' : 0.8224 ≤ π ^ 2 / 12 := by nlinarith
  -- the denominator `D(x) = x²/2 − y₃²/2 − π²/12`
  have hD : ∀ x : ℝ, 14 / 5 ≤ x → 3.09 ≤ x ^ 2 / 2 - y₃ ^ 2 / 2 - π ^ 2 / 12 := by
    intro x hx; nlinarith
  have hmono : ∀ x : ℝ, 14 / 5 ≤ x → n48_e_h y₃ x ≤ n48_e_h y₃ (14 / 5) := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hDx := hD x hx
    have hD0 := hD (14 / 5) le_rfl
    simp only [n48_e_h]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    -- `(a + b/x)²` and `x²/D(x)` both decrease
    set a := y₃; set b := V210.Vcl / 2; set c := y₃ ^ 2 / 2 + π ^ 2 / 12
    have hb : 0 < b := by simp only [b]; linarith
    have hc : 0 ≤ c := by positivity
    have e1 : x * a + b = x * (a + b / x) := by field_simp
    have e2 : 14 / 5 * a + b = 14 / 5 * (a + b / (14 / 5)) := by field_simp
    have h1 : a + b / x ≤ a + b / (14 / 5) := by gcongr
    have h1' : 0 ≤ a + b / x := by positivity
    have hxx : (14 / 5 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
    have h2 : x ^ 2 * ((14 / 5) ^ 2 / 2 - c) ≤ (14 / 5) ^ 2 * (x ^ 2 / 2 - c) := by
      nlinarith [mul_nonneg hc (sub_nonneg.2 hxx)]
    rw [show x ^ 2 / 2 - y₃ ^ 2 / 2 - π ^ 2 / 12 = x ^ 2 / 2 - c by simp only [c]; ring,
      show (14 / 5 : ℝ) ^ 2 / 2 - y₃ ^ 2 / 2 - π ^ 2 / 12 = (14 / 5) ^ 2 / 2 - c by
        simp only [c]; ring, e1, e2] at *
    have h3 : (a + b / x) ^ 2 ≤ (a + b / (14 / 5)) ^ 2 := pow_le_pow_left₀ h1' h1 2
    have hDc : 0 < (14 / 5 : ℝ) ^ 2 / 2 - c := by linarith
    have hxc : 0 < x ^ 2 / 2 - c := by linarith
    calc (x * (a + b / x)) ^ 2 * (4 * ((14 / 5) ^ 2 / 2 - c)) =
        4 * (a + b / x) ^ 2 * (x ^ 2 * ((14 / 5) ^ 2 / 2 - c)) := by ring
      _ ≤ 4 * (a + b / (14 / 5)) ^ 2 * ((14 / 5) ^ 2 * (x ^ 2 / 2 - c)) := by
          gcongr
      _ = (14 / 5 * (a + b / (14 / 5))) ^ 2 * (4 * (x ^ 2 / 2 - c)) := by ring
  refine ⟨hy₃b, fun x hx ↦ ?_, ?_, fun Λ x hx t σ ht hσ ↦ ?_⟩
  · obtain ⟨hre, him⟩ := n48_e_Phi_line x y₃ hy₃.le
    rw [abs_of_nonneg (show (0 : ℝ) ≤ x by linarith)] at him
    have hDx := hD x hx
    refine ⟨by linarith, ?_, hmono x hx⟩
    exact n48_e_H_le (by linarith) (by linarith) him
  · simp only [n48_e_h]
    rw [div_lt_iff₀ (by have := hD (14 / 5) le_rfl; linarith)]
    have h1 : 14 / 5 * y₃ + V210.Vcl / 2 ≤ 0.62621 := by linarith
    have h0 : 0 ≤ 14 / 5 * y₃ + V210.Vcl / 2 := by positivity
    have : (14 / 5 * y₃ + V210.Vcl / 2) ^ 2 ≤ 0.62621 ^ 2 := pow_le_pow_left₀ h0 h1 2
    nlinarith
  · have hΛ : 0 ≤ Λ := (abs_nonneg σ).trans hσ
    have hx4 : 4 ≤ x := by linarith
    obtain ⟨hre, him⟩ := n48_e_Phi_line x y₃ hy₃.le
    rw [abs_of_nonneg (show (0 : ℝ) ≤ x by linarith)] at him
    rw [V210.re_div_tau _ ht]
    have hs : σ * (V210.Phi (x + y₃ * I)).im ≤ Λ * (x * y₃ + V210.Vcl / 2) := by
      calc σ * (V210.Phi (x + y₃ * I)).im ≤ |σ * (V210.Phi (x + y₃ * I)).im| := le_abs_self _
        _ = |σ| * |(V210.Phi (x + y₃ * I)).im| := abs_mul _ _
        _ ≤ Λ * (x * y₃ + V210.Vcl / 2) := mul_le_mul hσ him (abs_nonneg _) hΛ
    have hnum : (V210.Phi (x + y₃ * I)).re + σ * (V210.Phi (x + y₃ * I)).im ≤ -x ^ 2 / 4 := by
      have : Λ * (x * y₃ + V210.Vcl / 2) ≤ Λ * x := by
        apply mul_le_mul_of_nonneg_left _ hΛ; nlinarith
      nlinarith
    have hσ2 : σ ^ 2 ≤ Λ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hσ 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ x ^ 2 := sq_nonneg x
    nlinarith

end MockTheta.N48
