module

public import MockTheta.N27Defs
public import MockTheta.N21ABound
public import QSeries.Analytic.QuadCauchy
import Mathlib.Tactic

/-!
# The Mordell integral `μ(c)` on the slanted lines `L* + ih` (v55 §1, v56 §1)

For `Im x < 0` let `F_c(s) = e^{−πixs²+2πcs}/(1 + e^{2πs})` (`n27_p10_F`), so that
`μ(c) = ∫_ℝ F_c(s) ds` (`n27_mu`, `n27_p10_mu_eq`). The line `L* + ih` of v55 §1 is
`s = i(M/x + h)`, `M ∈ ℝ`, run through with decreasing `M`, i.e. in the direction
`d = −i/x = 2σ` (`Re d > 0`).

* `n27_p10_line`: for `−½ < h < ½` and every `c`,
  `−(i/x)·∫_ℝ F_c(i(M/x + h)) dM = μ(c)`, and the integrand is integrable ("the same integral
  along `L*` instead of `ℝ` has the same value", v55 §1, for all the parallel lines between the
  poles `±i/2`).

Proof: the two rays `±ℝ₊` from `0` are translated to the rays from `ih` (no pole of
`1/(1 + e^{2πs})` in the strip `|Im s| < ½`; `QSeries.Analytic.integral_ray_translate`) and then
rotated about `ih` onto the rays `ih ± ℝ₊d` (`integral_ray_rotate`): the closed sectors between
the directions `±1` and `±d` meet the imaginary axis only at `ih`, and on them
`Im(x·z²) < 0` for the directions `z = (1 − t) + td` (the three coefficients `Im x`,
`Im(xd) = −1`, `Im(xd²) = Im(−1/x)` are negative), so the Gaussian decays uniformly
(`n27_p10_bound`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N27

open QSeries.Analytic MockTheta.N21 QSeries.AppellLerch

/-- The Mordell integrand `F_c(s) = e^{−πixs²+2πcs}/(1 + e^{2πs})`. -/
def n27_p10_F (x c s : ℂ) : ℂ :=
  cexp (-(π * I * x * s ^ 2) + 2 * π * c * s) / (1 + cexp (2 * π * s))

/-- `1 + e^{2πs} ≠ 0` off the imaginary axis and on it for `|Im s| < ½`. -/
lemma n27_p10_den_ne {s : ℂ} (h : s.re ≠ 0 ∨ |s.im| < 1 / 2) : 1 + cexp (2 * π * s) ≠ 0 := by
  intro H
  have he : cexp (2 * π * s) = -1 := by linear_combination H
  have hre : s.re = 0 := by
    have h1 := congrArg norm he
    rw [Complex.norm_exp, norm_neg, norm_one, Real.exp_eq_one_iff] at h1
    have h2 : (2 * (π : ℂ) * s).re = 2 * π * s.re := by simp
    rw [h2] at h1
    have := Real.pi_pos
    nlinarith [mul_pos two_pos this]
  rcases h with h | h
  · exact h hre
  · have hs : s = I * s.im := by
      apply Complex.ext <;> simp [hre]
    have h1 : cexp (2 * π * I * (s.im + 1 / 2)) = 1 := by
      have e : 2 * π * I * (s.im + 1 / 2) = 2 * π * s + π * I := by rw [hs]; simp; ring
      rw [e, Complex.exp_add, he, Complex.exp_pi_mul_I]
      norm_num
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have h2 : (s.im + 1 / 2 : ℝ) = n := by
      have hp := Real.pi_pos
      have h3 : 2 * π * (s.im + 1 / 2) = n * (2 * π) := by
        have := congrArg Complex.im hn
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.add_re,
          Complex.add_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re,
          Complex.div_ofNat_im, Complex.one_re, Complex.one_im] at this
        linarith
      field_simp at h3
      linarith
    have h3 := abs_lt.mp h
    have h4 : (0 : ℝ) < n := by linarith
    have h5 : (n : ℝ) < 1 := by linarith
    have h6 : (0 : ℤ) < n := by exact_mod_cast h4
    have h7 : n < (1 : ℤ) := by exact_mod_cast h5
    omega

lemma n27_p10_differentiableAt_F (x c : ℂ) {s : ℂ} (h : s.re ≠ 0 ∨ |s.im| < 1 / 2) :
    DifferentiableAt ℂ (n27_p10_F x c) s := by
  unfold n27_p10_F
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (n27_p10_den_ne h)

/-- `|1 + e^z| ≥ ½` for `|Re z| ≥ 1`. -/
lemma n27_p10_norm_one_add_exp {z : ℂ} (h : 1 ≤ |z.re|) : 1 / 2 ≤ ‖1 + cexp z‖ := by
  have hn : ‖cexp z‖ = Real.exp z.re := Complex.norm_exp z
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rcases le_abs'.mp h with h | h
  · have h1 : ‖cexp z‖ ≤ 1 + ‖1 + cexp z‖ := by
      calc ‖cexp z‖ = ‖-1 + (1 + cexp z)‖ := by ring_nf
        _ ≤ ‖(-1 : ℂ)‖ + ‖1 + cexp z‖ := norm_add_le _ _
        _ = 1 + ‖1 + cexp z‖ := by simp
    have h2 : Real.exp z.re ≤ Real.exp (-1) := Real.exp_le_exp.mpr h
    have h3 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have h4 : 1 - ‖cexp z‖ ≤ ‖1 + cexp z‖ := by
      calc (1 : ℝ) - ‖cexp z‖ = ‖(1 : ℂ)‖ - ‖-cexp z‖ := by simp
        _ ≤ ‖(1 : ℂ) - -cexp z‖ := norm_sub_norm_le _ _
        _ = ‖1 + cexp z‖ := by ring_nf
    nlinarith [Real.exp_pos (-1)]
  · have h1 : ‖cexp z‖ ≤ 1 + ‖1 + cexp z‖ := by
      calc ‖cexp z‖ = ‖-1 + (1 + cexp z)‖ := by ring_nf
        _ ≤ ‖(-1 : ℂ)‖ + ‖1 + cexp z‖ := norm_add_le _ _
        _ = 1 + ‖1 + cexp z‖ := by simp
    have h2 : Real.exp 1 ≤ Real.exp z.re := Real.exp_le_exp.mpr h
    linarith

/-- `Re(−i/x) = −Im x/|x|² > 0`. -/
lemma n27_p10_re_d {x : ℂ} (hx : x.im < 0) :
    (-I / x).re = -x.im / Complex.normSq x ∧ 0 < -x.im / Complex.normSq x := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  refine ⟨?_, div_pos (by linarith) (Complex.normSq_pos.mpr hx0)⟩
  rw [div_eq_mul_inv]
  simp [Complex.mul_re, Complex.inv_re, Complex.inv_im]

/-- The key estimate: `Im(x·z²) ≤ −m` on the directions `z = (1 − t) + t·(−i/x)`. -/
lemma n27_p10_im_xz2 {x : ℂ} (hx : x.im < 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (x * (1 - (t : ℂ) + t * (-I / x)) ^ 2).im ≤
      -min (-x.im) (min 1 (-x.im / Complex.normSq x)) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  set b := -x.im / Complex.normSq x with hb
  have e : x * (1 - (t : ℂ) + t * (-I / x)) ^ 2 =
      (((1 - t) ^ 2 : ℝ) : ℂ) * x + ((2 * t * (1 - t) : ℝ) : ℂ) * (-I) +
        ((t ^ 2 : ℝ) : ℂ) * (-x⁻¹) := by
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have hi : (-x⁻¹).im = -b := by
    rw [hb]; simp [Complex.inv_im]
  rw [e, Complex.add_im, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
    Complex.im_ofReal_mul, hi]
  simp only [Complex.neg_im, Complex.I_im]
  set m := min (-x.im) (min 1 b)
  have m1 : m ≤ -x.im := min_le_left _ _
  have m2 : m ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : m ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  have t1 : 0 ≤ 1 - t := by linarith [ht.2]
  have a1 := mul_le_mul_of_nonneg_left m1 (sq_nonneg (1 - t))
  have a2 := mul_le_mul_of_nonneg_left m2 (mul_nonneg (mul_nonneg two_pos.le ht.1) t1)
  have a3 := mul_le_mul_of_nonneg_left m3 (sq_nonneg t)
  have : (1 - t) ^ 2 + 2 * t * (1 - t) + t ^ 2 = 1 := by ring
  nlinarith

/-- **Uniform Gaussian bound** of `F_c` on the far parts of the sectors and strips:
for `s = ig + Rε·((1 − t) + t·(−i/x))`, `|g| ≤ 1`, `ε = ±1`, `0 ≤ t ≤ 1`, `R ≥ R₀`:
`|F_c(s)| ≤ C·e^{−κR² + LR}`. -/
lemma n27_p10_bound {x : ℂ} (hx : x.im < 0) (c : ℂ) :
    ∃ C κ L R₀ : ℝ, 0 < κ ∧ 0 < R₀ ∧ ∀ g : ℝ, |g| ≤ 1 → ∀ ε : ℝ, ε ^ 2 = 1 →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ R : ℝ, R₀ ≤ R →
        ‖n27_p10_F x c (I * g + R * ε * (1 - (t : ℂ) + t * (-I / x)))‖ ≤
          C * Real.exp (-(κ * R ^ 2) + L * R) := by
  obtain ⟨hbd, hb0⟩ := n27_p10_re_d hx
  set b := -x.im / Complex.normSq x with hb
  set d : ℂ := -I / x with hd
  set m := min (-x.im) (min 1 b) with hm
  have hm0 : 0 < m := lt_min (by linarith) (lt_min one_pos hb0)
  set m₁ := min 1 b with hm₁
  have hm₁0 : 0 < m₁ := lt_min one_pos hb0
  refine ⟨2 * Real.exp (π * ‖x‖ + 2 * π * ‖c‖), π * m,
    2 * π * (‖x‖ + ‖c‖) * (1 + ‖d‖), 1 / m₁, by positivity, by positivity, ?_⟩
  intro g hg ε hε t ht R hR
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  have hε' : (ε : ℂ) ^ 2 = 1 := by exact_mod_cast hε
  have hεa : |ε| = 1 := by
    have : |ε| ^ 2 = 1 := by rw [sq_abs, hε]
    nlinarith [abs_nonneg ε]
  set z : ℂ := 1 - (t : ℂ) + t * d with hz
  set s : ℂ := I * g + R * ε * z with hs
  -- the numerator
  set U : ℂ := π * I * x * g ^ 2 + 2 * π * I * c * g
  set V : ℂ := 2 * π * x * g * z + 2 * π * c * z
  set W : ℂ := -(π * I * x * z ^ 2)
  have hA : -(π * I * x * s ^ 2) + 2 * π * c * s =
      U + ((R * ε : ℝ) : ℂ) * V + ((R ^ 2 : ℝ) : ℂ) * W := by
    simp only [hs, U, V, W]
    push_cast
    linear_combination (-(π * I * x * R ^ 2 * z ^ 2)) * hε' +
      (-(π * I * x * g ^ 2) - 2 * π * x * g * R * ε * z) * Complex.I_sq
  have hz1 : ‖z‖ ≤ 1 + ‖d‖ := by
    calc ‖z‖ ≤ ‖((1 - t : ℝ) : ℂ)‖ + ‖(t : ℂ) * d‖ := by
          rw [hz]; push_cast; exact norm_add_le _ _
      _ = (1 - t) + t * ‖d‖ := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
      _ ≤ 1 + ‖d‖ := by nlinarith [ht.1, ht.2, norm_nonneg d]
  have hg2 : g ^ 2 ≤ 1 := by nlinarith [abs_nonneg g, sq_abs g]
  have hU : U.re ≤ π * ‖x‖ + 2 * π * ‖c‖ := by
    refine (Complex.re_le_norm _).trans ?_
    refine (norm_add_le _ _).trans ?_
    have e1 : ‖(π : ℂ) * I * x * g ^ 2‖ = π * ‖x‖ * g ^ 2 := by
      simp [abs_of_pos Real.pi_pos]
    have e2 : ‖2 * (π : ℂ) * I * c * g‖ = 2 * π * ‖c‖ * |g| := by
      simp [abs_of_pos Real.pi_pos]
    rw [e1, e2]
    have := Real.pi_pos
    have h1 : π * ‖x‖ * g ^ 2 ≤ π * ‖x‖ := by
      have := mul_le_mul_of_nonneg_left hg2 (mul_nonneg this.le (norm_nonneg x)); linarith
    have h2 : 2 * π * ‖c‖ * |g| ≤ 2 * π * ‖c‖ := by
      have := mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ 2 * π * ‖c‖); linarith
    linarith
  have hV : ‖V‖ ≤ 2 * π * (‖x‖ + ‖c‖) * (1 + ‖d‖) := by
    refine (norm_add_le _ _).trans ?_
    have e1 : ‖2 * (π : ℂ) * x * g * z‖ = 2 * π * ‖x‖ * |g| * ‖z‖ := by
      simp [abs_of_pos Real.pi_pos]
    have e2 : ‖2 * (π : ℂ) * c * z‖ = 2 * π * ‖c‖ * ‖z‖ := by
      simp [abs_of_pos Real.pi_pos]
    rw [e1, e2]
    have := Real.pi_pos
    have h1 : 2 * π * ‖x‖ * |g| * ‖z‖ ≤ 2 * π * ‖x‖ * (1 + ‖d‖) := by
      have := mul_le_mul hg hz1 (norm_nonneg z) zero_le_one
      have h0 : (0 : ℝ) ≤ 2 * π * ‖x‖ := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this h0]
    have h2 : 2 * π * ‖c‖ * ‖z‖ ≤ 2 * π * ‖c‖ * (1 + ‖d‖) :=
      mul_le_mul_of_nonneg_left hz1 (by positivity)
    nlinarith
  have hW : W.re ≤ -(π * m) := by
    have e : W.re = π * (x * z ^ 2).im := by
      simp only [W, Complex.neg_re]
      have : (π : ℂ) * I * x * z ^ 2 = I * ((π : ℝ) * (x * z ^ 2)) := by ring
      rw [this, Complex.I_mul_re, Complex.im_ofReal_mul]
      ring
    rw [e]
    have := n27_p10_im_xz2 hx ht
    have hp := Real.pi_pos
    rw [← hm] at this
    nlinarith
  have hRV : ((((R * ε : ℝ) : ℂ) * V).re) ≤ R * (2 * π * (‖x‖ + ‖c‖) * (1 + ‖d‖)) := by
    rw [Complex.re_ofReal_mul]
    have h1 : R * ε * V.re ≤ |R * ε * V.re| := le_abs_self _
    have h2 : |R * ε * V.re| ≤ R * ‖V‖ := by
      rw [abs_mul, abs_mul, hεa, abs_of_nonneg hR0, mul_one]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm V) hR0
    nlinarith [mul_le_mul_of_nonneg_left hV hR0]
  have hRW : ((((R ^ 2 : ℝ) : ℂ) * W).re) ≤ -(π * m * R ^ 2) := by
    rw [Complex.re_ofReal_mul]
    nlinarith [mul_le_mul_of_nonneg_left hW (sq_nonneg R)]
  have hre : (-(π * I * x * s ^ 2) + 2 * π * c * s).re ≤
      π * ‖x‖ + 2 * π * ‖c‖ + (-(π * m * R ^ 2) + 2 * π * (‖x‖ + ‖c‖) * (1 + ‖d‖) * R) := by
    rw [hA, Complex.add_re, Complex.add_re]
    linarith
  -- the denominator
  have hden : 1 / 2 ≤ ‖1 + cexp (2 * π * s)‖ := by
    apply n27_p10_norm_one_add_exp
    have e : (2 * (π : ℂ) * s).re = 2 * π * (R * ε * ((1 - t) + t * b)) := by
      simp only [hs, hz, hd]
      have : (2 * (π : ℂ) * (I * g + R * ε * (1 - t + t * (-I / x)))) =
          ((2 * π * R * ε * (1 - t) : ℝ) : ℂ) + ((2 * π * g : ℝ) : ℂ) * I +
            ((2 * π * R * ε * t : ℝ) : ℂ) * (-I / x) := by push_cast; ring
      rw [this, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, hbd]
      simp only [Complex.I_re, mul_zero, add_zero]
      ring
    have h1 : m₁ ≤ (1 - t) + t * b := by
      have a1 : m₁ ≤ 1 := min_le_left _ _
      have a2 : m₁ ≤ b := min_le_right _ _
      nlinarith [ht.1, ht.2]
    have h2 : 0 < (1 - t) + t * b := hm₁0.trans_le h1
    rw [e, show 2 * π * (R * ε * ((1 - t) + t * b)) = ε * (2 * π * R * ((1 - t) + t * b)) by
      ring, abs_mul, hεa, one_mul, abs_of_nonneg (by positivity)]
    have h3 : 1 ≤ R * m₁ := by
      have := mul_le_mul_of_nonneg_right hR hm₁0.le
      rwa [one_div, inv_mul_cancel₀ hm₁0.ne'] at this
    have h4 : R * m₁ ≤ R * ((1 - t) + t * b) := mul_le_mul_of_nonneg_left h1 hR0
    have hp : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
    nlinarith
  rw [n27_p10_F, norm_div, Complex.norm_exp]
  rw [div_le_iff₀ (by linarith)]
  calc Real.exp (-(π * I * x * s ^ 2) + 2 * π * c * s).re
      ≤ Real.exp (π * ‖x‖ + 2 * π * ‖c‖ +
          (-(π * m * R ^ 2) + 2 * π * (‖x‖ + ‖c‖) * (1 + ‖d‖) * R)) := Real.exp_le_exp.mpr hre
    _ = 2 * Real.exp (π * ‖x‖ + 2 * π * ‖c‖) *
          Real.exp (-(π * m * R ^ 2) + 2 * π * (‖x‖ + ‖c‖) * (1 + ‖d‖) * R) * (1 / 2) := by
        rw [Real.exp_add]; ring
    _ ≤ 2 * Real.exp (π * ‖x‖ + 2 * π * ‖c‖) *
          Real.exp (-(π * m * R ^ 2) + 2 * π * (‖x‖ + ‖c‖) * (1 + ‖d‖) * R) *
            ‖1 + cexp (2 * π * s)‖ := by gcongr

/-- `μ(c) = ∫_ℝ F_c(t) dt`. -/
lemma n27_p10_mu_eq (x c : ℂ) : n27_mu x c = ∫ t : ℝ, n27_p10_F x c t := by
  rw [n27_mu, mordellH, ← integral_const_mul]
  congr 1
  funext t
  rw [mordellHKer, n27_p10_F]
  have hc := cosh_pi_mul_real_ne_zero t
  have hd : 1 + cexp (2 * π * t) ≠ 0 := n27_p10_den_ne (Or.inr (by simp))
  have e1 : ↑π * I * -x * (t : ℂ) ^ 2 - 2 * ↑π * (1 / 2 - c) * t =
      (-(↑π * I * x * (t : ℂ) ^ 2) + 2 * ↑π * c * t) + -(↑π * t) := by ring
  have e2 : 2 * (π : ℂ) * t = ↑π * t + ↑π * t := by ring
  have e3 : cosh ((π : ℂ) * t) = (cexp (↑π * t) + cexp (-(↑π * t))) / 2 := by
    rw [← Complex.two_cosh]; ring
  rw [e1, Complex.exp_add _ (-(↑π * t)), e3, e2, Complex.exp_add (↑π * t) (↑π * t),
    Complex.exp_neg (↑π * t)]
  rw [e2, Complex.exp_add] at hd
  rw [e3, Complex.exp_neg] at hc
  have hu : cexp (↑π * t) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  ring

/-- The points `ig + aε + c(εd)` (`a, c ≥ 0`, `|g| < ½`, `ε = ±1`, `d = −i/x`) are off the
poles. -/
lemma n27_p10_adm {x : ℂ} (hx : x.im < 0) {g : ℝ} (hg : |g| < 1 / 2) {ε : ℝ} (hε : ε ^ 2 = 1)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (I * g + a * ε + c * (ε * (-I / x))).re ≠ 0 ∨
      |(I * g + a * ε + c * (ε * (-I / x))).im| < 1 / 2 := by
  obtain ⟨hbd, hb0⟩ := n27_p10_re_d hx
  have hre : (I * g + a * ε + c * (ε * (-I / x))).re =
      ε * (a + c * (-x.im / Complex.normSq x)) := by
    have : I * g + a * ε + c * (ε * (-I / x)) =
        ((a * ε : ℝ) : ℂ) + ((g : ℝ) : ℂ) * I + ((c * ε : ℝ) : ℂ) * (-I / x) := by
      push_cast; ring
    rw [this, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, hbd]
    simp only [Complex.I_re, mul_zero, add_zero]
    ring
  by_cases h0 : a + c * (-x.im / Complex.normSq x) = 0
  · right
    have ha0 : a = 0 := by nlinarith [mul_nonneg hc hb0.le]
    have hc0 : c = 0 := by
      have : c * (-x.im / Complex.normSq x) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hb0.ne'
    simpa [ha0, hc0, one_div] using hg
  · left
    rw [hre]
    have hε0 : ε ≠ 0 := by rintro rfl; norm_num at hε
    exact mul_ne_zero hε0 h0

/-- The points `aε + c·ih` (`a ≥ 0`, `0 ≤ c ≤ 1`, `|h| < ½`) are off the poles. -/
lemma n27_p10_adm_strip {h : ℝ} (hh : |h| < 1 / 2) {ε : ℝ} (hε : ε ^ 2 = 1)
    {a c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ((0 : ℂ) + a * ε + c * (I * h)).re ≠ 0 ∨ |((0 : ℂ) + a * ε + c * (I * h)).im| < 1 / 2 := by
  have e : ((0 : ℂ) + a * ε + c * (I * h)) = ((a * ε : ℝ) : ℂ) + ((c * h : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
    zero_add]
  by_cases ha0 : a = 0
  · right
    rw [abs_mul, abs_of_nonneg hc.1]
    calc c * |h| ≤ 1 * |h| := mul_le_mul_of_nonneg_right hc.2 (abs_nonneg h)
      _ < 1 / 2 := by rw [one_mul]; exact hh
  · left
    have hε0 : ε ≠ 0 := by rintro rfl; norm_num at hε
    exact mul_ne_zero ha0 hε0

/-- **One ray.** For `ε = ±1` the ray `ℝ₊ε` from `0` is moved to the ray `ih + ℝ₊εd`
(`d = −i/x`): `∫_{ℝ₊ε} F_c = ∫_{[0, ih]} F_c + ∫_{ih + ℝ₊εd} F_c`, with both rays integrable. -/
lemma n27_p10_ray {x : ℂ} (hx : x.im < 0) (c : ℂ) {h : ℝ} (h1 : -(1 / 2) < h) (h2 : h < 1 / 2)
    {ε : ℝ} (hε : ε ^ 2 = 1) :
    IntegrableOn (fun r : ℝ ↦ n27_p10_F x c (0 + r * (ε : ℂ)) * ε) (Ioi 0) ∧
    IntegrableOn (fun r : ℝ ↦ n27_p10_F x c (I * h + r * (ε * (-I / x))) * (ε * (-I / x)))
      (Ioi 0) ∧
    ∫ r in Ioi (0 : ℝ), n27_p10_F x c (0 + r * (ε : ℂ)) * ε =
      segInt (n27_p10_F x c) 0 (I * h) +
        ∫ r in Ioi (0 : ℝ), n27_p10_F x c (I * h + r * (ε * (-I / x))) * (ε * (-I / x)) := by
  obtain ⟨C, κ, L, R₀, hκ, hR₀, hB⟩ := n27_p10_bound hx c
  have hh : |h| < 1 / 2 := abs_lt.mpr ⟨h1, h2⟩
  have hεa : |ε| = 1 := by
    have : |ε| ^ 2 = 1 := by rw [sq_abs, hε]
    nlinarith [abs_nonneg ε]
  set d : ℂ := -I / x with hd
  set F := n27_p10_F x c
  -- the three rays
  have rayA : IntegrableOn (fun r : ℝ ↦ F (0 + r * (ε : ℂ)) * ε) (Ioi 0) := by
    refine integrableOn_ray_of_bound (fun r hr ↦ ?_) hκ (r₀ := R₀) (C := C) (L := L) fun r hr ↦ ?_
    · refine (n27_p10_differentiableAt_F x c ?_).continuousAt
      simp
    · have := hB 0 (by simp) ε hε 0 ⟨le_rfl, zero_le_one⟩ r hr
      convert this using 3
      push_cast; ring
  have rayB : IntegrableOn (fun r : ℝ ↦ F (I * h + r * (ε : ℂ)) * ε) (Ioi 0) := by
    refine integrableOn_ray_of_bound (fun r hr ↦ ?_) hκ (r₀ := R₀) (C := C) (L := L) fun r hr ↦ ?_
    · refine (n27_p10_differentiableAt_F x c ?_).continuousAt
      have := n27_p10_adm hx hh hε hr (le_refl 0)
      simpa using this
    · have := hB h (by linarith) ε hε 0 ⟨le_rfl, zero_le_one⟩ r hr
      convert this using 3
      push_cast; ring
  have rayC : IntegrableOn (fun r : ℝ ↦ F (I * h + r * (ε * d)) * (ε * d)) (Ioi 0) := by
    refine integrableOn_ray_of_bound (fun r hr ↦ ?_) hκ (r₀ := R₀) (C := C) (L := L) fun r hr ↦ ?_
    · refine (n27_p10_differentiableAt_F x c ?_).continuousAt
      have := n27_p10_adm hx hh hε (le_refl 0) hr
      simpa using this
    · have := hB h (by linarith) ε hε 1 ⟨zero_le_one, le_rfl⟩ r hr
      convert this using 3
      push_cast; ring
  refine ⟨rayA, rayC, ?_⟩
  -- translation
  have hT := integral_ray_translate (f := F) (y₀ := 0) (v := ε) (w := I * h) (h := 1) zero_le_one
    (fun a ha c' hc' ↦ n27_p10_differentiableAt_F x c (n27_p10_adm_strip hh hε hc'))
    (by
      refine tendsto_segInt_zero (C := C) (L := L) (K := 1) hκ ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
        have : (0 : ℂ) + R * ε + ((1 : ℝ) : ℂ) * (I * h) - (0 + R * ε) = I * h := by
          push_cast; ring
        rw [this, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        linarith
      · filter_upwards [eventually_ge_atTop R₀] with R hR τ hτ
        have hg : |τ * h| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg hτ.1]
          nlinarith [hτ.2, abs_nonneg h]
        have := hB (τ * h) hg ε hε 0 ⟨le_rfl, zero_le_one⟩ R hR
        convert this using 3
        push_cast; ring)
    rayA (by simpa using rayB)
  -- rotation
  have hR := integral_ray_rotate (f := F) (g := I * h) (v := ε) (w := ε * d)
    (fun a ha c' hc' ↦ n27_p10_differentiableAt_F x c (n27_p10_adm hx hh hε ha hc'))
    (by
      refine tendsto_segInt_zero (C := C) (L := L) (K := ‖d‖ + 1) hκ ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
        have : I * h + R * (ε * d) - (I * h + R * ε) = ((R * ε : ℝ) : ℂ) * (d - 1) := by
          push_cast; ring
        rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hεa,
          abs_of_nonneg hR, mul_one]
        have : ‖d - 1‖ ≤ ‖d‖ + 1 := by
          refine (norm_sub_le _ _).trans ?_; simp
        nlinarith [norm_nonneg d]
      · filter_upwards [eventually_ge_atTop R₀] with R hR τ hτ
        have := hB h (by linarith) ε hε τ hτ R hR
        convert this using 3
        ring)
    rayB rayC
  rw [hT]
  simp only [ofReal_one, one_mul, zero_add] at hR ⊢
  rw [hR]

/-- **The Mordell integral on the slanted line** `L* + ih`, `−½ < h < ½`:
`−(i/x)·∫_ℝ F_c(i(M/x + h)) dM = μ(c)` (and the integrand is integrable). -/
theorem n27_p10_line {x : ℂ} (hx : x.im < 0) (c : ℂ) {h : ℝ} (h1 : -(1 / 2) < h)
    (h2 : h < 1 / 2) :
    Integrable (fun M : ℝ ↦ n27_p10_F x c (I * (M / x + h))) ∧
      -(I / x) * ∫ M : ℝ, n27_p10_F x c (I * (M / x + h)) = n27_mu x c := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  obtain ⟨a1, b1, e1⟩ := n27_p10_ray hx c h1 h2 (ε := 1) (by norm_num)
  obtain ⟨a2, b2, e2⟩ := n27_p10_ray hx c h1 h2 (ε := -1) (by norm_num)
  simp only [ofReal_one, ofReal_neg, one_mul, neg_one_mul] at a1 b1 e1 a2 b2 e2
  obtain ⟨-, eR⟩ := n21_a_line_of_rays (f := n27_p10_F x c) (y₀ := 0) (v := 1) a1 a2
  obtain ⟨iL, eL⟩ := n21_a_line_of_rays (f := n27_p10_F x c) (y₀ := I * h) (v := -I / x) b1 b2
  unfold n21_a_ray at eR eL
  rw [e1, e2] at eR
  set d : ℂ := -I / x with hd
  have hd0 : d ≠ 0 := by rw [hd]; exact div_ne_zero (neg_ne_zero.mpr I_ne_zero) hx0
  set F := n27_p10_F x c
  have key : ∫ r : ℝ, F (I * h + r * d) * d = n27_mu x c := by
    have e0 : ∫ r : ℝ, F (0 + r * 1) * 1 = n27_mu x c := by
      rw [n27_p10_mu_eq]
      congr 1
      funext r
      simp [F]
    rw [← e0, eL, eR]
    ring
  have ept : ∀ M : ℝ, F (I * (M / x + h)) = (fun r : ℝ ↦ F (I * h + r * d)) (-M) := by
    intro M
    simp only [hd]
    congr 1
    push_cast
    field_simp
    ring
  have iG : Integrable (fun r : ℝ ↦ F (I * h + r * d)) := by
    have := iL.mul_const d⁻¹
    refine this.congr (Eventually.of_forall fun r ↦ ?_)
    simp only
    field_simp
  refine ⟨?_, ?_⟩
  · simp_rw [ept]
    exact iG.comp_neg
  · simp_rw [ept]
    rw [integral_neg_eq_self (fun r : ℝ ↦ F (I * h + r * d)), ← key, integral_mul_const,
      mul_comm, hd]
    ring

end MockTheta.N27
