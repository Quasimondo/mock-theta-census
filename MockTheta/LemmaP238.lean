module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

/-!
# v210: Lemma P238, the remainder of `1/(z; Q)_∞` as a Laplace integral; `ρ̂` holomorphic

For `|z| < 1`, `Re τ > 0`, `Q = e^{−2τ}`:
`log 1/(z; Q)_∞ = Li₂(z)/(2τ) − ½·log(1 − z) + ∫₀^∞ e^{−s/τ}·ρ̂(z, s) ds`, with
`ρ̂(z, s) = Σ_{n≥1} (1/(2π²n²))·[y(z·e^{is/(πn)}) + y(z·e^{−is/(πn)})]`, `y(w) = w/(1 − w)`.

The proof is the addendum's: `1/(1 − e^{−x}) = 1/x + ½ + Σ_{n≥1} 2x/(x² + 4π²n²)` from Mathlib's
partial fractions of the cotangent (`cot_series_rep'`), `τ/(m²τ² + π²n²)` as the Laplace integral
of `cos(ms/(πn))/(π²n²)`, and the exchange of the double sum with the integral by absolute
convergence (`integral_tsum_of_summable_integral_norm`). `log 1/(z; Q)_∞` is the series
`Σ_{m≥1} z^m/(m(1 − Q^m))` (`logPoch`), shown to be a logarithm of the product (`hasProd_poch`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real

noncomputable section
namespace MockTheta.V210


lemma re_pos_ne {x : ℂ} (hx : 0 < x.re) (c : ℝ) : x ≠ c * I := by
  intro h; rw [h] at hx; simp at hx

/-- `1/(1 − e^{−x}) = 1/x + ½ + Σ_{n≥1} 2x/(x² + 4π²n²)` for `Re x > 0`. -/
lemma inv_one_sub_exp {x : ℂ} (hx : 0 < x.re) :
    HasSum (fun n : ℕ ↦ 2 * x / (x ^ 2 + 4 * π ^ 2 * ((n : ℂ) + 1) ^ 2))
      (1 / (1 - cexp (-x)) - 1 / x - 1 / 2) := by
  set w : ℂ := I * x / (2 * π) with hw
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hxw : x = (-(2 * π) : ℝ) * I * w := by
    rw [hw]; push_cast; field_simp; rw [I_sq]; ring
  have hwZ : w ∈ integerComplement := by
    rintro ⟨n, hn⟩
    rw [← hn] at hxw
    exact re_pos_ne hx ((-(2 * π)) * n) (by rw [hxw]; push_cast; ring)
  have hs := summable_cotTerm hwZ
  have hden : ∀ n : ℕ, x ^ 2 + 4 * π ^ 2 * ((n : ℂ) + 1) ^ 2 ≠ 0 := by
    intro n h0
    have h1 : (x - (2 * π * ((n : ℝ) + 1) : ℝ) * I) *
        (x + (2 * π * ((n : ℝ) + 1) : ℝ) * I) = 0 := by
      push_cast
      linear_combination h0 - (2 * π * ((n : ℂ) + 1)) ^ 2 * I_sq
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact re_pos_ne hx _ (sub_eq_zero.1 h2)
    · exact re_pos_ne hx (-(2 * π * ((n : ℝ) + 1))) (by push_cast at h2 ⊢; linear_combination h2)
  have hwn : ∀ n : ℕ, w - ((n : ℂ) + 1) ≠ 0 ∧ w + ((n : ℂ) + 1) ≠ 0 := by
    intro n
    constructor <;> intro h0
    · exact hwZ ⟨n + 1, by push_cast; linear_combination -h0⟩
    · exact hwZ ⟨-(n + 1), by push_cast; linear_combination -h0⟩
  have hterm : ∀ n : ℕ, 2 * x / (x ^ 2 + 4 * π ^ 2 * ((n : ℂ) + 1) ^ 2) =
      I / (2 * π) * (1 / (w - ((n : ℂ) + 1)) + 1 / (w + ((n : ℂ) + 1))) := by
    intro n
    obtain ⟨h1, h2⟩ := hwn n
    have hx2 : x ^ 2 = -(4 * π ^ 2 * w ^ 2) := by
      rw [hxw]; push_cast; ring_nf; rw [I_sq]; ring
    have hd : w ^ 2 - ((n : ℂ) + 1) ^ 2 ≠ 0 := by
      rw [show w ^ 2 - ((n : ℂ) + 1) ^ 2 = (w - ((n : ℂ) + 1)) * (w + ((n : ℂ) + 1)) by ring]
      exact mul_ne_zero h1 h2
    rw [hx2, show -(4 * (π : ℂ) ^ 2 * w ^ 2) + 4 * π ^ 2 * ((n : ℂ) + 1) ^ 2 =
      -(4 * π ^ 2) * (w ^ 2 - ((n : ℂ) + 1) ^ 2) by ring, hxw]
    push_cast
    field_simp
    ring
  have hsum : HasSum (fun n : ℕ ↦ 2 * x / (x ^ 2 + 4 * π ^ 2 * ((n : ℂ) + 1) ^ 2))
      (I / (2 * π) * (π * cot (π * w) - 1 / w)) := by
    rw [cot_series_rep' hwZ]
    convert hs.hasSum.mul_left (I / (2 * π)) using 1
    funext n; rw [hterm]
  convert hsum using 1
  have hpw : (π : ℂ) * w = (x / 2) * I := by rw [hw]; field_simp
  set a := cexp (x / 2)
  set b := cexp (-(x / 2))
  have hc : Complex.cosh (x / 2) = (a + b) / 2 := by
    have := two_cosh (x := x / 2); linear_combination this / 2
  have hsn : Complex.sinh (x / 2) = (a - b) / 2 := by
    have := two_sinh (x := x / 2); linear_combination this / 2
  have hab : a * b = 1 := by simp only [a, b]; rw [← Complex.exp_add]; simp
  have hE : cexp (-x) = b * b := by simp only [b]; rw [← Complex.exp_add]; ring_nf
  have he : 1 - cexp (-x) ≠ 0 := by
    intro h0
    have h3 := congrArg (fun z ↦ ‖z‖) (sub_eq_zero.1 h0)
    simp only [norm_one, Complex.norm_exp] at h3
    have : (-x).re = 0 := by rw [← Real.exp_eq_one_iff]; linarith
    simp at this; linarith
  have hab' : a - b ≠ 0 := by
    intro h0; apply he; rw [hE]; linear_combination b * h0 - hab
  have hL : 1 / (1 - cexp (-x)) = a / (a - b) := by
    rw [hE] at he ⊢
    rw [div_eq_div_iff he hab']; linear_combination b * hab
  have hR : I / (2 * π) * (π * (Complex.cosh (x / 2) / (Complex.sinh (x / 2) * I)) - 1 / w) =
      (a + b) / (2 * (a - b)) - 1 / x := by
    rw [hc, hsn, hw]; field_simp
  rw [hpw, cot_eq_cos_div_sin, cos_mul_I, sin_mul_I, hR, hL]
  field_simp; ring

lemma cos_exp_split (ξ : ℂ) (α s : ℝ) :
    cexp (-ξ * s) * Complex.cos (α * s) =
      (cexp ((-ξ + α * I) * s) + cexp ((-ξ - α * I) * s)) / 2 := by
  have h := two_cos (x := (α * s : ℂ))
  rw [show Complex.cos (α * s) = (cexp (α * s * I) + cexp (-(α * s) * I)) / 2 by
    linear_combination h / 2]
  rw [mul_div_assoc', mul_add, ← Complex.exp_add, ← Complex.exp_add]
  ring_nf

lemma re_lt_of {ξ : ℂ} (hξ : 0 < ξ.re) (α : ℝ) :
    (-ξ + α * I).re < 0 ∧ (-ξ - α * I).re < 0 := by
  simpa using hξ

/-- `∫₀^∞ e^{−ξs}·cos(αs) ds = ξ/(ξ² + α²)` for `Re ξ > 0`, `α` real. -/
lemma laplace_cos {ξ : ℂ} (hξ : 0 < ξ.re) (α : ℝ) :
    IntegrableOn (fun s : ℝ ↦ cexp (-ξ * s) * Complex.cos (α * s)) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), cexp (-ξ * s) * Complex.cos (α * s) = ξ / (ξ ^ 2 + α ^ 2) := by
  obtain ⟨h1, h2⟩ := re_lt_of hξ α
  have i1 := integrableOn_exp_mul_complex_Ioi h1 0
  have i2 := integrableOn_exp_mul_complex_Ioi h2 0
  simp_rw [cos_exp_split]
  refine ⟨(i1.add i2).div_const 2, ?_⟩
  rw [integral_div, integral_add i1 i2, integral_exp_mul_complex_Ioi h1,
    integral_exp_mul_complex_Ioi h2]
  have n1 : -ξ + α * I ≠ 0 := fun h ↦ by rw [h] at h1; simp at h1
  have n2 : -ξ - α * I ≠ 0 := fun h ↦ by rw [h] at h2; simp at h2
  have n3 : ξ ^ 2 + (α : ℂ) ^ 2 ≠ 0 := by
    rw [show ξ ^ 2 + (α : ℂ) ^ 2 = (-ξ + α * I) * (-ξ - α * I) by ring_nf; rw [I_sq]; ring]
    exact mul_ne_zero n1 n2
  push_cast
  simp only [mul_zero, Complex.exp_zero]
  field_simp
  ring_nf; rw [I_sq]; ring

/-! ### The objects of Lemma P238 -/

/-- `Li₂(z) = Σ_{m≥1} z^m/m²`. -/
def Li2 (z : ℂ) : ℂ := ∑' m : ℕ, z ^ (m + 1) / ((m : ℂ) + 1) ^ 2

/-- `y(w) = w/(1 − w)`. -/
def yf (w : ℂ) : ℂ := w / (1 - w)

/-- The `n`-th term of `ρ̂`, `n ≥ 1` written `n + 1`. -/
def rhoTerm (z s : ℂ) (n : ℕ) : ℂ :=
  1 / (2 * π ^ 2 * ((n : ℂ) + 1) ^ 2) *
    (yf (z * cexp (I * s / (π * ((n : ℂ) + 1)))) + yf (z * cexp (-(I * s / (π * ((n : ℂ) + 1))))))

/-- `ρ̂(z, s) = Σ_{n≥1} (1/(2π²n²))·[y(z·e^{is/(πn)}) + y(z·e^{−is/(πn)})]`. -/
def rhoHat (z s : ℂ) : ℂ := ∑' n : ℕ, rhoTerm z s n

/-- `log 1/(z; Q)_∞ = Σ_{m≥1} z^m/(m(1 − Q^m))`, `Q = e^{−2τ}`. -/
def logPoch (z τ : ℂ) : ℂ :=
  ∑' m : ℕ, z ^ (m + 1) / (((m : ℂ) + 1) * (1 - cexp (-2 * τ) ^ (m + 1)))

lemma pi_ne : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
lemma succ_ne (n : ℕ) : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n

lemma summable_inv_sq : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2 := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  simpa using this

lemma norm_yf_le {w : ℂ} (hw : ‖w‖ < 1) : ‖yf w‖ ≤ ‖w‖ / (1 - ‖w‖) := by
  rw [yf, norm_div]
  have : 1 - ‖w‖ ≤ ‖1 - w‖ := by
    have := norm_sub_norm_le (1 : ℂ) w; simpa using this
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) this

lemma norm_z_exp_real (z : ℂ) (θ : ℝ) : ‖z * cexp (θ * I)‖ = ‖z‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma arg_real (s : ℝ) (n : ℕ) :
    I * (s : ℂ) / (π * ((n : ℂ) + 1)) = ((s / (π * ((n : ℝ) + 1)) : ℝ) : ℂ) * I := by
  push_cast; field_simp

/-- `|ρ̂(z, s)| ≤ |z|/(6(1 − |z|))` for real `s`. -/
lemma norm_rhoHat_le {z : ℂ} (hz : ‖z‖ < 1) (s : ℝ) : ‖rhoHat z s‖ ≤ ‖z‖ / (6 * (1 - ‖z‖)) := by
  have hz1 : 0 < 1 - ‖z‖ := by linarith
  have hg : HasSum (fun n : ℕ ↦ ‖z‖ / (1 - ‖z‖) / π ^ 2 * (1 / ((n : ℝ) + 1) ^ 2))
      (‖z‖ / (6 * (1 - ‖z‖))) := by
    have h' : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
      have := (hasSum_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).2
        (by simpa using hasSum_zeta_two)
      simpa using this
    convert h'.mul_left (‖z‖ / (1 - ‖z‖) / π ^ 2) using 1
    field_simp
  refine tsum_of_norm_bounded hg fun n ↦ ?_
  rw [rhoTerm, norm_mul, arg_real, ← neg_mul]
  have e1 := norm_yf_le (w := z * cexp (((s / (π * ((n : ℝ) + 1)) : ℝ) : ℂ) * I))
    (by rw [norm_z_exp_real]; exact hz)
  have e2 := norm_yf_le (w := z * cexp (-((s / (π * ((n : ℝ) + 1)) : ℝ) : ℂ) * I))
    (by rw [← ofReal_neg, norm_z_exp_real]; exact hz)
  rw [norm_z_exp_real] at e1
  rw [← ofReal_neg, norm_z_exp_real] at e2
  rw [← ofReal_neg]
  have hn : ‖1 / (2 * (π : ℂ) ^ 2 * ((n : ℂ) + 1) ^ 2)‖ = 1 / (2 * π ^ 2 * ((n : ℝ) + 1) ^ 2) := by
    rw [show (1 / (2 * (π : ℂ) ^ 2 * ((n : ℂ) + 1) ^ 2)) =
      ((1 / (2 * π ^ 2 * ((n : ℝ) + 1) ^ 2) : ℝ) : ℂ) by push_cast; rfl, norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hn]
  calc 1 / (2 * π ^ 2 * ((n : ℝ) + 1) ^ 2) * ‖yf (z * cexp (↑(s / (π * (↑n + 1))) * I)) +
        yf (z * cexp (↑(-(s / (π * (↑n + 1)))) * I))‖
      ≤ 1 / (2 * π ^ 2 * ((n : ℝ) + 1) ^ 2) * (‖z‖ / (1 - ‖z‖) + ‖z‖ / (1 - ‖z‖)) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add e1 e2)) (by positivity)
    _ = _ := by field_simp; ring

lemma hasSum_geom_succ {w : ℂ} (hw : ‖w‖ < 1) : HasSum (fun m : ℕ ↦ w ^ (m + 1)) (yf w) := by
  have := (hasSum_geometric_of_norm_lt_one hw).mul_left w
  rw [yf, div_eq_mul_inv]
  exact this.congr_fun fun m ↦ by ring

/-- `Σ_{m≥1} z^m·cos(mθ) = ½·[y(z·e^{iθ}) + y(z·e^{−iθ})]`. -/
lemma hasSum_cos {z : ℂ} (hz : ‖z‖ < 1) (θ : ℝ) :
    HasSum (fun m : ℕ ↦ z ^ (m + 1) * Complex.cos (((m : ℂ) + 1) * θ))
      ((yf (z * cexp (θ * I)) + yf (z * cexp (-θ * I))) / 2) := by
  have h1 := hasSum_geom_succ (w := z * cexp (θ * I)) (by rw [norm_z_exp_real]; exact hz)
  have h2 := hasSum_geom_succ (w := z * cexp (-θ * I))
    (by rw [← ofReal_neg, norm_z_exp_real]; exact hz)
  refine ((h1.add h2).div_const 2).congr_fun fun m ↦ ?_
  have hc := two_cos (x := ((m : ℂ) + 1) * θ)
  rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  push_cast
  rw [show Complex.cos (((m : ℂ) + 1) * θ) = (cexp (((m : ℂ) + 1) * θ * I) +
    cexp (-(((m : ℂ) + 1) * θ) * I)) / 2 by linear_combination hc / 2]
  ring_nf

lemma inv_re_pos {τ : ℂ} (hτ : 0 < τ.re) : 0 < (1 / τ).re := by
  rw [one_div, inv_re]
  have : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  exact div_pos hτ (normSq_pos.2 this)

/-- The term of the double series: `z^m/(π²n²)·e^{−s/τ}·cos(ms/(πn))`, `m, n ≥ 1`. -/
def Fmn (z τ : ℂ) (p : ℕ × ℕ) (s : ℝ) : ℂ :=
  z ^ (p.1 + 1) / (π ^ 2 * ((p.2 : ℂ) + 1) ^ 2) *
    (cexp (-(1 / τ) * s) * Complex.cos ((((p.1 : ℝ) + 1) / (π * ((p.2 : ℝ) + 1)) : ℝ) * s))

lemma Fmn_integrable {τ : ℂ} (hτ : 0 < τ.re) (z : ℂ) (p : ℕ × ℕ) :
    Integrable (Fmn z τ p) (volume.restrict (Ioi 0)) :=
  ((laplace_cos (inv_re_pos hτ) _).1).const_mul _

lemma den_ne {x : ℂ} (hx : 0 < x.re) (n : ℕ) : x ^ 2 + 4 * π ^ 2 * ((n : ℂ) + 1) ^ 2 ≠ 0 := by
  intro h0
  have h1 : (x - (2 * π * ((n : ℝ) + 1) : ℝ) * I) * (x + (2 * π * ((n : ℝ) + 1) : ℝ) * I) = 0 := by
    push_cast
    linear_combination h0 - (2 * π * ((n : ℂ) + 1)) ^ 2 * I_sq
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact re_pos_ne hx _ (sub_eq_zero.1 h2)
  · exact re_pos_ne hx (-(2 * π * ((n : ℝ) + 1))) (by push_cast at h2 ⊢; linear_combination h2)

lemma den2_ne {ξ : ℂ} (hξ : 0 < ξ.re) (α : ℝ) : ξ ^ 2 + (α : ℂ) ^ 2 ≠ 0 := by
  obtain ⟨h1, h2⟩ := re_lt_of hξ α
  have n1 : -ξ + α * I ≠ 0 := fun h ↦ by rw [h] at h1; simp at h1
  have n2 : -ξ - α * I ≠ 0 := fun h ↦ by rw [h] at h2; simp at h2
  rw [show ξ ^ 2 + (α : ℂ) ^ 2 = (-ξ + α * I) * (-ξ - α * I) by ring_nf; rw [I_sq]; ring]
  exact mul_ne_zero n1 n2

lemma x_re_pos {τ : ℂ} (hτ : 0 < τ.re) (m : ℕ) : 0 < (2 * ((m : ℂ) + 1) * τ).re := by
  have : (2 * ((m : ℂ) + 1) * τ).re = 2 * ((m : ℝ) + 1) * τ.re := by simp
  rw [this]; positivity

lemma Fmn_integral {τ : ℂ} (hτ : 0 < τ.re) (z : ℂ) (p : ℕ × ℕ) :
    ∫ s in Ioi (0 : ℝ), Fmn z τ p s = z ^ (p.1 + 1) / ((p.1 : ℂ) + 1) *
      (2 * (2 * ((p.1 : ℂ) + 1) * τ) /
        ((2 * ((p.1 : ℂ) + 1) * τ) ^ 2 + 4 * π ^ 2 * ((p.2 : ℂ) + 1) ^ 2)) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hl := laplace_cos (inv_re_pos hτ) (((p.1 : ℝ) + 1) / (π * ((p.2 : ℝ) + 1)))
  have hd1 := den2_ne (inv_re_pos hτ) (((p.1 : ℝ) + 1) / (π * ((p.2 : ℝ) + 1)))
  have hd2 := den_ne (x_re_pos hτ p.1) p.2
  simp only [Fmn]
  rw [integral_const_mul, hl.2]
  push_cast at hd1 ⊢
  have := succ_ne p.1; have := succ_ne p.2; have := pi_ne
  have hd3 : ((p.1 : ℂ) + 1) ^ 2 * τ ^ 2 + π ^ 2 * ((p.2 : ℂ) + 1) ^ 2 ≠ 0 := by
    intro h; apply hd2; linear_combination 4 * h
  rw [show (2 * ((p.1 : ℂ) + 1) * τ) ^ 2 + 4 * π ^ 2 * ((p.2 : ℂ) + 1) ^ 2 =
    4 * (((p.1 : ℂ) + 1) ^ 2 * τ ^ 2 + π ^ 2 * ((p.2 : ℂ) + 1) ^ 2) by ring,
    show (1 / τ) ^ 2 + (((p.1 : ℂ) + 1) / (π * ((p.2 : ℂ) + 1))) ^ 2 =
    (((p.1 : ℂ) + 1) ^ 2 * τ ^ 2 + π ^ 2 * ((p.2 : ℂ) + 1) ^ 2) /
      (τ ^ 2 * (π * ((p.2 : ℂ) + 1)) ^ 2)
    by field_simp; ring]
  field_simp
  ring

lemma norm_Fmn_le {τ : ℂ} (z : ℂ) (p : ℕ × ℕ) (s : ℝ) :
    ‖Fmn z τ p s‖ ≤ ‖z‖ ^ (p.1 + 1) * (1 / π ^ 2 * (1 / ((p.2 : ℝ) + 1) ^ 2)) *
      Real.exp (-(1 / τ).re * s) := by
  simp only [Fmn]
  rw [norm_mul, norm_mul, Complex.norm_exp, norm_div, norm_pow]
  have hc : ‖Complex.cos ((((p.1 : ℝ) + 1) / (π * ((p.2 : ℝ) + 1)) : ℝ) * s)‖ ≤ 1 := by
    rw [← ofReal_mul, ← ofReal_cos, norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have hn : ‖(π : ℂ) ^ 2 * ((p.2 : ℂ) + 1) ^ 2‖ = π ^ 2 * ((p.2 : ℝ) + 1) ^ 2 := by
    rw [show (π : ℂ) ^ 2 * ((p.2 : ℂ) + 1) ^ 2 = ((π ^ 2 * ((p.2 : ℝ) + 1) ^ 2 : ℝ) : ℂ) by
      push_cast; rfl, norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hn]
  have he : (-(1 / τ) * (s : ℂ)).re = -(1 / τ).re * s := by simp
  rw [he]
  have hp : 0 < π ^ 2 * ((p.2 : ℝ) + 1) ^ 2 := by positivity
  calc ‖z‖ ^ (p.1 + 1) / (π ^ 2 * ((p.2 : ℝ) + 1) ^ 2) * (Real.exp (-(1 / τ).re * s) *
        ‖Complex.cos ((((p.1 : ℝ) + 1) / (π * ((p.2 : ℝ) + 1)) : ℝ) * s)‖)
      ≤ ‖z‖ ^ (p.1 + 1) / (π ^ 2 * ((p.2 : ℝ) + 1) ^ 2) * (Real.exp (-(1 / τ).re * s) * 1) := by
        gcongr
    _ = _ := by field_simp

lemma summable_cmn {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ ‖z‖ ^ (p.1 + 1) * (1 / π ^ 2 * (1 / ((p.2 : ℝ) + 1) ^ 2)) := by
  have hg : Summable fun m : ℕ ↦ ‖z‖ ^ (m + 1) :=
    ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left ‖z‖).congr fun m ↦ by ring
  have hh : Summable fun n : ℕ ↦ 1 / π ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) :=
    summable_inv_sq.mul_left _
  exact Summable.mul_of_nonneg (f := fun m : ℕ ↦ ‖z‖ ^ (m + 1))
    (g := fun n : ℕ ↦ 1 / π ^ 2 * (1 / ((n : ℝ) + 1) ^ 2)) hg hh
    (fun m ↦ pow_nonneg (norm_nonneg _) _) (fun n ↦ by positivity)

lemma summable_Li2 {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun m : ℕ ↦ z ^ (m + 1) / ((m : ℂ) + 1) ^ 2 := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left ‖z‖) fun m ↦ ?_
  rw [norm_div, norm_pow, norm_pow, pow_succ']
  have h1 : 1 ≤ ‖(m : ℂ) + 1‖ := by
    rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos m
  have : 1 ≤ ‖(m : ℂ) + 1‖ ^ 2 := one_le_pow₀ h1
  exact div_le_self (by positivity) this

lemma hasSum_log_succ {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ ↦ z ^ (m + 1) / ((m : ℂ) + 1)) (-log (1 - z)) := by
  have := (hasSum_nat_add_iff' 1).2 (hasSum_taylorSeries_neg_log hz)
  simpa using this

/-- **Lemma P238 (a)**, the identity. -/
theorem logPoch_eq {z τ : ℂ} (hz : ‖z‖ < 1) (hτ : 0 < τ.re) :
    logPoch z τ = Li2 z / (2 * τ) - log (1 - z) / 2 +
      ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / τ) * rhoHat z s := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hξ := inv_re_pos hτ
  set c : ℕ × ℕ → ℝ := fun p ↦ ‖z‖ ^ (p.1 + 1) * (1 / π ^ 2 * (1 / ((p.2 : ℝ) + 1) ^ 2))
  have hc0 : ∀ p, 0 ≤ c p := fun p ↦ by positivity
  have hInt := Fmn_integrable hτ z
  have hbound : ∀ p, ∫ s in Ioi (0 : ℝ), ‖Fmn z τ p s‖ ≤ c p / (1 / τ).re := by
    intro p
    have hg : Integrable (fun s : ℝ ↦ c p * Real.exp (-(1 / τ).re * s))
        (volume.restrict (Ioi 0)) := (exp_neg_integrableOn_Ioi 0 hξ).const_mul _
    calc ∫ s in Ioi (0 : ℝ), ‖Fmn z τ p s‖
        ≤ ∫ s in Ioi (0 : ℝ), c p * Real.exp (-(1 / τ).re * s) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hg
            (ae_of_all _ fun s ↦ norm_Fmn_le z p s)
      _ = c p / (1 / τ).re := by
          rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hξ)]
          simp only [mul_zero, Real.exp_zero]
          field_simp
  have hsumN : Summable fun p ↦ ∫ s in Ioi (0 : ℝ), ‖Fmn z τ p s‖ :=
    Summable.of_nonneg_of_le (fun p ↦ integral_nonneg fun _ ↦ norm_nonneg _) hbound
      ((summable_cmn hz).div_const _)
  have hswap := integral_tsum_of_summable_integral_norm hInt hsumN
  have hS : HasSum (fun p ↦ ∫ s in Ioi (0 : ℝ), Fmn z τ p s)
      (∑' p, ∫ s in Ioi (0 : ℝ), Fmn z τ p s) :=
    (Summable.of_norm_bounded hsumN fun p ↦ norm_integral_le_integral_norm _).hasSum
  set C : ℕ → ℂ := fun m ↦ z ^ (m + 1) / ((m : ℂ) + 1) *
    (1 / (1 - cexp (-(2 * ((m : ℂ) + 1) * τ))) - 1 / (2 * ((m : ℂ) + 1) * τ) - 1 / 2)
  have hfib : ∀ m : ℕ, HasSum (fun n ↦ ∫ s in Ioi (0 : ℝ), Fmn z τ (m, n) s) (C m) := by
    intro m
    refine ((inv_one_sub_exp (x_re_pos hτ m)).mul_left (z ^ (m + 1) / ((m : ℂ) + 1))).congr_fun
      fun n ↦ ?_
    rw [Fmn_integral hτ]
  have hC := hS.prod_fiberwise hfib
  have hA : HasSum (fun m : ℕ ↦ z ^ (m + 1) / ((m : ℂ) + 1) * (1 / (2 * ((m : ℂ) + 1) * τ)))
      (Li2 z / (2 * τ)) := by
    refine ((summable_Li2 hz).hasSum.div_const (2 * τ)).congr_fun fun m ↦ ?_
    have := succ_ne m
    field_simp
  have hB : HasSum (fun m : ℕ ↦ z ^ (m + 1) / ((m : ℂ) + 1) * (1 / 2)) (-log (1 - z) / 2) := by
    refine ((hasSum_log_succ hz).div_const 2).congr_fun fun m ↦ ?_
    ring
  have hall := (hA.add hB).add hC
  have hpt : ∀ s ∈ Ioi (0 : ℝ), ∑' p, Fmn z τ p s = cexp (-(s : ℂ) / τ) * rhoHat z s := by
    intro s hs
    set e := cexp (-(1 / τ) * s)
    have he : e ≠ 0 := Complex.exp_ne_zero _
    have hsm : Summable fun p ↦ Fmn z τ p s := by
      refine Summable.of_norm_bounded (summable_cmn hz) fun p ↦ (norm_Fmn_le z p s).trans ?_
      have : Real.exp (-(1 / τ).re * s) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [hξ, (show (0 : ℝ) < s from hs)])
      calc c p * Real.exp (-(1 / τ).re * s) ≤ c p * 1 := mul_le_mul_of_nonneg_left this (hc0 p)
        _ = c p := mul_one _
    have hP := hsm.hasSum
    have hQ : HasSum ((fun p ↦ Fmn z τ p s) ∘ Equiv.prodComm ℕ ℕ) (∑' p, Fmn z τ p s) :=
      (Equiv.hasSum_iff _).2 hP
    have hfib2 : ∀ n : ℕ, HasSum (fun m ↦ ((fun p ↦ Fmn z τ p s) ∘ Equiv.prodComm ℕ ℕ) (n, m))
        (e * rhoTerm z s n) := by
      intro n
      set θ : ℝ := s / (π * ((n : ℝ) + 1))
      have h := (hasSum_cos hz θ).mul_left (e / (π ^ 2 * ((n : ℂ) + 1) ^ 2))
      convert h using 1
      · funext m
        simp only [Function.comp, Equiv.prodComm_apply, Prod.swap, Fmn]
        rw [show ((((m : ℝ) + 1) / (π * ((n : ℝ) + 1)) : ℝ) : ℂ) * (s : ℂ) =
          ((m : ℂ) + 1) * (θ : ℂ) by simp only [θ]; push_cast; ring]
        ring
      · rw [rhoTerm, arg_real]
        simp only [θ]
        rw [show -(((s / (π * ((n : ℝ) + 1)) : ℝ) : ℂ) * I) =
          -((s / (π * ((n : ℝ) + 1)) : ℝ) : ℂ) * I by ring]
        have := succ_ne n; have := pi_ne
        field_simp
    have hR := hQ.prod_fiberwise hfib2
    have hR' : HasSum (rhoTerm z s) ((∑' p, Fmn z τ p s) / e) :=
      (hR.div_const e).congr_fun fun n ↦ by field_simp
    have hee : cexp (-(s : ℂ) / τ) = e := by simp only [e]; congr 1; ring
    rw [rhoHat, hR'.tsum_eq, hee, mul_div_cancel₀ _ he]
  have hterm : ∀ m : ℕ, z ^ (m + 1) / (((m : ℂ) + 1) * (1 - cexp (-2 * τ) ^ (m + 1))) =
      z ^ (m + 1) / ((m : ℂ) + 1) * (1 / (2 * ((m : ℂ) + 1) * τ)) +
        z ^ (m + 1) / ((m : ℂ) + 1) * (1 / 2) + C m := by
    intro m
    rw [← Complex.exp_nat_mul, show ((m + 1 : ℕ) : ℂ) * (-2 * τ) = -(2 * ((m : ℂ) + 1) * τ) by
      push_cast; ring, ← div_div]
    simp only [C]; ring
  rw [logPoch, tsum_congr hterm, hall.tsum_eq, hswap, setIntegral_congr_fun measurableSet_Ioi hpt]
  ring

lemma norm_q_lt {τ : ℂ} (hτ : 0 < τ.re) : ‖cexp (-2 * τ)‖ < 1 := by
  rw [Complex.norm_exp]
  calc Real.exp (-2 * τ).re < Real.exp 0 := Real.exp_lt_exp.2 (by simp; linarith)
    _ = 1 := Real.exp_zero

/-- The double series of `log 1/(z; q)_∞`. -/
def Tkm (z q : ℂ) (p : ℕ × ℕ) : ℂ := (z * q ^ p.1) ^ (p.2 + 1) / ((p.2 : ℂ) + 1)

/-- `logPoch` is a logarithm of `1/(z; Q)_∞`: `Π_{k≥0} (1 − zQ^k) = e^{−logPoch}`. -/
lemma hasProd_q {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ 1 - z * q ^ k)
      (cexp (-∑' m : ℕ, z ^ (m + 1) / (((m : ℂ) + 1) * (1 - q ^ (m + 1))))) := by
  have hzq : ∀ k : ℕ, ‖z * q ^ k‖ < 1 := fun k ↦ by
    rw [norm_mul, norm_pow]
    calc ‖z‖ * ‖q‖ ^ k ≤ ‖z‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hq.le) (norm_nonneg _)
      _ < 1 := by linarith
  let T : ℕ × ℕ → ℂ := Tkm z q
  have hT : Summable T := by
    have hg : Summable fun p : ℕ × ℕ ↦ ‖q‖ ^ p.1 * ‖z‖ ^ (p.2 + 1) :=
      Summable.mul_of_nonneg (f := fun k : ℕ ↦ ‖q‖ ^ k) (g := fun m : ℕ ↦ ‖z‖ ^ (m + 1))
        (summable_geometric_of_lt_one (norm_nonneg _) hq)
        (((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left ‖z‖).congr fun m ↦ by ring)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine Summable.of_norm_bounded hg fun p ↦ ?_
    simp only [T, Tkm]
    rw [norm_div, mul_pow, norm_mul, norm_pow, norm_pow, norm_pow, ← pow_mul]
    have h1 : 1 ≤ ‖(p.2 : ℂ) + 1‖ := by
      rw [show (p.2 : ℂ) + 1 = ((p.2 + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos _
    have h2 : ‖q‖ ^ (p.1 * (p.2 + 1)) ≤ ‖q‖ ^ p.1 :=
      pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    calc ‖z‖ ^ (p.2 + 1) * ‖q‖ ^ (p.1 * (p.2 + 1)) / ‖(p.2 : ℂ) + 1‖
        ≤ ‖z‖ ^ (p.2 + 1) * ‖q‖ ^ (p.1 * (p.2 + 1)) :=
          div_le_self (by positivity) h1
      _ ≤ ‖z‖ ^ (p.2 + 1) * ‖q‖ ^ p.1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hk : ∀ k : ℕ, HasSum (fun m ↦ T (k, m)) (-log (1 - z * q ^ k)) := by
    intro k
    have h := hasSum_log_succ (hzq k)
    exact h
  have hK := hT.hasSum.prod_fiberwise hk
  have hm : ∀ m : ℕ, HasSum (fun k ↦ (T ∘ Equiv.prodComm ℕ ℕ) (m, k))
      (z ^ (m + 1) / (((m : ℂ) + 1) * (1 - q ^ (m + 1)))) := by
    intro m
    have hqm : ‖q ^ (m + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero _)
    have := (hasSum_geometric_of_norm_lt_one hqm).mul_left (z ^ (m + 1) / ((m : ℂ) + 1))
    convert this using 1
    · funext k
      simp only [Function.comp, Equiv.prodComm_apply, Prod.swap, T, Tkm]
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k]; ring
    · rw [← div_div]; ring
  have hM := ((Equiv.hasSum_iff _).2 hT.hasSum).prod_fiberwise hm
  have hL : ∑' m : ℕ, z ^ (m + 1) / (((m : ℂ) + 1) * (1 - q ^ (m + 1))) = ∑' p, T p :=
    hM.tsum_eq
  refine Complex.hasProd_of_hasSum_log (fun k h0 ↦ ?_) ?_
  · have := hzq k
    rw [show z * q ^ k = 1 by linear_combination -h0] at this; simp at this
  · rw [hL]
    exact hK.neg.congr_fun fun k ↦ by ring

theorem hasProd_poch {z τ : ℂ} (hz : ‖z‖ < 1) (hτ : 0 < τ.re) :
    HasProd (fun k : ℕ ↦ 1 - z * cexp (-2 * τ) ^ k) (cexp (-logPoch z τ)) :=
  hasProd_q hz (norm_q_lt hτ)


/-- `2πℤ ⊂ ℂ`. -/
def S2pi : Set ℂ := range fun k : ℤ ↦ (2 * π * k : ℂ)

/-- `Ω = {(u, s) : |s| < π·dist(u, 2πℤ)}`; it forces `u ∉ 2πℤ`. -/
def Omega : Set (ℂ × ℂ) := {p | ‖p.2‖ < π * infDist p.1 S2pi}

lemma isOpen_Omega : IsOpen Omega :=
  isOpen_lt (continuous_norm.comp continuous_snd)
    (continuous_const.mul ((continuous_infDist_pt S2pi).comp continuous_fst))

/-- `g(v) = y(e^{iv})`. -/
def gy (v : ℂ) : ℂ := yf (cexp (I * v))

lemma rhoTerm_eq (u s : ℂ) (n : ℕ) : rhoTerm (cexp (I * u)) s n =
    1 / (2 * π ^ 2 * ((n : ℂ) + 1) ^ 2) *
      (gy (u + (1 / (π * ((n : ℂ) + 1))) * s) + gy (u + (-(1 / (π * ((n : ℂ) + 1)))) * s)) := by
  rw [rhoTerm, gy, gy, ← Complex.exp_add, ← Complex.exp_add,
    show I * u + I * s / (π * ((n : ℂ) + 1)) = I * (u + (1 / (π * ((n : ℂ) + 1))) * s) by ring,
    show I * u + -(I * s / (π * ((n : ℂ) + 1))) =
      I * (u + (-(1 / (π * ((n : ℂ) + 1)))) * s) by ring]

/-- On `Ω`, `u + ts ∉ 2πℤ` for `|t| ≤ 1/π`. -/
lemma one_sub_ne {p : ℂ × ℂ} (hp : p ∈ Omega) {t : ℂ} (ht : ‖t‖ ≤ 1 / π) :
    1 - cexp (I * (p.1 + t * p.2)) ≠ 0 := by
  intro h0
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (sub_eq_zero.1 h0).symm
  have hv : p.1 + t * p.2 = 2 * π * n :=
    mul_left_cancel₀ I_ne_zero (by rw [hn]; ring)
  have hmem : p.1 + t * p.2 ∈ S2pi := ⟨n, hv.symm⟩
  have h1 := infDist_le_dist_of_mem (x := p.1) hmem
  rw [dist_eq_norm, show p.1 - (p.1 + t * p.2) = -(t * p.2) by ring, norm_neg, norm_mul] at h1
  have hp' : ‖p.2‖ < π * infDist p.1 S2pi := hp
  have : ‖t‖ * ‖p.2‖ ≤ ‖p.2‖ / π := by
    calc ‖t‖ * ‖p.2‖ ≤ 1 / π * ‖p.2‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ = ‖p.2‖ / π := by ring
  have := mul_le_mul_of_nonneg_left (h1.trans this) Real.pi_pos.le
  rw [mul_div_cancel₀ _ Real.pi_ne_zero] at this
  linarith

/-- Uniform bounds on a compact subset of `Ω`. -/
lemma compact_bounds {K : Set (ℂ × ℂ)} (hK : IsCompact K) (hKΩ : K ⊆ Omega) :
    ∃ δ M : ℝ, 0 < δ ∧ ∀ p ∈ K, ∀ t : ℂ, ‖t‖ ≤ 1 / π →
      δ ≤ ‖1 - cexp (I * (p.1 + t * p.2))‖ ∧ ‖cexp (I * (p.1 + t * p.2))‖ ≤ M := by
  set D : Set ℂ := closedBall 0 (1 / π)
  set L : Set ℂ := (fun q : (ℂ × ℂ) × ℂ ↦ q.1.1 + q.2 * q.1.2) '' (K ×ˢ D)
  have hL : IsCompact L := (hK.prod (isCompact_closedBall _ _)).image (by fun_prop)
  have hne : ∀ v ∈ L, 1 - cexp (I * v) ≠ 0 := by
    rintro _ ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩
    exact one_sub_ne (hKΩ hp) (by simpa [D] using ht)
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn (f := fun v ↦ (1 - cexp (I * v))⁻¹)
    (ContinuousOn.inv₀ (by fun_prop) hne)
  obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn (f := fun v ↦ cexp (I * v)) (by fun_prop)
  refine ⟨1 / max C 1, M, by positivity, fun p hp t ht ↦ ⟨?_, hM _ ⟨(p, t), ⟨hp, by simpa [D]
    using ht⟩, rfl⟩⟩⟩
  have hv : p.1 + t * p.2 ∈ L := ⟨(p, t), ⟨hp, by simpa [D] using ht⟩, rfl⟩
  have h1 := hC _ hv
  have h0 := hne _ hv
  rw [norm_inv] at h1
  have hpos : 0 < ‖1 - cexp (I * (p.1 + t * p.2))‖ := norm_pos_iff.2 h0
  rw [div_le_iff₀ (by positivity)]
  have : ‖1 - cexp (I * (p.1 + t * p.2))‖⁻¹ ≤ max C 1 := h1.trans (le_max_left _ _)
  rw [inv_le_iff_one_le_mul₀ hpos] at this
  linarith

/-- `g′(v) = i·e^{iv}/(1 − e^{iv})²`. -/
def gy' (v : ℂ) : ℂ := I * cexp (I * v) / (1 - cexp (I * v)) ^ 2

lemma hasDerivAt_gy {v : ℂ} (h : 1 - cexp (I * v) ≠ 0) : HasDerivAt gy (gy' v) v := by
  have he : HasDerivAt (fun w ↦ cexp (I * w)) (cexp (I * v) * I) v :=
    ((hasDerivAt_id v).const_mul I).cexp.congr_deriv (by simp)
  have := he.div ((hasDerivAt_const v (1 : ℂ)).sub he) h
  convert this using 1
  · funext w; simp only [gy, yf, Pi.div_apply, Pi.sub_apply]
  · simp only [gy', Pi.sub_apply]; field_simp; ring

/-- The linear map `(u, s) ↦ u + a·s`. -/
def Lin (a : ℂ) : ℂ × ℂ →L[ℂ] ℂ :=
  ContinuousLinearMap.fst ℂ ℂ ℂ + a • ContinuousLinearMap.snd ℂ ℂ ℂ

lemma Lin_apply (a : ℂ) (p : ℂ × ℂ) : Lin a p = p.1 + a * p.2 := by
  simp [Lin]

lemma norm_Lin_le (a : ℂ) : ‖Lin a‖ ≤ 1 + ‖a‖ := by
  refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_)
  rw [Lin_apply]
  calc ‖p.1 + a * p.2‖ ≤ ‖p.1‖ + ‖a‖ * ‖p.2‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ ‖p‖ + ‖a‖ * ‖p‖ := by
        gcongr; exacts [norm_fst_le p, norm_snd_le p]
    _ = (1 + ‖a‖) * ‖p‖ := by ring

lemma norm_coef_le (n : ℕ) : ‖(1 : ℂ) / (π * ((n : ℂ) + 1))‖ ≤ 1 / π := by
  rw [show (1 : ℂ) / (π * ((n : ℂ) + 1)) = ((1 / (π * ((n : ℝ) + 1)) : ℝ) : ℂ) by push_cast; rfl,
    norm_real, Real.norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le Real.pi_pos (le_mul_of_one_le_right Real.pi_pos.le
    (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith))

/-- The `n`-th term as a function on `ℂ²`. -/
def fT (n : ℕ) (p : ℂ × ℂ) : ℂ := rhoTerm (cexp (I * p.1)) p.2 n

/-- Its derivative. -/
def fT' (n : ℕ) (p : ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ :=
  (1 / (2 * π ^ 2 * ((n : ℂ) + 1) ^ 2)) •
    (gy' (p.1 + (1 / (π * ((n : ℂ) + 1))) * p.2) • Lin (1 / (π * ((n : ℂ) + 1))) +
      gy' (p.1 + (-(1 / (π * ((n : ℂ) + 1)))) * p.2) • Lin (-(1 / (π * ((n : ℂ) + 1)))))

lemma hasFDerivAt_pair {p : ℂ × ℂ} (hp : p ∈ Omega) {a : ℂ} (ha : ‖a‖ ≤ 1 / π) :
    HasFDerivAt (fun q : ℂ × ℂ ↦ gy (q.1 + a * q.2)) (gy' (p.1 + a * p.2) • Lin a) p := by
  have hL : HasFDerivAt (fun q : ℂ × ℂ ↦ q.1 + a * q.2) (Lin a) p :=
    (Lin a).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ (Lin_apply a q).symm)
  exact HasDerivAt.comp_hasFDerivAt (h₂ := gy) (f := fun q : ℂ × ℂ ↦ q.1 + a * q.2) p
    (hasDerivAt_gy (one_sub_ne hp ha)) hL

lemma hasFDerivAt_fT {p : ℂ × ℂ} (hp : p ∈ Omega) (n : ℕ) : HasFDerivAt (fT n) (fT' n p) p := by
  have ha := norm_coef_le n
  have ha' : ‖-(1 / (π * ((n : ℂ) + 1)))‖ ≤ 1 / π := by rw [norm_neg]; exact ha
  have h := ((hasFDerivAt_pair hp ha).add (hasFDerivAt_pair hp ha')).const_mul
    (1 / (2 * π ^ 2 * ((n : ℂ) + 1) ^ 2))
  have hf : fT n = fun q : ℂ × ℂ ↦ 1 / (2 * π ^ 2 * ((n : ℂ) + 1) ^ 2) *
      (gy (q.1 + (1 / (π * ((n : ℂ) + 1))) * q.2) +
        gy (q.1 + (-(1 / (π * ((n : ℂ) + 1)))) * q.2)) := by
    funext q; rw [fT, rhoTerm_eq]
  rw [hf]; exact h

lemma norm_coef2 (n : ℕ) : ‖(1 : ℂ) / (2 * π ^ 2 * ((n : ℂ) + 1) ^ 2)‖ =
    1 / (2 * π ^ 2 * ((n : ℝ) + 1) ^ 2) := by
  rw [show (1 : ℂ) / (2 * π ^ 2 * ((n : ℂ) + 1) ^ 2) =
    ((1 / (2 * π ^ 2 * ((n : ℝ) + 1) ^ 2) : ℝ) : ℂ) by push_cast; rfl, norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- Bounds for one term and its derivative on a compact subset of `Ω`. -/
lemma term_bounds {K : Set (ℂ × ℂ)} {δ M : ℝ} (hδ : 0 < δ)
    (hb : ∀ p ∈ K, ∀ t : ℂ, ‖t‖ ≤ 1 / π →
      δ ≤ ‖1 - cexp (I * (p.1 + t * p.2))‖ ∧ ‖cexp (I * (p.1 + t * p.2))‖ ≤ M)
    {p : ℂ × ℂ} (hp : p ∈ K) (n : ℕ) :
    ‖fT n p‖ ≤ 1 / (2 * π ^ 2 * ((n : ℝ) + 1) ^ 2) * (2 * (M / δ)) ∧
      ‖fT' n p‖ ≤ 1 / (2 * π ^ 2 * ((n : ℝ) + 1) ^ 2) * (2 * (M / δ ^ 2 * (1 + 1 / π))) := by
  have ha := norm_coef_le n
  have ha' : ‖-(1 / (π * ((n : ℂ) + 1)))‖ ≤ 1 / π := by rw [norm_neg]; exact ha
  have hg : ∀ t : ℂ, ‖t‖ ≤ 1 / π → ‖gy (p.1 + t * p.2)‖ ≤ M / δ ∧
      ‖gy' (p.1 + t * p.2)‖ ≤ M / δ ^ 2 := by
    intro t ht
    obtain ⟨h1, h2⟩ := hb p hp t ht
    have hM : 0 ≤ M := (norm_nonneg _).trans h2
    constructor
    · rw [gy, yf, norm_div]
      exact div_le_div₀ hM h2 hδ h1
    · rw [gy', norm_div, norm_mul, norm_I, one_mul, norm_pow]
      exact div_le_div₀ hM h2 (by positivity) (pow_le_pow_left₀ hδ.le h1 2)
  obtain ⟨g1, g1'⟩ := hg _ ha
  obtain ⟨g2, g2'⟩ := hg _ ha'
  have hc := norm_coef2 n
  constructor
  · rw [fT, rhoTerm_eq, norm_mul, hc]
    gcongr
    calc _ ≤ ‖gy (p.1 + 1 / (π * ((n : ℂ) + 1)) * p.2)‖ +
          ‖gy (p.1 + -(1 / (π * ((n : ℂ) + 1))) * p.2)‖ := norm_add_le _ _
      _ ≤ M / δ + M / δ := add_le_add g1 g2
      _ = _ := by ring
  · rw [fT', norm_smul, hc]
    gcongr
    have l1 := norm_Lin_le (1 / (π * ((n : ℂ) + 1)))
    have l2 := norm_Lin_le (-(1 / (π * ((n : ℂ) + 1))))
    calc _ ≤ ‖gy' (p.1 + 1 / (π * ((n : ℂ) + 1)) * p.2) • Lin (1 / (π * ((n : ℂ) + 1)))‖ +
          ‖gy' (p.1 + -(1 / (π * ((n : ℂ) + 1))) * p.2) • Lin (-(1 / (π * ((n : ℂ) + 1))))‖ :=
          norm_add_le _ _
      _ ≤ M / δ ^ 2 * (1 + 1 / π) + M / δ ^ 2 * (1 + 1 / π) := by
          rw [norm_smul, norm_smul]
          gcongr
          · exact (norm_nonneg _).trans g1'
          · exact l1.trans (by linarith)
          · exact (norm_nonneg _).trans g2'
          · exact l2.trans (by linarith)
      _ = _ := by ring

/-- **Lemma P238 (b)**, holomorphy: `(u, s) ↦ ρ̂(e^{iu}, s)` is complex-differentiable on `Ω`. -/
theorem rhoHat_differentiableOn :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ rhoHat (cexp (I * p.1)) p.2) Omega := by
  intro p0 hp0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_Omega p0 hp0
  have hcb : closedBall p0 (ε / 2) ⊆ Omega :=
    (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨δ, M, hδ, hb⟩ := compact_bounds (isCompact_closedBall p0 (ε / 2)) hcb
  have hu : Summable fun n : ℕ ↦
      1 / (2 * π ^ 2 * ((n : ℝ) + 1) ^ 2) * (2 * (M / δ ^ 2 * (1 + 1 / π))) :=
    (summable_inv_sq.mul_left (1 / (2 * π ^ 2))).mul_right (2 * (M / δ ^ 2 * (1 + 1 / π)))
      |>.congr fun n ↦ by
        have : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
  have hu0 : Summable fun n : ℕ ↦ 1 / (2 * π ^ 2 * ((n : ℝ) + 1) ^ 2) * (2 * (M / δ)) :=
    (summable_inv_sq.mul_left (1 / (2 * π ^ 2))).mul_right (2 * (M / δ)) |>.congr fun n ↦ by
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
  have hsub : ball p0 (ε / 2) ⊆ closedBall p0 (ε / 2) := ball_subset_closedBall
  have hD := hasFDerivAt_tsum_of_isPreconnected (f := fT) (f' := fT') hu isOpen_ball
    (convex_ball p0 (ε / 2)).isPreconnected
    (fun n x hx ↦ hasFDerivAt_fT (hcb (hsub hx)) n)
    (fun n x hx ↦ (term_bounds hδ hb (hsub hx) n).2) (mem_ball_self (by linarith))
    (Summable.of_norm_bounded hu0 fun n ↦ (term_bounds hδ hb (hsub (mem_ball_self
      (by linarith))) n).1)
    (mem_ball_self (by linarith))
  exact hD.differentiableAt.differentiableWithinAt

/-- **Lemma P238 (b)**, boundedness on compact subsets of `Ω`. -/
theorem rhoHat_bdd {K : Set (ℂ × ℂ)} (hK : IsCompact K) (hKΩ : K ⊆ Omega) :
    ∃ C : ℝ, ∀ p ∈ K, ‖rhoHat (cexp (I * p.1)) p.2‖ ≤ C := by
  obtain ⟨δ, M, hδ, hb⟩ := compact_bounds hK hKΩ
  have hu0 : Summable fun n : ℕ ↦ 1 / (2 * π ^ 2 * ((n : ℝ) + 1) ^ 2) * (2 * (M / δ)) :=
    (summable_inv_sq.mul_left (1 / (2 * π ^ 2))).mul_right (2 * (M / δ)) |>.congr fun n ↦ by
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
  exact ⟨_, fun p hp ↦ tsum_of_norm_bounded hu0.hasSum fun n ↦ (term_bounds hδ hb hp n).1⟩

/-- **Lemma P238 (b)**, evenness in `s`. -/
theorem rhoHat_even (z s : ℂ) : rhoHat z (-s) = rhoHat z s := by
  refine tsum_congr fun n ↦ ?_
  rw [rhoTerm, rhoTerm, show I * -s / (π * ((n : ℂ) + 1)) = -(I * s / (π * ((n : ℂ) + 1))) by
    ring, neg_neg, add_comm (yf _)]

/-- **Lemma P238 (b)**: `(u, s) ↦ ρ̂(e^{iu}, s)` is analytic on
`Ω = {(u, s) : u ∉ 2πℤ, |s| < π·dist(u, 2πℤ)}`, even in `s`, and bounded on compact subsets of `Ω`.

Scope: `Ω` is `{(u, s) ∈ ℂ² : |s| < π·infDist(u, 2πℤ)}` (`Omega`), which forces `u ∉ 2πℤ`.
"Analytic" is stated as holomorphic: complex-differentiable on the open set `Ω ⊂ ℂ²`
(`DifferentiableOn ℂ`); that this is analyticity in two variables is classical and not used
here. The proof is the addendum's (the terms are `O(1/n²)` uniformly on compact subsets), with
the derivatives of the terms bounded the same way (`hasFDerivAt_tsum_of_isPreconnected`); the
bounds `|1 − e^{i(u ± s/(πn))}| ≥ δ` on a compact set come from compactness, not from an
explicit formula. Evenness holds for every `z`, `s`.

[formalises: v210 Lemma P238 (b)] -/
theorem lemmaP238_b :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ rhoHat (cexp (I * p.1)) p.2) Omega ∧
    (∀ z s : ℂ, rhoHat z (-s) = rhoHat z s) ∧
    ∀ K : Set (ℂ × ℂ), IsCompact K → K ⊆ Omega →
      ∃ C : ℝ, ∀ p ∈ K, ‖rhoHat (cexp (I * p.1)) p.2‖ ≤ C :=
  ⟨rhoHat_differentiableOn, rhoHat_even, fun _ hK hKΩ ↦ rhoHat_bdd hK hKΩ⟩

/-- **Lemma P238 (a)**: `log 1/(z; Q)_∞ = Li₂(z)/(2τ) − ½·log(1 − z) + ∫₀^∞ e^{−s/τ}·ρ̂(z, s) ds`,
and `|ρ̂(z, s)| ≤ |z|/(6(1 − |z|))` for `s ≥ 0`.

Scope: for every `z` with `|z| < 1` and `τ` with `Re τ > 0`, `Q = e^{−2τ}`. `log 1/(z; Q)_∞` is
the series `Σ_{m≥1} z^m/(m(1 − Q^m))` (`logPoch`), and `e^{−logPoch}` is the product
`Π_{k≥0}(1 − zQ^k)` (first conjunct); `Li₂(z) = Σ_{m≥1} z^m/m²` (`Li2`), `log` the principal
branch; the integral is the Bochner integral over `(0, ∞)`. The bound holds for every real `s`.

[formalises: v210 Lemma P238 (a)] -/
theorem lemmaP238_a {z τ : ℂ} (hz : ‖z‖ < 1) (hτ : 0 < τ.re) :
    HasProd (fun k : ℕ ↦ 1 - z * cexp (-2 * τ) ^ k) (cexp (-logPoch z τ)) ∧
    logPoch z τ = Li2 z / (2 * τ) - log (1 - z) / 2 +
      ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / τ) * rhoHat z s ∧
    ∀ s : ℝ, ‖rhoHat z s‖ ≤ ‖z‖ / (6 * (1 - ‖z‖)) :=
  ⟨hasProd_poch hz hτ, logPoch_eq hz hτ, norm_rhoHat_le hz⟩

/-- **Lemma P238**, (a) and (b).

Scope: as in `lemmaP238_a` and `lemmaP238_b`.

[formalises: v210 Lemma P238] -/
theorem lemmaP238 :
    (∀ z τ : ℂ, ‖z‖ < 1 → 0 < τ.re →
      HasProd (fun k : ℕ ↦ 1 - z * cexp (-2 * τ) ^ k) (cexp (-logPoch z τ)) ∧
      logPoch z τ = Li2 z / (2 * τ) - log (1 - z) / 2 +
        ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / τ) * rhoHat z s ∧
      ∀ s : ℝ, ‖rhoHat z s‖ ≤ ‖z‖ / (6 * (1 - ‖z‖))) ∧
    (DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ rhoHat (cexp (I * p.1)) p.2) Omega ∧
    (∀ z s : ℂ, rhoHat z (-s) = rhoHat z s) ∧
    ∀ K : Set (ℂ × ℂ), IsCompact K → K ⊆ Omega →
      ∃ C : ℝ, ∀ p ∈ K, ‖rhoHat (cexp (I * p.1)) p.2‖ ≤ C) :=
  ⟨fun _ _ hz hτ ↦ lemmaP238_a hz hτ, lemmaP238_b⟩

end MockTheta.V210

end

end
