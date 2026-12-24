module

public import MockTheta.V118P99C
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Tactic

/-!
# v118: Lemma P99 (ii), the integral of Theorem 120 at `u = ct/(2πb)`, given Theorem 120

Notation of v118: `Im x > 0`, `t = −2πix`, `b = x^{1/2}` (principal), `c_b = i(b + 1/b)/2`,
`Q = e(x)`, `Q̃ = e(−1/x)`, `r = Q^{1/4} = e^{πix/2}`, `Q̃^{1/4} = e^{−πi/(2x)}` (`crt`).
Theorem 120 of v110 says that the integral `∫ F(y) dy` over its contours equals
`𝓡(u) = −ib·e^{−πic_b²/2 + 2πiuc_b}·((Q)∞/(Q̃)∞)·[EẼ + EÕ + OẼ − OÕ]` (`z7_R120`), `E, O` the even
and odd parts of `ω(·; Q)` at `Y = i·Q^{1/4}e^{−2πub}`, `Ẽ, Õ` those of `ω(·; Q̃)` at
`Ỹ = −i·Q̃^{1/4}e^{−2πu/b}`. Lemma P99 (ii) is the evaluation
`𝓡(ct/(2πb)) = e^{π²/(12t) + iπc − t(1/48 + c/2)}·M_c` (`lemmaP99_ii`): the bracket is
`ω(Y)Ẽ + ω(−Y)Õ = M_c`, and the prefactor comes from the transformation of Dedekind's `η` under
`S` (Mathlib's `ModularForm.eta_comp_eq_csqrt_I_inv`),
`(Q)∞/(Q̃)∞ = (2π/t)^{1/2}e^{−π²/(6t) + t/24}`.
-/

@[expose] public section

open Complex

noncomputable section

namespace MockTheta.Z7

open MockTheta.V118C
open scoped Real

/-- `(Q; Q)_∞ = Π_{n≥0}(1 − Q^{n+1})` at `Q = e(z)`. -/
def z7_Pq (z : ℂ) : ℂ := ∏' n : ℕ, (1 - cexp (2 * π * I * (n + 1) * z))

/-- `t = −2πix`. -/
def z7_t (x : ℂ) : ℂ := -2 * π * I * x

/-- `c_b = i(b + 1/b)/2`, `b = x^{1/2}`. -/
def z7_cb (x : ℂ) : ℂ := I * (Complex.sqrt x + (Complex.sqrt x)⁻¹) / 2

/-- `Q^{1/4} = e^{πix/2}`. -/
def z7_r (x : ℂ) : ℂ := cexp (π * I * x / 2)

/-- `Y = i·Q^{1/4}e^{−2πub}`. -/
def z7_Y (x u : ℂ) : ℂ := I * z7_r x * cexp (-(2 * π * u * Complex.sqrt x))

/-- `Ỹ = −i·Q̃^{1/4}e^{−2πu/b}`. -/
def z7_Yt (x u : ℂ) : ℂ := -I * crt x * cexp (-(2 * π * u / Complex.sqrt x))

/-- The right side of Theorem 120 of v110:
`−ib·e^{−πic_b²/2 + 2πiuc_b}·((Q)∞/(Q̃)∞)·[EẼ + EÕ + OẼ − OÕ]`. -/
def z7_R120 (x u : ℂ) : ℂ :=
  -I * Complex.sqrt x * cexp (-(π * I * z7_cb x ^ 2 / 2) + 2 * π * I * u * z7_cb x) *
    (z7_Pq x / z7_Pq (-1 / x)) *
    (cE (z7_r x) (z7_Y x u) * cE (crt x) (z7_Yt x u) +
      cE (z7_r x) (z7_Y x u) * cO (crt x) (z7_Yt x u) +
      cO (z7_r x) (z7_Y x u) * cE (crt x) (z7_Yt x u) -
      cO (z7_r x) (z7_Y x u) * cO (crt x) (z7_Yt x u))

lemma z7_sqrt_sq {x : ℂ} (hx : x ≠ 0) : Complex.sqrt x ^ 2 = x := by
  rw [_root_.sqrt_eq_exp hx, ← Complex.exp_nat_mul]; push_cast
  rw [show 2 * (log x / 2) = log x by ring, exp_log hx]

lemma z7_sqrt_ne {x : ℂ} (hx : x ≠ 0) : Complex.sqrt x ≠ 0 := by
  rw [_root_.sqrt_eq_exp hx]; exact exp_ne_zero _

/-- `(Q)∞/(Q̃)∞ = √I·e^{−2πi/(24x)}/(√x·e^{2πix/24})`, from `η(−1/x) = (√I)⁻¹√x·η(x)`. -/
lemma z7_Pq_div {x : ℂ} (hx : 0 < x.im) :
    z7_Pq x / z7_Pq (-1 / x) = Complex.sqrt I * cexp (2 * π * I * (-1 / x) / 24) /
      (Complex.sqrt x * cexp (2 * π * I * x / 24)) := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hx; simp at hx
  have h := ModularForm.eta_comp_eq_csqrt_I_inv (show x ∈ UpperHalfPlane.upperHalfPlaneSet from hx)
  have hx' : 0 < (-1 / x).im := by
    rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
    exact div_pos hx (normSq_pos.2 hx0)
  have hP : ∀ z : ℂ, ModularForm.eta z = cexp (2 * π * I * z / 24) * z7_Pq z := fun z ↦ by
    simp only [ModularForm.eta, Function.Periodic.qParam, z7_Pq, ModularForm.eta_q_eq_cexp]
    push_cast; ring_nf
  have hne : z7_Pq (-1 / x) ≠ 0 := by
    have := ModularForm.eta_ne_zero (show (-1 / x) ∈ UpperHalfPlane.upperHalfPlaneSet from hx')
    rw [hP] at this; exact right_ne_zero_of_mul this
  simp only [Function.comp, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hP] at h
  have hsI : Complex.sqrt I ≠ 0 := by
    rw [Complex.sqrt_I]
    refine mul_ne_zero (by simp) fun h1 ↦ ?_
    have := congrArg Complex.re h1; simp at this
  rw [div_eq_div_iff hne (mul_ne_zero (z7_sqrt_ne hx0) (exp_ne_zero _)), mul_assoc (Complex.sqrt I),
    h]
  field_simp

/-- The exponents: `−πi/4 − πic_b²/2 + 2πiuc_b − 2πi/(24x) − 2πix/24` is
`π²/(12t) + iπc − t(1/48 + c/2)` at `u = ct/(2πb)`, `x = b²`. -/
lemma z7_exponent (b : ℂ) (c : ℝ) (hb : b ≠ 0) :
    -(π * I / 4) + (-(π * I * (I * (b + b⁻¹) / 2) ^ 2 / 2) +
      2 * π * I * (c * (-2 * π * I * b ^ 2) / (2 * π * b)) * (I * (b + b⁻¹) / 2)) +
      2 * π * I * (-1 / b ^ 2) / 24 - 2 * π * I * b ^ 2 / 24 =
    π ^ 2 / (12 * (-2 * π * I * b ^ 2)) + I * π * c -
      (-2 * π * I * b ^ 2) * (1 / 48 + c / 2) := by
  have hI : I ≠ 0 := I_ne_zero
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring_nf
  simp only [I_sq, I_pow_four]
  ring_nf

/-- `−i·√i = e^{−πi/4}`. -/
lemma z7_neg_I_sqrt_I : -I * Complex.sqrt I = cexp (-(π * I / 4)) := by
  rw [Complex.sqrt_I, show -(π * I / 4) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √2 := by positivity
    exact_mod_cast this.ne'
  rw [Real.sqrt_inv]
  push_cast
  field_simp
  ring_nf
  rw [I_sq, h2]
  ring

lemma z7_cancel (b s E1 E2 E3 : ℂ) (hb : b ≠ 0) (h3 : E3 ≠ 0) :
    -I * b * E1 * (s * E2 / (b * E3)) = -I * s * E1 * E2 / E3 := by
  field_simp

/-- **Lemma P99 (ii)** of v118, given Theorem 120 of v110.

[formalises: v118 Lemma P99 (ii, given Theorem 120)]

Scope: `Im x > 0`, `c` real, `t = −2πix`, `b = x^{1/2}` (principal, `Complex.sqrt`),
`u = ct/(2πb)`. Theorem 120 of v110 (not formalised: it needs Faddeev's `Φ_b`, its inversion
relation and the residue sum over the poles in a cone) is used only through its right side
`𝓡(u)` (`z7_R120`); the integral `∫ F(y) dy` is not defined here. What is proved is the
computation of the text: `𝓡(ct/(2πb)) = e^{π²/(12t) + iπc − t(1/48 + c/2)}·M_c` with
`M_c = A_c·Ẽ(Ỹ_c) + B_c·Õ(Ỹ_c)` (`cM`), including the eta transformation
`(Q)∞/(Q̃)∞ = (2π/t)^{1/2}e^{−π²/(6t) + t/24}` (Mathlib's `η(−1/z) = (√i)⁻¹√z·η(z)`). -/
theorem lemmaP99_ii {x : ℂ} (hx : 0 < x.im) (c : ℝ) :
    z7_R120 x (c * z7_t x / (2 * π * Complex.sqrt x)) =
      cexp (π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2)) * cM x c := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hx; simp at hx
  have hb0 := z7_sqrt_ne hx0
  have hb2 := z7_sqrt_sq hx0
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set u := c * z7_t x / (2 * π * Complex.sqrt x)
  -- the bracket
  have hY : z7_Y x u = I * z7_r x * cQc x c := by
    rw [z7_Y, cQc]; congr 2; simp only [u, z7_t]; field_simp
  have hYt : z7_Yt x u = cYt x c := by
    rw [z7_Yt, cYt, mul_right_comm]; congr 2
    simp only [u, z7_t]; field_simp; rw [hb2]; field_simp
  have hr0 : z7_r x ≠ 0 := exp_ne_zero _
  have hr2 : z7_r x ^ 2 = cp0 x := by
    rw [z7_r, cp0, ← Complex.exp_nat_mul]; push_cast; ring_nf
  have hA : cωq (z7_r x) (z7_Y x u) = cA x c := by
    rw [cωq_eq hr0, hr2, hY, cA]; congr 1; field_simp
  have hB : cωq (z7_r x) (-z7_Y x u) = cB x c := by
    rw [cωq_eq hr0, hr2, hY, cB]; congr 1; field_simp
  have hbr : cE (z7_r x) (z7_Y x u) * cE (crt x) (z7_Yt x u) +
      cE (z7_r x) (z7_Y x u) * cO (crt x) (z7_Yt x u) +
      cO (z7_r x) (z7_Y x u) * cE (crt x) (z7_Yt x u) -
      cO (z7_r x) (z7_Y x u) * cO (crt x) (z7_Yt x u) = cM x c := by
    rw [cM, ← hA, ← hB, hYt]; simp only [cE, cO]; ring
  -- the prefactor
  have hpre : -I * Complex.sqrt x * cexp (-(π * I * z7_cb x ^ 2 / 2) + 2 * π * I * u * z7_cb x) *
      (z7_Pq x / z7_Pq (-1 / x)) =
      cexp (π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2)) := by
    rw [z7_Pq_div hx]
    have key := z7_exponent (Complex.sqrt x) c hb0
    rw [hb2] at key
    simp only [u, z7_cb, z7_t] at key ⊢
    rw [z7_cancel _ _ _ _ _ hb0 (exp_ne_zero _), ← key, z7_neg_I_sqrt_I, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_sub]
  rw [z7_R120, hbr, hpre]

end MockTheta.Z7
