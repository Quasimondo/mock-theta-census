module

public import MockTheta.LemmaP251
public import MockTheta.LemmaP242
public import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Tactic

/-!
# v213 Lemma P252, part 1: the summand as a function of `μ = hm`

For `A = ½`, `B = ¼` the series `g_s(t) = Σ_m s^m·Q^{m(m+1)/4}/(Q; Q)_m`, `Q = e^{−h}`, `h = 2t`,
has the summand `T_m = (h/2π)^{1/2}·e^{Ψ(hm)/h}·𝒢(hm, h)` for `m ≥ 1`, with
`Ψ(μ) = μ·log s − μ²/4 + π²/6 − Li₂(e^{−μ})` and an amplitude `𝒢` analytic in `μ`: Euler's product
`(x; Q)_∞ = exp(−Σ x^n/(n(1 − Qⁿ)))` for `x = Q^m`, and the transformation of `η` (Mathlib,
`eta_comp_eq_csqrt_I_inv`) for `(Q; Q)_∞ = (2π/h)^{1/2}e^{−π²/(6h) + h/24}(Q̃; Q̃)_∞`,
`Q̃ = e^{−4π²/h}`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory

noncomputable section

namespace MockTheta.V213.P252

open MockTheta.V190 MockTheta.V213.P251

/-! ### The products `(z; Q)_∞` -/

/-- `(z; Q)_∞ = Π_{k≥0}(1 − zQ^k)`, `Q = e^{−h}`. -/
def Pq (h : ℝ) (z : ℂ) : ℂ := ∏' k : ℕ, (1 - z * cexp (-h) ^ k)

lemma norm_expneg_lt {h : ℝ} (hh : 0 < h) : ‖cexp (-(h : ℂ))‖ < 1 := by
  rw [Complex.norm_exp]
  simpa using Real.exp_lt_one_iff.2 (neg_lt_zero.2 hh)

lemma hasProd_Pq {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : ‖z‖ < 1) :
    HasProd (fun k ↦ 1 - z * cexp (-h) ^ k) (cexp (-V210.logPoch z (h / 2))) := by
  have e : cexp (-2 * ((h : ℂ) / 2)) = cexp (-h) := by congr 1; ring
  rw [V210.logPoch, e]
  exact V210.hasProd_q hz (norm_expneg_lt hh)

lemma Pq_eq {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : ‖z‖ < 1) :
    Pq h z = cexp (-V210.logPoch z (h / 2)) := (hasProd_Pq hh hz).tprod_eq

lemma Pq_ne {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : ‖z‖ < 1) : Pq h z ≠ 0 := by
  rw [Pq_eq hh hz]; exact Complex.exp_ne_zero _

lemma Pq_shift {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : ‖z‖ < 1) :
    Pq h z = (1 - z) * Pq h (z * cexp (-h)) := by
  have hz' : ‖z * cexp (-(h : ℂ))‖ < 1 := by
    rw [norm_mul]
    calc ‖z‖ * ‖cexp (-(h : ℂ))‖ ≤ ‖z‖ * 1 := by gcongr; exact (norm_expneg_lt hh).le
      _ < 1 := by rw [mul_one]; exact hz
  have hm : Multipliable fun n : ℕ ↦ 1 - z * cexp (-h) ^ (n + 1) :=
    ((hasProd_Pq hh hz').multipliable).congr fun n ↦ by rw [pow_succ]; ring
  rw [Pq, tprod_eq_zero_mul' hm, pow_zero, mul_one, Pq]
  congr 2; funext n; rw [pow_succ]; ring

lemma norm_Qpow_lt {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : m ≠ 0) : ‖cexp (-(h : ℂ)) ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (norm_expneg_lt hh) hm

lemma Pq_Q {h : ℝ} (hh : 0 < h) (m : ℕ) :
    Pq h (cexp (-h)) = V189.pochQ (cexp (-h)) m * Pq h (cexp (-h) ^ (m + 1)) := by
  induction m with
  | zero => simp [V189.pochQ]
  | succ m ih =>
    rw [ih, Pq_shift hh (norm_Qpow_lt hh (show m + 1 ≠ 0 by omega)), ← pow_succ,
      V189.pochQ_succ]
    ring

/-- `1/(Q; Q)_m = (Q^m; Q)_∞/((1 − Q^m)(Q; Q)_∞)` for `m ≥ 1`. -/
lemma inv_pochQ_eq {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : m ≠ 0) :
    (V189.pochQ (cexp (-h)) m)⁻¹ =
      Pq h (cexp (-h) ^ m) / ((1 - cexp (-h) ^ m) * Pq h (cexp (-h))) := by
  have h1 := Pq_Q hh m
  have h2 := Pq_shift hh (norm_Qpow_lt hh hm)
  rw [← pow_succ] at h2
  have hQ : ‖cexp (-(h : ℂ))‖ < 1 := norm_expneg_lt hh
  have hP : Pq h (cexp (-h)) ≠ 0 := Pq_ne hh (by simpa using hQ)
  have hP1 : Pq h (cexp (-h) ^ (m + 1)) ≠ 0 := Pq_ne hh (norm_Qpow_lt hh (Nat.succ_ne_zero m))
  have hp : V189.pochQ (cexp (-h)) m ≠ 0 := V189.pochQ_ne hQ m
  have hx : 1 - cexp (-(h : ℂ)) ^ m ≠ 0 := fun h0 ↦ by
    have := norm_Qpow_lt hh hm; rw [show cexp (-(h : ℂ)) ^ m = 1 by linear_combination -h0,
      norm_one] at this
    exact lt_irrefl _ this
  rw [h2, h1]
  field_simp

/-! ### The transformation of `η` -/

lemma log_I_mul {r : ℝ} (hr : 0 < r) : Complex.log (I * r) = Real.log r + π / 2 * I := by
  rw [mul_comm, Complex.log_ofReal_mul hr I_ne_zero, Complex.log_I]

/-- `(Q; Q)_∞ = (2π/h)^{1/2}·e^{−π²/(6h) + h/24}·(Q̃; Q̃)_∞`, `Q̃ = e^{−4π²/h}`. -/
lemma eta_formula {h : ℝ} (hh : 0 < h) :
    Pq h (cexp (-h)) = (((2 * π / h) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      cexp (-(π ^ 2 / (6 * h)) + h / 24) * Pq (4 * π ^ 2 / h) (cexp (-(4 * π ^ 2 / h : ℝ))) := by
  set r : ℝ := h / (2 * π) with hr
  have hr0 : 0 < r := by positivity
  set z : ℂ := I * r
  have hz : z ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < z.im
    simp [z, hr0]
  have key := ModularForm.eta_comp_eq_csqrt_I_inv hz
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at key
  have hz0 : z ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hr0.ne')
  have hz1 : -1 / z = I * ((2 * π / h : ℝ) : ℂ) := by
    have har : ((2 * π / h : ℝ) : ℂ) * (r : ℂ) = 1 := by
      rw [← ofReal_mul, hr, show 2 * π / h * (h / (2 * π)) = 1 by field_simp, ofReal_one]
    rw [div_eq_iff hz0]
    simp only [z]
    linear_combination (-1 : ℂ) * I_sq - I ^ 2 * har
  rw [hz1] at key
  have hprod : ∀ (a : ℝ), 0 < a →
      ∏' n : ℕ, (1 - ModularForm.eta_q n (I * ((a / (2 * π) : ℝ) : ℂ))) =
      Pq a (cexp (-a)) := fun a ha ↦ by
    rw [Pq]
    congr 1; funext n
    rw [ModularForm.eta_q_eq_pow, pow_succ',
      show cexp (2 * π * I * (I * ((a / (2 * π) : ℝ) : ℂ))) = cexp (-a) by
        congr 1; push_cast; field_simp; linear_combination (a : ℂ) * I_sq]
  have hq : ∀ (a : ℝ), Function.Periodic.qParam 24 (I * ((a / (2 * π) : ℝ) : ℂ)) =
      cexp (-(a / 24)) := fun a ↦ by
    rw [Function.Periodic.qParam]
    congr 1
    push_cast
    field_simp
    linear_combination (a : ℂ) * I_sq
  have hzr : z = I * ((h / (2 * π) : ℝ) : ℂ) := rfl
  have h2 : (2 * π / h : ℝ) = (4 * π ^ 2 / h) / (2 * π) := by field_simp; ring
  simp only [ModularForm.eta] at key
  rw [h2, hprod _ (by positivity), hq, hzr, hprod _ hh, hq] at key
  -- `√I⁻¹·√z = √r`
  have hs : (Complex.sqrt I)⁻¹ * Complex.sqrt (I * ((h / (2 * π) : ℝ) : ℂ)) =
      ((r ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [sqrt_eq_exp I_ne_zero, sqrt_eq_exp (by rw [← hzr]; exact hz0), ← Complex.exp_neg,
      ← Complex.exp_add, ← hr, log_I_mul hr0, Complex.log_I,
      Real.rpow_def_of_pos hr0, ofReal_exp]
    congr 1; push_cast; ring
  rw [← mul_assoc, ← mul_assoc, hs] at key
  set A : ℂ := (((2 * π / h) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  set R : ℂ := ((r ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  have hAR : A * R = 1 := by
    simp only [A, R]
    rw [← ofReal_mul, ← Real.mul_rpow (by positivity) hr0.le, hr,
      show 2 * π / h * (h / (2 * π)) = 1 by field_simp, Real.one_rpow, ofReal_one]
  have he : cexp (h / 24) * cexp (-(h / 24)) = 1 := by rw [← Complex.exp_add]; simp
  have hK : cexp (-(((4 * π ^ 2 / h : ℝ) : ℂ) / 24)) = cexp (-(π ^ 2 / (6 * h))) := by
    congr 1; push_cast; field_simp; ring
  rw [hK] at key
  rw [Complex.exp_add]
  linear_combination (-(A * cexp (h / 24))) * key -
    (cexp (h / 24) * cexp (-(h / 24)) * Pq h (cexp (-h))) * hAR - Pq h (cexp (-h)) * he

/-! ### The phase, the amplitude and the summand -/

variable {w0 : ℝ}

/-- `log s`. -/
def ls (w0 : ℝ) : ℝ := Real.log (sW w0)

/-- `Ψ(μ) = μ·log s − μ²/4 + π²/6 − Li₂(e^{−μ})` (`A = ½`). -/
def PsiQ (w0 : ℝ) (μ : ℂ) : ℂ := μ * ls w0 - μ ^ 2 / 4 + π ^ 2 / 6 - V210.Li2 (cexp (-μ))

/-- `(Q̃; Q̃)_∞`, `Q̃ = e^{−4π²/h}`. -/
def Qt (h : ℝ) : ℂ := Pq (4 * π ^ 2 / h) (cexp (-(4 * π ^ 2 / h : ℝ)))

/-- The amplitude `𝒢(μ, h) = e^{−μ/4}(1 − x)^{−1/2}e^{−R(x, h/2) − h/24}/(Q̃; Q̃)_∞`, `x = e^{−μ}`,
written through `log 1/(x; Q)_∞ = Li₂(x)/h − ½log(1 − x) + R(x, h/2)`. -/
def Gq (h : ℝ) (μ : ℂ) : ℂ :=
  cexp (-μ / 4 - Complex.log (1 - cexp (-μ)) - V210.logPoch (cexp (-μ)) (h / 2) +
    V210.Li2 (cexp (-μ)) / h - h / 24) / Qt h

/-- `F(μ, h) = (h/2π)^{1/2}·e^{Ψ(μ)/h}·𝒢(μ, h)`. -/
def Fq (w0 h : ℝ) (μ : ℂ) : ℂ :=
  (((h / (2 * π)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * cexp (PsiQ w0 μ / h) * Gq h μ

lemma sW_pos (hw : 0 < w0) : 0 < sW w0 := mul_pos hw (Real.exp_pos _)

/-- **The summand**: `s^m·e^{−hm(m+1)/4}/(Q; Q)_m = F(hm, h)` for `m ≥ 1`. -/
lemma term_eq (hw : 0 < w0) {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : m ≠ 0) :
    ((sW w0 : ℝ) : ℂ) ^ m * cexp (-((h : ℂ) / 2) * ((m : ℂ) * (m + 1) / 2)) /
      V189.pochQ (cexp (-h)) m = Fq w0 h (h * m) := by
  have hx : cexp (-(h : ℂ)) ^ m = cexp (-(h * m)) := by
    rw [← Complex.exp_nat_mul]; ring_nf
  have hxn : ‖cexp (-((h : ℂ) * m))‖ < 1 := by rw [← hx]; exact norm_Qpow_lt hh hm
  have h1x : 1 - cexp (-((h : ℂ) * m)) ≠ 0 := fun h0 ↦ by
    rw [show cexp (-((h : ℂ) * m)) = 1 by linear_combination -h0, norm_one] at hxn
    exact lt_irrefl _ hxn
  have hsm : ((sW w0 : ℝ) : ℂ) ^ m = cexp (m * ls w0) := by
    rw [ls, ← ofReal_pow, ← Real.exp_log (pow_pos (sW_pos hw) m), Real.log_pow, ofReal_exp]
    push_cast; ring_nf
  have hhc : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have hAR :
      (((2 * π / h) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (((h / (2 * π)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.mul_rpow (by positivity) (by positivity),
      show 2 * π / h * (h / (2 * π)) = 1 by field_simp, Real.one_rpow, ofReal_one]
  rw [div_eq_mul_inv, inv_pochQ_eq hh hm, Pq_eq hh (norm_Qpow_lt hh hm), eta_formula hh, hx, hsm]
  rw [← Complex.exp_log h1x]
  simp only [Fq, Gq, PsiQ]
  rw [show Pq (4 * π ^ 2 / h) (cexp (-(4 * π ^ 2 / h : ℝ))) = Qt h from rfl,
    eq_inv_of_mul_eq_one_right hAR]
  have key : cexp (m * ls w0) * cexp (-((h : ℂ) / 2) * ((m : ℂ) * (m + 1) / 2)) *
      cexp (-V210.logPoch (cexp (-(h * m))) (h / 2)) =
      cexp (Complex.log (1 - cexp (-(h * m)))) * cexp (-(π ^ 2 / (6 * h)) + h / 24) *
      (cexp ((h * m * ls w0 - (h * m) ^ 2 / 4 + π ^ 2 / 6 - V210.Li2 (cexp (-(h * m)))) / h) *
        cexp (-(h * m) / 4 - Complex.log (1 - cexp (-(h * m))) -
          V210.logPoch (cexp (-(h * m))) (h / 2) + V210.Li2 (cexp (-(h * m))) / h - h / 24)) := by
    simp only [← Complex.exp_add]
    congr 1
    field_simp
    ring
  have hE : cexp (Complex.log (1 - cexp (-(h * m)))) * cexp (-(π ^ 2 / (6 * h)) + h / 24) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  set A : ℂ := (((2 * π / h) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  set eLD := cexp (Complex.log (1 - cexp (-(h * m)))) * cexp (-(π ^ 2 / (6 * h)) + h / 24)
  set E1 := cexp ((h * m * ls w0 - (h * m) ^ 2 / 4 + π ^ 2 / 6 - V210.Li2 (cexp (-(h * m)))) / h)
  set E2 := cexp (-(h * m) / 4 - Complex.log (1 - cexp (-(h * m))) -
    V210.logPoch (cexp (-(h * m))) (h / 2) + V210.Li2 (cexp (-(h * m))) / h - h / 24)
  set Xa := cexp (m * ls w0) * cexp (-((h : ℂ) / 2) * ((m : ℂ) * (m + 1) / 2))
  set Y := cexp (-V210.logPoch (cexp (-(h * m))) (h / 2))
  calc Xa * (Y / (cexp (Complex.log (1 - cexp (-(h * m)))) *
        (A * cexp (-(π ^ 2 / (6 * h)) + h / 24) * Qt h)))
      = Xa * Y / eLD / A / Qt h := by simp only [eLD]; ring
    _ = A⁻¹ * E1 * (E2 / Qt h) := by rw [key, mul_div_cancel_left₀ _ hE]; ring

/-! ### The saddle `μ* = 2L` and the real phase -/

/-- `μ* = 2L = −log(1 − w₀)`. -/
def μs (w0 : ℝ) : ℝ := 2 * LL w0

lemma μs_pos (hw : 0 < w0) (hw1 : w0 < 1) : 0 < μs w0 := by
  unfold μs; linarith [LL_pos hw hw1]

lemma exp_neg_μs (hw1 : w0 < 1) : Real.exp (-μs w0) = 1 - w0 := by
  rw [μs, LL, show -(2 * (-Real.log (1 - w0) / 2)) = Real.log (1 - w0) by ring,
    Real.exp_log (by linarith)]

lemma ls_eq (hw : 0 < w0) : ls w0 = Real.log w0 + LL w0 := by
  rw [ls, sW, Real.log_mul hw.ne' (Real.exp_pos _).ne', Real.log_exp]

/-- `Ψ` on the real axis. -/
def PsiR (w0 μ : ℝ) : ℝ := μ * ls w0 - μ ^ 2 / 4 + π ^ 2 / 6 - V189.Li2R (Real.exp (-μ))

lemma PsiQ_ofReal (μ : ℝ) : PsiQ w0 μ = PsiR w0 μ := by
  rw [PsiQ, PsiR, show cexp (-(μ : ℂ)) = ((Real.exp (-μ) : ℝ) : ℂ) by push_cast; rfl,
    Li2_ofReal']
  push_cast; ring

lemma summable_Li2R {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Summable fun n : ℕ ↦ x ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
  have h : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    exact this.congr fun n ↦ by push_cast; ring
  exact Summable.of_nonneg_of_le (fun n ↦ by positivity)
    (fun n ↦ div_le_div_of_nonneg_right (pow_le_one₀ hx0 hx1) (by positivity)) h

/-- `Ψ(μ* + v) ≤ Ψ(μ*) − v²/4`: termwise `e^{−nv} ≥ 1 − nv` in the series of `Li₂`. -/
lemma PsiR_le (hw : 0 < w0) (hw1 : w0 < 1) {v : ℝ} (hv : -μs w0 < v) :
    PsiR w0 (μs w0 + v) ≤ PsiR w0 (μs w0) - v ^ 2 / 4 := by
  set X := 1 - w0 with hXdef
  have hX0 : 0 < X := by rw [hXdef]; linarith
  have hX1 : X < 1 := by rw [hXdef]; linarith
  have hx : Real.exp (-(μs w0 + v)) = X * Real.exp (-v) := by
    rw [neg_add, Real.exp_add, exp_neg_μs hw1]
  have hx1 : X * Real.exp (-v) < 1 := by rw [← hx]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hx0 : 0 ≤ X * Real.exp (-v) := by positivity
  have h1 := (summable_Li2R hx0 hx1.le).hasSum
  have h2 := (summable_Li2R hX0.le hX1.le).hasSum
  have h3 := Real.hasSum_pow_div_log_of_abs_lt_one (show |X| < 1 by rw [abs_of_pos hX0]; exact hX1)
  have hterm : ∀ n : ℕ, 0 ≤ (X * Real.exp (-v)) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 -
      X ^ (n + 1) / ((n : ℝ) + 1) ^ 2 + v * (X ^ (n + 1) / ((n : ℝ) + 1)) := fun n ↦ by
    have he := Real.add_one_le_exp (((n : ℝ) + 1) * -v)
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have e : (X * Real.exp (-v)) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 -
        X ^ (n + 1) / ((n : ℝ) + 1) ^ 2 + v * (X ^ (n + 1) / ((n : ℝ) + 1)) =
        X ^ (n + 1) / ((n : ℝ) + 1) ^ 2 *
          (Real.exp (((n : ℝ) + 1) * -v) - 1 + ((n : ℝ) + 1) * v) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      push_cast
      field_simp
    rw [e]
    exact mul_nonneg (by positivity) (by linarith)
  have hs := ((h1.sub h2).add (h3.mul_left v)).nonneg hterm
  have hl : Real.log (1 - X) = Real.log w0 := by rw [hXdef]; ring_nf
  simp only [PsiR]
  rw [hx, exp_neg_μs hw1, ls_eq hw, ← hXdef]
  rw [hl, ← V189.Li2R_eq_tsum, ← V189.Li2R_eq_tsum] at hs
  have hμ : μs w0 = 2 * LL w0 := rfl
  rw [hμ]
  nlinarith [hs]

/-! ### The ratio of consecutive terms -/

/-- The summand `T_m = s^m·e^{−hm(m+1)/4}/(Q; Q)_m` of `g_s(h/2)`. -/
def Tm (w0 h : ℝ) (m : ℕ) : ℂ :=
  ((sW w0 : ℝ) : ℂ) ^ m * cexp (-((h : ℂ) / 2) * ((m : ℂ) * (m + 1) / 2)) /
    V189.pochQ (cexp (-h)) m

/-- `T_{m+1}/T_m = s/(e^{v/2} − e^{−v/2})`, `v = h(m + 1)`. -/
def rr (w0 v : ℝ) : ℝ := sW w0 / (Real.exp (v / 2) - Real.exp (-(v / 2)))

lemma den_pos {v : ℝ} (hv : 0 < v) : 0 < Real.exp (v / 2) - Real.exp (-(v / 2)) := by
  have := Real.exp_lt_exp.2 (show -(v / 2) < v / 2 by linarith); linarith

lemma rr_anti (hw : 0 < w0) {v v' : ℝ} (hv : 0 < v) (hvv : v ≤ v') : rr w0 v' ≤ rr w0 v := by
  refine div_le_div_of_nonneg_left (sW_pos hw).le (den_pos hv) ?_
  have := Real.exp_le_exp.2 (show v / 2 ≤ v' / 2 by linarith)
  have := Real.exp_le_exp.2 (show -(v' / 2) ≤ -(v / 2) by linarith)
  linarith

lemma rr_lt (hw : 0 < w0) {v v' : ℝ} (hv : 0 < v) (hvv : v < v') : rr w0 v' < rr w0 v := by
  refine div_lt_div_of_pos_left (sW_pos hw) (den_pos hv) ?_
  have := Real.exp_lt_exp.2 (show v / 2 < v' / 2 by linarith)
  have := Real.exp_lt_exp.2 (show -(v' / 2) < -(v / 2) by linarith)
  linarith

lemma rr_μs (hw : 0 < w0) (hw1 : w0 < 1) : rr w0 (μs w0) = 1 := by
  have h1 : Real.exp (-(μs w0 / 2)) = Real.exp (LL w0) * (1 - w0) := by
    rw [← exp_neg_μs hw1, ← Real.exp_add]; congr 1; unfold μs; ring
  have h2 : Real.exp (μs w0 / 2) = Real.exp (LL w0) := by congr 1; unfold μs; ring
  rw [rr, sW, h1, h2, div_eq_one_iff_eq (by
    have := den_pos (μs_pos hw hw1); rw [h1, h2] at this; exact this.ne')]
  ring

lemma norm_Tm_succ (hw : 0 < w0) {h : ℝ} (hh : 0 < h) (m : ℕ) :
    ‖Tm w0 h (m + 1)‖ = ‖Tm w0 h m‖ * rr w0 (h * (m + 1)) := by
  have hQ : ‖cexp (-(h : ℂ))‖ < 1 := norm_expneg_lt hh
  set v : ℝ := h * (m + 1)
  have hv : 0 < v := by positivity
  have hq : cexp (-(h : ℂ)) ^ (m + 1) = ((Real.exp (-v) : ℝ) : ℂ) := by
    rw [← Complex.exp_nat_mul, ofReal_exp]; congr 1; simp only [v]; push_cast; ring
  have hev : Real.exp (-v) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hp : V189.pochQ (cexp (-h)) m ≠ 0 := V189.pochQ_ne hQ m
  have e : Tm w0 h (m + 1) = Tm w0 h m *
      (((sW w0 * Real.exp (-(v / 2)) : ℝ) : ℂ) / ((1 - Real.exp (-v) : ℝ) : ℂ)) := by
    have hne : ((1 - Real.exp (-v) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
    simp only [Tm, V189.pochQ_succ, hq]
    rw [show cexp (-((h : ℂ) / 2) * ((((m + 1 : ℕ) : ℂ)) * ((m + 1 : ℕ) + 1) / 2)) =
        cexp (-((h : ℂ) / 2) * ((m : ℂ) * (m + 1) / 2)) * ((Real.exp (-(v / 2)) : ℝ) : ℂ) by
      rw [ofReal_exp, ← Complex.exp_add]; congr 1; simp only [v]; push_cast; ring]
    push_cast
    field_simp
    ring
  rw [e, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (mul_pos (sW_pos hw) (Real.exp_pos _)),
    abs_of_pos (by linarith)]
  congr 1
  rw [rr, div_eq_div_iff (by linarith) (den_pos hv).ne']
  have : Real.exp (-v) = Real.exp (-(v / 2)) * Real.exp (-(v / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (v / 2) * Real.exp (-(v / 2)) = 1 := by rw [← Real.exp_add]; simp
  rw [this]
  linear_combination (sW w0) * h2

/-! ### Bounds for the amplitude and the summand -/

lemma norm_inv_Qt_le {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) : ‖(Qt h)⁻¹‖ ≤ Real.exp 2 := by
  set H : ℝ := 4 * π ^ 2 / h
  have hH : 1 ≤ H := by
    rw [le_div_iff₀ hh]; nlinarith [Real.pi_gt_three]
  have hq : ‖cexp (-(H : ℂ))‖ = Real.exp (-H) := by rw [Complex.norm_exp]; simp
  have hq2 : ‖cexp (-2 * ((H : ℂ) / 2))‖ = Real.exp (-H) := by
    rw [show -2 * ((H : ℂ) / 2) = -(H : ℂ) by ring, hq]
  have he : Real.exp (-H) ≤ 1 / 2 := by
    have := Real.exp_le_exp.2 (show -H ≤ -1 by linarith)
    have h2 := Real.exp_one_gt_d9
    have : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have : (Real.exp 1)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
    linarith
  have hH0 : 0 < H := by linarith
  have hlt : ‖cexp (-(H : ℂ))‖ < 1 := by rw [hq]; linarith
  rw [Qt, Pq_eq hH0 hlt, ← Complex.exp_neg, neg_neg, Complex.norm_exp]
  apply Real.exp_le_exp.2
  refine (Complex.re_le_norm _).trans ((V210.norm_logPoch_le hlt (by
    rw [Complex.div_ofNat_re, ofReal_re]; positivity)).trans ?_)
  rw [hq, hq2]
  have hq0 : 0 < Real.exp (-H) := Real.exp_pos _
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

/-- The constant of the bound of `𝒢` for `Re μ ≥ a`. -/
def CG (a : ℝ) : ℝ := Real.exp (-Real.log (1 - Real.exp (-a)) / 2 + 16 / 3 + 2)

lemma norm_Gq_le {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {a : ℝ} (ha : 0 < a) (hha : h ≤ 4 * a)
    {μ : ℂ} (hμ : a ≤ μ.re) : ‖Gq h μ‖ ≤ CG a := by
  set x := cexp (-μ)
  have hxn : ‖x‖ = Real.exp (-μ.re) := by rw [Complex.norm_exp]; simp
  have hxa : ‖x‖ ≤ Real.exp (-a) := by rw [hxn]; exact Real.exp_le_exp.2 (by linarith)
  have hea : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hx1 : ‖x‖ < 1 := lt_of_le_of_lt hxa hea
  have hτ : ((h : ℂ) / 2) ∈ V189.Sec := by
    have e1 : ((h : ℂ) / 2).re = h / 2 := by rw [Complex.div_ofNat_re, ofReal_re]
    have e2 : ((h : ℂ) / 2).im = 0 := by rw [Complex.div_ofNat_im, ofReal_im, zero_div]
    refine ⟨?_, ?_⟩
    · rw [e1]; positivity
    · rw [e1, e2, abs_zero]; positivity
  have hR : ‖V189.Rrem x ((h : ℂ) / 2)‖ ≤ 16 / 3 := V189.norm_Rrem_le_const hτ (by
    refine hxa.trans (Real.exp_le_exp.2 ?_); simp; linarith)
  have hhc : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have hE : -μ / 4 - Complex.log (1 - x) - V210.logPoch x (h / 2) + V210.Li2 x / h - h / 24 =
      -μ / 4 - Complex.log (1 - x) / 2 - V189.Rrem x ((h : ℂ) / 2) - h / 24 := by
    rw [V189.logPoch_formula hτ hx1]; field_simp; ring
  have h1x : 1 - Real.exp (-a) ≤ ‖1 - x‖ := by
    have := norm_sub_norm_le (1 : ℂ) x; rw [norm_one] at this; linarith
  have hlog : Real.log (1 - Real.exp (-a)) ≤ Real.log ‖1 - x‖ :=
    Real.log_le_log (by linarith) h1x
  have hre : (-μ / 4 - Complex.log (1 - x) / 2 - V189.Rrem x ((h : ℂ) / 2) - h / 24).re ≤
      -Real.log (1 - Real.exp (-a)) / 2 + 16 / 3 := by
    have h1 : (-μ / 4).re = -μ.re / 4 := by simp
    have h2 : (Complex.log (1 - x) / 2).re = Real.log ‖1 - x‖ / 2 := by simp [Complex.log_re]
    have h3 : ((h : ℂ) / 24).re = h / 24 := by simp
    have h4 : -(V189.Rrem x ((h : ℂ) / 2)).re ≤ 16 / 3 := by
      have := Complex.re_le_norm (-V189.Rrem x ((h : ℂ) / 2))
      rw [norm_neg, Complex.neg_re] at this; linarith
    rw [Complex.sub_re, Complex.sub_re, Complex.sub_re, h1, h2, h3]
    linarith
  rw [Gq, hE, div_eq_mul_inv, norm_mul, Complex.norm_exp, CG, Real.exp_add]
  exact mul_le_mul (Real.exp_le_exp.2 hre) (norm_inv_Qt_le hh hh1) (norm_nonneg _)
    (Real.exp_pos _).le

lemma CG_pos (a : ℝ) : 0 < CG a := Real.exp_pos _

lemma norm_Fq_real_le {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {a : ℝ} (ha : 0 < a) (hha : h ≤ 4 * a)
    {μ : ℝ} (hμ : a ≤ μ) : ‖Fq w0 h μ‖ ≤ CG a * Real.exp (PsiR w0 μ / h) := by
  have hR : (h / (2 * π)) ^ (1 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity)
      (by rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three])
      (by norm_num)
  rw [Fq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    PsiQ_ofReal, Complex.norm_exp, show ((PsiR w0 μ : ℂ) / h).re = PsiR w0 μ / h by
      rw [← ofReal_div, ofReal_re]]
  calc (h / (2 * π)) ^ (1 / 2 : ℝ) * Real.exp (PsiR w0 μ / h) * ‖Gq h μ‖
      ≤ 1 * Real.exp (PsiR w0 μ / h) * CG a := by
        gcongr
        exact norm_Gq_le hh hh1 ha hha (by simpa using hμ)
    _ = _ := by ring

/-! ### The terms away from the maximum -/

lemma norm_Tm_le_left (hw : 0 < w0) (hw1 : w0 < 1) {h : ℝ} (hh : 0 < h) {m1 : ℕ}
    (hm1 : h * m1 ≤ μs w0) : ∀ m ≤ m1, ‖Tm w0 h m‖ ≤ ‖Tm w0 h m1‖ := by
  have step : ∀ k, k < m1 → ‖Tm w0 h k‖ ≤ ‖Tm w0 h (k + 1)‖ := fun k hk ↦ by
    rw [norm_Tm_succ hw hh]
    have hk' : h * ((k : ℝ) + 1) ≤ μs w0 := by
      have : ((k : ℝ) + 1) ≤ m1 := by exact_mod_cast hk
      nlinarith
    have : 1 ≤ rr w0 (h * (k + 1)) :=
      (rr_μs hw hw1).symm.le.trans (rr_anti hw (by positivity) hk')
    nlinarith [norm_nonneg (Tm w0 h k)]
  have key : ∀ n m, m + n = m1 → ‖Tm w0 h m‖ ≤ ‖Tm w0 h m1‖ := by
    intro n
    induction n with
    | zero => intro m hm; rw [← hm, add_zero]
    | succ n ih =>
      intro m hm
      exact (step m (by omega)).trans (ih (m + 1) (by omega))
  intro m hm
  exact key (m1 - m) m (by omega)

lemma rho_lt (hw : 0 < w0) (hw1 : w0 < 1) {δ : ℝ} (hδ : 0 < δ) : rr w0 (μs w0 + δ) < 1 := by
  rw [← rr_μs hw hw1]; exact rr_lt hw (μs_pos hw hw1) (by linarith)

lemma rr_nonneg (hw : 0 < w0) {v : ℝ} (hv : 0 < v) : 0 ≤ rr w0 v :=
  div_nonneg (sW_pos hw).le (den_pos hv).le

lemma norm_Tm_le_right (hw : 0 < w0) (hw1 : w0 < 1) {h : ℝ} (hh : 0 < h) {m2 : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hm2 : μs w0 + δ ≤ h * m2) :
    ∀ n, ‖Tm w0 h (m2 + n)‖ ≤ ‖Tm w0 h m2‖ * rr w0 (μs w0 + δ) ^ n := by
  have hμ := μs_pos hw hw1
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, norm_Tm_succ hw hh, pow_succ]
    have h1 : rr w0 (h * (((m2 + n : ℕ) : ℝ) + 1)) ≤ rr w0 (μs w0 + δ) := by
      refine rr_anti hw (by linarith) ?_
      have : (m2 : ℝ) ≤ ((m2 + n : ℕ) : ℝ) + 1 := by
        push_cast; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
      nlinarith
    have h0 := rr_nonneg hw (show 0 < μs w0 + δ by linarith)
    calc ‖Tm w0 h (m2 + n)‖ * rr w0 (h * (((m2 + n : ℕ) : ℝ) + 1))
        ≤ ‖Tm w0 h m2‖ * rr w0 (μs w0 + δ) ^ n * rr w0 (μs w0 + δ) :=
          mul_le_mul ih h1 (rr_nonneg hw (by positivity)) (by positivity)
      _ = _ := by ring

/-- A sum of nonnegative terms that are bounded by `B` up to `m₁`, geometric from `m₂` on, and
weighted by `0 ≤ w ≤ 1` vanishing in between. -/
lemma tsum_tail_le {t w : ℕ → ℝ} (ht0 : ∀ m, 0 ≤ t m) (hw0 : ∀ m, 0 ≤ w m)
    (hw1 : ∀ m, w m ≤ 1) {m1 m2 : ℕ} {B ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h1 : ∀ m ≤ m1, t m ≤ B) (h2 : ∀ n, t (m2 + n) ≤ B * ρ ^ n)
    (hw : ∀ m, m1 < m → m < m2 → w m = 0) :
    Summable (fun m ↦ w m * t m) ∧ ∑' m, w m * t m ≤ ((m1 + 1 : ℝ) + 1 / (1 - ρ)) * B := by
  have hB : 0 ≤ B := (ht0 0).trans (h1 0 (Nat.zero_le _))
  set f : ℕ → ℝ := fun m ↦ if m ≤ m1 then B else 0
  set g : ℕ → ℝ := fun m ↦ if m2 ≤ m then B * ρ ^ (m - m2) else 0
  have hf0 : ∀ m, 0 ≤ f m := fun m ↦ by simp only [f]; split_ifs <;> simp [hB]
  have hg0 : ∀ m, 0 ≤ g m := fun m ↦ by simp only [g]; split_ifs <;> positivity
  have hf : HasSum f ((m1 + 1 : ℝ) * B) := by
    have : HasSum f (∑ m ∈ Finset.range (m1 + 1), f m) := hasSum_sum_of_ne_finset_zero fun m hm ↦ by
      simp only [Finset.mem_range, not_lt] at hm
      simp only [f, show ¬ m ≤ m1 by omega, ite_false]
    have e : ∑ m ∈ Finset.range (m1 + 1), f m = ∑ _m ∈ Finset.range (m1 + 1), B :=
      Finset.sum_congr rfl fun m hm ↦ by
        simp only [Finset.mem_range] at hm
        simp only [f, show m ≤ m1 by omega, ite_true]
    rw [e] at this
    simpa using this
  have hg : HasSum g (B / (1 - ρ)) := by
    rw [← hasSum_nat_add_iff' m2]
    have e0 : ∑ i ∈ Finset.range m2, g i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      simp only [Finset.mem_range] at hi
      simp only [g, show ¬ m2 ≤ i by omega, ite_false]
    have e : (fun n ↦ g (n + m2)) = fun n ↦ B * ρ ^ n := by
      funext n
      simp only [g, show m2 ≤ n + m2 by omega, ite_true, show n + m2 - m2 = n by omega]
    rw [e0, sub_zero, e, div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left B
  have hle : ∀ m, w m * t m ≤ f m + g m := fun m ↦ by
    have hwt : w m * t m ≤ t m := mul_le_of_le_one_left (ht0 m) (hw1 m)
    by_cases hm1 : m ≤ m1
    · have : f m = B := by simp only [f, hm1, ite_true]
      linarith [h1 m hm1, hg0 m]
    by_cases hm2 : m2 ≤ m
    · have : g m = B * ρ ^ (m - m2) := by simp only [g, hm2, ite_true]
      have := h2 (m - m2)
      rw [show m2 + (m - m2) = m by omega] at this
      linarith [hf0 m]
    · rw [hw m (by omega) (by omega), zero_mul]; linarith [hf0 m, hg0 m]
  have hs : Summable (fun m ↦ w m * t m) :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (hw0 m) (ht0 m)) hle (hf.add hg).summable
  refine ⟨hs, (hs.tsum_le_tsum hle (hf.add hg).summable).trans ?_⟩
  rw [(hf.add hg).tsum_eq]
  rw [div_eq_mul_inv, one_div]; ring_nf; rfl

end MockTheta.V213.P252
