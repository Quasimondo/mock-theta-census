module

public import MockTheta.Theorem197
public import QSeries.Analytic.HankelGamma
import Mathlib.Tactic

/-!
# v192 Lemma P199: the integrals of `e^{A/τ+nτ}τ^{j−1/2}` are the terms `𝔅^{½}_j`

`𝔅^{½}_j(A, n) = Σ_{m≥0} A^m n^{m−j−1/2}/(m!Γ(m − j + 1/2))` (`n60d_B`, the series of the
notation of v192; Mathlib has no modified Bessel function, so the series is the definition).

* (a) `(1/2πi)∫_H e^{A/τ+nτ}τ^{j−1/2}dτ = 𝔅^{½}_j(A, n)` for the Hankel contours made of the ray
  `Im τ = −a` from `−∞` to `b − ia`, the segment to `b + ic` and the ray `Im τ = c` back to `−∞`
  (`n60d_p199_a`): Hankel's formula for `1/Γ` termwise
  (`QSeries.Analytic.hankel_exp_series`).
* (b) with `A₁ = iV/2`, `t = t_n`, `λ = √15`: the segment `Γ⁺` from `t` to `t(1 + iλ)` gives
  `𝔅^{½}_j(A₁, n) + O(e^{0.7422√(Vn)})` (`n60d_p199_b`): (a) with `a = t`, `b = t`, `c = λt`; on the
  lower ray and the segment from `t − it` to `t`, `|e^{A₁/τ}| ≤ 1`; on the upper ray
  `E(x) = nx + Re(A₁/τ) ≤ E(t) − (n/2)(t − x)` and `E(t) = (1/2 + λ/16)√(Vn)`.
* (c) for `j = 0`: `𝔅^{½}_0(A, n) = cosh(2√(An))/√(πn)` (`n60d_p199_c0`), from
  `m!Γ(m + ½) = (2m)!√π/4^m`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Interval

noncomputable section

namespace MockTheta.N60

/-- `𝔅^{½}_j(A, n) = Σ_{m≥0} A^m n^{m−j−1/2}/(m!Γ(m − j + 1/2))`. -/
def n60d_B (A : ℂ) (n : ℝ) (j : ℕ) : ℂ :=
  ∑' m : ℕ, A ^ m * (n : ℂ) ^ ((m : ℂ) - j - 1 / 2) /
    (m.factorial * Complex.Gamma ((m : ℂ) - j + 1 / 2))

/-- The integrand `e^{A/τ+nτ}τ^{j−1/2}` (principal power). -/
def n60d_g (A : ℂ) (n : ℝ) (j : ℕ) (τ : ℂ) : ℂ := cexp (A / τ + n * τ) * τ ^ ((j : ℂ) - 1 / 2)

lemma n60d_g_eq (A : ℂ) (n : ℝ) (j : ℕ) (τ : ℂ) :
    n60d_g A n j τ = cexp (A / τ) * hankelInt n (1 / 2 - j) τ := by
  rw [n60d_g, hankelInt, Complex.exp_add, neg_sub]; ring

/-- The Hankel integral of `e^{A/τ+nτ}τ^{j−1/2}` over the contour with parameters `a, b, c`. -/
def n60d_H (A : ℂ) (n : ℝ) (j : ℕ) (a b c : ℝ) : ℂ :=
  (∫ x in Iic b, n60d_g A n j (x - a * I)) + (∫ y in (-a)..c, n60d_g A n j (b + y * I) * I) -
    ∫ x in Iic b, n60d_g A n j (x + c * I)

lemma n60d_hasSum_B (A : ℂ) {n a b c : ℝ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (j : ℕ) :
    HasSum (fun m : ℕ ↦ A ^ m * (n : ℂ) ^ ((m : ℂ) - j - 1 / 2) /
      (m.factorial * Complex.Gamma ((m : ℂ) - j + 1 / 2)))
      ((2 * π * I)⁻¹ * n60d_H A n j a b c) := by
  have h := (hankel_exp_series hn ha hb hc A (1 / 2 - j)).mul_left (2 * π * I)⁻¹
  rw [n60d_H]
  simp only [n60d_g_eq]
  refine h.congr_fun fun m ↦ ?_
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [show (m : ℂ) + (1 / 2 - j) - 1 = m - j - 1 / 2 by ring,
    show (m : ℂ) + (1 / 2 - j) = m - j + 1 / 2 by ring]
  field_simp

/-- **Lemma P199 (a)** for the ray contours: `(1/2πi)∫_H e^{A/τ+nτ}τ^{j−1/2}dτ = 𝔅^{½}_j(A, n)`. -/
theorem n60d_p199_a (A : ℂ) {n a b c : ℝ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (j : ℕ) : (2 * π * I)⁻¹ * n60d_H A n j a b c = n60d_B A n j :=
  (n60d_hasSum_B A hn ha hb hc j).tsum_eq.symm

/-! ### Part (c) for `j = 0` -/

open scoped Nat in
lemma n60d_factorial_two_mul (m : ℕ) : (2 * m)! = 2 ^ m * m ! * (2 * m - 1)‼ := by
  cases m with
  | zero => simp
  | succ k =>
    have h := Nat.factorial_eq_mul_doubleFactorial (2 * k + 1)
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Nat.doubleFactorial_two_mul] at h
    rw [h, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

open scoped Nat in
lemma n60d_Gamma_half (m : ℕ) :
    Complex.Gamma ((m : ℂ) - (0 : ℕ) + 1 / 2) =
      (((2 * m - 1 : ℕ)‼ : ℝ) * √π / 2 ^ m : ℝ) := by
  rw [show (m : ℂ) - ((0 : ℕ) : ℂ) + 1 / 2 = ((m + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Real.Gamma_nat_add_half]

lemma n60d_cpow_half_sq (w : ℂ) : ((w ^ (1 / 2 : ℂ)) ^ 2) = w := by
  rw [← cpow_natCast, ← cpow_mul]
  · norm_num
  · have := Complex.neg_pi_lt_log_im w; have := Real.pi_pos; simp; linarith
  · have := Complex.log_im_le_pi w; have := Real.pi_pos; simp; linarith

/-- **Lemma P199 (c)** for `j = 0`: `𝔅^{½}_0(A, n) = cosh(2√(An))/√(πn)`. -/
theorem n60d_p199_c0 (A : ℂ) {n : ℝ} (hn : 0 < n) :
    n60d_B A n 0 = Complex.cosh (2 * (A * n) ^ (1 / 2 : ℂ)) / ((√(π * n) : ℝ) : ℂ) := by
  have h := (Complex.hasSum_cosh (2 * (A * n) ^ (1 / 2 : ℂ))).div_const ((√(π * n) : ℝ) : ℂ)
  rw [n60d_B]
  refine HasSum.tsum_eq (h.congr_fun fun m ↦ ?_)
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have e1 : (2 * (A * n) ^ (1 / 2 : ℂ)) ^ (2 * m) = 2 ^ (2 * m) * (A * n) ^ m := by
    rw [mul_pow, pow_mul ((A * n) ^ (1 / 2 : ℂ)) 2 m, n60d_cpow_half_sq]
  have e2 : (n : ℂ) ^ ((m : ℂ) - ((0 : ℕ) : ℂ) - 1 / 2) = (n : ℂ) ^ m * ((√n)⁻¹ : ℝ) := by
    rw [show (m : ℂ) - ((0 : ℕ) : ℂ) - 1 / 2 = m + ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
      cpow_add _ _ hn0, cpow_natCast, ← ofReal_cpow hn.le, Real.rpow_neg hn.le,
      ← Real.sqrt_eq_rpow]
  have e3 : ((2 * m).factorial : ℂ) = 2 ^ m * m.factorial * ((2 * m - 1).doubleFactorial : ℕ) := by
    exact_mod_cast n60d_factorial_two_mul m
  rw [e1, e2, n60d_Gamma_half, e3, Real.sqrt_mul Real.pi_pos.le]
  have hs : (√π : ℝ) ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hsn : (√n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  have hd : (((2 * m - 1).doubleFactorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have hf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  push_cast
  field_simp
  ring

/-! ### Part (b) -/

open MockTheta.V210

lemma n60d_re_AV_div (x y : ℝ) : (AV / ((x : ℂ) + y * I)).re = Vcl * y / (2 * (x ^ 2 + y ^ 2)) := by
  rw [AV, Complex.div_re]
  simp only [mul_re, I_re, ofReal_re, I_im, ofReal_im, mul_im, add_re, add_im, normSq_apply]
  field_simp
  ring

lemma n60d_norm_g (A : ℂ) (n : ℝ) (j : ℕ) {τ : ℂ} (hτ : τ ≠ 0) :
    ‖n60d_g A n j τ‖ = Real.exp ((A / τ).re + n * τ.re) * ‖τ‖ ^ ((j : ℝ) - 1 / 2) := by
  rw [n60d_g, norm_mul, Complex.norm_exp, norm_cpow_of_ne_zero hτ]
  simp

lemma n60d_rpow_le (j : ℕ) {ρ t R : ℝ} (ht : 0 < t) (htρ : t ≤ ρ) (hρR : ρ ≤ R) :
    ρ ^ ((j : ℝ) - 1 / 2) ≤ R ^ j / √t := by
  have hρ : 0 < ρ := ht.trans_le htρ
  rw [Real.rpow_sub hρ, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  exact div_le_div₀ (pow_nonneg (hρ.le.trans hρR) j) (pow_le_pow_left₀ hρ.le hρR j)
    (Real.sqrt_pos.2 ht)
    (Real.sqrt_le_sqrt htρ)

lemma n60d_pow_le_exp (j : ℕ) {y : ℝ} (hy : 0 ≤ y) : y ^ j ≤ j.factorial * Real.exp y := by
  have h := Real.pow_div_factorial_le_exp y hy j
  rw [div_le_iff₀ (by exact_mod_cast j.factorial_pos)] at h
  linarith

lemma n60d_ray_le {f : ℝ → ℂ} {K t : ℝ} (hf : ∀ x ≤ t, ‖f x‖ ≤ K * Real.exp x) :
    ‖∫ x in Iic t, f x‖ ≤ K * Real.exp t := by
  have hi : Integrable (fun x ↦ K * Real.exp x) (volume.restrict (Iic t)) :=
    (integrableOn_exp_Iic t).const_mul K
  refine (norm_integral_le_of_norm_le hi ((ae_restrict_iff' measurableSet_Iic).2
    (Eventually.of_forall fun x hx ↦ hf x hx))).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_exp_Iic]

/-- `E(x) = nx + Re(A₁/(x + iλt)) ≤ E(t) − (n/2)(t − x)` for `x ≤ t`. -/
lemma n60d_upper_expo {t x n : ℝ} (ht : 0 < t) (hn : n * t ^ 2 = Vcl / 4) (hx : x ≤ t) :
    n * x + Vcl * (lamB * t) / (2 * (x ^ 2 + (lamB * t) ^ 2)) ≤
      n * t + Vcl * lamB / (32 * t) - n / 2 * (t - x) := by
  have hV : 0 < Vcl := by linarith [Vcl_ge]
  have hl2 : lamB ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hl0 : 0 < lamB := Real.sqrt_pos.2 (by norm_num)
  have hl4 : lamB ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hD : 0 < x ^ 2 + (lamB * t) ^ 2 := by positivity
  have hn' : n = Vcl / (4 * t ^ 2) := by field_simp; linarith
  have key : lamB * t * (t + x) ≤ 4 * (x ^ 2 + (lamB * t) ^ 2) := by
    rw [mul_pow, hl2]
    rcases le_total (t + x) 0 with h | h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ lamB * t) h]
    · have : lamB * t * (t + x) ≤ 4 * t * (t + x) := by
        apply mul_le_mul_of_nonneg_right _ h; nlinarith
      nlinarith [sq_nonneg (x - t)]
  have e : n * t + Vcl * lamB / (32 * t) - n / 2 * (t - x) -
      (n * x + Vcl * (lamB * t) / (2 * (x ^ 2 + (lamB * t) ^ 2))) =
      Vcl * (t - x) * (4 * (x ^ 2 + (lamB * t) ^ 2) - lamB * t * (t + x)) /
        (32 * t ^ 2 * (x ^ 2 + (lamB * t) ^ 2)) := by
    rw [hn']; field_simp; linear_combination 8 * lamB * t ^ 3 * hl2
  have : 0 ≤ Vcl * (t - x) * (4 * (x ^ 2 + (lamB * t) ^ 2) - lamB * t * (t + x)) /
      (32 * t ^ 2 * (x ^ 2 + (lamB * t) ^ 2)) :=
    div_nonneg (mul_nonneg (mul_nonneg hV.le (by linarith)) (by linarith)) (by positivity)
  linarith

lemma n60d_continuous_g_vert (A : ℂ) (n : ℝ) (j : ℕ) {b : ℝ} (hb : 0 < b) :
    Continuous fun y : ℝ ↦ n60d_g A n j (b + y * I) := by
  simp_rw [n60d_g_eq]
  refine Continuous.mul ?_ (continuous_hankelInt_vert n _ hb)
  refine Complex.continuous_exp.comp (continuous_const.div (by fun_prop) fun y h ↦ ?_)
  have := congrArg Complex.re h; simp at this; linarith

lemma n60d_inv_sqrt_le {t x δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hx : 1 / t ≤ 2 * x) :
    1 / √t ≤ (1 + 2 / δ) * Real.exp (δ * x) := by
  have hx0 : 0 ≤ x := by have : 0 < 1 / t := by positivity
                         linarith
  have h1 : 1 / √t = √(1 / t) := by rw [Real.sqrt_div' 1 ht.le, Real.sqrt_one]
  have h2 : √(1 / t) ≤ 1 + 2 * x := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩; nlinarith
  have h3 : δ * x + 1 ≤ Real.exp (δ * x) := Real.add_one_le_exp _
  have h4 : 1 ≤ Real.exp (δ * x) := Real.one_le_exp (by positivity)
  have h5 : 2 * x ≤ 2 / δ * Real.exp (δ * x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; nlinarith
  rw [h1]; nlinarith

set_option maxHeartbeats 1600000 in
/-- **Lemma P199 (b)**: `(1/2πi)∫_{Γ⁺} e^{A₁/τ+nτ}τ^{j−1/2}dτ = 𝔅^{½}_j(A₁, n) +
O(e^{0.7422√(Vn)})`,
`Γ⁺` the segment from `t_n` to `t_n(1 + iλ)`, written with `τ = t_n(1 + iσ)`, `dτ = it_n dσ`. -/
theorem n60d_p199_b (j : ℕ) : ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
    ‖((tn Vcl n / (2 * π) : ℝ) : ℂ) *
        (∫ σ in (0 : ℝ)..lamB, n60d_g AV n j ((tn Vcl n : ℂ) * (1 + σ * I))) -
      n60d_B AV n j‖ ≤ C * Real.exp (0.7422 * √(Vcl * n)) := by
  set δ : ℝ := 0.00013
  set K : ℝ := 2 * j.factorial * Real.exp 2 + 1
  refine ⟨K / (2 * π) * (1 + 2 / δ), 100, fun n hn ↦ ?_⟩
  have hV1 := Vcl_ge
  have hV2 := Vcl_le
  have hV : (0 : ℝ) < Vcl := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  set t := tn Vcl n with htdef
  have ht : 0 < t := tn_pos hV hn0
  have htn : (n : ℝ) * t ^ 2 = Vcl / 4 := tn_sq hV hn0
  have ht16 : t ≤ 1 / 16 := by
    rw [htdef, tn, Real.sqrt_le_left (by norm_num), div_le_iff₀ (by positivity)]; nlinarith
  have hl0 : 0 < lamB := Real.sqrt_pos.2 (by norm_num)
  have hl4 : lamB ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hl1 : 1 ≤ lamB := Real.le_sqrt_of_sq_le (by norm_num)
  have hlt : lamB * t ≤ 1 := by nlinarith
  set x := √(Vcl * (n : ℝ))
  have hxt : x = Vcl / (2 * t) := sqrt_Vn hV hn0
  set Et : ℝ := n * t + Vcl * lamB / (32 * t)
  have hEt : Et ≤ 0.74207 * x := by
    have hl : lamB ≤ 3.873 := by
      rw [show lamB = √15 from rfl]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num), Real.sqrt_nonneg 15]
    have hnt : (n : ℝ) * t = Vcl / (4 * t) := by field_simp; linarith
    have e : Et = Vcl / (2 * t) * (1 / 2 + lamB / 16) := by
      simp only [Et]; rw [hnt]; field_simp; ring
    rw [e, hxt, mul_comm (0.74207 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hntE : (n : ℝ) * t ≤ Et := by
    simp only [Et]; have : 0 ≤ Vcl * lamB / (32 * t) := by positivity
    linarith
  -- part (a)
  have ha := n60d_p199_a AV (n := n) hn0 ht ht (mul_pos hl0 ht) j
  set g : ℂ → ℂ := n60d_g AV n j
  have hcv := n60d_continuous_g_vert AV n j ht
  have hvi : ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ ↦ g (t + y * I) * I) volume a b :=
    fun a b ↦ (hcv.mul continuous_const).intervalIntegrable a b
  set lo := ∫ x in Iic t, g (x - t * I)
  set up := ∫ x in Iic t, g (x + (lamB * t : ℝ) * I)
  set vm := ∫ y in (-t)..0, g (t + y * I) * I
  set S := ∫ σ in (0 : ℝ)..lamB, g ((t : ℂ) * (1 + σ * I))
  have hsub : ∫ y in (0 : ℝ)..(lamB * t), g (t + y * I) * I = t * I * S := by
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := lamB)
      (fun y : ℝ ↦ g (t + y * I) * I) ht.ne'
    rw [mul_zero, mul_comm t lamB] at h
    have e : ∀ σ : ℝ, g (t + ((t * σ : ℝ) : ℂ) * I) * I = g ((t : ℂ) * (1 + σ * I)) * I :=
      fun σ ↦ by congr 2; push_cast; ring
    simp only [e, intervalIntegral.integral_mul_const] at h
    rw [Complex.real_smul] at h
    push_cast at h
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [intervalIntegral.integral_mul_const]
    have h2 : (∫ y in (0 : ℝ)..(lamB * t), g (t + y * I)) * I = t * (S * I) := by
      simp only [S]; rw [h, ← mul_assoc, mul_inv_cancel₀ ht', one_mul]
    rw [h2]; ring
  have hH : n60d_H AV n j t t (lamB * t) = lo + (vm + t * I * S) - up := by
    rw [n60d_H, ← intervalIntegral.integral_add_adjacent_intervals (hvi _ 0) (hvi 0 _), hsub]
  have hdiff : ((t / (2 * π) : ℝ) : ℂ) * S - n60d_B AV n j = -((2 * π * I)⁻¹ * (lo + vm - up)) := by
    rw [← ha, hH]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp; ring
  have hsq : 0 < √t := Real.sqrt_pos.2 ht
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  have hn4 : (4 : ℝ) ≤ n := by linarith
  -- the lower ray
  have hlo : ‖lo‖ ≤ j.factorial * Real.exp 2 * Real.exp (n * t) / √t := by
    have hb : ∀ y ≤ t, ‖g (y - t * I)‖ ≤
        j.factorial * Real.exp 2 * Real.exp (n * t) * Real.exp (-t) / √t * Real.exp y := by
      intro y hy
      have hτ : (y : ℂ) - t * I = y + ((-t : ℝ) : ℂ) * I := by push_cast; ring
      have hne : (y : ℂ) - t * I ≠ 0 := fun h ↦ by
        have := congrArg Complex.im h; simp at this; linarith
      rw [n60d_norm_g _ _ _ hne]
      have h1 : t ≤ ‖(y : ℂ) - t * I‖ := by
        have := Complex.abs_im_le_norm ((y : ℂ) - t * I); simp at this
        rwa [abs_of_pos ht] at this
      have h2 : ‖(y : ℂ) - t * I‖ ≤ |y| + 1 := by
        refine (norm_sub_le _ _).trans ?_; simp [abs_of_pos ht]; linarith
      have h3 := n60d_rpow_le j ht h1 h2
      have h4 := n60d_pow_le_exp j (by positivity : 0 ≤ |y| + 1)
      have hre : (AV / ((y : ℂ) - t * I)).re + n * ((y : ℂ) - t * I).re ≤ n * y := by
        rw [hτ, n60d_re_AV_div]; simp only [add_re, ofReal_re, mul_re, I_re, mul_zero,
          ofReal_im, I_im, mul_one, sub_self, add_zero]
        have : Vcl * -t / (2 * (y ^ 2 + (-t) ^ 2)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
        linarith
      have hexp : n * y + (|y| + 1) ≤ n * t + -t + y + 2 := by
        rcases le_total y 0 with h | h
        · rw [abs_of_nonpos h]; nlinarith
        · rw [abs_of_nonneg h]; nlinarith
      calc Real.exp ((AV / ((y : ℂ) - t * I)).re + n * ((y : ℂ) - t * I).re) *
            ‖(y : ℂ) - t * I‖ ^ ((j : ℝ) - 1 / 2)
          ≤ Real.exp (n * y) * (j.factorial * Real.exp (|y| + 1) / √t) := by
            gcongr; exact h3.trans (by gcongr)
        _ = j.factorial * Real.exp (n * y + (|y| + 1)) / √t := by
            simp only [Real.exp_add]; ring
        _ ≤ j.factorial * Real.exp (n * t + -t + y + 2) / √t := by gcongr
        _ = _ := by simp only [Real.exp_add]; ring
    refine (n60d_ray_le hb).trans (le_of_eq ?_)
    rw [show j.factorial * Real.exp 2 * Real.exp (n * t) * Real.exp (-t) / √t * Real.exp t =
      j.factorial * Real.exp 2 * Real.exp (n * t) / √t * (Real.exp (-t) * Real.exp t) by ring,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  -- the upper ray
  have hup : ‖up‖ ≤ j.factorial * Real.exp 2 * Real.exp Et / √t := by
    have hb : ∀ y ≤ t, ‖g (y + (lamB * t : ℝ) * I)‖ ≤
        j.factorial * Real.exp 2 * Real.exp Et * Real.exp (-t) / √t * Real.exp y := by
      intro y hy
      have hne : (y : ℂ) + (lamB * t : ℝ) * I ≠ 0 := fun h ↦ by
        have h' := congrArg Complex.im h
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add,
          zero_im] at h'
        nlinarith [mul_pos hl0 ht]
      rw [n60d_norm_g _ _ _ hne]
      have h1 : t ≤ ‖(y : ℂ) + (lamB * t : ℝ) * I‖ := by
        have := Complex.abs_im_le_norm ((y : ℂ) + (lamB * t : ℝ) * I)
        have him : ((y : ℂ) + (lamB * t : ℝ) * I).im = lamB * t := by simp
        rw [him, abs_of_pos (by positivity : 0 < lamB * t)] at this; nlinarith
      have h2 : ‖(y : ℂ) + (lamB * t : ℝ) * I‖ ≤ |y| + 1 := by
        refine (norm_add_le _ _).trans ?_
        simp only [Complex.norm_real, norm_mul, norm_I, mul_one, Real.norm_eq_abs]
        rw [abs_of_pos hl0, abs_of_pos ht]; linarith
      have h3 := n60d_rpow_le j ht h1 h2
      have h4 := n60d_pow_le_exp j (by positivity : 0 ≤ |y| + 1)
      have hre : (AV / ((y : ℂ) + (lamB * t : ℝ) * I)).re +
          n * ((y : ℂ) + (lamB * t : ℝ) * I).re ≤ Et - n / 2 * (t - y) := by
        rw [n60d_re_AV_div]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]
        have := n60d_upper_expo ht htn hy
        simp only [Et]; linarith
      have hexp : Et - n / 2 * (t - y) + (|y| + 1) ≤ Et + -t + y + 2 := by
        rcases le_total y 0 with h | h
        · rw [abs_of_nonpos h]; nlinarith
        · rw [abs_of_nonneg h]; nlinarith
      calc Real.exp ((AV / ((y : ℂ) + (lamB * t : ℝ) * I)).re +
              n * ((y : ℂ) + (lamB * t : ℝ) * I).re) *
            ‖(y : ℂ) + (lamB * t : ℝ) * I‖ ^ ((j : ℝ) - 1 / 2)
          ≤ Real.exp (Et - n / 2 * (t - y)) * (j.factorial * Real.exp (|y| + 1) / √t) := by
            gcongr; exact h3.trans (by gcongr)
        _ = j.factorial * Real.exp (Et - n / 2 * (t - y) + (|y| + 1)) / √t := by
            simp only [Real.exp_add]; ring
        _ ≤ j.factorial * Real.exp (Et + -t + y + 2) / √t := by gcongr
        _ = _ := by simp only [Real.exp_add]; ring
    refine (n60d_ray_le hb).trans (le_of_eq ?_)
    rw [show j.factorial * Real.exp 2 * Real.exp Et * Real.exp (-t) / √t * Real.exp t =
      j.factorial * Real.exp 2 * Real.exp Et / √t * (Real.exp (-t) * Real.exp t) by ring,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  -- the segment from `t − it` to `t`
  have hvm : ‖vm‖ ≤ Real.exp (n * t) / √t := by
    have hb : ∀ y ∈ Ι (-t) 0, ‖g (t + y * I) * I‖ ≤ Real.exp (n * t) / √t := by
      intro y hy
      rw [uIoc_of_le (by linarith)] at hy
      have hne : (t : ℂ) + y * I ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      rw [norm_mul, norm_I, mul_one, n60d_norm_g _ _ _ hne]
      have h1 : t ≤ ‖(t : ℂ) + y * I‖ := by
        have := Complex.re_le_norm ((t : ℂ) + y * I); simpa using this
      have h2 : ‖(t : ℂ) + y * I‖ ≤ 1 := by
        refine (norm_add_le _ _).trans ?_; simp [abs_of_pos ht]
        rw [abs_of_nonpos hy.2]; linarith [hy.1]
      have h3 := n60d_rpow_le j ht h1 h2
      have hre : (AV / ((t : ℂ) + y * I)).re + n * ((t : ℂ) + y * I).re ≤ n * t := by
        rw [n60d_re_AV_div]; simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
          I_im, mul_one, sub_self, add_zero]
        have : Vcl * y / (2 * (t ^ 2 + y ^ 2)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by nlinarith [hy.2]) (by positivity)
        linarith
      calc Real.exp ((AV / ((t : ℂ) + y * I)).re + n * ((t : ℂ) + y * I).re) *
            ‖(t : ℂ) + y * I‖ ^ ((j : ℝ) - 1 / 2) ≤ Real.exp (n * t) * (1 ^ j / √t) := by
            gcongr
        _ = _ := by rw [one_pow]; ring
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
    rw [show (0 : ℝ) - -t = t by ring, abs_of_pos ht]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  -- assembling
  have hinv := n60d_inv_sqrt_le (x := x) ht (by norm_num : (0 : ℝ) < δ) (by
    rw [hxt, show 2 * (Vcl / (2 * t)) = Vcl / t by field_simp]
    exact div_le_div_of_nonneg_right hV1 ht.le)
  rw [hdiff, norm_neg, norm_mul, norm_inv]
  have h2π : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  rw [h2π]
  have hsum : ‖lo + vm - up‖ ≤ K * Real.exp Et / √t := by
    have hn1 : ‖lo + vm - up‖ ≤ ‖lo‖ + ‖vm‖ + ‖up‖ := by
      have := norm_sub_le (lo + vm) up; have := norm_add_le lo vm; linarith
    refine hn1.trans ?_
    have h1 : Real.exp (n * t) ≤ Real.exp Et := Real.exp_le_exp.2 hntE
    have h2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have e : K * Real.exp Et / √t = j.factorial * Real.exp 2 * Real.exp Et / √t +
        Real.exp Et / √t + j.factorial * Real.exp 2 * Real.exp Et / √t := by
      simp only [K]; ring
    rw [e]
    have : j.factorial * Real.exp 2 * Real.exp (n * t) / √t ≤
        j.factorial * Real.exp 2 * Real.exp Et / √t := by gcongr
    have : Real.exp (n * t) / √t ≤ Real.exp Et / √t := by gcongr
    linarith
  have hK0 : 0 ≤ K := by positivity
  calc (2 * π)⁻¹ * ‖lo + vm - up‖ ≤ (2 * π)⁻¹ * (K * Real.exp Et / √t) := by gcongr
    _ = K / (2 * π) * Real.exp Et * (1 / √t) := by ring
    _ ≤ K / (2 * π) * Real.exp (0.74207 * x) * ((1 + 2 / δ) * Real.exp (δ * x)) := by
        gcongr
    _ = K / (2 * π) * (1 + 2 / δ) * Real.exp (0.7422 * x) := by
        rw [mul_assoc, mul_left_comm (Real.exp _), ← Real.exp_add]
        simp only [δ]; ring_nf

/-- **Lemma P199** of v192: (a) `(1/2πi)∫_H e^{A/τ+nτ}τ^{j−1/2}dτ = 𝔅^{½}_j(A, n)` for every
complex `A`, `n > 0`, `j ≥ 0`; (b) `(1/2πi)∫_{Γ⁺} e^{A₁/τ+nτ}τ^{j−1/2}dτ = 𝔅^{½}_j(A₁, n) +
O(e^{0.7422√(Vn)})`, `Γ⁺` the segment from `t_n` to `t_n(1 + iλ)`; (c) `𝔅^{½}_0(A, n) =
cosh(2√(An))/√(πn)`.

Scope: `H` is the contour of three pieces, the ray from `−∞ − ia` to `b − ia`, the segment to
`b + ic` and the ray back to `−∞ + ic` (`a, b, c > 0`), not every admissible contour; in (b) the
segment is parametrised by `τ = t_n(1 + iσ)`, `0 ≤ σ ≤ λ`, and `n ∈ ℕ`; the identity of (c) with
`I_{j+1/2}` and `K_{j+1/2}` (and `𝔅` as a Bessel function) is not formalised.
[formalises: v192 Lemma P199 (a for three-piece contours, b, c for j = 0)] -/
theorem n60_lemmaP199 :
    (∀ (A : ℂ) {n a b c : ℝ}, 0 < n → 0 < a → 0 < b → 0 < c → ∀ j : ℕ,
      (2 * π * I)⁻¹ * n60d_H A n j a b c = n60d_B A n j) ∧
    (∀ j : ℕ, ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖((tn Vcl n / (2 * π) : ℝ) : ℂ) *
          (∫ σ in (0 : ℝ)..lamB, n60d_g AV n j ((tn Vcl n : ℂ) * (1 + σ * I))) -
        n60d_B AV n j‖ ≤ C * Real.exp (0.7422 * √(Vcl * n))) ∧
    (∀ (A : ℂ) {n : ℝ}, 0 < n →
      n60d_B A n 0 = Complex.cosh (2 * (A * n) ^ (1 / 2 : ℂ)) / ((√(π * n) : ℝ) : ℂ)) :=
  ⟨fun A _ _ _ _ hn ha hb hc j ↦ n60d_p199_a A hn ha hb hc j, n60d_p199_b,
    fun A _ hn ↦ n60d_p199_c0 A hn⟩

end MockTheta.N60
