module

public import QSeries.Analytic.LaplaceMethod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# All-orders Laplace's method: the coefficients and the Gaussian integrals

Notation (fixed `N ≥ 1`): the amplitude `P(s, t) = Σ_{m<N} Σ_{l<2N} B_{m,l} s^l t^m`
(`lao_amp`), the cubic and higher part of the exponent `g(s) = Σ_{j=3}^{2N+1} A_j s^j`
(`lao_cub`, written `Σ_{j<2N−1} A_{j+3} s^{j+3}`) and
`Q(s, t) = P(s, t)·Σ_{p<2N} (g(s)/t)^p/p!` (`lao_Q`).

Expanding `(g/t)^p` over `f : Fin p → Fin (2N − 1)` (`j_i = f_i + 3`), `Q` is a sum of monomials
`B_{m,l}/p!·∏ A_{j_i}·s^q·t^{m−p}` with `q = l + Σ j_i` (`lao_jsum f = Σ j_i`). Against the Gaussian
`e^{A₂s²/(2t)}` (with `Re(−A₂/t) > 0`) the monomial integrates to `0` for odd `q` and to
`(2πt/(−A₂))^{1/2}·B_{m,l}/p!·∏ A_{j_i}·(q − 1)!!·(−1/A₂)^{q/2}·t^{m + q/2 − p}` for even `q`
(`lao_term`, `lao_kidx`); note `q/2 ≥ p`.

* `lao_coeff N A₂ A B k`: the coefficient `c_k`, the sum of the `lao_term` over the indices with
  even `q` and `m + q/2 − p = k`. It is the formal Gaussian expectation
  `c_k = [t^k] E_{u∼N(0,1)}[P(αu√t, t)·exp(Σ_j A_j α^j t^{j/2−1} u^j)]`, `α² = −1/A₂`, truncated.
* `lao_integral_gauss`: `∫ e^{A₂s²/(2t)}Q(s, t) ds = (2πt/(−A₂))^{1/2}·Σ_{(m,l,p,f), q even}
  lao_term·t^{lao_kidx}`.
* `lao_trunc`: this sum differs from `Σ_{k<N} c_k t^k` by at most `lao_Kt N c C·|t|^N` if
  `|t| ≤ 1`, `|A₂| ≥ c`, `|A_j|, |B_{m,l}| ≤ C`.
* `lao_coeff_zero`: `c_0 = B_{0,0}`; `lao_coeff_one` (`N ≥ 2`): with `α² = −1/A₂`,
  `c_1 = B_{1,0} + B_{0,2}α² + 3B_{0,1}A₃α⁴ + 3B_{0,0}A₄α⁴ + (15/2)B_{0,0}A₃²α⁶`.

The Gaussian moments `∫ s^{2m}e^{−bs²} = (2m − 1)!!/(2b)^m·(π/b)^{1/2}` (`Re b > 0`) are proved by
integration by parts (as in `MockTheta.V190`).
-/

@[expose] public section

open Complex Set Filter MeasureTheory
open scoped Real

noncomputable section

namespace QSeries.Analytic

/-! ### Gaussian moments -/

lemma lao_pow_le_exp {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (n : ℕ) :
    x ^ n ≤ n.factorial * (1 / c) ^ n * Real.exp (c * x) := by
  have h := Real.pow_div_factorial_le_exp (c * x) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hf, mul_pow] at h
  have e : x ^ n = (1 / c) ^ n * (c ^ n * x ^ n) := by
    rw [← mul_assoc, ← mul_pow, one_div_mul_cancel hc.ne', one_pow, one_mul]
  rw [e]
  have : 0 ≤ (1 / c) ^ n := by positivity
  nlinarith

lemma lao_pow_abs_le_gauss {B : ℝ} (hB : 0 < B) (n : ℕ) (v : ℝ) :
    |v| ^ n * Real.exp (-B * v ^ 2) ≤
      (1 + n.factorial * (2 / B) ^ n) * Real.exp (-(B / 2) * v ^ 2) := by
  have h1 : |v| ^ n ≤ 1 + (v ^ 2) ^ n := by
    rcases le_or_gt |v| 1 with h | h
    · have : |v| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg v) h
      have : 0 ≤ (v ^ 2) ^ n := by positivity
      linarith
    · have : |v| ^ n ≤ (v ^ 2) ^ n := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg v) (by nlinarith) n
      linarith
  have h2 := lao_pow_le_exp (c := B / 2) (by positivity) (sq_nonneg v) n
  rw [show 1 / (B / 2) = 2 / B by field_simp] at h2
  have e1 : Real.exp (-B * v ^ 2) ≤ Real.exp (-(B / 2) * v ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg v])
  have e2 : Real.exp (B / 2 * v ^ 2) * Real.exp (-B * v ^ 2) = Real.exp (-(B / 2) * v ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  calc |v| ^ n * Real.exp (-B * v ^ 2) ≤ (1 + (v ^ 2) ^ n) * Real.exp (-B * v ^ 2) := by gcongr
    _ ≤ (1 + n.factorial * (2 / B) ^ n * Real.exp (B / 2 * v ^ 2)) * Real.exp (-B * v ^ 2) := by
        gcongr
    _ = Real.exp (-B * v ^ 2) + n.factorial * (2 / B) ^ n *
          (Real.exp (B / 2 * v ^ 2) * Real.exp (-B * v ^ 2)) := by ring
    _ ≤ _ := by rw [e2]; nlinarith [Real.exp_pos (-(B / 2) * v ^ 2)]

lemma lao_norm_pow_cexp (b : ℂ) (n : ℕ) (v : ℝ) :
    ‖(v : ℂ) ^ n * cexp (-b * v ^ 2)‖ = |v| ^ n * Real.exp (-b.re * v ^ 2) := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  congr 2
  rw [show (v : ℂ) ^ 2 = ((v ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_mul_ofReal,
    Complex.neg_re]

lemma lao_integrable_pow_cexp {b : ℂ} (hb : 0 < b.re) (n : ℕ) :
    Integrable fun v : ℝ ↦ (v : ℂ) ^ n * cexp (-b * v ^ 2) := by
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < b.re / 2)).const_mul
    (1 + n.factorial * (2 / b.re) ^ n)).mono' (by fun_prop) (ae_of_all _ fun v ↦ ?_)
  rw [lao_norm_pow_cexp]; exact lao_pow_abs_le_gauss hb n v

lemma lao_moment_rec {b : ℂ} (hb : 0 < b.re) (n : ℕ) :
    ∫ v : ℝ, (v : ℂ) ^ (n + 2) * cexp (-b * v ^ 2) =
      (n + 1) / (2 * b) * ∫ v : ℝ, (v : ℂ) ^ n * cexp (-b * v ^ 2) := by
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
  have hu : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (n + 1)) ((n + 1) * (x : ℂ) ^ n) x :=
    fun x ↦ by simpa using (hasDerivAt_pow (n + 1) (x : ℂ)).comp_ofReal
  have hv : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ cexp (-b * (x : ℂ) ^ 2))
      (-2 * b * x * cexp (-b * (x : ℂ) ^ 2)) x := fun x ↦ by
    have := (((hasDerivAt_pow 2 (x : ℂ)).const_mul (-b)).cexp).comp_ofReal
    convert this using 1; push_cast; ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ ↦ hu x) (fun x _ ↦ hv x)
    (by
      refine ((lao_integrable_pow_cexp hb (n + 2)).const_mul (-2 * b)).congr
        (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.mul_apply]; ring)
    (by
      refine ((lao_integrable_pow_cexp hb n).const_mul ((n : ℂ) + 1)).congr
        (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.mul_apply]; ring)
    (lao_integrable_pow_cexp hb (n + 1))
  have e1 : ∫ x : ℝ, (x : ℂ) ^ (n + 1) * (-2 * b * x * cexp (-b * (x : ℂ) ^ 2)) =
      -2 * b * ∫ v : ℝ, (v : ℂ) ^ (n + 2) * cexp (-b * v ^ 2) := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  have e2 : ∫ x : ℝ, ((n : ℂ) + 1) * (x : ℂ) ^ n * cexp (-b * (x : ℂ) ^ 2) =
      ((n : ℂ) + 1) * ∫ v : ℝ, (v : ℂ) ^ n * cexp (-b * v ^ 2) := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [e1, e2] at h
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero two_ne_zero hb0)]
  linear_combination -h

lemma lao_moment_odd {b : ℂ} (n : ℕ) :
    ∫ v : ℝ, (v : ℂ) ^ (2 * n + 1) * cexp (-b * v ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun v : ℝ ↦ (v : ℂ) ^ (2 * n + 1) * cexp (-b * v ^ 2)) volume
  have e : ∀ v : ℝ, ((-v : ℝ) : ℂ) ^ (2 * n + 1) * cexp (-b * ((-v : ℝ) : ℂ) ^ 2) =
      -((v : ℂ) ^ (2 * n + 1) * cexp (-b * v ^ 2)) := fun v ↦ by
    push_cast; rw [neg_pow, pow_succ (-1 : ℂ), pow_mul]; ring_nf
  simp only [e, integral_neg] at h
  linear_combination (-1 / 2 : ℂ) * h

lemma lao_df_succ (m : ℕ) :
    (2 * (m + 1) - 1).doubleFactorial = (2 * m + 1) * (2 * m - 1).doubleFactorial := by
  rcases m with _ | m
  · simp
  · rw [show 2 * (m + 1 + 1) - 1 = (2 * m + 1) + 2 by omega, Nat.doubleFactorial_add_two,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    ring

lemma lao_moment_even {b : ℂ} (hb : 0 < b.re) (m : ℕ) :
    ∫ v : ℝ, (v : ℂ) ^ (2 * m) * cexp (-b * v ^ 2) =
      ((2 * m - 1).doubleFactorial : ℂ) / (2 * b) ^ m * (π / b) ^ (1 / 2 : ℂ) := by
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
  induction m with
  | zero => simpa using integral_gaussian_complex hb
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, lao_moment_rec hb, ih,
      ← show 2 * (m + 1) = 2 * m + 2 by ring, lao_df_succ]
    push_cast
    field_simp
    ring

/-! ### The coefficients -/

/-- `Σᵢ (fᵢ + 3)`: the total `s`-degree of `∏ᵢ A_{fᵢ+3}s^{fᵢ+3}`. -/
def lao_jsum {p n : ℕ} (f : Fin p → Fin n) : ℕ := ∑ i, ((f i : ℕ) + 3)

/-- The Gaussian expectation of the monomial `B_{m,l}/p!·∏ A_{fᵢ+3}·s^q·t^{m−p}`
(`q = l + Σ(fᵢ + 3)` even), divided by `t^{m+q/2−p}`:
`B_{m,l}/p!·∏ A_{fᵢ+3}·(q − 1)!!·(−1/A₂)^{q/2}`. -/
def lao_term (A2 : ℂ) (A : ℕ → ℂ) (B : ℕ → ℕ → ℂ) (m l p : ℕ) {n : ℕ} (f : Fin p → Fin n) :
    ℂ :=
  B m l / (p.factorial : ℂ) * (∏ i, A ((f i : ℕ) + 3)) *
    ((l + lao_jsum f - 1).doubleFactorial : ℂ) * (-1 / A2) ^ ((l + lao_jsum f) / 2)

/-- The power of `t` of a monomial: `m + q/2 − p`. -/
def lao_kidx (m l p : ℕ) {n : ℕ} (f : Fin p → Fin n) : ℕ := m + (l + lao_jsum f) / 2 - p

/-- **The coefficient `c_k`** of the all-orders Laplace expansion: the sum of `lao_term` over
`m < N`, `l < 2N`, `p < 2N`, `f : Fin p → Fin (2N − 1)` with `q = l + Σ(fᵢ + 3)` even and
`m + q/2 − p = k`. Here `A j` (`3 ≤ j ≤ 2N + 1`) are the Taylor coefficients of the exponent,
`A₂/2·s²` its quadratic part and `B m l` those of the amplitude `Σ_m a_m(s)t^m`. -/
def lao_coeff (N : ℕ) (A2 : ℂ) (A : ℕ → ℂ) (B : ℕ → ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ m ∈ Finset.range N, ∑ l ∈ Finset.range (2 * N), ∑ p ∈ Finset.range (2 * N),
    ∑ f : Fin p → Fin (2 * N - 1),
      if Even (l + lao_jsum f) ∧ lao_kidx m l p f = k then lao_term A2 A B m l p f else 0

/-- The truncated amplitude `Σ_{m<N} Σ_{l<2N} B_{m,l} s^l t^m`. -/
def lao_amp (N : ℕ) (B : ℕ → ℕ → ℂ) (t s : ℂ) : ℂ :=
  ∑ m ∈ Finset.range N, ∑ l ∈ Finset.range (2 * N), B m l * s ^ l * t ^ m

/-- The cubic-and-higher Taylor polynomial `Σ_{j=3}^{2N+1} A_j s^j` of the exponent. -/
def lao_cub (N : ℕ) (A : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (2 * N - 1), A (j + 3) * s ^ (j + 3)

/-- `Q(s, t) = P(s, t)·Σ_{p<2N} (g(s)/t)^p/p!`. -/
def lao_Q (N : ℕ) (A : ℕ → ℂ) (B : ℕ → ℕ → ℂ) (t s : ℂ) : ℂ :=
  lao_amp N B t s * ∑ p ∈ Finset.range (2 * N), (lao_cub N A s / t) ^ p / (p.factorial : ℂ)

lemma lao_jsum_eq {p n : ℕ} (f : Fin p → Fin n) :
    lao_jsum f = (∑ i, (f i : ℕ)) + 3 * p := by
  simp [lao_jsum, Finset.sum_add_distrib, mul_comm]

lemma lao_jsum_zero {n : ℕ} (f : Fin 0 → Fin n) : lao_jsum f = 0 := by
  simp [lao_jsum]

lemma lao_p_le {l p n : ℕ} (f : Fin p → Fin n) : p ≤ (l + lao_jsum f) / 2 := by
  rw [lao_jsum_eq, Nat.le_div_iff_mul_le two_pos]; omega

lemma lao_cub_pow (N : ℕ) (A : ℕ → ℂ) (t s : ℂ) (p : ℕ) :
    (lao_cub N A s / t) ^ p = ∑ f : Fin p → Fin (2 * N - 1),
      (∏ i, A ((f i : ℕ) + 3)) * s ^ lao_jsum f * t⁻¹ ^ p := by
  have e : lao_cub N A s / t =
      ∑ j : Fin (2 * N - 1), A ((j : ℕ) + 3) * s ^ ((j : ℕ) + 3) * t⁻¹ := by
    rw [lao_cub, Finset.sum_div, ← Fin.sum_univ_eq_sum_range
      (fun j ↦ A (j + 3) * s ^ (j + 3) / t)]
    simp [div_eq_mul_inv]
  rw [e, Finset.sum_pow', Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, lao_jsum]

/-- `Q` as a sum of monomials. -/
lemma lao_Q_eq (N : ℕ) (A : ℕ → ℂ) (B : ℕ → ℕ → ℂ) (t s : ℂ) :
    lao_Q N A B t s = ∑ m ∈ Finset.range N, ∑ l ∈ Finset.range (2 * N),
      ∑ p ∈ Finset.range (2 * N), ∑ f : Fin p → Fin (2 * N - 1),
        B m l / (p.factorial : ℂ) * (∏ i, A ((f i : ℕ) + 3)) * t ^ m * t⁻¹ ^ p *
          s ^ (l + lao_jsum f) := by
  rw [lao_Q, lao_amp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [lao_cub_pow, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [pow_add]; ring

/-! ### The Gaussian integral of `Q` -/

lemma lao_mono_integrable {b : ℂ} (hb : 0 < b.re) (a : ℂ) (q : ℕ) :
    Integrable fun s : ℝ ↦ cexp (-b * s ^ 2) * (a * (s : ℂ) ^ q) :=
  ((lao_integrable_pow_cexp hb q).const_mul a).congr (ae_of_all _ fun v ↦ by ring)

lemma lao_mono_integral {b : ℂ} (hb : 0 < b.re) (a : ℂ) (r : ℕ) :
    (∫ s : ℝ, cexp (-b * s ^ 2) * (a * (s : ℂ) ^ (2 * r))) =
      a * (((2 * r - 1).doubleFactorial : ℂ) / (2 * b) ^ r * (π / b) ^ (1 / 2 : ℂ)) ∧
    (∫ s : ℝ, cexp (-b * s ^ 2) * (a * (s : ℂ) ^ (2 * r + 1))) = 0 := by
  have h1 : ∀ q : ℕ, ∫ s : ℝ, cexp (-b * s ^ 2) * (a * (s : ℂ) ^ q) =
      a * ∫ s : ℝ, (s : ℂ) ^ q * cexp (-b * s ^ 2) := fun q ↦ by
    rw [← integral_const_mul]; congr 1; funext s; ring
  rw [h1, h1, lao_moment_even hb, lao_moment_odd, mul_zero]
  exact ⟨rfl, rfl⟩

/-- **The Gaussian integral of `Q`**: for `Re(−A₂/(2t)) > 0`,
`∫ e^{A₂s²/(2t)}Q(s, t) ds = (2πt/(−A₂))^{1/2}·Σ_{q even} lao_term·t^{lao_kidx}`. -/
theorem lao_integral_gauss (N : ℕ) {A2 t : ℂ} (ht : t ≠ 0) (hb : 0 < (-A2 / (2 * t)).re)
    (A : ℕ → ℂ) (B : ℕ → ℕ → ℂ) :
    Integrable (fun s : ℝ ↦ cexp (A2 / (2 * t) * s ^ 2) * lao_Q N A B t s) ∧
    ∫ s : ℝ, cexp (A2 / (2 * t) * s ^ 2) * lao_Q N A B t s =
      (2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * ∑ m ∈ Finset.range N, ∑ l ∈ Finset.range (2 * N),
        ∑ p ∈ Finset.range (2 * N), ∑ f : Fin p → Fin (2 * N - 1),
          if Even (l + lao_jsum f) then lao_term A2 A B m l p f * t ^ lao_kidx m l p f
          else 0 := by
  set b : ℂ := -A2 / (2 * t) with hbdef
  have hA2 : A2 ≠ 0 := by rintro rfl; simp [hbdef] at hb
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
  have hexp : ∀ s : ℝ, cexp (A2 / (2 * t) * s ^ 2) = cexp (-b * s ^ 2) := fun s ↦ by
    congr 1; rw [hbdef]; ring
  set a : ℕ → ℕ → (p : ℕ) → (Fin p → Fin (2 * N - 1)) → ℂ :=
    fun m l p f ↦ B m l / (p.factorial : ℂ) * (∏ i, A ((f i : ℕ) + 3)) * t ^ m * t⁻¹ ^ p
    with ha
  have hF : (fun s : ℝ ↦ cexp (A2 / (2 * t) * s ^ 2) * lao_Q N A B t s) = fun s : ℝ ↦
      ∑ m ∈ Finset.range N, ∑ l ∈ Finset.range (2 * N), ∑ p ∈ Finset.range (2 * N),
        ∑ f : Fin p → Fin (2 * N - 1),
          cexp (-b * s ^ 2) * (a m l p f * (s : ℂ) ^ (l + lao_jsum f)) := by
    funext s
    rw [hexp, lao_Q_eq]
    simp only [Finset.mul_sum, ha]
  have hI : ∀ m l p (f : Fin p → Fin (2 * N - 1)), Integrable fun s : ℝ ↦
      cexp (-b * s ^ 2) * (a m l p f * (s : ℂ) ^ (l + lao_jsum f)) := fun m l p f ↦
    lao_mono_integrable hb _ _
  refine ⟨?_, ?_⟩
  · rw [hF]
    exact integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun l _ ↦
      integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun f _ ↦ hI m l p f
  rw [hF, integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun l _ ↦
      integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun f _ ↦ hI m l p f,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun p _ ↦
      integrable_finsetSum _ fun f _ ↦ hI m l p f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun f _ ↦ hI m l p f,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_finsetSum _ fun f _ ↦ hI m l p f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hp := lao_p_le (l := l) f
  obtain ⟨r, hr | hr⟩ := Nat.even_or_odd' (l + lao_jsum f)
  · have hev : Even (l + lao_jsum f) := ⟨r, by omega⟩
    rw [ite_eq_left hev, hr, (lao_mono_integral hb _ r).1]
    have hr2 : (l + lao_jsum f) / 2 = r := by omega
    have hk : lao_kidx m l p f = m + r - p := by rw [lao_kidx, hr2]
    rw [hk, lao_term, hr2, ← hr]
    have hpr : p ≤ r := hr2 ▸ hp
    have htp : t ^ (m + r) = t ^ (m + r - p) * t ^ p := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have e1 : (2 * b) ^ r = ((-1 / A2) ^ r)⁻¹ * t⁻¹ ^ r := by
      rw [hbdef, ← inv_pow, ← mul_pow]; congr 1; field_simp
    have e2 : π / b = 2 * π * t / -A2 := by rw [hbdef]; field_simp
    have htp2 : t ^ (m + r - p) = t ^ m * t ^ r * t⁻¹ ^ p := by
      rw [← pow_add, htp, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]
    rw [e1, e2, ha, htp2]
    simp only
    field_simp
    rw [div_pow, one_pow]
    field_simp
  · have hodd : ¬ Even (l + lao_jsum f) := by rw [Nat.not_even_iff_odd]; exact ⟨r, hr⟩
    rw [ite_eq_right hodd, hr, (lao_mono_integral hb _ r).2, mul_zero]

/-! ### Truncation -/

/-- The constant of `lao_trunc`. -/
def lao_Kt (N : ℕ) (c C : ℝ) : ℝ :=
  ∑ _m ∈ Finset.range N, ∑ l ∈ Finset.range (2 * N), ∑ p ∈ Finset.range (2 * N),
    ∑ f : Fin p → Fin (2 * N - 1),
      C / p.factorial * C ^ p * (l + lao_jsum f - 1).doubleFactorial *
        (1 / c) ^ ((l + lao_jsum f) / 2)

lemma lao_term_norm {N : ℕ} {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) {A2 : ℂ} (hA2 : c ≤ ‖A2‖)
    {A : ℕ → ℂ} {B : ℕ → ℕ → ℂ} (hA : ∀ j < 2 * N - 1, ‖A (j + 3)‖ ≤ C)
    (hB : ∀ m < N, ∀ l < 2 * N, ‖B m l‖ ≤ C) {m l p : ℕ} (hm : m < N) (hl : l < 2 * N)
    (f : Fin p → Fin (2 * N - 1)) :
    ‖lao_term A2 A B m l p f‖ ≤ C / p.factorial * C ^ p * (l + lao_jsum f - 1).doubleFactorial *
        (1 / c) ^ ((l + lao_jsum f) / 2) := by
  have hA2p : 0 < ‖A2‖ := lt_of_lt_of_le hc hA2
  rw [lao_term, norm_mul, norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_natCast,
    Complex.norm_natCast, norm_div, norm_neg, norm_one]
  have h1 : ‖B m l‖ / (p.factorial : ℝ) ≤ C / p.factorial :=
    div_le_div_of_nonneg_right (hB m hm l hl) (by positivity)
  have h2 : ‖∏ i, A ((f i : ℕ) + 3)‖ ≤ C ^ p := by
    rw [norm_prod]
    calc ∏ i, ‖A ((f i : ℕ) + 3)‖ ≤ ∏ _i : Fin p, C := by
          gcongr with i; exact hA _ (f i).2
      _ = C ^ p := by simp
  have h3 : (1 / ‖A2‖) ^ ((l + lao_jsum f) / 2) ≤ (1 / c) ^ ((l + lao_jsum f) / 2) := by
    gcongr
  gcongr

/-- **Truncation**: the full Gaussian sum differs from `Σ_{k<N} c_k t^k` by `O(|t|^N)`. -/
theorem lao_trunc {N : ℕ} {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) {A2 t : ℂ} (hA2 : c ≤ ‖A2‖)
    (ht1 : ‖t‖ ≤ 1) {A : ℕ → ℂ} {B : ℕ → ℕ → ℂ} (hA : ∀ j < 2 * N - 1, ‖A (j + 3)‖ ≤ C)
    (hB : ∀ m < N, ∀ l < 2 * N, ‖B m l‖ ≤ C) :
    ‖(∑ m ∈ Finset.range N, ∑ l ∈ Finset.range (2 * N), ∑ p ∈ Finset.range (2 * N),
        ∑ f : Fin p → Fin (2 * N - 1),
          if Even (l + lao_jsum f) then lao_term A2 A B m l p f * t ^ lao_kidx m l p f else 0) -
      ∑ k ∈ Finset.range N, lao_coeff N A2 A B k * t ^ k‖ ≤ ‖t‖ ^ N * lao_Kt N c C := by
  -- swap the `k`-sum inside
  have hswap : ∑ k ∈ Finset.range N, lao_coeff N A2 A B k * t ^ k =
      ∑ m ∈ Finset.range N, ∑ l ∈ Finset.range (2 * N), ∑ p ∈ Finset.range (2 * N),
        ∑ f : Fin p → Fin (2 * N - 1), ∑ k ∈ Finset.range N,
          (if Even (l + lao_jsum f) ∧ lao_kidx m l p f = k then lao_term A2 A B m l p f
            else 0) * t ^ k := by
    simp only [lao_coeff, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hswap]
  simp only [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [lao_Kt, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ ↦ ?_
  have hm' := Finset.mem_range.1 hm
  have hl' := Finset.mem_range.1 hl
  have hT := lao_term_norm (N := N) hc hC hA2 hA hB hm' hl' f
  set a := lao_term A2 A B m l p f
  set k0 := lao_kidx m l p f
  have hsum : ∑ k ∈ Finset.range N, (if Even (l + lao_jsum f) ∧ k0 = k then a else 0) * t ^ k =
      if Even (l + lao_jsum f) ∧ k0 < N then a * t ^ k0 else 0 := by
    by_cases he : Even (l + lao_jsum f)
    · simp only [he, true_and, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp [Finset.mem_range]
    · simp [he]
  rw [hsum]
  by_cases he : Even (l + lao_jsum f)
  · by_cases hk : k0 < N
    · simp only [he, hk, and_self, ite_true, sub_self, norm_zero]
      positivity
    · simp only [he, hk, and_false, ite_true, ite_false, sub_zero, norm_mul, norm_pow]
      have : ‖t‖ ^ k0 ≤ ‖t‖ ^ N := pow_le_pow_of_le_one (norm_nonneg _) ht1 (by omega)
      rw [mul_comm]
      gcongr
  · simp only [he, false_and, ite_false, sub_zero, norm_zero]
    positivity

/-! ### `c₀` and `c₁` -/

lemma lao_cond_zero {m l p n : ℕ} (f : Fin p → Fin n) :
    (Even (l + lao_jsum f) ∧ lao_kidx m l p f = 0) ↔ (m = 0 ∧ l = 0 ∧ p = 0) := by
  have hj := lao_jsum_eq f
  have hp0 : p = 0 → ∑ i, (f i : ℕ) = 0 := by rintro rfl; simp
  rw [lao_kidx, Nat.even_iff]
  omega

/-- **`c₀ = B₀₀`**. -/
theorem lao_coeff_zero {N : ℕ} (hN : 1 ≤ N) (A2 : ℂ) (A : ℕ → ℂ) (B : ℕ → ℕ → ℂ) :
    lao_coeff N A2 A B 0 = B 0 0 := by
  rw [lao_coeff, Finset.sum_eq_single 0, Finset.sum_eq_single 0, Finset.sum_eq_single 0]
  · rw [Fintype.sum_unique]
    have h := (lao_cond_zero (m := 0) (l := 0) (default : Fin 0 → Fin (2 * N - 1))).2
      ⟨rfl, rfl, rfl⟩
    rw [ite_eq_left h, lao_term, lao_jsum_zero]
    simp
  · intro p _ hp; refine Finset.sum_eq_zero fun f _ ↦ ?_
    rw [ite_eq_right]; rw [lao_cond_zero]; omega
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · intro l _ hl; refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun f _ ↦ ?_
    rw [ite_eq_right]; rw [lao_cond_zero]; omega
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · intro m _ hm; refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun p _ ↦
      Finset.sum_eq_zero fun f _ ↦ ?_
    rw [ite_eq_right]; rw [lao_cond_zero]; omega
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

lemma lao_cond_one {m l p n : ℕ} (f : Fin p → Fin n) :
    (Even (l + lao_jsum f) ∧ lao_kidx m l p f = 1) ↔
      ((m = 1 ∧ l = 0 ∧ p = 0) ∨ (m = 0 ∧ l + ∑ i, (f i : ℕ) + p = 2)) := by
  have hj := lao_jsum_eq f
  have hp0 : p = 0 → ∑ i, (f i : ℕ) = 0 := by rintro rfl; simp
  rw [lao_kidx, Nat.even_iff]
  omega

/-- **`c₁`** (for `N ≥ 2`), with `α² = −1/A₂`:
`c₁ = B₁₀ + B₀₂α² + 3B₀₁A₃α⁴ + 3B₀₀A₄α⁴ + (15/2)B₀₀A₃²α⁶`. -/
theorem lao_coeff_one {N : ℕ} (hN : 2 ≤ N) (A2 : ℂ) (A : ℕ → ℂ) (B : ℕ → ℕ → ℂ) :
    lao_coeff N A2 A B 1 = B 1 0 + B 0 2 * (-1 / A2) + 3 * B 0 1 * A 3 * (-1 / A2) ^ 2 +
      3 * B 0 0 * A 4 * (-1 / A2) ^ 2 + 15 / 2 * B 0 0 * A 3 ^ 2 * (-1 / A2) ^ 3 := by
  set G : ℕ → ℕ → ℕ → ℂ := fun m l p ↦ ∑ f : Fin p → Fin (2 * N - 1),
    if Even (l + lao_jsum f) ∧ lao_kidx m l p f = 1 then lao_term A2 A B m l p f else 0
    with hG
  set box := Finset.range N ×ˢ (Finset.range (2 * N) ×ˢ Finset.range (2 * N))
  have hc : lao_coeff N A2 A B 1 = ∑ x ∈ box, G x.1 x.2.1 x.2.2 := by
    rw [Finset.sum_product]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_product]
  set S : Finset (ℕ × ℕ × ℕ) := {(1, 0, 0), (0, 2, 0), (0, 1, 1), (0, 0, 1), (0, 0, 2)}
  have hS : S ⊆ box := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [box, Finset.mem_product, Finset.mem_range]
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  have hzero : ∀ x ∈ box, x ∉ S → G x.1 x.2.1 x.2.2 = 0 := by
    rintro ⟨m, l, p⟩ _ hx
    dsimp only
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    rw [ite_eq_right]
    intro hcond
    apply hx
    rw [lao_cond_one] at hcond
    have hp0 : p = 0 → ∑ i, (f i : ℕ) = 0 := by rintro rfl; simp
    have : (m = 1 ∧ l = 0 ∧ p = 0) ∨ (m = 0 ∧ l = 2 ∧ p = 0) ∨ (m = 0 ∧ l = 1 ∧ p = 1) ∨
        (m = 0 ∧ l = 0 ∧ p = 1) ∨ (m = 0 ∧ l = 0 ∧ p = 2) := by omega
    rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ <;> simp [S]
  rw [hc, ← Finset.sum_subset hS hzero]
  have hne : ∀ f : Fin 0 → Fin (2 * N - 1), lao_jsum f = 0 := lao_jsum_zero
  have g1 : G 1 0 0 = B 1 0 := by
    simp only [hG]
    rw [Fintype.sum_unique, ite_eq_left ((lao_cond_one _).2 (Or.inl ⟨rfl, rfl, rfl⟩)),
      lao_term, hne]
    simp
  have g2 : G 0 2 0 = B 0 2 * (-1 / A2) := by
    simp only [hG]
    rw [Fintype.sum_unique, ite_eq_left ((lao_cond_one _).2 (Or.inr ⟨rfl, by simp⟩)),
      lao_term, hne]
    simp [Nat.doubleFactorial]
  have g3 : G 0 1 1 = 3 * B 0 1 * A 3 * (-1 / A2) ^ 2 := by
    set f0 : Fin 1 → Fin (2 * N - 1) := fun _ ↦ ⟨0, by omega⟩ with hf0
    simp only [hG]
    rw [Finset.sum_eq_single f0]
    · rw [ite_eq_left ((lao_cond_one f0).2 (Or.inr ⟨rfl, by simp [f0]⟩)), lao_term]
      have : lao_jsum f0 = 3 := by simp [lao_jsum, f0]
      rw [this]
      simp [f0, Nat.doubleFactorial]
      exact Or.inl (by ring)
    · intro f _ hf
      rw [ite_eq_right]
      rw [lao_cond_one]
      intro h
      have hs : ∑ i, (f i : ℕ) = 0 := by omega
      rw [Fin.sum_univ_one] at hs
      apply hf; funext i
      rw [Subsingleton.elim i 0]; ext; simp [f0, hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  have g4 : G 0 0 1 = 3 * B 0 0 * A 4 * (-1 / A2) ^ 2 := by
    set f0 : Fin 1 → Fin (2 * N - 1) := fun _ ↦ ⟨1, by omega⟩ with hf0
    simp only [hG]
    rw [Finset.sum_eq_single f0]
    · rw [ite_eq_left ((lao_cond_one f0).2 (Or.inr ⟨rfl, by simp [f0]⟩)), lao_term]
      have : lao_jsum f0 = 4 := by simp [lao_jsum, f0]
      rw [this]
      simp [f0, Nat.doubleFactorial]
      exact Or.inl (by ring)
    · intro f _ hf
      rw [ite_eq_right]
      rw [lao_cond_one]
      intro h
      have hs : ∑ i, (f i : ℕ) = 1 := by omega
      rw [Fin.sum_univ_one] at hs
      apply hf; funext i
      rw [Subsingleton.elim i 0]; ext; simp [f0, hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  have g5 : G 0 0 2 = 15 / 2 * B 0 0 * A 3 ^ 2 * (-1 / A2) ^ 3 := by
    set f0 : Fin 2 → Fin (2 * N - 1) := fun _ ↦ ⟨0, by omega⟩ with hf0
    simp only [hG]
    rw [Finset.sum_eq_single f0]
    · rw [ite_eq_left ((lao_cond_one f0).2 (Or.inr ⟨rfl, by simp [f0]⟩)), lao_term]
      have : lao_jsum f0 = 6 := by simp [lao_jsum, f0]
      rw [this]
      simp [f0, Nat.doubleFactorial]
      exact Or.inl (by ring)
    · intro f _ hf
      rw [ite_eq_right]
      rw [lao_cond_one]
      intro h
      have hs : ∑ i, (f i : ℕ) = 0 := by omega
      rw [Fin.sum_univ_two] at hs
      apply hf; funext i
      fin_cases i <;> ext <;> simp [f0] <;> omega
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [S]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only
  rw [g1, g2, g3, g4, g5]
  ring

end QSeries.Analytic
