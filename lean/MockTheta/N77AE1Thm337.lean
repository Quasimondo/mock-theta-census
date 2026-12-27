module

public import MockTheta.N77N9Thm309
public import MockTheta.N75QSigma
public import QSeries.Analytic.TaylorExp
import Mathlib.Tactic

/-!
# v289 Theorem 337: Cohen's `σ` at `e(−h/N)` for all `N` and all coprime `h`

`f(x) = e(x/24)σ(e(x))` at `x ∈ ℚ` (`n77_ae1_f`, `σ` Cohen's terminating sum of length the
reduced denominator), `f̂ = e^{−t/24}σ̂` with coefficients `f̂_j = Σ_{i≤j}(−1/24)^i/i!·s_{j−i}`
(`n77_ae1_fc`) and truncations `f̂_J` (`n77_ae1_fHat`). Elementary facts: `f(x + n) = e(n/24)f(x)`,
`f(−x) = conj f(x)`, `σ(ζ) = 2Σ_{n<d}(−1)^n(ζ; ζ)_n` at a `d`-th root of unity, and
`e^{τ/24}f̂_J(τ) = σ̂_J(τ) + O(|τ|^J)` (`n77_ae1_fHat_sigHat`).

Lemmas P410 (3) (the Fricke law `f(−1/(2x)) + √2x·conj f(x) = H_{W₂}(x)` on `ℚ_{>0}`) and
P411 (2) (the Gevrey-1 bound `|H_{W₂}(x) − f̂_{2K}(πi/x)| ≤ B_K(x)`) rest on Cohen's Maass form
`u(τ)` (Cohen 1988), `K₀`-Bessel functions and Green's-form contour integrals, none of which is
formalised; they enter in the combined form `n77_ae1_Hyp`, with `H_{W₂}` eliminated. From it:
Theorem 337 (1) in both forms for `1 ≤ h ≤ N` (`n77_ae1_thm337_1f`, `n77_ae1_thm337_1s`),
(2) for every `N ≥ 1` (`n77_ae1_thm337_2`), and (3) (`n77_ae1_thm337_3_values`,
`n77_ae1_thm337_3_h2`, `n77_ae1_thm337_3_h3`). The non-vanishing of `σ` at roots of prime-power
order (Corollary 158 (1)) is `n77_ae1_sig_ne_zero` (unconditional).
-/

@[expose] public section

open Finset Complex QSeries.Analytic
open scoped QTheory Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.N6

/-- `f(x) = e(x/24)σ(e(x))` at `x ∈ ℚ`, `σ` Cohen's terminating sum of length `den x`. -/
def n77_ae1_f (x : ℚ) : ℂ :=
  cexp (2 * π * I * (x : ℂ) / 24) * n6_sigM (cexp (2 * π * I * (x : ℂ))) x.den

/-- Telescoping: `σ^{(M)}(y) = 2Σ_{n<M}(−1)^n(y; y)_n + (−1)^M(y; y)_M`. -/
lemma n77_ae1_sigM_tele {R : Type*} [CommRing R] (y : R) (M : ℕ) :
    n6_sigM y M = 2 * ∑ n ∈ range M, (-1) ^ n * (y; y)_n + (-1) ^ M * (y; y)_M := by
  induction M with
  | zero => simp [n6_sigM]
  | succ M ih =>
    have h1 : n6_sigM y (M + 1) = n6_sigM y M + (-1) ^ M * y ^ (M + 1) * (y; y)_M := by
      simp only [n6_sigM, sum_range_succ]; ring
    rw [h1, ih, sum_range_succ, qPochhammer_succ']
    ring

/-- At `y` with `(y; y)_M = 0`: `σ^{(M)}(y) = 2Σ_{n<M}(−1)^n(y; y)_n`. -/
lemma n77_ae1_sigM_two {R : Type*} [CommRing R] {y : R} {M : ℕ} (h : (y; y)_M = 0) :
    n6_sigM y M = 2 * ∑ n ∈ range M, (-1) ^ n * (y; y)_n := by
  rw [n77_ae1_sigM_tele, h, mul_zero, add_zero]

lemma n77_ae1_poch_root {R : Type*} [CommRing R] {y : R} {d : ℕ} (hd : 0 < d) (hy : y ^ d = 1) :
    (y; y)_d = 0 := by
  unfold qPochhammer
  refine prod_eq_zero (mem_range.2 (Nat.sub_lt hd one_pos)) ?_
  rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d), hy, sub_self]

lemma n77_ae1_sigM_conj (y : ℂ) (M : ℕ) :
    (starRingEnd ℂ) (n6_sigM y M) = n6_sigM ((starRingEnd ℂ) y) M := by
  simp [n6_sigM, map_sum, map_qPochhammer]

lemma n77_ae1_f_neg (x : ℚ) : n77_ae1_f (-x) = (starRingEnd ℂ) (n77_ae1_f x) := by
  unfold n77_ae1_f
  have e (c : ℂ) (hc : (starRingEnd ℂ) c = c) :
      (starRingEnd ℂ) (2 * π * I * (x : ℂ) / c) = 2 * π * I * ((-x : ℚ) : ℂ) / c := by
    simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, hc, map_ofNat, map_ratCast]
    push_cast; ring
  have e1 := e 24 (map_ofNat _ 24)
  have e2 := e 1 (map_one _)
  simp only [div_one] at e2
  rw [Rat.den_neg_eq_den, map_mul, n77_ae1_sigM_conj, ← Complex.exp_conj, ← Complex.exp_conj,
    e1, e2]

lemma n77_ae1_f_add_nat (x : ℚ) (n : ℕ) :
    n77_ae1_f (x + n) = cexp (2 * π * I * (n : ℂ) / 24) * n77_ae1_f x := by
  unfold n77_ae1_f
  rw [Rat.add_natCast_den]
  have h : cexp (2 * π * I * (((x + n : ℚ)) : ℂ)) = cexp (2 * π * I * (x : ℂ)) := by
    push_cast
    rw [mul_add, Complex.exp_add, show 2 * π * I * (n : ℂ) = n * (2 * π * I) by ring,
      Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rw [h, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- The integer polynomial `P_d = Σ_{n<d}(−1)^n Π_{k<n}(1 − X^{k+1})`, `P_d(ζ) = σ(ζ)/2`. -/
def n77_ae1_P (d : ℕ) : Polynomial ℤ :=
  ∑ n ∈ range d, (-1) ^ n * ∏ k ∈ range n, (1 - Polynomial.X ^ (k + 1))

lemma n77_ae1_P_one {d : ℕ} (hd : 0 < d) : (n77_ae1_P d).eval 1 = 1 := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  simp [n77_ae1_P, sum_range_succ', prod_range_succ', Polynomial.eval_finsetSum,
    Polynomial.eval_prod]

lemma n77_ae1_P_aeval (ζ : ℂ) (d : ℕ) :
    Polynomial.aeval ζ (n77_ae1_P d) = ∑ n ∈ range d, (-1) ^ n * (ζ; ζ)_n := by
  simp only [n77_ae1_P, map_sum, map_mul, map_prod, map_pow, map_neg, map_one, map_sub,
    Polynomial.aeval_X, qPochhammer]
  refine sum_congr rfl fun n _ ↦ ?_
  congr 1
  exact prod_congr rfl fun k _ ↦ by rw [pow_succ']

/-- **Corollary 158 (1)**, the prime-power part: `σ(ζ) ≠ 0` at a primitive `p^a`-th root. -/
theorem n77_ae1_sig_ne_zero {ζ : ℂ} {p a : ℕ} (hp : p.Prime) (hζ : IsPrimitiveRoot ζ (p ^ a)) :
    n6_sigM ζ (p ^ a) ≠ 0 := by
  have hd : 0 < p ^ a := pow_pos hp.pos a
  rw [n77_ae1_sigM_two (n77_ae1_poch_root hd hζ.pow_eq_one), ← n77_ae1_P_aeval]
  refine mul_ne_zero two_ne_zero fun h ↦ ?_
  rcases a with _ | k
  · simp [n77_ae1_P] at h
  · have : Fact p.Prime := ⟨hp⟩
    have hdvd := minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hd) h
    rw [← Polynomial.cyclotomic_eq_minpoly hζ hd] at hdvd
    obtain ⟨Q, hQ⟩ := hdvd
    have h1 := congrArg (Polynomial.eval 1) hQ
    rw [n77_ae1_P_one hd, Polynomial.eval_mul, Polynomial.eval_one_cyclotomic_prime_pow] at h1
    have : (p : ℤ) ∣ 1 := ⟨_, h1⟩
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)

/-- `f(x) ≠ 0` when the reduced denominator of `x` is a prime power. -/
theorem n77_ae1_f_ne_zero {x : ℚ} {p a : ℕ} (hp : p.Prime) (hx : x.den = p ^ a) :
    n77_ae1_f x ≠ 0 := by
  unfold n77_ae1_f
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  have hζ := Complex.isPrimitiveRoot_exp_rat x
  rw [hx] at hζ ⊢
  exact n77_ae1_sig_ne_zero hp hζ

/-- `f̂_j = Σ_{i≤j}(−1/24)^i/i!·s_{j−i}`, the coefficients of `f̂(t) = e^{−t/24}σ̂(t)`. -/
def n77_ae1_fc (j : ℕ) : ℂ :=
  ∑ i ∈ range (j + 1), (-1 / 24 : ℂ) ^ i / (i ! : ℂ) * n77_n9_sc (j - i)

/-- `f̂_J(t) = Σ_{j<J} f̂_j t^j`. -/
def n77_ae1_fHat (J : ℕ) (τ : ℂ) : ℂ := ∑ j ∈ range J, n77_ae1_fc j * τ ^ j

/-- `G_J(τ) = 2Σ_{m<J}(−1)^m g_m(τ)`, an entire function with `T_J G_J = σ̂_J`. -/
def n77_ae1_G (J : ℕ) (τ : ℂ) : ℂ := 2 * ∑ m ∈ range J, (-1) ^ m * n77_n9_g m τ

lemma n77_ae1_G_diff (J : ℕ) : Differentiable ℂ (n77_ae1_G J) := by
  unfold n77_ae1_G n77_n9_g; fun_prop

lemma n77_ae1_G_coeff {J j : ℕ} (hj : j < J) : taylorCoeff (n77_ae1_G J) j = n77_n9_sc j := by
  have ha : ∀ m, AnalyticAt ℂ (n77_n9_g m) 0 := fun m ↦ (n77_n9_g_diff m).analyticAt 0
  have hs : AnalyticAt ℂ (fun τ ↦ ∑ m ∈ range J, (-1) ^ m * n77_n9_g m τ) 0 :=
    Finset.analyticAt_fun_sum _ fun m _ ↦ analyticAt_const.mul (ha m)
  rw [← coeff_taylorSer]
  unfold n77_ae1_G
  rw [taylorSer_const_mul _ hs, taylorSer_sum (F := fun m τ ↦ (-1) ^ m * n77_n9_g m τ) _
    fun m _ ↦ analyticAt_const.mul (ha m)]
  simp_rw [taylorSer_const_mul _ (ha _)]
  rw [PowerSeries.coeff_C_mul, map_sum]
  simp_rw [PowerSeries.coeff_C_mul, coeff_taylorSer]
  unfold n77_n9_sc
  congr 1
  symm
  refine sum_subset (range_subset_range.2 (by omega)) fun m _ hm ↦ ?_
  rw [mem_range, not_lt] at hm
  rw [n77_n9_g_coeff (by omega), mul_zero]

lemma n77_ae1_sigHat_eq (J : ℕ) : n77_n9_sigHat J = n77_n9_T (n77_ae1_G J) J := by
  funext τ
  unfold n77_n9_sigHat n77_n9_T
  exact sum_congr rfl fun j hj ↦ by rw [n77_ae1_G_coeff (mem_range.1 hj)]

lemma n77_ae1_F_coeff {J j : ℕ} (hj : j < J) :
    taylorCoeff (fun τ ↦ cexp ((-1 / 24) * τ) * n77_ae1_G J τ) j = n77_ae1_fc j := by
  have he : AnalyticAt ℂ (fun τ : ℂ ↦ cexp ((-1 / 24) * τ)) 0 :=
    (by fun_prop : Differentiable ℂ fun τ : ℂ ↦ cexp ((-1 / 24) * τ)).analyticAt 0
  rw [← coeff_taylorSer, taylorSer_mul he ((n77_ae1_G_diff J).analyticAt 0), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold n77_ae1_fc
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.1 hi
  rw [coeff_taylorSer, coeff_taylorSer, n77_ae1_G_coeff (by omega)]
  congr 1
  exact taylorCoeff_cexp_const_mul _ i

lemma n77_ae1_fHat_eq (J : ℕ) :
    n77_ae1_fHat J = n77_n9_T (fun τ ↦ cexp ((-1 / 24) * τ) * n77_ae1_G J τ) J := by
  funext τ
  unfold n77_ae1_fHat n77_n9_T
  exact sum_congr rfl fun j hj ↦ by rw [n77_ae1_F_coeff (mem_range.1 hj)]

/-- `e^{τ/24}f̂_J(τ) = σ̂_J(τ) + O(|τ|^J)` on `|τ| ≤ r`. -/
theorem n77_ae1_fHat_sigHat (J : ℕ) {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℂ,
    ‖τ‖ ≤ r → ‖cexp (τ / 24) * n77_ae1_fHat J τ - n77_n9_sigHat J τ‖ ≤ C * ‖τ‖ ^ J := by
  have hF : Differentiable ℂ (fun τ ↦ cexp ((-1 / 24) * τ) * n77_ae1_G J τ) :=
    ((differentiable_id.const_mul _).cexp).mul (n77_ae1_G_diff J)
  obtain ⟨C1, hC1, h1⟩ := n77_n9_entire_rem hF J hr
  obtain ⟨C2, hC2, h2⟩ := n77_n9_entire_rem (n77_ae1_G_diff J) J hr
  refine ⟨Real.exp (r / 24) * C1 + C2, by positivity, fun τ hτ ↦ ?_⟩
  rw [n77_ae1_fHat_eq, n77_ae1_sigHat_eq]
  set F := fun τ ↦ cexp ((-1 / 24) * τ) * n77_ae1_G J τ
  have hE : cexp (τ / 24) * F τ = n77_ae1_G J τ := by
    simp only [F, ← mul_assoc, ← Complex.exp_add]
    rw [show τ / 24 + -1 / 24 * τ = 0 by ring, Complex.exp_zero, one_mul]
  have e : cexp (τ / 24) * n77_n9_T F J τ - n77_n9_T (n77_ae1_G J) J τ =
      -(cexp (τ / 24) * (F τ - n77_n9_T F J τ)) +
        (n77_ae1_G J τ - n77_n9_T (n77_ae1_G J) J τ) := by
    rw [← hE]; ring
  have hexp : ‖cexp (τ / 24)‖ ≤ Real.exp (r / 24) := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
  rw [e]
  calc _ ≤ ‖cexp (τ / 24) * (F τ - n77_n9_T F J τ)‖ +
        ‖n77_ae1_G J τ - n77_n9_T (n77_ae1_G J) J τ‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_neg]
    _ ≤ Real.exp (r / 24) * (C1 * ‖τ‖ ^ J) + C2 * ‖τ‖ ^ J := by
        rw [norm_mul]
        gcongr
        · exact h1 τ hτ
        · exact h2 τ hτ
    _ = _ := by ring


/-! ### Theorem 337 -/

/-- `L_{|T|}(s) = Σ_{n∈ℤ}|T(n)|/|n|^s`, `T(n)` Cohen's coefficients (`N75.n75_q_T`). -/
def n77_ae1_LT (s : ℕ) : ℝ := ∑' n : ℤ, |(N75.n75_q_T n : ℝ)| / |(n : ℝ)| ^ s

/-- The Gevrey-1 bound of Lemma P411 (2):
`B_K(x) = √2(2K)!(12/(πx))^{2K}(12/π²)(L_{|T|}(2K+1) + 12(2K+1)/(πx)·L_{|T|}(2K+2))`. -/
def n77_ae1_B (K : ℕ) (x : ℝ) : ℝ :=
  √2 * ((2 * K)! : ℝ) * (12 / (π * x)) ^ (2 * K) * (12 / π ^ 2) *
    (n77_ae1_LT (2 * K + 1) + 12 * (2 * K + 1) / (π * x) * n77_ae1_LT (2 * K + 2))

/-- The left side of Lemma P410 (3), `f(−1/(2x)) + √2·x·conj f(x)` (there `= H_{W₂}(x)`). -/
def n77_ae1_H (x : ℚ) : ℂ :=
  n77_ae1_f (-1 / (2 * x)) + ((√2 * (x : ℝ) : ℝ) : ℂ) * (starRingEnd ℂ) (n77_ae1_f x)

/-- Lemmas P410 (3) and P411 (2) together, with `H_{W₂}` eliminated: for every `K ≥ 1` and
every rational `x > 0`, `|f(−1/(2x)) + √2·x·conj f(x) − f̂_{2K}(πi/x)| ≤ B_K(x)`. -/
def n77_ae1_Hyp : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∀ x : ℚ, 0 < x →
    ‖n77_ae1_H x - n77_ae1_fHat (2 * K) (π * I / (x : ℂ))‖ ≤ n77_ae1_B K x

lemma n77_ae1_pow_le {x : ℝ} (hx : 1 / 2 ≤ x) {J j : ℕ} (h : J ≤ j) : x ^ J ≤ 2 ^ j * x ^ j := by
  rcases le_total 1 x with h1 | h1
  · calc x ^ J ≤ x ^ j := pow_le_pow_right₀ h1 h
      _ ≤ 2 ^ j * x ^ j := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  · calc x ^ J ≤ 1 := pow_le_one₀ (by linarith) h1
      _ ≤ (2 * x) ^ j := one_le_pow₀ (by linarith)
      _ = _ := mul_pow _ _ _

lemma n77_ae1_inv_pow_le {x : ℝ} (hx : 1 / 2 ≤ x) {J j : ℕ} (h : J ≤ j) :
    1 / x ^ j ≤ 2 ^ j / x ^ J := by
  have hx0 : 0 < x := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact n77_ae1_pow_le hx h

lemma n77_ae1_B_le (K : ℕ) : ∃ D : ℝ, ∀ x : ℝ, 1 / 2 ≤ x → n77_ae1_B K x ≤ D / x ^ (2 * K) := by
  set A := √2 * ((2 * K)! : ℝ) * (12 / π) ^ (2 * K) * (12 / π ^ 2)
  refine ⟨A * (|n77_ae1_LT (2 * K + 1)| + 24 * (2 * K + 1) / π * |n77_ae1_LT (2 * K + 2)|),
    fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hA : 0 ≤ A := by positivity
  have e : n77_ae1_B K x = A * (n77_ae1_LT (2 * K + 1) +
      12 * (2 * K + 1) / (π * x) * n77_ae1_LT (2 * K + 2)) / x ^ (2 * K) := by
    simp only [n77_ae1_B, A, div_pow, mul_pow]
    field_simp
  rw [e]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hA) (by positivity)
  refine add_le_add (le_abs_self _) ?_
  · refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 12 * (2 * K + 1) / (π * x))]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [div_le_div_iff₀ (by positivity) Real.pi_pos]
    have : 0 ≤ (2 * (K : ℝ) + 1) * π := by positivity
    nlinarith

/-- From the hypothesis: `|H(x) − f̂_J(πi/x)| ≤ C_J/x^J` for all rational `x ≥ 1/2`, all `J`. -/
theorem n77_ae1_H_est (hyp : n77_ae1_Hyp) (J : ℕ) : ∃ C : ℝ, ∀ x : ℚ, 1 / 2 ≤ x →
    ‖n77_ae1_H x - n77_ae1_fHat J (π * I / (x : ℂ))‖ ≤ C / (x : ℝ) ^ J := by
  set K := J / 2 + 1
  have hK : J ≤ 2 * K := by omega
  obtain ⟨D, hD⟩ := n77_ae1_B_le K
  refine ⟨|D| * 2 ^ (2 * K) + ∑ j ∈ Ico J (2 * K), ‖n77_ae1_fc j‖ * π ^ j * 2 ^ j,
    fun x hx ↦ ?_⟩
  have hxr : (1 / 2 : ℝ) ≤ x := by
    have := (Rat.cast_le (K := ℝ)).2 hx; push_cast at this; linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hxq : (0 : ℚ) < x := by exact_mod_cast hx0
  have h1 := (hyp K (by omega) x hxq).trans (hD x hxr)
  have hsplit : n77_ae1_fHat (2 * K) (π * I / (x : ℂ)) - n77_ae1_fHat J (π * I / (x : ℂ)) =
      ∑ j ∈ Ico J (2 * K), n77_ae1_fc j * (π * I / (x : ℂ)) ^ j := by
    unfold n77_ae1_fHat; rw [Finset.sum_Ico_eq_sub _ hK]
  have e : n77_ae1_H x - n77_ae1_fHat J (π * I / (x : ℂ)) =
      (n77_ae1_H x - n77_ae1_fHat (2 * K) (π * I / (x : ℂ))) +
        ∑ j ∈ Ico J (2 * K), n77_ae1_fc j * (π * I / (x : ℂ)) ^ j := by
    rw [← hsplit]; ring
  have hnx : ‖π * I / (x : ℂ)‖ = π / x := by
    rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    congr 1
    rw [show ((x : ℚ) : ℂ) = ((x : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg hx0.le]
  rw [e, add_div]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine h1.trans ?_
    calc D / (x : ℝ) ^ (2 * K) ≤ |D| * (1 / (x : ℝ) ^ (2 * K)) := by
          rw [mul_one_div]; gcongr; exact le_abs_self D
      _ ≤ |D| * (2 ^ (2 * K) / (x : ℝ) ^ J) :=
          mul_le_mul_of_nonneg_left (n77_ae1_inv_pow_le hxr hK) (abs_nonneg _)
      _ = _ := by ring
  · refine (norm_sum_le _ _).trans ?_
    rw [sum_div]
    refine sum_le_sum fun j hj ↦ ?_
    have hj := (mem_Ico.1 hj).1
    rw [norm_mul, norm_pow, hnx, div_pow]
    calc ‖n77_ae1_fc j‖ * (π ^ j / (x : ℝ) ^ j) =
        ‖n77_ae1_fc j‖ * π ^ j * (1 / (x : ℝ) ^ j) := by ring
      _ ≤ ‖n77_ae1_fc j‖ * π ^ j * (2 ^ j / (x : ℝ) ^ J) :=
          mul_le_mul_of_nonneg_left (n77_ae1_inv_pow_le hxr hj) (by positivity)
      _ = _ := by ring

/-- **Theorem 337 (1)**, first form: for `1 ≤ h ≤ N` and every `J`,
`|f(−h/N) + N/(h√2)·conj f(N/(2h)) − f̂_J(2πih/N)| ≤ C_J(h/N)^J`. -/
theorem n77_ae1_thm337_1f (hyp : n77_ae1_Hyp) (J : ℕ) : ∃ C : ℝ, ∀ N h : ℕ, 0 < h → h ≤ N →
    ‖n77_ae1_f (-(h : ℚ) / N) + (((N : ℝ) / (h * √2) : ℝ) : ℂ) *
        (starRingEnd ℂ) (n77_ae1_f ((N : ℚ) / (2 * h))) -
      n77_ae1_fHat J (2 * π * I * h / N)‖ ≤ C * ((h : ℝ) / N) ^ J := by
  obtain ⟨C, hC⟩ := n77_ae1_H_est hyp J
  refine ⟨C * 2 ^ J, fun N h hh hN ↦ ?_⟩
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hh.trans_le hN
  have hhN : (h : ℝ) ≤ N := by exact_mod_cast hN
  have hx : (1 / 2 : ℚ) ≤ (N : ℚ) / (2 * h) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (h : ℚ) ≤ N := by exact_mod_cast hN
    linarith
  have h1 := hC _ hx
  have e1 : -1 / (2 * ((N : ℚ) / (2 * h))) = -(h : ℚ) / N := by
    have : (N : ℚ) ≠ 0 := by exact_mod_cast (hh.trans_le hN).ne'
    have : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
    field_simp
  have e2 : (√2 * (((N : ℚ) / (2 * h) : ℚ) : ℝ) : ℝ) = (N : ℝ) / (h * √2) := by
    have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs0 : 0 < √2 := by positivity
    push_cast
    field_simp
    exact Real.sq_sqrt (by norm_num)
  have e3 : π * I / ((((N : ℚ) / (2 * h) : ℚ)) : ℂ) = 2 * π * I * h / N := by
    have : (N : ℂ) ≠ 0 := by exact_mod_cast (hh.trans_le hN).ne'
    have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    push_cast
    field_simp
  unfold n77_ae1_H at h1
  rw [e1, e2, e3] at h1
  refine h1.trans (le_of_eq ?_)
  push_cast
  rw [div_pow, div_pow, mul_pow]
  field_simp

lemma n77_ae1_f_neg_div {N h : ℕ} (hN : 0 < N) (hc : Nat.Coprime h N) :
    n77_ae1_f (-(h : ℚ) / N) =
      cexp (-(2 * π * I * h / N) / 24) * n6_sigM (cexp (-(2 * π * I * h / N))) N := by
  have hden : (-(h : ℚ) / N).den = N := by
    have := Rat.den_div_eq_of_coprime (a := -(h : ℤ)) (b := N) (by exact_mod_cast hN)
      (by simpa using hc)
    have e : ((-(h : ℤ) : ℤ) : ℚ) / ((N : ℤ) : ℚ) = -(h : ℚ) / N := by push_cast; ring
    rw [e] at this; exact_mod_cast this
  unfold n77_ae1_f
  rw [hden]
  push_cast
  congr 3 <;> ring

lemma n77_ae1_norm_tau {N : ℕ} (h : ℕ) (hN : 0 < N) :
    ‖2 * π * I * h / N‖ = 2 * π * ((h : ℝ) / N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  simp [abs_of_pos Real.pi_pos]
  ring

lemma n77_ae1_norm_exp_tau (h N : ℕ) : ‖cexp (2 * π * I * h / N / 24)‖ = 1 := by
  have e : 2 * π * I * h / N / 24 = ((2 * π * h / (24 * N) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

/-- **Theorem 337 (1)**, the form for `σ`: for coprime `1 ≤ h ≤ N`, `N = 2hq + r`, `0 ≤ r < 2h`,
`|σ(e(−h/N)) + N/(h√2)·conj f(r/(2h))·e(−(N − r)/(48h) + h/(24N)) − σ̂_J(2πih/N)| ≤
C_J(h/N)^J`. -/
theorem n77_ae1_thm337_1s (hyp : n77_ae1_Hyp) (J : ℕ) : ∃ C : ℝ, ∀ N h : ℕ, 0 < h → h ≤ N →
    Nat.Coprime h N →
    ‖n6_sigM (cexp (-(2 * π * I * h / N))) N +
        (((N : ℝ) / (h * √2) : ℝ) : ℂ) *
          (starRingEnd ℂ) (n77_ae1_f ((N % (2 * h) : ℕ) / (2 * h))) *
          cexp (2 * π * I * (-(((N : ℂ) - (N % (2 * h) : ℕ)) / (48 * h)) + h / (24 * N))) -
      n77_n9_sigHat J (2 * π * I * h / N)‖ ≤ C * ((h : ℝ) / N) ^ J := by
  obtain ⟨C1, hC1⟩ := n77_ae1_thm337_1f hyp J
  obtain ⟨C2, hC20, hC2⟩ := n77_ae1_fHat_sigHat J (r := 2 * π) (by positivity)
  refine ⟨C1 + C2 * (2 * π) ^ J, fun N h hh hN hc ↦ ?_⟩
  have hN0 : 0 < N := hh.trans_le hN
  have h1 := hC1 N h hh hN
  have hNqr : N = 2 * h * (N / (2 * h)) + N % (2 * h) := (Nat.div_add_mod N (2 * h)).symm
  set r := N % (2 * h)
  set q := N / (2 * h)
  have hx : (N : ℚ) / (2 * h) = (r : ℚ) / (2 * h) + q := by
    have : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
    rw [hNqr]; push_cast; field_simp; ring
  have hfx : n77_ae1_f ((N : ℚ) / (2 * h)) =
      cexp (2 * π * I * q / 24) * n77_ae1_f ((r : ℚ) / (2 * h)) := by
    rw [hx, n77_ae1_f_add_nat]
  have hfneg := n77_ae1_f_neg_div hN0 hc
  set τ : ℂ := 2 * π * I * h / N with hτ
  have he1 : cexp (τ / 24) * cexp (-τ / 24) = 1 := by
    rw [← Complex.exp_add, show τ / 24 + -τ / 24 = 0 by ring, Complex.exp_zero]
  have he2 : cexp (τ / 24) * (starRingEnd ℂ) (cexp (2 * π * I * q / 24)) =
      cexp (2 * π * I * (-(((N : ℂ) - r) / (48 * h)) + h / (24 * N))) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    have hq : (q : ℂ) = ((N : ℂ) - r) / (2 * h) := by
      have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
      rw [eq_div_iff (by simpa using this)]
      have := congrArg (fun n : ℕ ↦ (n : ℂ)) hNqr
      push_cast at this
      linear_combination -this
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
    rw [hq, hτ]
    have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
    field_simp
    ring
  have hneg : -(2 * π * I * h / N) = -τ := by rw [hτ]
  rw [hneg] at hfneg
  set S := n6_sigM (cexp (-τ)) N
  set c : ℂ := (((N : ℝ) / (h * √2) : ℝ) : ℂ)
  set Fr := (starRingEnd ℂ) (n77_ae1_f ((r : ℚ) / (2 * h)))
  have key : S + c * Fr * cexp (2 * π * I * (-(((N : ℂ) - r) / (48 * h)) + h / (24 * N))) -
      n77_n9_sigHat J τ =
      cexp (τ / 24) * (n77_ae1_f (-(h : ℚ) / N) + c *
        (starRingEnd ℂ) (n77_ae1_f ((N : ℚ) / (2 * h))) - n77_ae1_fHat J τ) +
      (cexp (τ / 24) * n77_ae1_fHat J τ - n77_n9_sigHat J τ) := by
    rw [hfx, map_mul, hfneg]
    linear_combination (-S) * he1 - (c * Fr) * he2
  rw [key]
  have hτn : ‖τ‖ = 2 * π * ((h : ℝ) / N) := n77_ae1_norm_tau h hN0
  have hhN : (h : ℝ) / N ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hN0)]; exact_mod_cast hN
  have hτr : ‖τ‖ ≤ 2 * π := by
    rw [hτn]
    nlinarith [Real.pi_pos, div_nonneg (Nat.cast_nonneg (α := ℝ) h) (Nat.cast_nonneg (α := ℝ) N)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, n77_ae1_norm_exp_tau, one_mul, add_mul]
  refine add_le_add h1 ((hC2 τ hτr).trans (le_of_eq ?_))
  rw [hτn, mul_pow]; ring

lemma n77_ae1_f_zero : n77_ae1_f 0 = 2 := by
  simp [n77_ae1_f, n6_sigM]; norm_num

lemma n77_ae1_f_half : n77_ae1_f (1 / 2) = -2 * cexp (π * I / 24) := by
  have hden : (1 / 2 : ℚ).den = 2 := by
    have := Rat.den_div_eq_of_coprime (a := 1) (b := 2) (by norm_num) (by decide)
    push_cast at this; exact_mod_cast this
  unfold n77_ae1_f
  rw [hden]
  have e : cexp (2 * π * I * (((1 / 2 : ℚ)) : ℂ)) = -1 := by
    push_cast
    rw [show 2 * π * I * (1 / 2) = π * I by ring, Complex.exp_pi_mul_I]
  rw [e]
  have e2 : 2 * π * I * (((1 / 2 : ℚ)) : ℂ) / 24 = π * I / 24 := by push_cast; ring
  rw [e2]
  simp [n6_sigM, qPochhammer, sum_range_succ]
  ring

/-- **Theorem 337 (2)**: for every `N ≥ 1` (even and odd) and every `J`,
`|σ(e(−1/N)) − (−1)^{N+1}√2·N·e(−N/48 + 1/(24N)) − σ̂_J(2πi/N)| ≤ C_J N^{−J}`. -/
theorem n77_ae1_thm337_2 (hyp : n77_ae1_Hyp) (J : ℕ) : ∃ C : ℝ, ∀ N : ℕ, 0 < N →
    ‖n6_sigM (cexp (-(2 * π * I / N))) N -
        (-1) ^ (N + 1) * ((√2 * N : ℝ) : ℂ) * cexp (2 * π * I * (-(N / 48) + 1 / (24 * N))) -
      n77_n9_sigHat J (2 * π * I / N)‖ ≤ C / (N : ℝ) ^ J := by
  obtain ⟨C, hC⟩ := n77_ae1_thm337_1s hyp J
  refine ⟨C, fun N hN ↦ ?_⟩
  have h1 := hC N 1 one_pos hN (Nat.coprime_one_left N)
  have hR : (((N : ℝ) / ((1 : ℕ) * √2) : ℝ) : ℂ) * 2 = ((√2 * N : ℝ) : ℂ) := by
    have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs0 : √2 ≠ 0 := by positivity
    have : (N : ℝ) / ((1 : ℕ) * √2) * 2 = √2 * N := by
      field_simp; linear_combination (-1 : ℝ) * hs
    exact_mod_cast this
  set E := cexp (2 * π * I * (-(N / 48) + 1 / (24 * N)))
  set E1 := cexp (2 * π * I * (-(((N : ℂ) - ((N % (2 * 1) : ℕ) : ℂ)) / (48 * ((1 : ℕ) : ℂ))) +
    ((1 : ℕ) : ℂ) / (24 * N)))
  set c : ℂ := (((N : ℝ) / ((1 : ℕ) * √2) : ℝ) : ℂ)
  have hmain : (-1) ^ (N + 1) * ((√2 * N : ℝ) : ℂ) * E =
      -(c * (starRingEnd ℂ) (n77_ae1_f (((N % (2 * 1) : ℕ) : ℚ) / (2 * ((1 : ℕ) : ℚ)))) * E1) := by
    rcases Nat.mod_two_eq_zero_or_one N with h2 | h2
    · have h2' : N % (2 * 1) = 0 := by simpa using h2
      have hp : (-1 : ℂ) ^ (N + 1) = -1 := by
        rw [pow_succ, (Nat.even_iff.2 h2).neg_one_pow]; ring
      have hE : E1 = E := by simp only [E1, E, h2']; congr 1; push_cast; ring
      rw [hE, hp]
      simp only [h2', Nat.cast_zero, zero_div, n77_ae1_f_zero, map_ofNat]
      linear_combination E * hR
    · have h2' : N % (2 * 1) = 1 := by simpa using h2
      have hp : (-1 : ℂ) ^ (N + 1) = 1 := by
        rw [pow_succ, (Nat.odd_iff.2 h2).neg_one_pow]; ring
      have hc : (starRingEnd ℂ) (π * I / 24 : ℂ) = -(π * I / 24) := by
        simp [map_div₀, Complex.conj_ofReal, map_ofNat]; ring
      have hf : (starRingEnd ℂ) (n77_ae1_f (((N % (2 * 1) : ℕ) : ℚ) / (2 * ((1 : ℕ) : ℚ)))) =
          -2 * cexp (-(π * I / 24)) := by
        rw [h2', show (((1 : ℕ) : ℚ) / (2 * ((1 : ℕ) : ℚ))) = 1 / 2 by norm_num,
          n77_ae1_f_half, map_mul, ← Complex.exp_conj, hc]
        simp [map_ofNat]
      have he : cexp (-(π * I / 24)) * E1 = E := by
        simp only [E1, E, h2', ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hf, hp]
      linear_combination (-((√2 * N : ℝ) : ℂ)) * he + (-(cexp (-(π * I / 24)) * E1)) * hR
  calc _ = ‖n6_sigM (cexp (-(2 * π * I * ((1 : ℕ) : ℂ) / N))) N +
        c * (starRingEnd ℂ) (n77_ae1_f (((N % (2 * 1) : ℕ) : ℚ) / (2 * ((1 : ℕ) : ℚ)))) * E1 -
      n77_n9_sigHat J (2 * π * I * ((1 : ℕ) : ℂ) / N)‖ := by
        rw [hmain]; push_cast; ring_nf
    _ ≤ _ := h1
    _ = _ := by push_cast; rw [one_div_pow, mul_one_div]

/-! ### Theorem 337 (3): small `h` -/

lemma n77_ae1_sig4 {z : ℂ} (hz : z ^ 2 + 1 = 0) : n6_sigM z 4 = -4 - 2 * z := by
  simp only [n6_sigM, qPochhammer, sum_range_succ, prod_range_succ, sum_range_zero,
    prod_range_zero]
  linear_combination (z ^ 8 - z ^ 7 - 2 * z ^ 6 + z ^ 5 + 4 * z ^ 4 - z ^ 3 - 6 * z ^ 2 +
    3 * z + 5) * hz

lemma n77_ae1_sig3 {z : ℂ} (hz : z ^ 2 + z + 1 = 0) : n6_sigM z 3 = 6 + 2 * z := by
  simp only [n6_sigM, qPochhammer, sum_range_succ, prod_range_succ, sum_range_zero,
    prod_range_zero]
  linear_combination (z ^ 4 - 2 * z ^ 3 + 4 * z - 5) * hz

lemma n77_ae1_sig6 {z : ℂ} (hz : z ^ 2 - z + 1 = 0) : n6_sigM z 6 = -2 - 6 * z := by
  simp only [n6_sigM, qPochhammer, sum_range_succ, prod_range_succ, sum_range_zero,
    prod_range_zero]
  linear_combination (z ^ 19 - 2 * z ^ 17 - 2 * z ^ 16 + 3 * z ^ 14 + 5 * z ^ 13 + 2 * z ^ 12 -
    5 * z ^ 11 - 8 * z ^ 10 - 4 * z ^ 9 + 7 * z ^ 8 + 10 * z ^ 7 + 3 * z ^ 6 - 7 * z ^ 5 -
    10 * z ^ 4 - 2 * z ^ 3 + 6 * z ^ 2 + 10 * z + 3) * hz

/-- `e(1/6) = 1/2 + (√3/2)i`. -/
lemma n77_ae1_e6 : cexp (π * I / 3) = 1 / 2 + ((√3 / 2 : ℝ) : ℂ) * I := by
  rw [show π * I / 3 = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

lemma n77_ae1_e6_eq : cexp (π * I / 3) ^ 2 - cexp (π * I / 3) + 1 = 0 := by
  rw [n77_ae1_e6]
  have hs : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  push_cast
  linear_combination ((√3 : ℂ) ^ 2 / 4) * Complex.I_sq - (1 / 4) * hs

lemma n77_ae1_e3 : cexp (2 * π * I / 3) = cexp (π * I / 3) ^ 2 := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- `σ(±i) = ∓2i − 4`, `σ(e(±1/3)) = 5 ± i√3`, `σ(e(±1/6)) = −5 ∓ 3i√3`. -/
theorem n77_ae1_thm337_3_values :
    n6_sigM I 4 = -4 - 2 * I ∧ n6_sigM (-I) 4 = -4 + 2 * I ∧
    n6_sigM (cexp (2 * π * I / 3)) 3 = 5 + ((√3 : ℝ) : ℂ) * I ∧
    n6_sigM (cexp (-(2 * π * I / 3))) 3 = 5 - ((√3 : ℝ) : ℂ) * I ∧
    n6_sigM (cexp (π * I / 3)) 6 = -5 - 3 * ((√3 : ℝ) : ℂ) * I ∧
    n6_sigM (cexp (-(π * I / 3))) 6 = -5 + 3 * ((√3 : ℝ) : ℂ) * I := by
  have h4 : n6_sigM I 4 = -4 - 2 * I := n77_ae1_sig4 (by rw [Complex.I_sq]; ring)
  have h3 : n6_sigM (cexp (2 * π * I / 3)) 3 = 5 + ((√3 : ℝ) : ℂ) * I := by
    have hω : cexp (2 * π * I / 3) ^ 2 + cexp (2 * π * I / 3) + 1 = 0 := by
      rw [n77_ae1_e3]
      linear_combination (cexp (π * I / 3) ^ 2 + cexp (π * I / 3) + 1) * n77_ae1_e6_eq
    rw [n77_ae1_sig3 hω, n77_ae1_e3]
    rw [show cexp (π * I / 3) ^ 2 = cexp (π * I / 3) - 1 by linear_combination n77_ae1_e6_eq,
      n77_ae1_e6]
    push_cast; ring
  have h6 : n6_sigM (cexp (π * I / 3)) 6 = -5 - 3 * ((√3 : ℝ) : ℂ) * I := by
    rw [n77_ae1_sig6 n77_ae1_e6_eq, n77_ae1_e6]; push_cast; ring
  have c1 : cexp (-(2 * π * I / 3)) = (starRingEnd ℂ) (cexp (2 * π * I / 3)) := by
    rw [← Complex.exp_conj]; congr 1; simp [map_div₀, Complex.conj_ofReal, map_ofNat]; ring
  have c2 : cexp (-(π * I / 3)) = (starRingEnd ℂ) (cexp (π * I / 3)) := by
    rw [← Complex.exp_conj]; congr 1; simp [map_div₀, Complex.conj_ofReal, map_ofNat]; ring
  refine ⟨h4, ?_, h3, ?_, h6, ?_⟩
  · rw [show -I = (starRingEnd ℂ) I by simp, ← n77_ae1_sigM_conj, h4]; simp [map_ofNat]
  · rw [c1, ← n77_ae1_sigM_conj, h3]; simp [Complex.conj_ofReal, map_ofNat]; ring
  · rw [c2, ← n77_ae1_sigM_conj, h6]; simp [Complex.conj_ofReal, map_ofNat]

lemma n77_ae1_norm_f (x : ℚ) :
    ‖n77_ae1_f x‖ = ‖n6_sigM (cexp (2 * π * I * (x : ℂ))) x.den‖ := by
  unfold n77_ae1_f
  rw [norm_mul, show 2 * π * I * (x : ℂ) / 24 = ((2 * π * x / 24 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

lemma n77_ae1_norm_f_one_sub (x : ℚ) : ‖n77_ae1_f (1 - x)‖ = ‖n77_ae1_f x‖ := by
  have := n77_ae1_f_add_nat (-x) 1
  rw [show -x + ((1 : ℕ) : ℚ) = 1 - x by push_cast; ring, n77_ae1_f_neg] at this
  rw [this, norm_mul, Complex.norm_conj,
    show 2 * π * I * ((1 : ℕ) : ℂ) / 24 = ((π / 12 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

lemma n77_ae1_sqrt_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : y ^ 2 = x) : √x = y := by
  rw [← h, Real.sqrt_sq hy]

lemma n77_ae1_norm_ab (a b : ℝ) : ‖(a : ℂ) + (b : ℂ) * I‖ = √(a ^ 2 + b ^ 2) :=
  Complex.norm_add_mul_I a b

lemma n77_ae1_den_dvd (a b : ℕ) : ((a : ℚ) / b).den ∣ b := by
  have := Rat.den_dvd a b
  rw [← Rat.intCast_div_eq_divInt] at this
  push_cast at this
  exact_mod_cast this

lemma n77_ae1_den_of_coprime {a b : ℕ} (hb : 0 < b) (h : Nat.Coprime a b) :
    ((a : ℚ) / b).den = b := by
  have := Rat.den_div_eq_of_coprime (a := a) (b := b) (by exact_mod_cast hb) (by simpa using h)
  push_cast at this; exact_mod_cast this

lemma n77_ae1_norm_f14 : ‖n77_ae1_f (1 / 4)‖ = 2 * √5 := by
  rw [n77_ae1_norm_f, show (1 / 4 : ℚ) = ((1 : ℕ) : ℚ) / (4 : ℕ) by norm_num,
    n77_ae1_den_of_coprime (by norm_num) (by norm_num)]
  have e : cexp (2 * π * I * ((((1 : ℕ) : ℚ) / (4 : ℕ) : ℚ) : ℂ)) = I := by
    rw [show 2 * π * I * ((((1 : ℕ) : ℚ) / (4 : ℕ) : ℚ) : ℂ) = ((π / 2 : ℝ) : ℂ) * I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [e, n77_ae1_thm337_3_values.1, show -4 - 2 * I = ((-4 : ℝ) : ℂ) + ((-2 : ℝ) : ℂ) * I by
    push_cast; ring, n77_ae1_norm_ab]
  refine n77_ae1_sqrt_of_sq (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma n77_ae1_norm_f13 : ‖n77_ae1_f (1 / 3)‖ = 2 * √7 := by
  rw [n77_ae1_norm_f, show (1 / 3 : ℚ) = ((1 : ℕ) : ℚ) / (3 : ℕ) by norm_num,
    n77_ae1_den_of_coprime (by norm_num) (by norm_num)]
  rw [show 2 * π * I * ((((1 : ℕ) : ℚ) / (3 : ℕ) : ℚ) : ℂ) = 2 * π * I / 3 by push_cast; ring,
    n77_ae1_thm337_3_values.2.2.1, show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num, n77_ae1_norm_ab]
  refine n77_ae1_sqrt_of_sq (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num

lemma n77_ae1_norm_f16 : ‖n77_ae1_f (1 / 6)‖ = 2 * √13 := by
  rw [n77_ae1_norm_f, show (1 / 6 : ℚ) = ((1 : ℕ) : ℚ) / (6 : ℕ) by norm_num,
    n77_ae1_den_of_coprime (by norm_num) (by norm_num)]
  rw [show 2 * π * I * ((((1 : ℕ) : ℚ) / (6 : ℕ) : ℚ) : ℂ) = π * I / 3 by push_cast; ring,
    n77_ae1_thm337_3_values.2.2.2.2.1,
    show -5 - 3 * ((√3 : ℝ) : ℂ) * I = ((-5 : ℝ) : ℂ) + ((-3 * √3 : ℝ) : ℂ) * I by
      push_cast; ring, n77_ae1_norm_ab]
  refine n77_ae1_sqrt_of_sq (by positivity) ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num

/-- From Theorem 337 (1) at `J = 0`: `|‖σ(e(−h/N))‖ − N/(h√2)·‖f(r/(2h))‖| ≤ C`. -/
theorem n77_ae1_abs_main (hyp : n77_ae1_Hyp) : ∃ C : ℝ, ∀ N h : ℕ, 0 < h → h ≤ N →
    Nat.Coprime h N →
    |‖n6_sigM (cexp (-(2 * π * I * h / N))) N‖ -
      (N : ℝ) / (h * √2) * ‖n77_ae1_f ((N % (2 * h) : ℕ) / (2 * h))‖| ≤ C := by
  obtain ⟨C, hC⟩ := n77_ae1_thm337_1s hyp 0
  refine ⟨C, fun N h hh hN hc ↦ ?_⟩
  have h1 := hC N h hh hN hc
  have hs0 : n77_n9_sigHat 0 (2 * π * I * h / N) = 0 := by simp [n77_n9_sigHat]
  rw [hs0, sub_zero, pow_zero, mul_one] at h1
  have hE : ‖cexp (2 * π * I * (-(((N : ℂ) - (N % (2 * h) : ℕ)) / (48 * h)) + h / (24 * N)))‖
      = 1 := by
    rw [show 2 * π * I * (-(((N : ℂ) - (N % (2 * h) : ℕ)) / (48 * h)) + h / (24 * N)) =
      ((2 * π * (-(((N : ℝ) - (N % (2 * h) : ℕ)) / (48 * h)) + h / (24 * N)) : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hc0 : (0 : ℝ) ≤ (N : ℝ) / (h * √2) := by positivity
  set S := n6_sigM (cexp (-(2 * π * I * h / N))) N
  set Mt := (((N : ℝ) / (h * √2) : ℝ) : ℂ) *
    (starRingEnd ℂ) (n77_ae1_f ((N % (2 * h) : ℕ) / (2 * h))) *
    cexp (2 * π * I * (-(((N : ℂ) - (N % (2 * h) : ℕ)) / (48 * h)) + h / (24 * N)))
  have hM : ‖Mt‖ = (N : ℝ) / (h * √2) * ‖n77_ae1_f ((N % (2 * h) : ℕ) / (2 * h))‖ := by
    simp only [Mt]
    rw [norm_mul, norm_mul, hE, mul_one, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg hc0]
  rw [← hM]
  calc |‖S‖ - ‖Mt‖| = |‖S‖ - ‖-Mt‖| := by rw [norm_neg]
    _ ≤ ‖S - -Mt‖ := abs_norm_sub_norm_le _ _
    _ = ‖S + Mt‖ := by rw [sub_neg_eq_add]
    _ ≤ C := h1

lemma n77_ae1_sqrt_id {a h N : ℝ} (hh : h ≠ 0) :
    N / (h * √2) * (2 * √a) = √(2 * a) / h * N := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : √2 ≠ 0 := by positivity
  rw [Real.sqrt_mul (by norm_num) a]
  field_simp
  linear_combination (-(N * √a)) * hs

/-- **Theorem 337 (3)**, `h = 2`: `|σ(e(−2/N))| = (√10/2)N + O(1)` for odd `N`
(`√10/2 = √(5/2)`). -/
theorem n77_ae1_thm337_3_h2 (hyp : n77_ae1_Hyp) : ∃ C : ℝ, ∀ N : ℕ, Odd N → 2 ≤ N →
    |‖n6_sigM (cexp (-(2 * π * I * 2 / N))) N‖ - √10 / 2 * N| ≤ C := by
  obtain ⟨C, hC⟩ := n77_ae1_abs_main hyp
  refine ⟨C, fun N hN h2 ↦ ?_⟩
  have h1 := hC N 2 two_pos h2 (Nat.coprime_two_left.2 hN)
  have hr : N % (2 * 2) = 1 ∨ N % (2 * 2) = 3 := by
    rcases hN with ⟨k, rfl⟩; omega
  have hf : ‖n77_ae1_f (((N % (2 * 2) : ℕ) : ℚ) / (2 * ((2 : ℕ) : ℚ)))‖ = 2 * √5 := by
    rcases hr with hr | hr <;> rw [hr]
    · rw [show (((1 : ℕ) : ℚ) / (2 * ((2 : ℕ) : ℚ))) = 1 / 4 by norm_num, n77_ae1_norm_f14]
    · rw [show (((3 : ℕ) : ℚ) / (2 * ((2 : ℕ) : ℚ))) = 1 - 1 / 4 by norm_num,
        n77_ae1_norm_f_one_sub, n77_ae1_norm_f14]
  rw [hf, n77_ae1_sqrt_id (by norm_num)] at h1
  push_cast at h1
  convert h1 using 4
  norm_num

/-- **Theorem 337 (3)**, `h = 3`: `|σ(e(−3/N))| = (√14/3)N + O(1)` for even `N`, and
`(√26/3)N + O(1)` for odd `N`, `3 ∤ N`. -/
theorem n77_ae1_thm337_3_h3 (hyp : n77_ae1_Hyp) : ∃ C : ℝ, ∀ N : ℕ, 3 ≤ N → ¬ 3 ∣ N →
    (Even N → |‖n6_sigM (cexp (-(2 * π * I * 3 / N))) N‖ - √14 / 3 * N| ≤ C) ∧
    (Odd N → |‖n6_sigM (cexp (-(2 * π * I * 3 / N))) N‖ - √26 / 3 * N| ≤ C) := by
  obtain ⟨C, hC⟩ := n77_ae1_abs_main hyp
  refine ⟨C, fun N h3 hd ↦ ?_⟩
  have hcop : Nat.Coprime 3 N := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hd
  have h1 := hC N 3 (by norm_num) h3 hcop
  have hd' : N % 3 ≠ 0 := fun h ↦ hd (Nat.dvd_of_mod_eq_zero h)
  constructor
  · intro he
    have hr : N % (2 * 3) = 2 ∨ N % (2 * 3) = 4 := by rcases he with ⟨k, rfl⟩; omega
    have hf : ‖n77_ae1_f (((N % (2 * 3) : ℕ) : ℚ) / (2 * ((3 : ℕ) : ℚ)))‖ = 2 * √7 := by
      rcases hr with hr | hr <;> rw [hr]
      · rw [show (((2 : ℕ) : ℚ) / (2 * ((3 : ℕ) : ℚ))) = 1 / 3 by norm_num, n77_ae1_norm_f13]
      · rw [show (((4 : ℕ) : ℚ) / (2 * ((3 : ℕ) : ℚ))) = 1 - 1 / 3 by norm_num,
          n77_ae1_norm_f_one_sub, n77_ae1_norm_f13]
    rw [hf, n77_ae1_sqrt_id (by norm_num)] at h1
    push_cast at h1
    convert h1 using 4
    norm_num
  · intro ho
    have hr : N % (2 * 3) = 1 ∨ N % (2 * 3) = 5 := by rcases ho with ⟨k, rfl⟩; omega
    have hf : ‖n77_ae1_f (((N % (2 * 3) : ℕ) : ℚ) / (2 * ((3 : ℕ) : ℚ)))‖ = 2 * √13 := by
      rcases hr with hr | hr <;> rw [hr]
      · rw [show (((1 : ℕ) : ℚ) / (2 * ((3 : ℕ) : ℚ))) = 1 / 6 by norm_num, n77_ae1_norm_f16]
      · rw [show (((5 : ℕ) : ℚ) / (2 * ((3 : ℕ) : ℚ))) = 1 - 1 / 6 by norm_num,
          n77_ae1_norm_f_one_sub, n77_ae1_norm_f16]
    rw [hf, n77_ae1_sqrt_id (by norm_num)] at h1
    push_cast at h1
    convert h1 using 4
    norm_num

/-- **v289 Theorem 337**. For coprime `N, h ≥ 1`, `N = 2hq + r`, `0 ≤ r < 2h`: (1)
`|f(−h/N) + N/(h√2)·conj f(N/(2h)) − f̂_J(2πih/N)| ≤ C_J(h/N)^J`, equivalently
`σ(e(−h/N)) = −N/(h√2)·conj f(r/(2h))·e(−(N − r)/(48h) + h/(24N)) + σ̂_J(2πih/N) +
O_J((h/N)^J)`; (2) `σ(e(−1/N)) = (−1)^{N+1}√2N·e(−N/48 + 1/(24N)) + σ̂_J(2πi/N) + O_J(N^{−J})`
for every `N ≥ 1`; (3) `σ(±i) = ∓2i − 4`, `σ(e(±1/3)) = 5 ± i√3`, `σ(e(±1/6)) = −5 ∓ 3i√3`, and
`|σ(e(−2/N))| = √(5/2)N + O(1)` (`N` odd), `|σ(e(−3/N))| = (√14/3)N + O(1)` (`N` even) resp.
`(√26/3)N + O(1)` (`N` odd).

Scope: `σ(e(−h/N)) = N6.n6_sigM (exp(−2πih/N)) N`, `f = n77_ae1_f`, `σ̂_J = n77_n9_sigHat J`,
`√(5/2)` written `√10/2`; Lemmas P410 (3) and P411 (2) are assumed in the combined form
`n77_ae1_Hyp` (`H_{W₂}(x)` replaced by the left side of P410 (3), with the explicit `B_K(x)` of
P411 (2), `L_{|T|}` from `N75.n75_q_T`); (1) and (3) are proved for `h ≤ N` only, as in the
text's proof (the bound of P411 (2) is not `O(x^{−2K})` as `x → 0`); in (2) `h = 1 ≤ N` always.
[formalises: v289 Theorem 337 (given Lemma P410 and Lemma P411)] -/
theorem n77_ae1_thm337 (hyp : n77_ae1_Hyp) :
    type_of% (n77_ae1_thm337_1f hyp) ∧ type_of% (n77_ae1_thm337_1s hyp) ∧
    type_of% (n77_ae1_thm337_2 hyp) ∧ type_of% n77_ae1_thm337_3_values ∧
    type_of% (n77_ae1_thm337_3_h2 hyp) ∧ type_of% (n77_ae1_thm337_3_h3 hyp) :=
  ⟨n77_ae1_thm337_1f hyp, n77_ae1_thm337_1s hyp, n77_ae1_thm337_2 hyp,
    n77_ae1_thm337_3_values, n77_ae1_thm337_3_h2 hyp, n77_ae1_thm337_3_h3 hyp⟩

end MockTheta.N77
