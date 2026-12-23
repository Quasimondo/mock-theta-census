module

public import MockTheta.N27FBase
import Mathlib.Tactic

/-!
# Theorem 40 of v59: the kernel integrals at the fixed point in closed form

For `Im τ < 0`, `R = e^{−πiτ}`, `P = e^{πi/τ}`, `R^{1/4} = e^{−πiτ/4}`, `w̃ = −1` (`c₀ = −τ/2`),
`a₁ = (1 + τ)/2`: the pieces of the braces of Theorem 38 of v56 (`n27_T38 τ (−τ/2) a₁`) at
`a₁` and `a₁ + τ` ("The values at the fixed point", v59 §1):

* `N_Q(1/z₁) = 𝔑(R)`, `𝔑(R³)` (`n27_f_NQ_a1`, `n27_f_NQ_a2`);
* `r̂₀ = −i·R^{1/4}/(−P; P²)_∞`, `−i·R^{5/4}/(−P; P²)_∞` (`n27_f_rhat_a1`, `n27_f_rhat_a2`);
* `C(a₁) = C(P)`, `C(a₁ + τ) = −C(P)` (`n27_f_Cof_a1`, `n27_f_Cof_a2`), using
  `ρₖ(−1)·P^{k²} = sₖ(P)/(P²; P²)_∞` with the terms `sₖ` of `S[·]` (`n27_f_s`, `n27_f_rho_P`);
* `E(a₁)`, `E(a₁ + τ) = −R²·E(a₁)` as multiples of `Σₖ sₖ(P)σₖ(P)`, `σₖ = Σ_{i=1}^{k} P^{−i²}`
  (`n27_f_Eof_a1`, `n27_f_Eof_a2`), and `S[θ] = S[1] + 2·Σₖ sₖσₖ` (`n27_f_S_th`);
* (M2): `μ(½ + τ) = −R·μ(½) + R^{3/4}`, `μ(3τ/2) = R²·μ(τ/2) + i·R^{5/4}`;
* the double sums: `R^{1/4}·𝒬₀(½) = 𝐪₀₁`, `R^{5/4}·𝒬₀(½ + τ) + R²·𝔑(R³) = 𝐪₀₂`,
  `𝒬₁(a₁) = i·R^{1/4}·𝐪₁₁`, `−𝒬₁(a₁ + τ) − i·R^{5/4}·𝔑(R³) = i·R^{1/4}·𝐪₁₂`
  (`n27_f_Q0_a1`, `n27_f_Q0_a2`, `n27_f_Q1_a1`, `n27_f_Q1_a2`): for each `j` the inner sum over
  `m < j` is the reflected partial sum `ψ` or `θ` (finite identities), then `tsum_congr`;
* summability of the single sums used (`n27_f_summable_s`, `n27_f_summable_R`, ...).

Main results: `n27_f_T38_fixed` (the braces of Theorem 38 at the two points give `n27_T40 τ`,
unconditionally) and `n27_f_theorem40` (Theorem 40, `N(τ) = n27_T40 τ`, given Theorem 38 of v56
at `c₀ = −τ/2`).
-/

@[expose] public section

open Complex
open scoped Real QTheory

noncomputable section

namespace MockTheta.N27

open QSeries.AppellLerch QSeries.Analytic

variable {τ : ℂ}

/-- The `S`-term `(−1)ᵏ·t^{2k²+3k+1}/((t²; t²)_k(1 + t^{2k+1}))` (so `S[g] = Σ_k sₖ·g_k`). -/
def n27_f_s (t : ℂ) (k : ℕ) : ℂ :=
  (-1) ^ k * t ^ (2 * k ^ 2 + 3 * k + 1) / ((t ^ 2; t ^ 2)_k * (1 + t ^ (2 * k + 1)))

lemma n27_f_S_eq (t : ℂ) (g : ℕ → ℂ) : n27_S t g = ∑' k, n27_f_s t k * g k := by
  rw [n27_S]; congr 1; ext k; rw [n27_f_s]; ring

lemma n27_f_D0 (hτ : τ.im < 0) (k : ℕ) :
    n27_Pp τ ((k + 1 / 2) ^ 2) * cexp (-(2 * π * I * ((1 + τ) / 2) * (k + 1 / 2) / τ)) =
      -I * (-1) ^ k * n27_Pp τ (-(1 / 4)) * n27_P τ ^ (k ^ 2) := by
  have hτ0 := n27_x_ne_zero hτ
  rw [n27_f_neg_I, n27_f_neg_one_pow_neg, n27_P, ← Complex.exp_nat_mul]
  simp only [n27_Pp, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

lemma n27_f_D1 (hτ : τ.im < 0) (k : ℕ) :
    n27_Pp τ ((k + 1 / 2) ^ 2) * cexp (-(2 * π * I * ((1 + τ) / 2 + τ) * (k + 1 / 2) / τ)) =
      I * (-1) ^ k * n27_Pp τ (-(1 / 4)) * n27_P τ ^ (k ^ 2) := by
  have hτ0 := n27_x_ne_zero hτ
  have e : cexp (-(2 * π * I * ((1 + τ) / 2 + τ) * (k + 1 / 2) / τ)) =
      cexp (-(2 * π * I * ((1 + τ) / 2) * (k + 1 / 2) / τ)) * (cexp (k * (2 * π * I)))⁻¹ *
        cexp (-(π * I)) := by
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp
    ring
  have h1 : cexp (-(π * I)) = -1 := by rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  rw [e, Complex.exp_nat_mul_two_pi_mul_I, h1, inv_one, mul_one, ← mul_assoc, n27_f_D0 hτ]
  ring

/-- `ρₖ(−1)·P^{k²} = sₖ(P)/(P²; P²)_∞`. -/
lemma n27_f_rho_P (τ : ℂ) (k : ℕ) :
    n27_rho τ (-1) k * n27_P τ ^ (k ^ 2) =
      n27_f_s (n27_P τ) k / (n27_P τ ^ 2; n27_P τ ^ 2)_∞ := by
  rw [n27_rho, n27_f_s, show (1 - -1 * n27_P τ ^ (2 * k + 1)) = 1 + n27_P τ ^ (2 * k + 1) by ring]
  generalize (n27_P τ ^ 2; n27_P τ ^ 2)_∞ = A
  generalize (n27_P τ ^ 2; n27_P τ ^ 2)_k = B
  generalize 1 + n27_P τ ^ (2 * k + 1) = C
  ring

/-- `C(a₁) = C(P)` at `a₁ = (1 + τ)/2`, `w̃ = −1`. -/
lemma n27_f_Cof_a1 (hτ : τ.im < 0) :
    n27_Cof τ (n27_rho τ (-1)) ((1 + τ) / 2) = n27_CP τ := by
  rw [n27_Cof, n27_CP, n27_f_S_eq]
  have : ∀ k : ℕ, (-1) ^ k * n27_rho τ (-1) k * n27_Pp τ ((k + 1 / 2) ^ 2) *
      cexp (-(2 * π * I * ((1 + τ) / 2) * (k + 1 / 2) / τ)) =
      -(I * n27_Pp τ (-(1 / 4))) / (n27_P τ ^ 2; n27_P τ ^ 2)_∞ * (n27_f_s (n27_P τ) k * 1) := by
    intro k
    rw [mul_assoc _ (n27_Pp τ _), n27_f_D0 hτ, mul_one]
    linear_combination (-(I * n27_Pp τ (-(1 / 4))) * n27_rho τ (-1) k * n27_P τ ^ (k ^ 2)) *
      (n27_f_neg_one_pow_mul_two k) + (-(I * n27_Pp τ (-(1 / 4)))) * n27_f_rho_P τ k
  rw [tsum_congr this, tsum_mul_left]
  ring

/-- `C(a₁ + τ) = −C(P)`. -/
lemma n27_f_Cof_a2 (hτ : τ.im < 0) :
    n27_Cof τ (n27_rho τ (-1)) ((1 + τ) / 2 + τ) = -n27_CP τ := by
  rw [n27_Cof, n27_CP, n27_f_S_eq]
  have : ∀ k : ℕ, (-1) ^ k * n27_rho τ (-1) k * n27_Pp τ ((k + 1 / 2) ^ 2) *
      cexp (-(2 * π * I * ((1 + τ) / 2 + τ) * (k + 1 / 2) / τ)) =
      I * n27_Pp τ (-(1 / 4)) / (n27_P τ ^ 2; n27_P τ ^ 2)_∞ * (n27_f_s (n27_P τ) k * 1) := by
    intro k
    rw [mul_assoc _ (n27_Pp τ _), n27_f_D1 hτ, mul_one]
    linear_combination (I * n27_Pp τ (-(1 / 4)) * n27_rho τ (-1) k * n27_P τ ^ (k ^ 2)) *
      (n27_f_neg_one_pow_mul_two k) + (I * n27_Pp τ (-(1 / 4))) * n27_f_rho_P τ k
  rw [tsum_congr this, tsum_mul_left]
  ring

/-- `γ(a₁ − ½ − i) = (iτ)^{−1/2}·R^{1/4}·(−1)ⁱ·P^{−i²}`. -/
lemma n27_f_gam1 (hτ : τ.im < 0) (i : ℕ) :
    n27_gam τ ((1 + τ) / 2 - 1 / 2 - i) =
      (I * τ) ^ (-(1 / 2) : ℂ) * cexp (-(π * I * τ / 4)) * (-1) ^ i * (n27_P τ ^ (i ^ 2))⁻¹ := by
  have hτ0 := n27_x_ne_zero hτ
  rw [n27_gam, n27_f_neg_one_pow, n27_P, ← Complex.exp_nat_mul, ← Complex.exp_neg]
  simp only [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring

/-- `γ(a₁ + τ − ½ − i) = (iτ)^{−1/2}·R^{9/4}·(−1)ⁱ·P^{−i²}`. -/
lemma n27_f_gam2 (hτ : τ.im < 0) (i : ℕ) :
    n27_gam τ ((1 + τ) / 2 + τ - 1 / 2 - i) =
      (I * τ) ^ (-(1 / 2) : ℂ) * cexp (-(π * I * τ / 4)) ^ 9 * (-1) ^ i *
        (n27_P τ ^ (i ^ 2))⁻¹ := by
  have hτ0 := n27_x_ne_zero hτ
  have hs : (-1 : ℂ) ^ i = cexp (π * I * ((3 * i : ℕ) : ℂ)) := by
    rw [← n27_f_neg_one_pow, pow_mul]; norm_num
  rw [n27_gam, hs, n27_P, ← Complex.exp_nat_mul (π * I / τ), ← Complex.exp_neg,
    ← Complex.exp_nat_mul]
  simp only [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring
/-- `σ_k = Σ_{i=1}^{k} t^{−i²}`, so `θ_k = 1 + 2σ_k`. -/
def n27_f_sig (t : ℂ) (k : ℕ) : ℂ := ∑ n ∈ Finset.range k, (t ^ ((n + 1) ^ 2))⁻¹

lemma n27_f_sign_add (k i : ℕ) : (-1 : ℂ) ^ (k + i) * (-1) ^ i = (-1) ^ k := by
  rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num

lemma n27_f_inner1 (hτ : τ.im < 0) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, (-1) ^ (k + i) * n27_gam τ ((1 + τ) / 2 - 1 / 2 - i) =
      (-1) ^ k * (I * τ) ^ (-(1 / 2) : ℂ) * cexp (-(π * I * τ / 4)) * n27_f_sig (n27_P τ) k := by
  rw [n27_f_sig, Finset.mul_sum, ← n27_f_sum_Icc_one (fun i ↦ (-1) ^ k * (I * τ) ^ (-(1 / 2) : ℂ) *
    cexp (-(π * I * τ / 4)) * (n27_P τ ^ (i ^ 2))⁻¹)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [n27_f_gam1 hτ, ← n27_f_sign_add k i]
  ring

lemma n27_f_inner2 (hτ : τ.im < 0) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, (-1) ^ (k + i) * n27_gam τ ((1 + τ) / 2 + τ - 1 / 2 - i) =
      (-1) ^ k * (I * τ) ^ (-(1 / 2) : ℂ) * cexp (-(π * I * τ / 4)) ^ 9 *
        n27_f_sig (n27_P τ) k := by
  rw [n27_f_sig, Finset.mul_sum, ← n27_f_sum_Icc_one (fun i ↦ (-1) ^ k * (I * τ) ^ (-(1 / 2) : ℂ) *
    cexp (-(π * I * τ / 4)) ^ 9 * (n27_P τ ^ (i ^ 2))⁻¹)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [n27_f_gam2 hτ, ← n27_f_sign_add k i]
  ring

/-- `E(a₁) = −i·(iτ)^{−1/2}·R^{1/4}·P^{−1/4}·Σ_k sₖ(P)σₖ(P)/(P²; P²)_∞`. -/
lemma n27_f_Eof_a1 (hτ : τ.im < 0) :
    n27_Eof τ (n27_rho τ (-1)) ((1 + τ) / 2) =
      -I * (I * τ) ^ (-(1 / 2) : ℂ) * cexp (-(π * I * τ / 4)) * n27_Pp τ (-(1 / 4)) /
        (n27_P τ ^ 2; n27_P τ ^ 2)_∞ * ∑' k, n27_f_s (n27_P τ) k * n27_f_sig (n27_P τ) k := by
  rw [n27_Eof, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [mul_assoc (n27_rho τ (-1) k), n27_f_D0 hτ, n27_f_inner1 hτ]
  linear_combination (-I * (I * τ) ^ (-(1 / 2) : ℂ) * cexp (-(π * I * τ / 4)) *
    n27_Pp τ (-(1 / 4)) * n27_f_sig (n27_P τ) k) *
    (n27_rho τ (-1) k * n27_P τ ^ (k ^ 2) * n27_f_neg_one_pow_mul_two k + n27_f_rho_P τ k)

/-- `E(a₁ + τ) = i·(iτ)^{−1/2}·R^{9/4}·P^{−1/4}·Σ_k sₖ(P)σₖ(P)/(P²; P²)_∞`. -/
lemma n27_f_Eof_a2 (hτ : τ.im < 0) :
    n27_Eof τ (n27_rho τ (-1)) ((1 + τ) / 2 + τ) =
      I * (I * τ) ^ (-(1 / 2) : ℂ) * cexp (-(π * I * τ / 4)) ^ 9 * n27_Pp τ (-(1 / 4)) /
        (n27_P τ ^ 2; n27_P τ ^ 2)_∞ * ∑' k, n27_f_s (n27_P τ) k * n27_f_sig (n27_P τ) k := by
  rw [n27_Eof, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [mul_assoc (n27_rho τ (-1) k), n27_f_D1 hτ, n27_f_inner2 hτ]
  linear_combination (I * (I * τ) ^ (-(1 / 2) : ℂ) * cexp (-(π * I * τ / 4)) ^ 9 *
    n27_Pp τ (-(1 / 4)) * n27_f_sig (n27_P τ) k) *
    (n27_rho τ (-1) k * n27_P τ ^ (k ^ 2) * n27_f_neg_one_pow_mul_two k + n27_f_rho_P τ k)
/-- `Σ_k sₖ(t)·g_k` converges when `‖t^{k²}·g_k‖ ≤ k + 1`. -/
lemma n27_f_summable_s {t : ℂ} (ht : ‖t‖ < 1) {g : ℕ → ℂ}
    (hg : ∀ k : ℕ, ‖t ^ (k ^ 2) * g k‖ ≤ k + 1) : Summable fun k ↦ n27_f_s t k * g k := by
  have ht2 : ‖t ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht (by norm_num)
  have hM := n27_f_norm_inv_qpoch_le ht2
  have hM0 : 0 ≤ (qPochhammerInf ‖t ^ 2‖ ‖t ^ 2‖)⁻¹ :=
    inv_nonneg.2 (qPochhammerInf_norm_pos ht2).le
  have h1 : 0 < 1 - ‖t‖ := by linarith
  refine n27_f_summable_of_le ht
    (C := (qPochhammerInf ‖t ^ 2‖ ‖t ^ 2‖)⁻¹ * (1 - ‖t‖)⁻¹) fun k ↦ ?_
  have e : n27_f_s t k * g k = (-1) ^ k * t ^ (k ^ 2 + 3 * k + 1) * (t ^ (k ^ 2) * g k) *
      ((t ^ 2; t ^ 2)_k)⁻¹ * (1 + t ^ (2 * k + 1))⁻¹ := by
    rw [n27_f_s]
    generalize (t ^ 2; t ^ 2)_k = A
    generalize 1 + t ^ (2 * k + 1) = B
    ring
  have hB : ‖(1 + t ^ (2 * k + 1))⁻¹‖ ≤ (1 - ‖t‖)⁻¹ := by
    rw [norm_inv]
    apply inv_anti₀ h1
    have h2 := norm_sub_norm_le (1 : ℂ) (-(t ^ (2 * k + 1)))
    have hx : ‖t ^ (2 * k + 1)‖ ≤ ‖t‖ := by
      rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg _) ht.le (by omega)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h2
    linarith
  have hP : ‖t ^ (k ^ 2 + 3 * k + 1)‖ ≤ ‖t‖ ^ k := by
    rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) ht.le (by nlinarith)
  rw [e, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc ‖t ^ (k ^ 2 + 3 * k + 1)‖ * ‖t ^ (k ^ 2) * g k‖ * ‖((t ^ 2; t ^ 2)_k)⁻¹‖ *
        ‖(1 + t ^ (2 * k + 1))⁻¹‖ ≤ ‖t‖ ^ k * (k + 1) * (qPochhammerInf ‖t ^ 2‖ ‖t ^ 2‖)⁻¹ *
        (1 - ‖t‖)⁻¹ := by
        gcongr
        · exact hg k
        · exact hM k
    _ = _ := by ring

lemma n27_f_summable_s_one (hτ : τ.im < 0) : Summable fun k ↦ n27_f_s (n27_P τ) k * 1 := by
  refine n27_f_summable_s (n27_f_norm_P_lt_one hτ) fun k ↦ ?_
  rw [mul_one, norm_pow]
  have := pow_le_one₀ (n := k ^ 2) (norm_nonneg _) (n27_f_norm_P_lt_one hτ).le
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

lemma n27_f_summable_s_sig (hτ : τ.im < 0) :
    Summable fun k ↦ n27_f_s (n27_P τ) k * n27_f_sig (n27_P τ) k := by
  refine n27_f_summable_s (n27_f_norm_P_lt_one hτ) fun k ↦ ?_
  rw [n27_f_sig, Finset.mul_sum]
  refine (n27_f_norm_sum_le_card fun n hn ↦ ?_).trans ?_
  · refine n27_f_norm_pow_mul_inv_le (n27_f_P_ne_zero τ) (n27_f_norm_P_lt_one hτ).le ?_
    have := Finset.mem_range.1 hn
    exact Nat.pow_le_pow_left (by omega) 2
  · simp

/-- `S[θ] = S[1] + 2·Σ_k sₖσₖ`. -/
lemma n27_f_S_th (hτ : τ.im < 0) :
    n27_S (n27_P τ) (n27_th (n27_P τ)) = n27_S (n27_P τ) (fun _ ↦ 1) +
      2 * ∑' k, n27_f_s (n27_P τ) k * n27_f_sig (n27_P τ) k := by
  rw [n27_f_S_eq, n27_f_S_eq, ← tsum_mul_left, ← Summable.tsum_add (n27_f_summable_s_one hτ)
    ((n27_f_summable_s_sig hτ).mul_left 2)]
  refine tsum_congr fun k ↦ ?_
  rw [n27_f_th_range, n27_f_sig]
  ring

lemma n27_f_neg_exp (z : ℂ) : -cexp z = cexp (z - π * I) := by
  rw [Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]

lemma n27_f_I_mul_exp (z : ℂ) : I * cexp z = cexp (z + π * I / 2) := by
  rw [Complex.exp_add, cexp_pi_I_div_two, mul_comm]

lemma n27_f_mR (τ : ℂ) : cexp (-(2 * π * I * ((1 + τ) / 2))) = -n27_R τ := by
  rw [n27_R, n27_f_neg_exp]
  congr 1; ring

lemma n27_f_mR3 (τ : ℂ) : cexp (-(2 * π * I * ((1 + τ) / 2 + τ))) = -n27_R τ ^ 3 := by
  rw [n27_R, ← Complex.exp_nat_mul, n27_f_neg_exp]
  congr 1; push_cast; ring

/-- `N_Q(1/z₁) = 𝔑(R)` at `a₁ = (1 + τ)/2`. -/
lemma n27_f_NQ_a1 (τ : ℂ) :
    n27_NQ τ (cexp (-(2 * π * I * ((1 + τ) / 2)))) = n27_frN (n27_R τ) (n27_R τ) := by
  rw [n27_NQ, n27_frN, n27_f_mR, n27_f_Q_R]
  refine tsum_congr fun j ↦ ?_
  ring

/-- `N_Q(1/z₁) = 𝔑(R³)` at `a₁ + τ`. -/
lemma n27_f_NQ_a2 (τ : ℂ) :
    n27_NQ τ (cexp (-(2 * π * I * ((1 + τ) / 2 + τ)))) = n27_frN (n27_R τ) (n27_R τ ^ 3) := by
  rw [n27_NQ, n27_frN, n27_f_mR3, n27_f_Q_R]
  refine tsum_congr fun j ↦ ?_
  ring

/-- `r̂₀ = −i·R^{1/4}/(−P; P²)_∞` at `(a₁, c₀) = ((1 + τ)/2, −τ/2)`. -/
lemma n27_f_rhat_a1 (hτ : τ.im < 0) :
    n27_rhat τ (-τ / 2) ((1 + τ) / 2) =
      -(I * cexp (-(π * I * τ / 4))) / (-n27_P τ; n27_P τ ^ 2)_∞ := by
  have hτ0 := n27_x_ne_zero hτ
  rw [n27_rhat, n27_f_om hτ, mul_neg_one, ← neg_mul, n27_f_neg_I, ← Complex.exp_add]
  congr 2
  field_simp
  ring

/-- `r̂₀ = −i·R^{5/4}/(−P; P²)_∞` at `(a₁ + τ, −τ/2)`. -/
lemma n27_f_rhat_a2 (hτ : τ.im < 0) :
    n27_rhat τ (-τ / 2) ((1 + τ) / 2 + τ) =
      -(I * cexp (-(π * I * τ / 4)) ^ 5) / (-n27_P τ; n27_P τ ^ 2)_∞ := by
  have hτ0 := n27_x_ne_zero hτ
  rw [n27_rhat, n27_f_om hτ, mul_neg_one, ← neg_mul, n27_f_neg_I, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring

/-- (M2): `μ(½ + τ) = −R·μ(½) + R^{3/4}`. -/
lemma n27_f_mu_a2 (hτ : τ.im < 0) :
    n27_mu τ ((1 + τ) / 2 + τ + -τ / 2) =
      -(cexp (-(π * I * τ / 4)) ^ 4 * n27_mu τ (1 / 2)) + cexp (-(π * I * τ / 4)) ^ 3 := by
  rw [show (1 + τ) / 2 + τ + -τ / 2 = 1 / 2 + τ by ring, n27_mu_add_x hτ]
  have e1 : n27_Qp τ (1 / 2) * cexp (-(2 * π * I * (1 / 2))) = -cexp (-(π * I * τ / 4)) ^ 4 := by
    rw [← Complex.exp_nat_mul, n27_Qp, n27_f_neg_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have e2 : I * n27_Qp τ (3 / 8) * cexp (-(π * I * (1 / 2))) = cexp (-(π * I * τ / 4)) ^ 3 := by
    rw [← Complex.exp_nat_mul, n27_Qp, n27_f_I_mul_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [e1, e2]
  ring

/-- (M2): `μ(3τ/2) = R²·μ(τ/2) + i·R^{5/4}`. -/
lemma n27_f_mu_b2 (hτ : τ.im < 0) :
    n27_mu τ ((1 + τ) / 2 + τ - 1 / 2) =
      cexp (-(π * I * τ / 4)) ^ 8 * n27_mu τ (τ / 2) + I * cexp (-(π * I * τ / 4)) ^ 5 := by
  rw [show (1 + τ) / 2 + τ - 1 / 2 = τ / 2 + τ by ring, n27_mu_add_x hτ]
  have e1 : n27_Qp τ (1 / 2) * cexp (-(2 * π * I * (τ / 2))) = cexp (-(π * I * τ / 4)) ^ 8 := by
    rw [← Complex.exp_nat_mul, n27_Qp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have e2 : n27_Qp τ (3 / 8) * cexp (-(π * I * (τ / 2))) = cexp (-(π * I * τ / 4)) ^ 5 := by
    rw [← Complex.exp_nat_mul, n27_Qp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [e1, mul_assoc I, e2]
/-! ### The double sums `𝒬₀`, `𝒬₁` at the fixed point -/

lemma n27_f_e_half (m : ℕ) : cexp (-(2 * π * I * (1 / 2) * m)) = (-1) ^ m := by
  rw [n27_f_neg_one_pow_neg]; congr 1; ring

lemma n27_f_e_half_tau (τ : ℂ) (m : ℕ) :
    cexp (-(2 * π * I * (1 / 2 + τ) * m)) = (-1) ^ m * n27_R τ ^ (2 * m) := by
  rw [n27_f_neg_one_pow_neg, n27_R, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma n27_f_e_a1 (τ : ℂ) (m : ℕ) :
    cexp (-(2 * π * I * ((1 + τ) / 2) * m)) = (-1) ^ m * n27_R τ ^ m := by
  rw [n27_f_neg_one_pow_neg, n27_R, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; ring

lemma n27_f_e_a2 (τ : ℂ) (m : ℕ) :
    cexp (-(2 * π * I * ((1 + τ) / 2 + τ) * m)) = (-1) ^ m * n27_R τ ^ (3 * m) := by
  rw [n27_f_neg_one_pow_neg, n27_R, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma n27_f_e_c0 (τ : ℂ) (j : ℕ) : cexp (2 * π * I * j * (-τ / 2)) = n27_R τ ^ j := by
  rw [n27_R, ← Complex.exp_nat_mul]; congr 1; ring

/-- The exponent `(2jm + j − 1 − m − m²)/2` at `j = m + 1 + d`. -/
lemma n27_f_Qp_E (τ : ℂ) (m d : ℕ) :
    n27_Qp τ ((2 * ((m + 1 + d : ℕ) : ℂ) * m + ((m + 1 + d : ℕ) : ℂ) - 1 - m - m ^ 2) / 2) =
      n27_R τ ^ (m ^ 2 + 2 * m + 2 * d * m + d) := by
  rw [← n27_f_Qp_nat]; congr 1; push_cast; ring

lemma n27_f_Q0_term1 (τ : ℂ) (j m : ℕ) (hm : m < j) :
    n27_R τ * (n27_c τ j * cexp (2 * π * I * j * (-τ / 2)) *
      cexp (-(2 * π * I * (1 / 2) * m)) * n27_Qp τ ((2 * j * m + j - 1 - m - m ^ 2) / 2)) =
    -((-1) ^ j * n27_R τ ^ (2 * j ^ 2 + j) * ((-1) ^ (j - 1 - m) *
      (n27_R τ ^ ((j - 1 - m) * ((j - 1 - m) + 1)))⁻¹) / (n27_R τ ^ 2; n27_R τ ^ 2)_j) := by
  obtain ⟨d, rfl⟩ : ∃ d, j = m + 1 + d := ⟨j - 1 - m, by omega⟩
  rw [show m + 1 + d - 1 - m = d by omega, n27_f_e_c0, n27_f_e_half, n27_f_Qp_E, n27_f_c_R]
  have hR := n27_f_R_ne_zero τ
  generalize n27_R τ = r at hR ⊢
  generalize (r ^ 2; r ^ 2)_(m + 1 + d) = D
  rw [pow_add (-1 : ℂ) (m + 1) d, pow_succ]
  rcases eq_or_ne D 0 with hD | hD
  · simp [hD]
  field_simp
  ring_nf
  simp only [n27_f_neg_one_pow_mul_two, mul_one]
lemma n27_f_pre_half (τ : ℂ) :
    I * n27_Qp τ (3 / 8) * cexp (-(π * I * (1 / 2))) = cexp (-(π * I * τ / 4)) ^ 3 := by
  rw [← Complex.exp_nat_mul, n27_Qp, mul_assoc, ← Complex.exp_add, n27_f_I_mul_exp]
  congr 1; push_cast; ring

/-- `R^{1/4}·𝒬₀(½) = 𝐪₀(R)₁` (`c₀ = −τ/2`). -/
lemma n27_f_Q0_a1 (τ : ℂ) :
    cexp (-(π * I * τ / 4)) * n27_Q0 τ (-τ / 2) ((1 + τ) / 2 + -τ / 2) =
      (n27_q0vec (n27_R τ)).1 := by
  rw [show (1 + τ) / 2 + -τ / 2 = 1 / 2 by ring, n27_Q0, n27_q0vec, n27_f_pre_half,
    show ∀ X : ℂ, cexp (-(π * I * τ / 4)) * (cexp (-(π * I * τ / 4)) ^ 3 * X) = n27_R τ * X by
      intro X; rw [n27_f_R_u]; ring, ← tsum_mul_left, ← tsum_neg]
  refine tsum_congr fun j ↦ ?_
  rw [n27_psi, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  conv_rhs => rw [← Finset.sum_range_reflect]
  exact Finset.sum_congr rfl fun m hm ↦ n27_f_Q0_term1 τ j m (Finset.mem_range.1 hm)
/-- `Σ_j (−1)ʲ·t^{e_j}·g_j/(t²; t²)_j` converges when `e_j ≥ j` and `‖g_j‖ ≤ 2(j + 1)`. -/
lemma n27_f_summable_R {t : ℂ} (ht : ‖t‖ < 1) (e : ℕ → ℕ) (he : ∀ j, j ≤ e j) (g : ℕ → ℂ)
    (hg : ∀ j : ℕ, ‖g j‖ ≤ 2 * (j + 1)) :
    Summable fun j ↦ (-1) ^ j * t ^ (e j) * g j / (t ^ 2; t ^ 2)_j := by
  have ht2 : ‖t ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht (by norm_num)
  have hM := n27_f_norm_inv_qpoch_le ht2
  refine n27_f_summable_of_le ht (C := 2 * (qPochhammerInf ‖t ^ 2‖ ‖t ^ 2‖)⁻¹) fun j ↦ ?_
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, norm_pow]
  have h1 : ‖t‖ ^ e j ≤ ‖t‖ ^ j := pow_le_pow_of_le_one (norm_nonneg _) ht.le (he j)
  calc ‖t‖ ^ e j * ‖g j‖ * ‖((t ^ 2; t ^ 2)_j)⁻¹‖ ≤
        ‖t‖ ^ j * (2 * (j + 1)) * (qPochhammerInf ‖t ^ 2‖ ‖t ^ 2‖)⁻¹ := by
        gcongr
        · exact hg j
        · exact hM j
    _ = _ := by ring

lemma n27_f_summable_N3 (hτ : τ.im < 0) :
    Summable fun j : ℕ ↦ (-1) ^ j * n27_R τ ^ (2 * j ^ 2) * (n27_R τ ^ 3) ^ j /
      (n27_R τ ^ 2; n27_R τ ^ 2)_j := by
  refine (n27_f_summable_R (n27_f_norm_R_lt_one hτ) (fun j ↦ 2 * j ^ 2 + 3 * j)
    (fun j ↦ by nlinarith) (fun _ ↦ 1) (fun j ↦ ?_)).congr fun j ↦ ?_
  · simp only [norm_one]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  · ring

lemma n27_f_summable_G0 (hτ : τ.im < 0) :
    Summable fun j : ℕ ↦ (-1) ^ j * n27_R τ ^ (2 * j ^ 2 + 3 * j) * n27_psi (n27_R τ) (j + 1) /
      (n27_R τ ^ 2; n27_R τ ^ 2)_j := by
  refine (n27_f_summable_R (n27_f_norm_R_lt_one hτ) (fun j ↦ j ^ 2 + 2 * j)
    (fun j ↦ by nlinarith) (fun j ↦ n27_R τ ^ (j * (j + 1)) * n27_psi (n27_R τ) (j + 1))
    (fun j ↦ ?_)).congr fun j ↦ ?_
  · rw [n27_psi, Finset.mul_sum]
    refine (n27_f_norm_sum_le_card fun n hn ↦ ?_).trans ?_
    · have hn := Finset.mem_range.1 hn
      rw [mul_left_comm, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact n27_f_norm_pow_mul_inv_le (n27_f_R_ne_zero τ) (n27_f_norm_R_lt_one hτ).le
        (Nat.mul_le_mul (by omega) (by omega))
    · simp only [Finset.card_range]
      push_cast
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
  · ring

lemma n27_f_summable_G1 (hτ : τ.im < 0) :
    Summable fun j : ℕ ↦ (-1) ^ j * n27_R τ ^ (2 * j ^ 2 + 3 * j) *
      (n27_th (n27_R τ) (j + 1) - 1) / (n27_R τ ^ 2; n27_R τ ^ 2)_j := by
  refine (summable_mul_left_iff (n27_f_R_ne_zero τ)).1 ?_
  refine (n27_f_summable_R (n27_f_norm_R_lt_one hτ) (fun j ↦ j ^ 2 + j)
    (fun j ↦ by nlinarith) (fun j ↦ n27_R τ ^ ((j + 1) ^ 2) * (n27_th (n27_R τ) (j + 1) - 1))
    (fun j ↦ ?_)).congr fun j ↦ ?_
  · rw [n27_f_th_range, add_sub_cancel_left, mul_left_comm, Finset.mul_sum, norm_mul,
      Complex.norm_ofNat]
    gcongr
    refine (n27_f_norm_sum_le_card fun n hn ↦ ?_).trans ?_
    · have hn := Finset.mem_range.1 hn
      exact n27_f_norm_pow_mul_inv_le (n27_f_R_ne_zero τ) (n27_f_norm_R_lt_one hτ).le
        (Nat.pow_le_pow_left (by omega) 2)
    · simp
  · ring
lemma n27_f_Q0_term2 (τ : ℂ) (j m : ℕ) (hm : m < j) :
    n27_R τ * (n27_c τ j * cexp (2 * π * I * j * (-τ / 2)) *
      cexp (-(2 * π * I * (1 / 2 + τ) * m)) * n27_Qp τ ((2 * j * m + j - 1 - m - m ^ 2) / 2)) =
    (-1) ^ j * n27_R τ ^ (2 * j ^ 2 + 3 * j) / (n27_R τ ^ 2; n27_R τ ^ 2)_j *
      ((-1) ^ (j - 1 - m + 1) * (n27_R τ ^ ((j - 1 - m + 1) * ((j - 1 - m + 1) + 1)))⁻¹) := by
  obtain ⟨d, rfl⟩ : ∃ d, j = m + 1 + d := ⟨j - 1 - m, by omega⟩
  rw [show m + 1 + d - 1 - m = d by omega, n27_f_e_c0, n27_f_e_half_tau, n27_f_Qp_E, n27_f_c_R]
  have hR := n27_f_R_ne_zero τ
  generalize n27_R τ = r at hR ⊢
  generalize (r ^ 2; r ^ 2)_(m + 1 + d) = D
  rw [pow_add (-1 : ℂ) (m + 1) d, pow_succ, pow_succ (-1 : ℂ) d]
  rcases eq_or_ne D 0 with hD | hD
  · simp [hD]
  field_simp
  ring_nf
  simp only [n27_f_neg_one_pow_mul_two, mul_one]

lemma n27_f_pre_half_tau (τ : ℂ) :
    I * n27_Qp τ (3 / 8) * cexp (-(π * I * (1 / 2 + τ))) = cexp (-(π * I * τ / 4)) ^ 7 := by
  rw [← Complex.exp_nat_mul, n27_Qp, mul_assoc, ← Complex.exp_add, n27_f_I_mul_exp]
  congr 1; push_cast; ring

/-- `R^{5/4}·𝒬₀(½ + τ) + R²·𝔑(R³) = 𝐪₀(R)₂` (`c₀ = −τ/2`). -/
lemma n27_f_Q0_a2 (hτ : τ.im < 0) :
    cexp (-(π * I * τ / 4)) ^ 5 * n27_Q0 τ (-τ / 2) ((1 + τ) / 2 + τ + -τ / 2) +
      n27_R τ ^ 2 * n27_frN (n27_R τ) (n27_R τ ^ 3) = (n27_q0vec (n27_R τ)).2 := by
  rw [show (1 + τ) / 2 + τ + -τ / 2 = 1 / 2 + τ by ring, n27_Q0, n27_q0vec, n27_frN,
    n27_f_pre_half_tau,
    show ∀ X : ℂ, cexp (-(π * I * τ / 4)) ^ 5 * (cexp (-(π * I * τ / 4)) ^ 7 * X) =
      n27_R τ ^ 2 * (n27_R τ * X) by intro X; rw [n27_f_R_u]; ring,
    ← tsum_mul_left (a := n27_R τ)]
  have hj : ∀ j : ℕ, n27_R τ * ∑ m ∈ Finset.range j, n27_c τ j *
      cexp (2 * π * I * j * (-τ / 2)) * cexp (-(2 * π * I * (1 / 2 + τ) * m)) *
        n27_Qp τ ((2 * j * m + j - 1 - m - m ^ 2) / 2) =
      (-1) ^ j * n27_R τ ^ (2 * j ^ 2 + 3 * j) * n27_psi (n27_R τ) (j + 1) /
        (n27_R τ ^ 2; n27_R τ ^ 2)_j -
      (-1) ^ j * n27_R τ ^ (2 * j ^ 2) * (n27_R τ ^ 3) ^ j / (n27_R τ ^ 2; n27_R τ ^ 2)_j := by
    intro j
    rw [n27_psi, Finset.sum_range_succ']
    have hs : ∀ X : ℂ, (-1) ^ j * n27_R τ ^ (2 * j ^ 2 + 3 * j) *
        (X + (-1) ^ 0 * (n27_R τ ^ (0 * (0 + 1)))⁻¹) / (n27_R τ ^ 2; n27_R τ ^ 2)_j -
        (-1) ^ j * n27_R τ ^ (2 * j ^ 2) * (n27_R τ ^ 3) ^ j / (n27_R τ ^ 2; n27_R τ ^ 2)_j =
        (-1) ^ j * n27_R τ ^ (2 * j ^ 2 + 3 * j) / (n27_R τ ^ 2; n27_R τ ^ 2)_j * X := by
      intro X; simp only [pow_zero, zero_mul, inv_one, mul_one]; ring
    rw [hs, Finset.mul_sum, Finset.mul_sum]
    conv_rhs => rw [← Finset.sum_range_reflect]
    exact Finset.sum_congr rfl fun m hm ↦ n27_f_Q0_term2 τ j m (Finset.mem_range.1 hm)
  rw [tsum_congr hj, Summable.tsum_sub (n27_f_summable_G0 hτ) (n27_f_summable_N3 hτ)]
  ring
lemma n27_f_Q1_term1 (τ : ℂ) (j m : ℕ) (hm : m < j) :
    n27_R τ * ((-1) ^ j * n27_c τ j * (-1) ^ m * cexp (-(2 * π * I * ((1 + τ) / 2) * m)) *
      n27_Qp τ ((2 * j * m + j - 1 - m - m ^ 2) / 2)) =
    (-1) ^ j * n27_R τ ^ (2 * j ^ 2 + j) / (n27_R τ ^ 2; n27_R τ ^ 2)_j *
      (n27_R τ ^ ((j - 1 - m + 1) ^ 2))⁻¹ := by
  obtain ⟨d, rfl⟩ : ∃ d, j = m + 1 + d := ⟨j - 1 - m, by omega⟩
  rw [show m + 1 + d - 1 - m = d by omega, n27_f_e_a1, n27_f_Qp_E, n27_f_c_R]
  have hR := n27_f_R_ne_zero τ
  generalize n27_R τ = r at hR ⊢
  generalize (r ^ 2; r ^ 2)_(m + 1 + d) = D
  rcases eq_or_ne D 0 with hD | hD
  · simp [hD]
  field_simp
  ring_nf
  simp only [n27_f_neg_one_pow_mul_two, mul_one]

lemma n27_f_Q1_term2 (τ : ℂ) (j m : ℕ) (hm : m < j) :
    (-1) ^ j * n27_c τ j * (-1) ^ m * cexp (-(2 * π * I * ((1 + τ) / 2 + τ) * m)) *
      n27_Qp τ ((2 * j * m + j - 1 - m - m ^ 2) / 2) =
    (-1) ^ j * n27_R τ ^ (2 * j ^ 2 + 3 * j) / (n27_R τ ^ 2; n27_R τ ^ 2)_j *
      (n27_R τ ^ ((j - 1 - m + 1 + 1) ^ 2))⁻¹ := by
  obtain ⟨d, rfl⟩ : ∃ d, j = m + 1 + d := ⟨j - 1 - m, by omega⟩
  rw [show m + 1 + d - 1 - m = d by omega, n27_f_e_a2, n27_f_Qp_E, n27_f_c_R]
  have hR := n27_f_R_ne_zero τ
  generalize n27_R τ = r at hR ⊢
  generalize (r ^ 2; r ^ 2)_(m + 1 + d) = D
  rcases eq_or_ne D 0 with hD | hD
  · simp [hD]
  field_simp
  ring_nf
  simp only [n27_f_neg_one_pow_mul_two, mul_one]

lemma n27_f_pre_a1 (τ : ℂ) :
    n27_Qp τ (3 / 8) * cexp (-(π * I * ((1 + τ) / 2))) = -I * cexp (-(π * I * τ / 4)) ^ 5 := by
  rw [← Complex.exp_nat_mul, n27_Qp, ← Complex.exp_add, n27_f_neg_I, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma n27_f_pre_a2 (τ : ℂ) :
    n27_Qp τ (3 / 8) * cexp (-(π * I * ((1 + τ) / 2 + τ))) =
      -I * cexp (-(π * I * τ / 4)) ^ 9 := by
  rw [← Complex.exp_nat_mul, n27_Qp, ← Complex.exp_add, n27_f_neg_I, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- `𝒬₁(a₁) = i·R^{1/4}·𝐪₁(R)₁`. -/
lemma n27_f_Q1_a1 (τ : ℂ) :
    n27_Q1 τ ((1 + τ) / 2) = I * cexp (-(π * I * τ / 4)) * (n27_q1vec (n27_R τ)).1 := by
  rw [n27_Q1, n27_q1vec, n27_f_pre_a1,
    show ∀ X : ℂ, -(-I * cexp (-(π * I * τ / 4)) ^ 5) * X =
      I * cexp (-(π * I * τ / 4)) * (n27_R τ * X) by intro X; rw [n27_f_R_u]; ring,
    ← tsum_mul_left (a := n27_R τ), ← tsum_mul_left (a := (1 / 2 : ℂ))]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [n27_f_th_range,
    show ∀ X : ℂ, 1 / 2 * ((-1) ^ j * n27_R τ ^ (2 * j ^ 2 + j) * (1 + 2 * X - 1) /
      (n27_R τ ^ 2; n27_R τ ^ 2)_j) =
      (-1) ^ j * n27_R τ ^ (2 * j ^ 2 + j) / (n27_R τ ^ 2; n27_R τ ^ 2)_j * X by
      intro X; ring, Finset.mul_sum, Finset.mul_sum]
  conv_rhs => rw [← Finset.sum_range_reflect]
  exact Finset.sum_congr rfl fun m hm ↦ n27_f_Q1_term1 τ j m (Finset.mem_range.1 hm)

/-- `−𝒬₁(a₁ + τ) − i·R^{5/4}·𝔑(R³) = i·R^{1/4}·𝐪₁(R)₂`. -/
lemma n27_f_Q1_a2 (hτ : τ.im < 0) :
    -n27_Q1 τ ((1 + τ) / 2 + τ) - I * cexp (-(π * I * τ / 4)) ^ 5 *
      n27_frN (n27_R τ) (n27_R τ ^ 3) = I * cexp (-(π * I * τ / 4)) * (n27_q1vec (n27_R τ)).2 := by
  have hR := n27_f_R_ne_zero τ
  have hj : ∀ j : ℕ, n27_R τ * (1 / 2 * ((-1) ^ j * n27_R τ ^ (2 * j ^ 2 + 3 * j) *
      (n27_th (n27_R τ) (j + 1) - 1) / (n27_R τ ^ 2; n27_R τ ^ 2)_j)) -
      (-1) ^ j * n27_R τ ^ (2 * j ^ 2) * (n27_R τ ^ 3) ^ j / (n27_R τ ^ 2; n27_R τ ^ 2)_j =
      n27_R τ * ∑ m ∈ Finset.range j, (-1) ^ j * n27_c τ j * (-1) ^ m *
        cexp (-(2 * π * I * ((1 + τ) / 2 + τ) * m)) *
        n27_Qp τ ((2 * j * m + j - 1 - m - m ^ 2) / 2) := by
    intro j
    rw [n27_f_th_range, Finset.sum_range_succ',
      show ∀ X : ℂ, n27_R τ * (1 / 2 * ((-1) ^ j * n27_R τ ^ (2 * j ^ 2 + 3 * j) *
        (1 + 2 * (X + (n27_R τ ^ ((0 + 1) ^ 2))⁻¹) - 1) / (n27_R τ ^ 2; n27_R τ ^ 2)_j)) -
        (-1) ^ j * n27_R τ ^ (2 * j ^ 2) * (n27_R τ ^ 3) ^ j / (n27_R τ ^ 2; n27_R τ ^ 2)_j =
        n27_R τ * ((-1) ^ j * n27_R τ ^ (2 * j ^ 2 + 3 * j) / (n27_R τ ^ 2; n27_R τ ^ 2)_j * X) by
        intro X
        generalize (n27_R τ ^ 2; n27_R τ ^ 2)_j = D
        field_simp
        ring]
    congr 1
    rw [Finset.mul_sum]
    conv_lhs => rw [← Finset.sum_range_reflect]
    exact (Finset.sum_congr rfl fun m hm ↦ n27_f_Q1_term2 τ j m (Finset.mem_range.1 hm)).symm
  have hsum : Summable fun j : ℕ ↦ n27_R τ * (1 / 2 * ((-1) ^ j *
      n27_R τ ^ (2 * j ^ 2 + 3 * j) * (n27_th (n27_R τ) (j + 1) - 1) /
        (n27_R τ ^ 2; n27_R τ ^ 2)_j)) :=
    ((n27_f_summable_G1 hτ).mul_left (1 / 2)).mul_left _
  have h1 := (Summable.tsum_sub hsum (n27_f_summable_N3 hτ)).symm
  rw [tsum_congr hj, tsum_mul_left, tsum_mul_left, tsum_mul_left] at h1
  rw [n27_Q1, n27_q1vec, n27_f_pre_a2, n27_frN]
  rw [n27_f_R_u] at h1 ⊢
  linear_combination (I * cexp (-(π * I * τ / 4)) ^ 5) * h1
/-! ### Assembly -/

/-- The braces of Theorem 38 at `(a₁, c₀) = ((1 + τ)/2, −τ/2)`: the first component of the braces
of Theorem 40. -/
lemma n27_f_T38_a1 (hτ : τ.im < 0) :
    n27_T38 τ (-τ / 2) ((1 + τ) / 2) =
      n27_Lam τ * (n27_nvec (n27_R τ)).1 - I / (-n27_P τ; n27_P τ ^ 2)_∞ * (n27_q0vec (n27_R τ)).1 +
        I * cexp (-(π * I * τ / 4)) * n27_CP τ * (n27_q1vec (n27_R τ)).1 := by
  have h1 : n27_mu τ ((1 + τ) / 2 + -τ / 2) = n27_mu τ (1 / 2) := by congr 1; ring
  have h2 : n27_mu τ ((1 + τ) / 2 - 1 / 2) =
      1 / 2 * cexp (-(π * I * τ / 4)) * ((I * τ) ^ (-(1 / 2) : ℂ) + I) := by
    rw [← n27_f_mu_half_tau hτ]; congr 1; ring
  have h3 := n27_f_Q0_a1 τ
  have h4 := n27_f_Q1_a1 τ
  rw [n27_T38, n27_f_om hτ, n27_f_NQ_a1, n27_f_rhat_a1 hτ, n27_f_Cof_a1 hτ, n27_f_Eof_a1 hτ, h1,
    h2, h4, ← h3, n27_Lam, n27_nvec, n27_f_S_th hτ, n27_f_cpow hτ, n27_CP]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The braces of Theorem 38 at `(a₁ + τ, −τ/2)`: the second component of the braces of
Theorem 40. -/
lemma n27_f_T38_a2 (hτ : τ.im < 0) :
    n27_T38 τ (-τ / 2) ((1 + τ) / 2 + τ) =
      n27_Lam τ * (n27_nvec (n27_R τ)).2 - I / (-n27_P τ; n27_P τ ^ 2)_∞ * (n27_q0vec (n27_R τ)).2 +
        I * cexp (-(π * I * τ / 4)) * n27_CP τ * (n27_q1vec (n27_R τ)).2 := by
  have h2 : n27_mu τ (τ / 2) =
      1 / 2 * cexp (-(π * I * τ / 4)) * ((I * τ) ^ (-(1 / 2) : ℂ) + I) := n27_f_mu_half_tau hτ
  have h3 := n27_f_Q0_a2 hτ
  have h4 := n27_f_Q1_a2 hτ
  rw [n27_T38, n27_f_om hτ, n27_f_NQ_a2, n27_f_rhat_a2 hτ, n27_f_Cof_a2 hτ, n27_f_Eof_a2 hτ,
    n27_f_mu_a2 hτ, n27_f_mu_b2 hτ, h2, ← h3,
    show I * cexp (-(π * I * τ / 4)) * n27_CP τ * (n27_q1vec (n27_R τ)).2 =
      n27_CP τ * (I * cexp (-(π * I * τ / 4)) * (n27_q1vec (n27_R τ)).2) by ring,
    ← h4, n27_Lam, n27_nvec, n27_f_S_th hτ, n27_f_cpow hτ, n27_CP, n27_f_R_u]
  ring_nf
  rw [Complex.I_sq]
  ring
/-- The insertion of the values at the fixed point into the braces of Theorem 38 of v56 (proof of
Theorem 40 of v59), unconditionally: with `w̃ = −1` (`c₀ = −τ/2`), `a₁ = (1 + τ)/2`,
`ν•(b·{T38 at a₁}, b·{T38 at a₁ + τ}) = ν·b·{Λ·𝐧(R) − i·𝐪₀(R)/(−P; P²)_∞ + i·R^{1/4}·C(P)·𝐪₁(R)}`.
This is the series/Mordell part of Theorem 40; with Theorem 38 it gives `n27_f_theorem40`. -/
theorem n27_f_T38_fixed (hτ : τ.im < 0) :
    n27_nu τ • (n27_b τ * n27_T38 τ (-τ / 2) ((1 + τ) / 2),
      n27_b τ * n27_T38 τ (-τ / 2) ((1 + τ) / 2 + τ)) = n27_T40 τ := by
  rw [n27_T40, n27_f_T38_a1 hτ, n27_f_T38_a2 hτ]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul] <;> ring

/-- **Theorem 40 of v59**, given Theorem 38 of v56 at `c₀ = −τ/2` (`w̃ = −1`, line `η = −¼`):
for `Im τ < 0`, `N = ν·b·{Λ·𝐧(R) − i·𝐪₀(R)/(−P; P²)_∞ + i·R^{1/4}·C(P)·𝐪₁(R)}`.

Scope: the whole statement of Theorem 40, with Theorem 38 of v56 (the reduced form of the kernel
integral `J(a₁/b; −1)` at `c₀ = −τ/2`, for all `a₁`) as the hypothesis `h38`; everything else
(Lemma P12, the shift rule (M2), the values at the fixed point, the single sums with the weights
`ψ` and `θ`) is proved (`n27_f_T38_fixed`). Conditional theorem, not tagged. -/
theorem n27_f_theorem40 {τ : ℂ} (hτ : τ.im < 0)
    (h38 : ∀ a₁ : ℂ, n27_J τ (-1) (-(1 / 4)) (a₁ / n27_b τ) =
      n27_b τ * n27_T38 τ (-τ / 2) a₁) :
    n27_N τ = n27_T40 τ := by
  rw [n27_N, h38, h38, n27_f_T38_fixed hτ]
end MockTheta.N27
