module

public import MockTheta.N77N9Ends
import Mathlib.Tactic

/-!
# v277 Lemma P379 (b): the upper end of Cohen's sum, the series `Ψ̂`

`h_k(τ) = a_k(e^{−τ})` (`n77_n9_h`) is holomorphic on `|τ| ≤ 1/(4(k+1))` with `|h_k| ≤ ρ^k`,
`ρ = (2/3)e^{1/8} < 1` (`n77_n9_h_bound`), so `|[τ^j]h_k| ≤ ρ^k(4(k+1))^j` and
`ψ_j = Σ_k[τ^j]h_k` converges absolutely; `Ψ̂_J(τ) = Σ_{j<J}ψ_jτ^j = Σ_k T_J h_k(τ)`.
With `x = 4(k+1)|τ|`: `|h_k − T_J h_k| ≤ 2ρ^k x^J` for `x ≤ 1/2`, and
`|T_J h_k| ≤ J2^Jρ^k x^J` for `x > 1/2` (`n77_n9_h_rem`, `n77_n9_T_big`).
At `τ = 2πi/N`, `N = 2M`, `K = ⌈M/2⌉`: `|Σ_{k<K} a_k(ζ) − Ψ̂_J(τ)| ≤ C_J N^{−J}`
(`n77_n9_P379b`).
-/

@[expose] public section

open Finset Complex Metric QSeries.Analytic
open scoped QTheory Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.N6 MockTheta.N55 MockTheta.RK

/-- `h_k(τ) = a_k(e^{−τ})`. -/
def n77_n9_h (k : ℕ) (τ : ℂ) : ℂ := n55d_am (cexp (-τ)) k

/-- `ψ_j = Σ_k [τ^j]h_k`. -/
def n77_n9_pc (j : ℕ) : ℂ := ∑' k, taylorCoeff (n77_n9_h k) j

/-- `Ψ̂_J(τ) = Σ_{j<J} ψ_jτ^j`. -/
def n77_n9_psiHat (J : ℕ) (τ : ℂ) : ℂ := ∑ j ∈ range J, n77_n9_pc j * τ ^ j

/-- `ρ = (2/3)e^{1/8}`. -/
def n77_n9_rho : ℝ := Real.exp (1 / 8) * (2 / 3)

lemma n77_n9_rho_pos : 0 < n77_n9_rho := by unfold n77_n9_rho; positivity

lemma n77_n9_rho_lt : n77_n9_rho < 1 := by
  have h1 : Real.exp (1 / 8) < 3 / 2 := by
    by_contra h
    push Not at h
    have h8 : (3 / 2 : ℝ) ^ 8 ≤ Real.exp (1 / 8) ^ 8 := pow_le_pow_left₀ (by norm_num) h 8
    rw [← Real.exp_nat_mul] at h8
    norm_num at h8
    linarith [Real.exp_one_lt_d9]
  unfold n77_n9_rho; linarith

lemma n77_n9_h_eq (k : ℕ) (τ : ℂ) : n77_n9_h k τ =
    (-1) ^ k * cexp (-τ) ^ (k * (k + 1) / 2) / ∏ i ∈ range k, (1 + cexp (-τ) ^ (i + 1)) := by
  rw [n77_n9_h, n55d_am, n77_n9_P_eq]

lemma n77_n9_exp_pow (τ : ℂ) (n : ℕ) : cexp (-τ) ^ n = cexp (-((n : ℂ) * τ)) := by
  rw [← Complex.exp_nat_mul]; ring_nf

lemma n77_n9_one_add_exp {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) : 3 / 2 ≤ ‖1 + cexp w‖ := by
  have h := Complex.norm_exp_sub_one_le (by linarith : ‖w‖ ≤ 1)
  have h2 := norm_sub_le (1 + cexp w) (cexp w - 1)
  rw [show 1 + cexp w - (cexp w - 1) = 2 by ring, Complex.norm_two] at h2
  linarith

lemma n77_n9_tri_real (k : ℕ) : ((k * (k + 1) / 2 : ℕ) : ℝ) = k * (k + 1) / 2 := by
  have : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (Nat.even_mul_succ_self k).two_dvd
  have h : ((k * (k + 1) / 2 : ℕ) : ℝ) * 2 = k * (k + 1) := by exact_mod_cast this
  linarith

/-- On `|τ| ≤ 1/(4(k+1))`: the denominator of `h_k` does not vanish and `|h_k(τ)| ≤ ρ^k`. -/
lemma n77_n9_h_bound {k : ℕ} {τ : ℂ} (hτ : ‖τ‖ ≤ 1 / (4 * (k + 1))) :
    (∏ i ∈ range k, (1 + cexp (-τ) ^ (i + 1))) ≠ 0 ∧ ‖n77_n9_h k τ‖ ≤ n77_n9_rho ^ k := by
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hP : (3 / 2 : ℝ) ^ k ≤ ‖∏ i ∈ range k, (1 + cexp (-τ) ^ (i + 1))‖ := by
    rw [norm_prod]
    calc (3 / 2 : ℝ) ^ k = ∏ _i ∈ range k, (3 / 2 : ℝ) := by rw [prod_const, card_range]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i hi ↦ by
          have hi' : (i + 1 : ℝ) ≤ k := by exact_mod_cast mem_range.1 hi
          rw [n77_n9_exp_pow]
          refine n77_n9_one_add_exp ?_
          rw [norm_neg, norm_mul, Complex.norm_natCast]
          push_cast
          calc ((i : ℝ) + 1) * ‖τ‖ ≤ k * (1 / (4 * (k + 1))) :=
                mul_le_mul hi' hτ (norm_nonneg _) (by positivity)
            _ ≤ 1 / 4 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hP0 : 0 < ‖∏ i ∈ range k, (1 + cexp (-τ) ^ (i + 1))‖ := lt_of_lt_of_le (by positivity) hP
  refine ⟨norm_pos_iff.1 hP0, ?_⟩
  have hN : ‖cexp (-τ) ^ (k * (k + 1) / 2)‖ ≤ Real.exp (1 / 8) ^ k := by
    rw [n77_n9_exp_pow, Complex.norm_exp, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ((re_le_norm _).trans ?_)
    rw [norm_neg, norm_mul, Complex.norm_natCast, n77_n9_tri_real]
    calc (k : ℝ) * (k + 1) / 2 * ‖τ‖ ≤ k * (k + 1) / 2 * (1 / (4 * (k + 1))) :=
          mul_le_mul_of_nonneg_left hτ (by positivity)
      _ = k * (1 / 8) := by field_simp; ring
  rw [n77_n9_h_eq, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    div_le_iff₀ hP0]
  calc ‖cexp (-τ) ^ (k * (k + 1) / 2)‖ ≤ Real.exp (1 / 8) ^ k := hN
    _ = n77_n9_rho ^ k * (3 / 2) ^ k := by
        rw [n77_n9_rho, ← mul_pow]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hP (pow_nonneg n77_n9_rho_pos.le k)

lemma n77_n9_h_diffOn (k : ℕ) :
    DifferentiableOn ℂ (n77_n9_h k) (closedBall 0 (1 / (4 * (k + 1)))) := by
  intro τ hτ
  have hne := (n77_n9_h_bound (mem_closedBall_zero_iff.1 hτ)).1
  have e : n77_n9_h k = fun τ ↦
      (-1) ^ k * cexp (-τ) ^ (k * (k + 1) / 2) / ∏ i ∈ range k, (1 + cexp (-τ) ^ (i + 1)) :=
    funext (n77_n9_h_eq k)
  rw [e]
  have h1 : DifferentiableAt ℂ (fun τ : ℂ ↦ (-1 : ℂ) ^ k * cexp (-τ) ^ (k * (k + 1) / 2)) τ := by
    fun_prop
  have h2 : DifferentiableAt ℂ (fun τ : ℂ ↦ ∏ i ∈ range k, (1 + cexp (-τ) ^ (i + 1))) τ := by
    fun_prop
  exact (h1.div h2 hne).differentiableWithinAt

lemma n77_n9_h_bound_ball (k : ℕ) :
    ∀ z ∈ closedBall (0 : ℂ) (1 / (4 * (k + 1))), ‖n77_n9_h k z‖ ≤ n77_n9_rho ^ k :=
  fun _ hz ↦ (n77_n9_h_bound (mem_closedBall_zero_iff.1 hz)).2

/-- `|[τ^j]h_k| ≤ ρ^k(4(k+1))^j`. -/
lemma n77_n9_h_coeff (k j : ℕ) :
    ‖taylorCoeff (n77_n9_h k) j‖ ≤ n77_n9_rho ^ k * (4 * (k + 1)) ^ j := by
  have h := n77_n9_coeff_le (by positivity) (n77_n9_h_diffOn k) (n77_n9_h_bound_ball k) j
  rwa [one_div, inv_pow, div_inv_eq_mul] at h

/-- `|h_k − T_J h_k| ≤ 2ρ^k(4(k+1)|τ|)^J` for `4(k+1)|τ| ≤ 1/2`. -/
lemma n77_n9_h_small {k : ℕ} (J : ℕ) {τ : ℂ} (hτ : 4 * (k + 1) * ‖τ‖ ≤ 1 / 2) :
    ‖n77_n9_h k τ - n77_n9_T (n77_n9_h k) J τ‖ ≤
      2 * n77_n9_rho ^ k * (4 * (k + 1) * ‖τ‖) ^ J := by
  have hk : (0 : ℝ) < 4 * (k + 1) := by positivity
  have hz : ‖τ‖ ≤ 1 / (4 * (k + 1)) / 2 := by
    rw [div_div, le_div_iff₀ (by positivity)]; linarith
  have h := n77_n9_taylor_rem_ball (by positivity) (n77_n9_h_diffOn k) (n77_n9_h_bound_ball k)
    J hz
  rwa [show ‖τ‖ / (1 / (4 * ((k : ℝ) + 1))) = 4 * (k + 1) * ‖τ‖ by field_simp] at h

/-- `|T_J h_k(τ)| ≤ J2^Jρ^k x^J` for `x = 4(k+1)|τ| > 1/2`. -/
lemma n77_n9_T_big {k : ℕ} (J : ℕ) {τ : ℂ} (hx : 1 / 2 < 4 * (k + 1) * ‖τ‖) :
    ‖n77_n9_T (n77_n9_h k) J τ‖ ≤ J * 2 ^ J * n77_n9_rho ^ k * (4 * (k + 1) * ‖τ‖) ^ J := by
  have hr := n77_n9_rho_pos.le
  unfold n77_n9_T
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ range J, ‖taylorCoeff (n77_n9_h k) j * τ ^ j‖ ≤
        ∑ j ∈ range J, n77_n9_rho ^ k * (2 ^ J * (4 * (k + 1) * ‖τ‖) ^ J) :=
      sum_le_sum fun j hj ↦ by
        rw [norm_mul, norm_pow]
        calc ‖taylorCoeff (n77_n9_h k) j‖ * ‖τ‖ ^ j ≤
            n77_n9_rho ^ k * (4 * (k + 1)) ^ j * ‖τ‖ ^ j :=
              mul_le_mul_of_nonneg_right (n77_n9_h_coeff k j) (by positivity)
          _ = n77_n9_rho ^ k * (4 * (k + 1) * ‖τ‖) ^ j := by
              rw [mul_pow (4 * ((k : ℝ) + 1)) ‖τ‖ j]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (n77_n9_pow_le hx (mem_range.1 hj))
              (pow_nonneg hr k)
    _ = J * 2 ^ J * n77_n9_rho ^ k * (4 * (k + 1) * ‖τ‖) ^ J := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- The remainder for every `τ`: if `|h_k(τ)| ≤ r^k` whenever `x = 4(k+1)|τ| > 1/2`, then
`|h_k(τ) − T_J h_k(τ)| ≤ (2 + 2^J + J2^J)r^k x^J`. -/
lemma n77_n9_h_rem (J k : ℕ) (τ : ℂ) {r : ℝ} (hr : n77_n9_rho ≤ r)
    (hbig : 1 / 2 < 4 * (k + 1) * ‖τ‖ → ‖n77_n9_h k τ‖ ≤ r ^ k) :
    ‖n77_n9_h k τ - n77_n9_T (n77_n9_h k) J τ‖ ≤
      (2 + 2 ^ J + J * 2 ^ J) * r ^ k * (4 * (k + 1) * ‖τ‖) ^ J := by
  have hr0 := n77_n9_rho_pos.le
  have hrk : n77_n9_rho ^ k ≤ r ^ k := pow_le_pow_left₀ hr0 hr k
  have hrk0 : 0 ≤ r ^ k := (pow_nonneg hr0 k).trans hrk
  set x := 4 * (k + 1) * ‖τ‖ with hx
  have hx0 : 0 ≤ x := by positivity
  have hxJ : 0 ≤ x ^ J := pow_nonneg hx0 J
  by_cases hxs : x ≤ 1 / 2
  · calc _ ≤ 2 * n77_n9_rho ^ k * x ^ J := n77_n9_h_small J hxs
      _ ≤ 2 * r ^ k * x ^ J := by gcongr
      _ ≤ _ := by
          have : 0 ≤ (2 ^ J + J * 2 ^ J) * r ^ k * x ^ J := by positivity
          nlinarith
  · push Not at hxs
    have h1 := hbig hxs
    have h2 := n77_n9_T_big J hxs
    have h3 : 1 ≤ 2 ^ J * x ^ J := by
      rw [← mul_pow]; exact one_le_pow₀ (by linarith)
    calc _ ≤ ‖n77_n9_h k τ‖ + ‖n77_n9_T (n77_n9_h k) J τ‖ := norm_sub_le _ _
      _ ≤ r ^ k * (2 ^ J * x ^ J) + J * 2 ^ J * r ^ k * x ^ J := by
          gcongr
          · nlinarith
          · exact h2.trans (by gcongr)
      _ ≤ _ := by
          have : 0 ≤ 2 * r ^ k * x ^ J := by positivity
          nlinarith

lemma n77_n9_pc_summable (j : ℕ) : Summable (fun k ↦ taylorCoeff (n77_n9_h k) j) := by
  refine Summable.of_norm_bounded
    (((n77_n9_summable_shift n77_n9_rho_pos n77_n9_rho_lt j 1).mul_left (4 ^ j))) fun k ↦ ?_
  refine (n77_n9_h_coeff k j).trans (le_of_eq ?_)
  push_cast; rw [mul_pow]; ring

lemma n77_n9_T_summable (J : ℕ) (τ : ℂ) : Summable (fun k ↦ n77_n9_T (n77_n9_h k) J τ) :=
  summable_sum fun j _ ↦ (n77_n9_pc_summable j).mul_right _

/-- `Ψ̂_J(τ) = Σ_k T_J h_k(τ)`. -/
lemma n77_n9_psiHat_eq (J : ℕ) (τ : ℂ) :
    n77_n9_psiHat J τ = ∑' k, n77_n9_T (n77_n9_h k) J τ := by
  unfold n77_n9_psiHat n77_n9_T n77_n9_pc
  rw [Summable.tsum_finsetSum fun j _ ↦ (n77_n9_pc_summable j).mul_right _]
  exact sum_congr rfl fun j _ ↦ (tsum_mul_right).symm

/-- `r₀ = max(ρ, √2/2, e^{−1/16}) < 1`. -/
def n77_n9_r : ℝ := max n77_n9_rho (max (√2 / 2) (Real.exp (-(1 / 16))))

lemma n77_n9_r_pos : 0 < n77_n9_r := lt_max_of_lt_left n77_n9_rho_pos

lemma n77_n9_r_lt : n77_n9_r < 1 := by
  have h2 : √2 / 2 < 1 := by
    rw [div_lt_one (by norm_num)]
    calc √2 < √4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h3 : Real.exp (-(1 / 16)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  exact max_lt n77_n9_rho_lt (max_lt h2 h3)

lemma n77_n9_rho_le_r : n77_n9_rho ≤ n77_n9_r := le_max_left _ _

/-- Splitting a partial sum against a tail. -/
lemma n77_n9_split_bound {a b : ℕ → ℂ} {w : ℕ → ℝ} (K : ℕ) (hw : Summable w)
    (ha : ∀ k < K, ‖a k‖ ≤ w k) (hb : ∀ k, K ≤ k → ‖b k‖ ≤ w k) :
    ‖∑ k ∈ range K, a k - ∑' k, b (k + K)‖ ≤ ∑' k, w k := by
  have hw0 : ∀ k, K ≤ k → 0 ≤ w k := fun k hk ↦ (norm_nonneg _).trans (hb k hk)
  have hwK : Summable (fun k ↦ w (k + K)) := (summable_nat_add_iff K).2 hw
  have hbK : ‖∑' k, b (k + K)‖ ≤ ∑' k, w (k + K) :=
    tsum_of_norm_bounded hwK.hasSum fun k ↦ hb _ (by omega)
  rw [← hw.sum_add_tsum_nat_add K]
  refine (norm_sub_le _ _).trans (add_le_add ?_ hbK)
  exact (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ha k (mem_range.1 hk))

/-- `|a_k(ζ)| ≤ (√2/2)^k` at `ζ = e(−1/N)` for `2k ≤ M`. -/
lemma n77_n9_am_root_le {M k : ℕ} (hM : 0 < M) (hk : 2 * k ≤ M) :
    ‖n55d_am (cexp (-(2 * π * I) / (2 * M))) k‖ ≤ (√2 / 2) ^ k := by
  have hs : (0 : ℝ) < √2 := by positivity
  have hP : √2 ^ k ≤ ‖∏ i ∈ range k, (1 + cexp (-(2 * π * I) / (2 * M)) ^ (i + 1))‖ := by
    rw [norm_prod]
    calc √2 ^ k = ∏ _i ∈ range k, √2 := by rw [prod_const, card_range]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ hs.le) fun i hi ↦ by
          have hi' := mem_range.1 hi
          rw [show cexp (-(2 * π * I) / (2 * M)) = n77_c9_z M from rfl,
            n77_c9_norm_one_add (by omega)]
          exact n77_c9_cos_ge hM (by omega)
  have hP0 : 0 < ‖∏ i ∈ range k, (1 + cexp (-(2 * π * I) / (2 * M)) ^ (i + 1))‖ :=
    lt_of_lt_of_le (by positivity) hP
  rw [n55d_am, n77_n9_P_eq, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    show cexp (-(2 * π * I) / (2 * M)) = n77_c9_z M from rfl, n77_c9_norm_z_pow,
    div_le_iff₀ (by rwa [show cexp (-(2 * π * I) / (2 * M)) = n77_c9_z M from rfl] at hP0)]
  have e : (√2 / 2) ^ k * √2 ^ k = 1 := by
    rw [← mul_pow, show √2 / 2 * √2 = 1 by
      rw [div_mul_eq_mul_div, Real.mul_self_sqrt (by norm_num)]; norm_num, one_pow]
  calc (1 : ℝ) = (√2 / 2) ^ k * √2 ^ k := e.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact hP) (by positivity)

lemma n77_n9_h_root (M k : ℕ) :
    n77_n9_h k (2 * π * I / (2 * M)) = n55d_am (cexp (-(2 * π * I) / (2 * M))) k := by
  rw [n77_n9_h, neg_div]

/-- **Lemma P379 (b)**: `|Σ_{k<K} a_k(ζ) − Ψ̂_J(τ)| ≤ C_J N^{−J}`, `K = ⌈M/2⌉`. -/
theorem n77_n9_P379b (J : ℕ) : ∃ C : ℝ, ∀ M : ℕ, 0 < M →
    ‖∑ k ∈ range ((M + 1) / 2), n55d_am (cexp (-(2 * π * I) / (2 * M))) k -
      n77_n9_psiHat J (2 * π * I / (2 * M))‖ ≤ C / ((2 * M : ℕ) : ℝ) ^ J := by
  set D : ℝ := 2 + 2 ^ J + J * 2 ^ J with hD
  have hD0 : 0 ≤ D := by positivity
  have hS := n77_n9_summable_shift n77_n9_r_pos n77_n9_r_lt J 1
  set S : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ J * n77_n9_r ^ k
  refine ⟨D * (8 * π) ^ J * S, fun M hM ↦ ?_⟩
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set N : ℝ := ((2 * M : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; push_cast; positivity
  set τ : ℂ := 2 * π * I / (2 * M) with hτ
  set K := (M + 1) / 2 with hK
  have hτn : ‖τ‖ = π / M := by
    rw [hτ, norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, norm_mul, Complex.norm_natCast]
    field_simp
  have hx : ∀ k : ℕ, 4 * ((k : ℝ) + 1) * ‖τ‖ = 8 * π * ((k + 1 : ℕ) : ℝ) / N := by
    intro k; rw [hτn, hN]; push_cast; field_simp; ring
  set w : ℕ → ℝ := fun k ↦ D * (8 * π) ^ J / N ^ J * (((k + 1 : ℕ) : ℝ) ^ J * n77_n9_r ^ k)
  have hw : Summable w := hS.mul_left _
  have hwx : ∀ k : ℕ, D * n77_n9_r ^ k * (4 * ((k : ℝ) + 1) * ‖τ‖) ^ J = w k := by
    intro k; simp only [w]; rw [hx, div_pow, mul_pow]; ring
  have hdec : ∑ k ∈ range K, n55d_am (cexp (-(2 * π * I) / (2 * M))) k - n77_n9_psiHat J τ =
      ∑ k ∈ range K, (n77_n9_h k τ - n77_n9_T (n77_n9_h k) J τ) -
        ∑' k, n77_n9_T (n77_n9_h (k + K)) J τ := by
    rw [n77_n9_psiHat_eq, ← (n77_n9_T_summable J τ).sum_add_tsum_nat_add K, sum_sub_distrib]
    simp only [hτ, n77_n9_h_root]
    ring
  rw [hdec]
  refine (n77_n9_split_bound (a := fun k ↦ n77_n9_h k τ - n77_n9_T (n77_n9_h k) J τ)
    (b := fun k ↦ n77_n9_T (n77_n9_h k) J τ) K hw (fun k hk ↦ ?_) (fun k hk ↦ ?_)).trans
    (le_of_eq ?_)
  · rw [← hwx]
    refine n77_n9_h_rem J k τ n77_n9_rho_le_r fun _ ↦ ?_
    rw [hτ, n77_n9_h_root]
    refine (n77_n9_am_root_le hM (by omega)).trans ?_
    exact pow_le_pow_left₀ (by positivity) ((le_max_left _ _).trans (le_max_right _ _)) k
  · rw [← hwx]
    have hbig : 1 / 2 < 4 * ((k : ℝ) + 1) * ‖τ‖ := by
      rw [hτn]
      have hk2 : (M : ℝ) ≤ 2 * ((k : ℝ) + 1) := by
        have : M ≤ 2 * (k + 1) := by omega
        exact_mod_cast this
      rw [show 4 * ((k : ℝ) + 1) * (π / M) = 4 * ((k : ℝ) + 1) * π / M by ring,
        lt_div_iff₀ hM']
      nlinarith [Real.pi_gt_three]
    refine (n77_n9_T_big J hbig).trans ?_
    have h1 : n77_n9_rho ^ k ≤ n77_n9_r ^ k :=
      pow_le_pow_left₀ n77_n9_rho_pos.le n77_n9_rho_le_r k
    have h2 : (J : ℝ) * 2 ^ J ≤ D := by rw [hD]; nlinarith [pow_pos (two_pos (α := ℝ)) J]
    have h3 : 0 ≤ (4 * ((k : ℝ) + 1) * ‖τ‖) ^ J := by positivity
    calc (J : ℝ) * 2 ^ J * n77_n9_rho ^ k * (4 * ((k : ℝ) + 1) * ‖τ‖) ^ J ≤
        D * n77_n9_r ^ k * (4 * ((k : ℝ) + 1) * ‖τ‖) ^ J := by
          have := pow_nonneg n77_n9_rho_pos.le k
          gcongr
      _ = _ := rfl
  · simp only [w]; rw [tsum_mul_left]; ring

end MockTheta.N77
