module

public import MockTheta.N77N9P378
public import MockTheta.N77C9R
public import QSeries.Analytic.TaylorBall
public import QSeries.Analytic.TaylorCoeffZero
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic

/-!
# v277 Lemma P379 (a), (b): the two ends of Cohen's sum at `e(−1/N)`

The two formal power series of v277 in `τ` are defined through Taylor coefficients at `0`
(`QSeries.Analytic.taylorCoeff`):

* `g_m(τ) = Π_{l≤m}(1 − e^{−lτ})` (`n77_n9_g`), entire, with Taylor coefficients `0` below `τ^m`;
  `s_j = 2Σ_{m≤j}(−1)^m[τ^j]g_m` (`n77_n9_sc`), so `σ̂ = Σ_j s_jτ^j = 2Σ_m(−1)^m g_m` formally,
  and `σ̂_J(τ) = Σ_{j<J} s_jτ^j` (`n77_n9_sigHat`);
* `h_k(τ) = a_k(e^{−τ})` (`n77_n9_h`), holomorphic on `|τ| ≤ 1/(4(k+1))` with `|h_k| ≤ ρ^k`
  there (`ρ = (2/3)e^{1/8}`), so `|[τ^j]h_k| ≤ ρ^k(4(k+1))^j` and `ψ_j = Σ_k[τ^j]h_k`
  converges absolutely (`n77_n9_pc`); `Ψ̂_J(τ) = Σ_{j<J} ψ_jτ^j` (`n77_n9_psiHat`).

At `ζ = e(−1/N)`, `τ = 2πi/N`, `N = 2M`, `K = ⌈M/2⌉`, for every `J` (`n77_n9_P379a`,
`n77_n9_P379b`):

  |Σ_{m<M−K}(−1)^m(ζ; ζ)_m − ½σ̂_J(τ)| ≤ C_J N^{−J},    |Σ_{k<K} a_k(ζ) − Ψ̂_J(τ)| ≤ C_J N^{−J}.

The remainder estimate for `h_k` (`n77_n9_h_rem`) is stated for every `τ`, so that it serves
also for real `τ = t → 0+` (Lemma P379 (c)).
-/

@[expose] public section

open Finset Complex Metric QSeries.Analytic
open scoped QTheory Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.N6 MockTheta.N55 MockTheta.RK MockTheta.V189

/-! ### Generic Taylor facts -/

/-- The Taylor polynomial `T_J f(z) = Σ_{j<J}[z^j]f·z^j` at `0`. -/
def n77_n9_T (f : ℂ → ℂ) (J : ℕ) (z : ℂ) : ℂ := ∑ j ∈ range J, taylorCoeff f j * z ^ j

lemma n77_n9_taylor_rem_ball {f : ℂ → ℂ} {R B : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall 0 R)) (hB : ∀ z ∈ closedBall (0 : ℂ) R, ‖f z‖ ≤ B)
    (J : ℕ) {z : ℂ} (hz : ‖z‖ ≤ R / 2) : ‖f z - n77_n9_T f J z‖ ≤ 2 * B * (‖z‖ / R) ^ J :=
  norm_sub_taylor_le_of_sphere hR hf (fun z hz ↦ hB z (sphere_subset_closedBall hz)) J hz

/-- Cauchy's estimate for the Taylor coefficients: `|[z^n]f| ≤ B/R^n`. -/
lemma n77_n9_coeff_le {f : ℂ → ℂ} {R B : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall 0 R)) (hB : ∀ z ∈ closedBall (0 : ℂ) R, ‖f z‖ ≤ B)
    (n : ℕ) : ‖taylorCoeff f n‖ ≤ B / R ^ n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
    (hf.diffContOnCl_ball subset_rfl) (fun z hz ↦ hB z (sphere_subset_closedBall hz))
  have hn : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [taylorCoeff, norm_div, Complex.norm_natCast, div_le_iff₀ hn]
  calc ‖iteratedDeriv n f 0‖ ≤ n ! * B / R ^ n := h
    _ = B / R ^ n * n ! := by ring

/-- An entire function minus its Taylor polynomial is `O(|z|^J)` on `|z| ≤ r`. -/
lemma n77_n9_entire_rem {f : ℂ → ℂ} (hf : Differentiable ℂ f) (J : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ ≤ r → ‖f z - n77_n9_T f J z‖ ≤ C * ‖z‖ ^ J := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (2 * r)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hB' : ∀ z ∈ closedBall (0 : ℂ) (2 * r), ‖f z‖ ≤ |B| := fun z hz ↦ (hB z hz).trans
    (le_abs_self B)
  refine ⟨2 * |B| / (2 * r) ^ J, by positivity, fun z hz ↦ ?_⟩
  have h := n77_n9_taylor_rem_ball (by positivity) hf.differentiableOn hB' J
    (by linarith : ‖z‖ ≤ 2 * r / 2)
  calc _ ≤ _ := h
    _ = 2 * |B| / (2 * r) ^ J * ‖z‖ ^ J := by rw [div_pow]; field_simp

lemma n77_n9_summable_shift {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (J a : ℕ) :
    Summable (fun i : ℕ ↦ ((i + a : ℕ) : ℝ) ^ J * r ^ i) := by
  have h := (summable_nat_add_iff a).2 (summable_pow_mul_geometric_of_norm_lt_one J (r := r)
    (by rw [Real.norm_of_nonneg hr0.le]; exact hr1))
  refine (h.mul_right (r ^ a)⁻¹).congr fun i ↦ ?_
  have : r ^ a ≠ 0 := pow_ne_zero _ hr0.ne'
  simp only [pow_add]
  field_simp

/-- `x^j ≤ 2^J x^J` for `j < J`, `x > 1/2`. -/
lemma n77_n9_pow_le {x : ℝ} (hx : 1 / 2 < x) {j J : ℕ} (hj : j < J) : x ^ j ≤ 2 ^ J * x ^ J := by
  have hx0 : 0 < x := by linarith
  have h1 : (1 / 2 : ℝ) ^ (J - j) ≤ x ^ (J - j) := pow_le_pow_left₀ (by norm_num) hx.le _
  have h2 : (1 / 2 : ℝ) ^ J ≤ (1 / 2) ^ (J - j) := pow_le_pow_of_le_one (by norm_num)
    (by norm_num) (by omega)
  have e : x ^ J = x ^ j * x ^ (J - j) := by rw [← pow_add]; congr 1; omega
  have h3 : (2 : ℝ) ^ J * (1 / 2) ^ J = 1 := by rw [← mul_pow]; norm_num
  rw [e]
  have hxj : 0 ≤ x ^ j := by positivity
  have h4 : 1 ≤ 2 ^ J * x ^ (J - j) := by
    rw [← h3]; exact mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h4 hxj]

/-! ### The series `σ̂` -/

/-- `g_m(τ) = Π_{l<m}(1 − e^{−(l+1)τ})`. -/
def n77_n9_g (m : ℕ) (τ : ℂ) : ℂ := ∏ l ∈ range m, (1 - cexp (-(((l + 1 : ℕ) : ℂ) * τ)))

/-- `s_j = 2Σ_{m≤j}(−1)^m[τ^j]g_m`. -/
def n77_n9_sc (j : ℕ) : ℂ := 2 * ∑ m ∈ range (j + 1), (-1) ^ m * taylorCoeff (n77_n9_g m) j

/-- `σ̂_J(τ) = Σ_{j<J} s_jτ^j`. -/
def n77_n9_sigHat (J : ℕ) (τ : ℂ) : ℂ := ∑ j ∈ range J, n77_n9_sc j * τ ^ j

lemma n77_n9_g_diff (m : ℕ) : Differentiable ℂ (n77_n9_g m) := by
  unfold n77_n9_g; fun_prop

lemma n77_n9_g_dvd (m : ℕ) : PowerSeries.X ^ m ∣ taylorSer (n77_n9_g m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : n77_n9_g (m + 1) =
        fun τ ↦ n77_n9_g m τ * (1 - cexp (-(((m + 1 : ℕ) : ℂ) * τ))) := by
      funext τ; simp only [n77_n9_g, prod_range_succ]
    have hd : Differentiable ℂ (fun τ : ℂ ↦ 1 - cexp (-(((m + 1 : ℕ) : ℂ) * τ))) := by fun_prop
    rw [e, taylorSer_mul ((n77_n9_g_diff m).analyticAt 0) (hd.analyticAt 0), pow_succ]
    exact mul_dvd_mul ih (X_dvd_taylorSer (by simp))

lemma n77_n9_g_coeff {m j : ℕ} (h : j < m) : taylorCoeff (n77_n9_g m) j = 0 := by
  rw [← coeff_taylorSer]
  exact PowerSeries.X_pow_dvd_iff.1 (n77_n9_g_dvd m) j h

/-- `½σ̂_J(τ) = Σ_{m<J}(−1)^m T_J g_m(τ)`. -/
lemma n77_n9_sigHat_eq (J : ℕ) (τ : ℂ) :
    n77_n9_sigHat J τ / 2 = ∑ m ∈ range J, (-1) ^ m * n77_n9_T (n77_n9_g m) J τ := by
  unfold n77_n9_sigHat n77_n9_sc n77_n9_T
  simp_rw [mul_sum]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' := mem_range.1 hj
  have hs : ∑ m ∈ range (j + 1), (-1) ^ m * (taylorCoeff (n77_n9_g m) j * τ ^ j) =
      ∑ m ∈ range J, (-1) ^ m * (taylorCoeff (n77_n9_g m) j * τ ^ j) := by
    refine sum_subset (range_subset_range.2 (by omega)) fun m _ hm ↦ ?_
    rw [mem_range, not_lt] at hm
    rw [n77_n9_g_coeff (by omega)]; ring
  rw [← hs, sum_mul, sum_div]
  refine sum_congr rfl fun m _ ↦ ?_
  ring

/-- `g_m(2πi/N) = (ζ; ζ)_m` at `ζ = e(−1/N)`, `N = 2M`. -/
lemma n77_n9_g_root (M m : ℕ) :
    n77_n9_g m (2 * π * I / (2 * M)) =
      (cexp (-(2 * π * I) / (2 * M)); cexp (-(2 * π * I) / (2 * M)))_m := by
  unfold n77_n9_g qPochhammer
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← pow_succ', ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- `|(ζ; ζ)_m| ≤ (π(m + 1)/N)^m` for `m < M`. -/
lemma n77_n9_norm_poch_le {M m : ℕ} (hM : 0 < M) (hm : m < M) :
    ‖(cexp (-(2 * π * I) / (2 * M)); cexp (-(2 * π * I) / (2 * M)))_m‖ ≤
      (π * (m + 1 : ℕ) / (2 * M)) ^ m := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hfac : ∀ j : ℕ, j ≤ 2 * M → ‖1 - n77_c9_z M ^ j‖ = 2 * Real.sin (π * j / (2 * M)) := by
    intro j hj
    rw [n77_c9_z_pow, show -(2 * ((π * j / (2 * M) : ℝ) : ℂ)) * I =
      ((-(2 * (π * j / (2 * M)))) : ℝ) * I by push_cast; ring, norm_one_sub_exp,
      show -(2 * (π * j / (2 * M))) / 2 = -(π * j / (2 * M)) by ring, Real.sin_neg, abs_neg,
      abs_of_nonneg]
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    rw [div_le_iff₀ (by positivity)]
    have : (j : ℝ) ≤ 2 * M := by exact_mod_cast hj
    nlinarith [Real.pi_pos]
  have e : ‖(cexp (-(2 * π * I) / (2 * M)); cexp (-(2 * π * I) / (2 * M)))_m‖ =
      ∏ i ∈ range m, 2 * Real.sin (π * (m - i : ℕ) / (2 * M)) := by
    unfold qPochhammer
    rw [norm_prod, ← prod_range_reflect]
    refine prod_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.1 hi
    rw [← pow_succ', show m - 1 - i + 1 = m - i by omega]
    exact hfac _ (by omega)
  rw [e]
  exact n77_c9_sin_prod_le M m hM hm

lemma n77_n9_norm_poch_le_two (ζ : ℂ) (hζ : ‖ζ‖ = 1) (m : ℕ) : ‖(ζ; ζ)_m‖ ≤ 2 ^ m := by
  unfold qPochhammer
  rw [norm_prod]
  calc ∏ i ∈ range m, ‖1 - ζ * ζ ^ i‖ ≤ ∏ _i ∈ range m, (2 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
          calc ‖1 - ζ * ζ ^ i‖ ≤ ‖(1 : ℂ)‖ + ‖ζ * ζ ^ i‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_mul, norm_pow, hζ]; norm_num
    _ = 2 ^ m := by rw [prod_const, card_range]

lemma n77_n9_norm_z (M : ℕ) : ‖cexp (-(2 * π * I) / (2 * M))‖ = 1 := by
  have := n77_c9_norm_z_pow M 1
  rwa [pow_one] at this

/-- **Lemma P379 (a)**: `|Σ_{m<M−K}(−1)^m(ζ; ζ)_m − ½σ̂_J(τ)| ≤ C_J N^{−J}` with `K = ⌈M/2⌉`. -/
theorem n77_n9_P379a (J : ℕ) : ∃ C : ℝ, ∀ M : ℕ, 0 < M →
    ‖∑ m ∈ range (M / 2), (-1) ^ m *
        (cexp (-(2 * π * I) / (2 * M)); cexp (-(2 * π * I) / (2 * M)))_m -
      n77_n9_sigHat J (2 * π * I / (2 * M)) / 2‖ ≤ C / ((2 * M : ℕ) : ℝ) ^ J := by
  have hrem := fun m ↦ n77_n9_entire_rem (n77_n9_g_diff m) J Real.pi_pos
  choose Cg hCg0 hCg using hrem
  set E : ℝ := ∑ m ∈ range J, ∑ j ∈ range J, ‖taylorCoeff (n77_n9_g m) j‖ * π ^ j with hE
  have hE0 : 0 ≤ E := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity
  have hq0 : (0 : ℝ) < π / 4 := by positivity
  have hq1 : π / 4 < 1 := by linarith [Real.pi_lt_four]
  have hsum := n77_n9_summable_shift hq0 hq1 J (J + 1)
  set S : ℝ := ∑' i : ℕ, ((i + (J + 1) : ℕ) : ℝ) ^ J * (π / 4) ^ i with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  refine ⟨(∑ m ∈ range J, Cg m) * (2 * π) ^ J + π ^ J * S + (J * 2 ^ J + E) * (4 * J + 2) ^ J,
    fun M hM ↦ ?_⟩
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set N : ℝ := ((2 * M : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; push_cast; positivity
  set τ : ℂ := 2 * π * I / (2 * M) with hτ
  set ζ : ℂ := cexp (-(2 * π * I) / (2 * M)) with hζ
  have hτn : ‖τ‖ = 2 * π / N := by
    rw [hτ, hN, norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, norm_mul, Complex.norm_natCast]
    push_cast; norm_num
  have hτπ : ‖τ‖ ≤ π := by
    rw [hτn, div_le_iff₀ hN0]
    have : (2 : ℝ) ≤ N := by rw [hN]; push_cast; linarith [(by exact_mod_cast hM : (1 : ℝ) ≤ M)]
    nlinarith [Real.pi_pos]
  have hT : ∀ m, ‖n77_n9_T (n77_n9_g m) J τ‖ ≤
      ∑ j ∈ range J, ‖taylorCoeff (n77_n9_g m) j‖ * π ^ j := by
    intro m
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, norm_pow]
    gcongr
  rw [n77_n9_sigHat_eq]
  have hg : ∀ m, (ζ; ζ)_m = n77_n9_g m τ := fun m ↦ (n77_n9_g_root M m).symm
  simp only [hg]
  have hCpos : 0 ≤ (∑ m ∈ range J, Cg m) * (2 * π) ^ J :=
    mul_nonneg (sum_nonneg fun m _ ↦ hCg0 m) (by positivity)
  by_cases hJM : J ≤ M / 2
  · -- the main case
    have hsplit : ∑ m ∈ range (M / 2), (-1) ^ m * n77_n9_g m τ -
        ∑ m ∈ range J, (-1) ^ m * n77_n9_T (n77_n9_g m) J τ =
        ∑ m ∈ range J, (-1) ^ m * (n77_n9_g m τ - n77_n9_T (n77_n9_g m) J τ) +
        ∑ i ∈ range (M / 2 - J), (-1) ^ (J + i) * n77_n9_g (J + i) τ := by
      rw [show M / 2 = J + (M / 2 - J) by omega, sum_range_add, show J + (M / 2 - J) - J =
        M / 2 - J by omega]
      simp only [mul_sub, sum_sub_distrib]
      ring
    rw [hsplit]
    have h1 : ‖∑ m ∈ range J, (-1) ^ m * (n77_n9_g m τ - n77_n9_T (n77_n9_g m) J τ)‖ ≤
        (∑ m ∈ range J, Cg m) * (2 * π) ^ J / N ^ J := by
      refine (norm_sum_le _ _).trans ?_
      rw [sum_mul, sum_div]
      refine sum_le_sum fun m _ ↦ ?_
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine (hCg m τ hτπ).trans (le_of_eq ?_)
      rw [hτn, div_pow]; ring
    have h2 : ‖∑ i ∈ range (M / 2 - J), (-1) ^ (J + i) * n77_n9_g (J + i) τ‖ ≤
        π ^ J * S / N ^ J := by
      refine (norm_sum_le _ _).trans ?_
      have hb : ∀ i ∈ range (M / 2 - J), ‖(-1 : ℂ) ^ (J + i) * n77_n9_g (J + i) τ‖ ≤
          π ^ J / N ^ J * (((i + (J + 1) : ℕ) : ℝ) ^ J * (π / 4) ^ i) := by
        intro i hi
        have hi' := mem_range.1 hi
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← hg]
        refine (n77_n9_norm_poch_le hM (by omega)).trans ?_
        set x : ℝ := π * (J + i + 1 : ℕ) / (2 * M)
        have hx0 : 0 ≤ x := by positivity
        have hx : x ≤ π / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (2 * (J + i + 1) : ℝ) ≤ M := by
            exact_mod_cast (show 2 * (J + i + 1) ≤ M by omega)
          push_cast; nlinarith [Real.pi_pos]
        rw [pow_add]
        have hxi : x ^ i ≤ (π / 4) ^ i := pow_le_pow_left₀ hx0 hx i
        have hxJ : x ^ J = π ^ J / N ^ J * ((i + (J + 1) : ℕ) : ℝ) ^ J := by
          simp only [x, hN]; rw [div_pow, mul_pow]; push_cast; ring
        rw [hxJ]
        have : 0 ≤ π ^ J / N ^ J * ((i + (J + 1) : ℕ) : ℝ) ^ J := by positivity
        calc π ^ J / N ^ J * ((i + (J + 1) : ℕ) : ℝ) ^ J * x ^ i ≤
            π ^ J / N ^ J * ((i + (J + 1) : ℕ) : ℝ) ^ J * (π / 4) ^ i :=
              mul_le_mul_of_nonneg_left hxi this
          _ = _ := by ring
      refine (sum_le_sum hb).trans ?_
      rw [← mul_sum, mul_div_right_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact hsum.sum_le_tsum _ fun _ _ ↦ by positivity
    have h3 : 0 ≤ (J * 2 ^ J + E) * (4 * J + 2) ^ J / N ^ J := by positivity
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ (∑ m ∈ range J, Cg m) * (2 * π) ^ J / N ^ J + π ^ J * S / N ^ J := add_le_add h1 h2
      _ ≤ _ := by rw [add_div, add_div]; linarith
  · -- finitely many `M`
    push Not at hJM
    have hNle : N ≤ 4 * J + 2 := by
      rw [hN]; push_cast
      have : M ≤ 2 * J + 1 := by omega
      have : (M : ℝ) ≤ 2 * J + 1 := by exact_mod_cast this
      linarith
    have hA : ‖∑ m ∈ range (M / 2), (-1) ^ m * n77_n9_g m τ‖ ≤ J * 2 ^ J := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ m ∈ range (M / 2), ‖(-1 : ℂ) ^ m * n77_n9_g m τ‖ ≤ ∑ m ∈ range (M / 2), (2 : ℝ) ^ J :=
            sum_le_sum fun m hm ↦ by
              rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← hg]
              refine (n77_n9_norm_poch_le_two ζ (n77_n9_norm_z M) m).trans ?_
              exact pow_le_pow_right₀ (by norm_num) (by have := mem_range.1 hm; omega)
        _ = (M / 2 : ℕ) * 2 ^ J := by rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ J * 2 ^ J := by
            gcongr
    have hB : ‖∑ m ∈ range J, (-1) ^ m * n77_n9_T (n77_n9_g m) J τ‖ ≤ E := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun m _ ↦ ?_)
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact hT m
    have h1 : (1 : ℝ) ≤ (4 * J + 2) ^ J / N ^ J := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ hN0.le hNle J
    have h4 : 0 ≤ π ^ J * S / N ^ J := by positivity
    have h5 : 0 ≤ (∑ m ∈ range J, Cg m) * (2 * π) ^ J / N ^ J := by positivity
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ J * 2 ^ J + E := add_le_add hA hB
      _ ≤ (J * 2 ^ J + E) * ((4 * J + 2) ^ J / N ^ J) := le_mul_of_one_le_right (by positivity) h1
      _ = (J * 2 ^ J + E) * (4 * J + 2) ^ J / N ^ J := by ring
      _ ≤ _ := by rw [add_div, add_div]; linarith

end MockTheta.N77
