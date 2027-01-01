module

public import MockTheta.N77N9Psi
public import MockTheta.N75RThm203
public import QSeries.Analytic.DawsonExpansion
public import QSeries.Analytic.ExpMulTrunc
public import QSeries.Analytic.AsymptoticPolyUnique
import Mathlib.Tactic

/-!
# v277 Lemma P379 (c): `Ψ̂(τ) = e^{τ/24}Σ_m(2/π)(2m − 1)!!L_{2m+1}(3τ/(4π²))^m` and `Λ`

* Step 1 (`n77_n9_psi_real`): `Ψ(e^{−t}) = Ψ̂_J(t) + O(t^J)` for real `t > 0`, from the
  remainder estimate of `h_k` with `|h_k(t)| ≤ e^{−tk(k+1)/2}` for real `t`;
* Step 2 (`n77_n9_psi_dawson`): `e^{−t/24}Ψ(e^{−t}) = Σ_{m<J} λ_m t^m + O(t^J)` for `0 < t ≤ 1`,
  `λ_m = (2/π)(2m − 1)!!L_{2m+1}(3/(4π²))^m` (`n77_n9_lam`), from Theorem 202 of v193 (the Dawson
  series, `n75_thm202`) and Dawson's expansion (`QSeries.Analytic.abs_dawson_sub_sum_le`);
* Step 3 (`n77_n9_pc_eq`): uniqueness of asymptotic expansions gives the identity of formal
  series `ψ_j = Σ_{i≤j}(1/24)^i/i!·λ_{j−i}`, i.e. `Ψ̂(τ) = e^{τ/24}Σ_m λ_mτ^m`;
* `n77_n9_lam_psiHat`: with Theorem 203 of v193 (`Λ(y) ~ Σ_m (2/π)(2m−1)!!L_{2m+1}(3i/(2πy))^m`):
  `|ζ^{−1/24}Λ(N) − Ψ̂_J(τ)| ≤ C_J N^{−J}`, `ζ = e(−1/N)`, `τ = 2πi/N`, all `N ≥ 1`.
-/

@[expose] public section

open Filter Topology Finset Complex Metric QSeries.Analytic
open scoped QTheory Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.N6 MockTheta.N55 MockTheta.N75

/-! ### Step 1 -/

/-- For real `t > 0` with `4(k+1)t > 1/2`: `|h_k(t)| ≤ (e^{−1/16})^k`. -/
lemma n77_n9_h_real_le {k : ℕ} {t : ℝ} (_ht : 0 < t) (hx : 1 / 2 < 4 * (k + 1) * t) :
    ‖n77_n9_h k t‖ ≤ Real.exp (-(1 / 16)) ^ k := by
  have hP : 1 ≤ ‖∏ i ∈ range k, (1 + cexp (-(t : ℂ)) ^ (i + 1))‖ := by
    rw [norm_prod]
    refine Finset.one_le_prod₀ fun i _ ↦ ?_
    rw [← ofReal_neg, ← ofReal_exp, ← ofReal_pow, ← ofReal_one, ← ofReal_add, norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith [pow_nonneg (Real.exp_pos (-t)).le (i + 1)]
  rw [n77_n9_h_eq, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    div_le_iff₀ (by linarith)]
  have hN : ‖cexp (-(t : ℂ)) ^ (k * (k + 1) / 2)‖ ≤ Real.exp (-(1 / 16)) ^ k := by
    rw [norm_pow, ← ofReal_neg, ← ofReal_exp, norm_real, Real.norm_of_nonneg (by positivity),
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, n77_n9_tri_real]
    refine Real.exp_le_exp.2 ?_
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  calc _ ≤ Real.exp (-(1 / 16)) ^ k := hN
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hP

/-- **Step 1**: `|Ψ(e^{−t}) − Ψ̂_J(t)| ≤ C t^J` for real `t > 0`. -/
theorem n77_n9_psi_real (J : ℕ) : ∃ C : ℝ, ∀ t : ℝ, 0 < t →
    ‖n75_Psi (cexp (-(t : ℂ))) - n77_n9_psiHat J t‖ ≤ C * t ^ J := by
  set D : ℝ := 2 + 2 ^ J + J * 2 ^ J
  have hS := n77_n9_summable_shift n77_n9_r_pos n77_n9_r_lt J 1
  set S : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ J * n77_n9_r ^ k
  refine ⟨D * 4 ^ J * S, fun t ht ↦ ?_⟩
  set w : ℕ → ℝ := fun k ↦ D * 4 ^ J * t ^ J * (((k + 1 : ℕ) : ℝ) ^ J * n77_n9_r ^ k)
  have hw : Summable w := hS.mul_left _
  have hb : ∀ k, ‖n77_n9_h k t - n77_n9_T (n77_n9_h k) J t‖ ≤ w k := by
    intro k
    have h := n77_n9_h_rem J k t n77_n9_rho_le_r fun hx ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg ht.le] at hx
      refine (n77_n9_h_real_le ht hx).trans ?_
      exact pow_le_pow_left₀ (by positivity) ((le_max_right _ _).trans (le_max_right _ _)) k
    refine h.trans (le_of_eq ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
    simp only [w]; push_cast; rw [mul_pow, mul_pow]; ring
  have hsd : Summable fun k ↦ n77_n9_h k t - n77_n9_T (n77_n9_h k) J t :=
    Summable.of_norm_bounded hw hb
  have hsT := n77_n9_T_summable J (t : ℂ)
  have hsh : Summable fun k ↦ n77_n9_h k t := (hsd.add hsT).congr fun k ↦ by ring
  have e : n75_Psi (cexp (-(t : ℂ))) - n77_n9_psiHat J t =
      ∑' k, (n77_n9_h k t - n77_n9_T (n77_n9_h k) J t) := by
    rw [n77_n9_psiHat_eq, hsh.tsum_sub hsT]; rfl
  rw [e]
  refine (tsum_of_norm_bounded hw.hasSum hb).trans (le_of_eq ?_)
  simp only [w]; rw [tsum_mul_left]; ring

/-! ### Step 2 -/

/-- `λ_m = (2/π)(2m − 1)!!L_{2m+1}(3/(4π²))^m`. -/
def n77_n9_lam (m : ℕ) : ℂ := 2 / π * ((2 * m - 1)‼ : ℂ) * n75_r_Lc m * (3 / (4 * π ^ 2)) ^ m

/-- Dawson's function at real points. -/
lemma n77_n9_dawson_real (x : ℝ) : n75_dawson (x : ℂ) =
    ((x * ∫ u in (0 : ℝ)..1, Real.exp (-(x ^ 2 * (1 - u ^ 2))) : ℝ) : ℂ) := by
  rw [n75_dawson, ofReal_mul, ← intervalIntegral.integral_ofReal]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [ofReal_exp]; push_cast; ring_nf

lemma n77_n9_dawsonCoef (m : ℕ) : dawsonCoef m = ((2 * m - 1)‼ : ℝ) / 2 ^ (m + 1) := by
  rw [dawsonCoef, n75_r_factorial_two_mul]
  have hm : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
  push_cast
  rw [show 2 * m + 1 = m + (m + 1) by ring, pow_add]
  field_simp

/-- The main term: `(4/a)d_m(a/π)^{2m+1}L_{2m+1} = λ_m t^m` for `a² = 3t/2`. -/
lemma n77_n9_main_term {a t : ℝ} (ha : 0 < a) (hat : a ^ 2 = 3 * t / 2) (m : ℕ) :
    4 / (a : ℂ) * ((dawsonCoef m : ℝ) : ℂ) * ((a / π : ℝ) : ℂ) ^ (2 * m + 1) * n75_r_Lc m =
      n77_n9_lam m * (t : ℂ) ^ m := by
  rw [n77_n9_dawsonCoef, n77_n9_lam]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hat' : (a : ℂ) ^ 2 = 3 * t / 2 := by exact_mod_cast hat
  have e1 : ((a / π : ℝ) : ℂ) ^ (2 * m + 1) =
      (a : ℂ) * ((3 : ℂ) ^ m * (t : ℂ) ^ m / (2 : ℂ) ^ m) / ((π : ℂ) ^ m * (π : ℂ) ^ m * π) := by
    push_cast
    rw [div_pow, pow_succ, pow_mul, hat', div_pow, mul_pow, show 2 * m + 1 = m + m + 1 by ring,
      pow_succ, pow_add]
    ring
  have e2 : (3 / (4 * (π : ℂ) ^ 2)) ^ m =
      (3 : ℂ) ^ m / ((2 : ℂ) ^ m * (2 : ℂ) ^ m * ((π : ℂ) ^ m * (π : ℂ) ^ m)) := by
    rw [div_pow, mul_pow, ← pow_mul, show (4 : ℂ) = 2 * 2 by norm_num, mul_pow,
      show 2 * m = m + m by ring, pow_add]
  have e3 : (2 : ℂ) ^ (m + 1) = (2 : ℂ) ^ m * 2 := pow_succ _ _
  rw [e1, e2]
  push_cast
  rw [e3]
  field_simp
  ring

/-- **Step 2**: `|e^{−t/24}Ψ(e^{−t}) − Σ_{m<J} λ_m t^m| ≤ C t^J` for `0 < t ≤ 1`, `J ≥ 1`. -/
theorem n77_n9_psi_dawson_pos {J : ℕ} (hJ : 1 ≤ J) : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
    ‖cexp (-(t : ℂ) / 24) * n75_Psi (cexp (-(t : ℂ))) - ∑ m ∈ range J, n77_n9_lam m * t ^ m‖ ≤
      C * t ^ J := by
  set S₂ : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2
  have hS₂ : 0 ≤ S₂ := tsum_nonneg fun k ↦ by positivity
  set B : ℝ := (J + 1) * (2 * J)!
  have hB : 0 ≤ B := by positivity
  refine ⟨4 * B * S₂ * (3 / 2) ^ J / π ^ (2 * J + 1), fun t ht ht1 ↦ ?_⟩
  have hπ := Real.pi_pos
  set a : ℝ := √(3 * t / 2) with ha_def
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hat : a ^ 2 = 3 * t / 2 := Real.sq_sqrt (by positivity)
  have haπ : a ≤ π := by
    rw [ha_def, show π = √(π ^ 2) by rw [Real.sqrt_sq hπ.le]]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  have hτ : 0 < ((t : ℂ)).re := by simpa using ht
  have hlim := n75_thm202 hτ
  have hsq : (3 * (t : ℂ) / 2) ^ (1 / 2 : ℂ) = (a : ℂ) := by
    rw [show 3 * (t : ℂ) / 2 = ((3 * t / 2 : ℝ) : ℂ) by push_cast; ring,
      n75_real_cpow_half (by positivity)]
  simp only [hsq] at hlim
  -- the points `x_k = π(k+1)/a ≥ 1`
  set x : ℕ → ℝ := fun k ↦ π * ((k : ℝ) + 1) / a with hx
  have hx1 : ∀ k, 1 ≤ x k := fun k ↦ by
    simp only [hx]; rw [le_div_iff₀ ha]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hxk : ∀ k : ℕ, π * ((k : ℂ) + 1) / (a : ℂ) = ((x k : ℝ) : ℂ) := fun k ↦ by
    simp only [hx]; push_cast; ring
  set F : ℝ → ℝ := fun y ↦ y * ∫ u in (0 : ℝ)..1, Real.exp (-(y ^ 2 * (1 - u ^ 2)))
  set δ : ℕ → ℂ := fun k ↦ ((F (x k) - ∑ m ∈ range J, dawsonCoef m / x k ^ (2 * m + 1) : ℝ) : ℂ)
  have hδ : ∀ k, ‖n75_sk k * δ k‖ ≤ B * (a / π) ^ (2 * J + 1) * (1 / ((k : ℝ) + 1) ^ 2) := by
    intro k
    rw [norm_mul]
    have h1 := abs_dawson_sub_sum_le J (hx1 k)
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hxe : x k ^ (2 * J + 1) = (π / a) ^ (2 * J + 1) * ((k : ℝ) + 1) ^ (2 * J + 1) := by
      simp only [hx]; rw [← mul_pow]; congr 1; ring
    calc ‖n75_sk k‖ * ‖δ k‖ ≤ 1 * (B / x k ^ (2 * J + 1)) := by
          refine mul_le_mul (n75_norm_s_le k) ?_ (norm_nonneg _) zero_le_one
          simp only [δ]; rw [norm_real, Real.norm_eq_abs]; exact h1
      _ = B * (a / π) ^ (2 * J + 1) * (1 / ((k : ℝ) + 1) ^ (2 * J + 1)) := by
          rw [hxe, div_pow, div_pow]; field_simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hk (by omega))
  have hsδ : Summable fun k ↦ n75_sk k * δ k :=
    Summable.of_norm_bounded (n75_summable_inv_sq.mul_left _) hδ
  -- the partial sums
  have hterm : ∀ k m : ℕ, ((dawsonCoef m : ℝ) : ℂ) * ((a / π : ℝ) : ℂ) ^ (2 * m + 1) *
      (n75_sk k / ((k : ℂ) + 1) ^ (2 * m + 1)) =
      n75_sk k * ((dawsonCoef m / x k ^ (2 * m + 1) : ℝ) : ℂ) := by
    intro k m
    have hk0 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
    have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
    have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    simp only [hx]
    push_cast
    field_simp
    have hp : ((a : ℂ) / π) ^ (2 * m + 1) * (π * ((k : ℂ) + 1) / a) ^ (2 * m + 1) =
        ((k : ℂ) + 1) ^ (2 * m + 1) := by
      rw [← mul_pow]; congr 1; field_simp
    linear_combination ((dawsonCoef m : ℂ) * n75_sk k) * hp
  have hpart : ∀ K : ℕ, 4 / (a : ℂ) * ∑ k ∈ range K, n75_sk k *
      n75_dawson (π * ((k : ℂ) + 1) / (a : ℂ)) =
      4 / (a : ℂ) * (∑ m ∈ range J, ((dawsonCoef m : ℝ) : ℂ) * ((a / π : ℝ) : ℂ) ^ (2 * m + 1) *
        ∑ k ∈ range K, n75_sk k / ((k : ℂ) + 1) ^ (2 * m + 1) +
        ∑ k ∈ range K, n75_sk k * δ k) := by
    intro K
    congr 1
    simp only [mul_sum]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_congr rfl fun m _ ↦ hterm k m, hxk, n77_n9_dawson_real, ← mul_sum, ← mul_add]
    congr 1
    simp only [δ, F]
    push_cast
    ring
  have hlim2 : Tendsto (fun K ↦ 4 / (a : ℂ) * ∑ k ∈ range K,
      n75_sk k * n75_dawson (π * ((k : ℂ) + 1) / (a : ℂ)))
      atTop (𝓝 (4 / (a : ℂ) * (∑ m ∈ range J, ((dawsonCoef m : ℝ) : ℂ) *
        ((a / π : ℝ) : ℂ) ^ (2 * m + 1) * n75_r_Lc m + ∑' k, n75_sk k * δ k))) := by
    simp only [hpart]
    refine Tendsto.const_mul _ (Tendsto.add ?_ hsδ.hasSum.tendsto_sum_nat)
    exact tendsto_finsetSum _ fun m _ ↦ (n75_r_Lc_tendsto m).const_mul _
  have hval := tendsto_nhds_unique hlim hlim2
  have hmain : ∑ m ∈ range J, n77_n9_lam m * (t : ℂ) ^ m = 4 / (a : ℂ) * ∑ m ∈ range J,
      ((dawsonCoef m : ℝ) : ℂ) * ((a / π : ℝ) : ℂ) ^ (2 * m + 1) * n75_r_Lc m := by
    rw [mul_sum]
    exact sum_congr rfl fun m _ ↦ by rw [← n77_n9_main_term ha hat m]; ring
  rw [hval, hmain, ← mul_sub, add_sub_cancel_left, norm_mul]
  have htsum : ‖∑' k, n75_sk k * δ k‖ ≤ B * (a / π) ^ (2 * J + 1) * S₂ := by
    rw [← tsum_mul_left]
    exact tsum_of_norm_bounded ((n75_summable_inv_sq.mul_left _).hasSum) hδ
  have h4a : ‖4 / (a : ℂ)‖ = 4 / a := by
    rw [norm_div, Complex.norm_ofNat, norm_real, Real.norm_of_nonneg ha.le]
  rw [h4a]
  calc 4 / a * ‖∑' k, n75_sk k * δ k‖ ≤ 4 / a * (B * (a / π) ^ (2 * J + 1) * S₂) := by gcongr
    _ = 4 * B * S₂ * (a ^ 2) ^ J / π ^ (2 * J + 1) := by
        rw [div_pow, pow_succ a, pow_mul]; field_simp
    _ = _ := by rw [hat, div_pow, mul_pow, div_pow]; field_simp

/-- **Step 2** for every `J`. -/
theorem n77_n9_psi_dawson (J : ℕ) : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
    ‖cexp (-(t : ℂ) / 24) * n75_Psi (cexp (-(t : ℂ))) - ∑ m ∈ range J, n77_n9_lam m * t ^ m‖ ≤
      C * t ^ J := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · obtain ⟨C, hC⟩ := n77_n9_psi_dawson_pos (J := 1) le_rfl
    refine ⟨|C| + ‖n77_n9_lam 0‖, fun t ht ht1 ↦ ?_⟩
    have h := hC t ht ht1
    simp only [range_one, sum_singleton, pow_zero, mul_one, pow_one] at h
    simp only [range_zero, sum_empty, sub_zero, pow_zero, mul_one]
    calc _ ≤ ‖cexp (-(t : ℂ) / 24) * n75_Psi (cexp (-(t : ℂ))) - n77_n9_lam 0‖ +
          ‖n77_n9_lam 0‖ := norm_le_norm_sub_add _ _
      _ ≤ |C| + ‖n77_n9_lam 0‖ := by
          gcongr
          exact h.trans (by nlinarith [le_abs_self C, abs_nonneg C])
  · exact n77_n9_psi_dawson_pos hJ

/-! ### Step 3: the identity of formal series -/

/-- The coefficients of `e^{τ/24}Σ_m λ_mτ^m`. -/
def n77_n9_mu (j : ℕ) : ℂ := ∑ i ∈ range (j + 1), (1 / 24 : ℂ) ^ i / (i ! : ℂ) * n77_n9_lam (j - i)

/-- **Lemma P379 (c)**, the identity of formal series: `ψ_j = Σ_{i≤j}(1/24)^i/i!·λ_{j−i}`,
i.e. `Ψ̂(τ) = e^{τ/24}·Σ_m (2/π)(2m − 1)!!L_{2m+1}(3τ/(4π²))^m` in `ℂ[[τ]]`. -/
theorem n77_n9_pc_eq (j : ℕ) : n77_n9_pc j = n77_n9_mu j := by
  set J := j + 1
  obtain ⟨C₁, hC₁⟩ := n77_n9_psi_real J
  obtain ⟨C₂, hC₂⟩ := n77_n9_psi_dawson J
  obtain ⟨C₃, -, hC₃⟩ := emt_exp_mul J n77_n9_lam (l := 1 / 24) (by norm_num)
  have hE : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖cexp ((t : ℂ) / 24)‖ ≤ Real.exp 1 := fun t ht ht1 ↦ by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 (by simp; linarith)
  have h2 : ∀ x : ℝ, 0 < x → x ≤ 1 → ‖n75_Psi (cexp (-(x : ℂ))) -
      ∑ k ∈ range J, n77_n9_mu k * ((1 : ℂ) * x) ^ k‖ ≤ (Real.exp 1 * |C₂| + |C₃|) * x ^ J := by
    intro x hx hx1
    have hxn : ‖(x : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_of_nonneg hx.le]; exact hx1
    have h3 := hC₃ x hxn
    rw [norm_real, Real.norm_of_nonneg hx.le] at h3
    have hd := hC₂ x hx hx1
    have e : n75_Psi (cexp (-(x : ℂ))) - ∑ k ∈ range J, n77_n9_mu k * ((1 : ℂ) * x) ^ k =
        cexp ((x : ℂ) / 24) * (cexp (-(x : ℂ) / 24) * n75_Psi (cexp (-(x : ℂ))) -
          ∑ m ∈ range J, n77_n9_lam m * (x : ℂ) ^ m) +
        (cexp (1 / 24 * (x : ℂ)) * ∑ k ∈ range J, n77_n9_lam k * (x : ℂ) ^ k -
          ∑ k ∈ range J, (∑ i ∈ range (k + 1), (1 / 24 : ℂ) ^ i / (i ! : ℂ) *
            n77_n9_lam (k - i)) * (x : ℂ) ^ k) := by
      have e1 : cexp ((x : ℂ) / 24) * cexp (-(x : ℂ) / 24) = 1 := by
        rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
      have e2 : cexp (1 / 24 * (x : ℂ)) = cexp ((x : ℂ) / 24) := by ring_nf
      simp only [n77_n9_mu, one_mul, e2]
      linear_combination (-n75_Psi (cexp (-(x : ℂ)))) * e1
    rw [e]
    have hx0 : 0 ≤ x ^ J := by positivity
    calc _ ≤ ‖cexp ((x : ℂ) / 24)‖ * ‖cexp (-(x : ℂ) / 24) * n75_Psi (cexp (-(x : ℂ))) -
          ∑ m ∈ range J, n77_n9_lam m * (x : ℂ) ^ m‖ + C₃ * x ^ J := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]; gcongr
      _ ≤ Real.exp 1 * (|C₂| * x ^ J) + |C₃| * x ^ J := by
          gcongr
          · exact hE x hx hx1
          · exact hd.trans (by gcongr; exact le_abs_self _)
          · exact le_abs_self _
      _ = _ := by ring
  have h1 : ∀ x : ℝ, 0 < x → x ≤ 1 → ‖n75_Psi (cexp (-(x : ℂ))) -
      ∑ k ∈ range J, n77_n9_pc k * ((1 : ℂ) * x) ^ k‖ ≤ C₁ * x ^ J := by
    intro x hx _
    simpa only [one_mul, n77_n9_psiHat] using hC₁ x hx
  exact apu_coeff_eq le_rfl le_rfl one_ne_zero one_pos one_pos h1 h2 j (by omega)

/-- `Ψ̂_J(τ) = Σ_{j<J} μ_jτ^j`. -/
lemma n77_n9_psiHat_mu (J : ℕ) (τ : ℂ) :
    n77_n9_psiHat J τ = ∑ j ∈ range J, n77_n9_mu j * τ ^ j := by
  unfold n77_n9_psiHat
  exact sum_congr rfl fun j _ ↦ by rw [n77_n9_pc_eq]

/-- The coefficients of `Λ` at `y = N`: `(2/π)(2m − 1)!!L_{2m+1}(3i/(2πN))^m = λ_mτ^m`. -/
lemma n77_n9_lamCoef_eq (m : ℕ) {N : ℝ} (hN : 0 < N) :
    n75_r_lamCoef m N = n77_n9_lam m * (2 * π * I / N) ^ m := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hN0 : (N : ℂ) ≠ 0 := ofReal_ne_zero.2 hN.ne'
  have h : 3 * I / (2 * π * N) = 3 / (4 * π ^ 2) * (2 * π * I / N) := by field_simp; ring
  rw [n75_r_lamCoef, n77_n9_lam, h, mul_pow]
  ring

/-- **Lemma P379 (c)**, the statement for `Λ`: `|ζ^{−1/24}Λ(N) − Ψ̂_J(τ)| ≤ C_J N^{−J}` with
`ζ^{−1/24} = e(1/(24N))`, `τ = 2πi/N`, for all `N ≥ 1`. -/
theorem n77_n9_lam_psiHat (J : ℕ) : ∃ C : ℝ, ∀ N : ℕ, 0 < N →
    ‖cexp (2 * π * I / (24 * N)) * n75_Lam N - n77_n9_psiHat J (2 * π * I / N)‖ ≤
      C / (N : ℝ) ^ J := by
  obtain ⟨CΛ, hCΛ⟩ := n75_r_Lam_expansion J
  obtain ⟨C₃, hC₃0, hC₃⟩ := emt_exp_mul J n77_n9_lam (l := 1 / 24) (by norm_num)
  set f : ℕ → ℝ := fun N ↦
    ‖cexp (2 * π * I / (24 * N)) * n75_Lam N - n77_n9_psiHat J (2 * π * I / N)‖
  refine ⟨|CΛ| + C₃ * (2 * π) ^ J + 7 ^ J * ∑ n ∈ range 7, f n, fun N hN ↦ ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNJ : (0 : ℝ) < (N : ℝ) ^ J := by positivity
  have hf0 : ∀ n, 0 ≤ f n := fun n ↦ norm_nonneg _
  have hfs0 : 0 ≤ 7 ^ J * ∑ n ∈ range 7, f n := by
    have : 0 ≤ ∑ n ∈ range 7, f n := sum_nonneg fun n _ ↦ hf0 n
    positivity
  by_cases hN7 : N < 7
  · -- finitely many `N`
    have h1 : f N ≤ ∑ n ∈ range 7, f n :=
      single_le_sum (fun n _ ↦ hf0 n) (mem_range.2 hN7)
    have h2 : (N : ℝ) ^ J ≤ 7 ^ J :=
      pow_le_pow_left₀ hN0.le (by exact_mod_cast hN7.le) J
    have h3 : f N ≤ (7 ^ J * ∑ n ∈ range 7, f n) / (N : ℝ) ^ J := by
      rw [le_div_iff₀ hNJ]
      have := hf0 N
      nlinarith
    have h4 : 0 ≤ (|CΛ| + C₃ * (2 * π) ^ J) / (N : ℝ) ^ J := by positivity
    calc f N ≤ (7 ^ J * ∑ n ∈ range 7, f n) / (N : ℝ) ^ J := h3
      _ ≤ _ := by rw [add_div]; linarith
  · push Not at hN7
    have hN7' : (7 : ℝ) ≤ N := by exact_mod_cast hN7
    set τ : ℂ := 2 * π * I / N with hτ
    have hτn : ‖τ‖ = 2 * π / N := by
      rw [hτ, norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_natCast]
      norm_num
    have hτ1 : ‖τ‖ ≤ 1 := by
      rw [hτn, div_le_one hN0]; nlinarith [Real.pi_lt_d2]
    have hE : cexp (2 * π * I / (24 * N)) = cexp (1 / 24 * τ) := by
      rw [hτ]; congr 1; field_simp
    have hEn : ‖cexp (1 / 24 * τ)‖ = 1 := by
      rw [Complex.norm_exp, hτ]
      have : (1 / 24 * (2 * π * I / N)).re = 0 := by simp
      rw [this, Real.exp_zero]
    have hΛ := hCΛ N (by exact_mod_cast hN)
    have hsum : ∑ m ∈ range J, n75_r_lamCoef m N = ∑ m ∈ range J, n77_n9_lam m * τ ^ m :=
      sum_congr rfl fun m _ ↦ n77_n9_lamCoef_eq m hN0
    rw [hsum] at hΛ
    have h3 := hC₃ τ hτ1
    have e : cexp (2 * π * I / (24 * N)) * n75_Lam N - n77_n9_psiHat J τ =
        cexp (1 / 24 * τ) * (n75_Lam N - ∑ m ∈ range J, n77_n9_lam m * τ ^ m) +
        (cexp (1 / 24 * τ) * ∑ k ∈ range J, n77_n9_lam k * τ ^ k - ∑ k ∈ range J,
          (∑ i ∈ range (k + 1), (1 / 24 : ℂ) ^ i / (i ! : ℂ) * n77_n9_lam (k - i)) * τ ^ k) := by
      rw [hE, n77_n9_psiHat_mu]; simp only [n77_n9_mu]; ring
    change f N ≤ _
    simp only [f]
    rw [← hτ, e]
    calc _ ≤ ‖cexp (1 / 24 * τ)‖ * ‖n75_Lam N - ∑ m ∈ range J, n77_n9_lam m * τ ^ m‖ +
          C₃ * ‖τ‖ ^ J := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]; gcongr
      _ ≤ |CΛ| / (N : ℝ) ^ J + C₃ * (2 * π) ^ J / (N : ℝ) ^ J := by
          rw [hEn, one_mul, hτn, div_pow]
          gcongr
          · exact hΛ.trans (by gcongr; exact le_abs_self _)
          · exact le_of_eq (by ring)
      _ ≤ _ := by
          have := div_nonneg hfs0 hNJ.le
          rw [add_div, add_div]; linarith

end MockTheta.N77
