module

public import MockTheta.N62TCoeff
public import MockTheta.N62SFact
public import QSeries.Analytic.TaylorExp
import Mathlib.Tactic

/-!
# v276 Lemma P376: the residue series is the trivial series `𝓕(z; t)`

Notation of v276 §2 and v17 Lemma T: `t = −2πix`, `q = e^{−t}`,
`τₙ(t) = q^{n²+n}/(2(−q; q)ₙ)` (`N43.n43_tau n`), `τ_{n,k} = [tᵏ]τₙ` (`N62.n62_s_tk n k`). The
trivial series of v33 §4 is `𝓕(z; x) = Σ_k c_k^{(x)}(z)xᵏ` with the rational continuation
`c_k^{(x)} = N62.n62_t_c k` (pole only at `z = ½`); in the variable `t` its coefficients are
`c_k(z) = c_k^{(x)}(z)/(−2πi)ᵏ` (`n77_m9_c`), since `x = t/(−2πi)`.

* `n77_m9_lam c = e^{c}/(2 − 2c)` and `n77_m9_tk_le`: Lemma T for every `0 < c ≤ 3/10` with this
  `λ(c)` (which tends to `½` as `c → 0`): `|τ_{n,k}| ≤ (e^{c}/2)·λ(c)ⁿ·(n/c)ᵏ`;
* `n77_m9_ct k z = Σ_{n≥0} (−z^{−n−1})·τ_{n,k}`, `n77_m9_ct_summable`, `n77_m9_ct_diff`;
* `n77_m9_ct_eq`: `c̃_k(z) = c_k(z)` for `|z| > ½`, by the recursion of `G_k`
  (`N62.n62_t_G_eq`), which is `[xᵏ](LY) = δ_{k0}`, satisfied by `c̃` through the identity
  `(e^{(m+1)t} + e^{2(m+1)t})τ_{m+1}(t) = τ_m(t)`;
* `n77_m9_lemP376`: **Lemma P376**.
-/

@[expose] public section

open Complex Set Filter Topology Metric PowerSeries QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.N43 MockTheta.N62

/-! ### Definitions -/

/-- `c_k(z) = c_k^{(x)}(z)/(−2πi)ᵏ`, the coefficient of `tᵏ` in the trivial series `𝓕(z; t)`. -/
def n77_m9_c (k : ℕ) (z : ℂ) : ℂ := n62_t_c k z / (-2 * π * I) ^ k

/-- `c̃_k(z) = Σ_{n≥0} (−z^{−n−1})·τ_{n,k}`. -/
def n77_m9_ct (k : ℕ) (z : ℂ) : ℂ := ∑' n : ℕ, -(z⁻¹) ^ (n + 1) * n62_s_tk n k

/-- `λ(c) = e^{c}/(2 − 2c)`. -/
def n77_m9_lam (c : ℝ) : ℝ := Real.exp c / (2 - 2 * c)

/-! ### Lemma T for small `c` -/

lemma n77_m9_lam_pos {c : ℝ} (hc : c ≤ 3 / 10) : 0 < n77_m9_lam c := by
  unfold n77_m9_lam; exact div_pos (Real.exp_pos _) (by linarith)

lemma n77_m9_fac_ge {c : ℝ} (hc : c ≤ 3 / 10) {u : ℂ} (hu : ‖u‖ ≤ c) :
    2 - 2 * c ≤ ‖1 + cexp (-u)‖ := by
  have h1 : ‖cexp (-u) - 1‖ ≤ 2 * ‖-u‖ := Complex.norm_exp_sub_one_le (by rw [norm_neg]; linarith)
  rw [norm_neg] at h1
  have h2 : 1 + cexp (-u) = 2 + (cexp (-u) - 1) := by ring
  have h3 := norm_sub_norm_le (2 : ℂ) (-(cexp (-u) - 1))
  rw [h2]
  rw [sub_neg_eq_add, norm_neg, Complex.norm_ofNat] at h3
  linarith

lemma n77_m9_poch_ge {c : ℝ} (hc : c ≤ 3 / 10) {n : ℕ} {t : ℂ} (ht : n * ‖t‖ ≤ c) :
    (2 - 2 * c) ^ n ≤ ‖n43_poch t n‖ := by
  unfold n43_poch
  rw [norm_prod]
  calc (2 - 2 * c) ^ n = ∏ _j ∈ Finset.range n, (2 - 2 * c) := by
        rw [Finset.prod_const, Finset.card_range]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ by linarith)
      fun j hj ↦ n77_m9_fac_ge hc ((n43_norm_jt (Finset.mem_range.1 hj)).trans ht)

/-- `|τₙ(t)| ≤ (e^{c}/2)·λ(c)ⁿ` for `n|t| ≤ c`. -/
lemma n77_m9_tau_le {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 3 / 10) {n : ℕ} {t : ℂ}
    (ht : n * ‖t‖ ≤ c) : ‖n43_tau n t‖ ≤ Real.exp c / 2 * n77_m9_lam c ^ n := by
  have hP := n77_m9_poch_ge hc ht
  have h2c : 0 < 2 - 2 * c := by linarith
  have hP0 : 0 < ‖n43_poch t n‖ := lt_of_lt_of_le (by positivity) hP
  rw [n43_tau, norm_div, norm_mul, Complex.norm_exp, Complex.norm_ofNat,
    div_le_iff₀ (by positivity)]
  have h1 : Real.exp (-(((n : ℂ) ^ 2 + n) * t)).re ≤ Real.exp c ^ (n + 1) := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have e : ‖((n : ℂ) ^ 2 + n) * t‖ = ((n : ℝ) + 1) * (n * ‖t‖) := by
      rw [norm_mul, show (n : ℂ) ^ 2 + n = ((n ^ 2 + n : ℕ) : ℂ) by push_cast; ring,
        Complex.norm_natCast]; push_cast; ring
    have h3 := abs_re_le_norm (-(((n : ℂ) ^ 2 + n) * t))
    rw [norm_neg, e] at h3
    have h4 : ((n : ℝ) + 1) * (n * ‖t‖) ≤ ((n : ℝ) + 1) * c :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    push_cast
    linarith [le_abs_self (-(((n : ℂ) ^ 2 + n) * t)).re]
  have e : Real.exp c / 2 * n77_m9_lam c ^ n * (2 * (2 - 2 * c) ^ n) = Real.exp c ^ (n + 1) := by
    have h0 : (2 - 2 * c) ^ n ≠ 0 := pow_ne_zero _ h2c.ne'
    unfold n77_m9_lam
    calc Real.exp c / 2 * (Real.exp c / (2 - 2 * c)) ^ n * (2 * (2 - 2 * c) ^ n)
        = Real.exp c * Real.exp c ^ n * ((2 - 2 * c) ^ n)⁻¹ * (2 - 2 * c) ^ n := by
          rw [div_pow]; ring
      _ = _ := by rw [inv_mul_cancel_right₀ h0, pow_succ]; ring
  calc Real.exp (-(((n : ℂ) ^ 2 + n) * t)).re ≤ Real.exp c ^ (n + 1) := h1
    _ = Real.exp c / 2 * n77_m9_lam c ^ n * (2 * (2 - 2 * c) ^ n) := e.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by
        have := n77_m9_lam_pos hc; positivity)

/-- Cauchy's estimate on `|t| = c/n`. -/
lemma n77_m9_coeff_aux {f : ℂ → ℂ} {n : ℕ} (hn : 1 ≤ n) {c C : ℝ} (hc0 : 0 < c)
    (hc : c ≤ 3 / 10) (hd : DifferentiableOn ℂ f (ball 0 (π / n)))
    (hC : ∀ t, n * ‖t‖ ≤ c → ‖f t‖ ≤ C) (k : ℕ) :
    ‖iteratedDeriv k f 0 / k.factorial‖ ≤ C * (n / c) ^ k := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hR : (0 : ℝ) < c / n := by positivity
  have hsub : closedBall (0 : ℂ) (c / n) ⊆ ball 0 (π / n) := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    rw [mem_ball, dist_zero_right]
    exact hz.trans_lt (div_lt_div_of_pos_right (by linarith [Real.pi_gt_three]) hn0)
  have hdc : DiffContOnCl ℂ f (ball 0 (c / n)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hR.ne']
    exact hd.mono hsub
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hdc fun z hz ↦ by
    rw [mem_sphere_iff_norm, sub_zero] at hz
    refine hC z ?_
    rw [hz]; field_simp; rfl
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast k.factorial_pos)]
  refine h.trans (le_of_eq ?_)
  rw [show (c / n : ℝ) = ((n : ℝ) / c)⁻¹ by field_simp, inv_pow, div_inv_eq_mul]
  ring

/-- **Lemma T for `0 < c ≤ 3/10`**: `|τ_{n,k}| ≤ (e^{c}/2)·λ(c)ⁿ·(n/c)ᵏ`,
`λ(c) = e^{c}/(2 − 2c)`. -/
theorem n77_m9_tk_le {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 3 / 10) (n k : ℕ) :
    ‖n62_s_tk n k‖ ≤ Real.exp c / 2 * n77_m9_lam c ^ n * (n / c) ^ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold n62_s_tk; rw [n62_s_tau_zero, iteratedDeriv_const]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have := Real.add_one_le_exp c
      norm_num; linarith
    · simp [hk.ne']
  · exact n77_m9_coeff_aux hn hc0 hc (n43_lemmaT hn).1.1
      (fun t ht ↦ n77_m9_tau_le hc0 hc ht) k

/-- `λ(c) < r` for some `0 < c ≤ 3/10`, whenever `r > ½`. -/
lemma n77_m9_exists_c {r : ℝ} (hr : 1 / 2 < r) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 3 / 10 ∧ n77_m9_lam c < r := by
  have hcont : ContinuousAt n77_m9_lam 0 := by
    unfold n77_m9_lam
    exact (Real.continuous_exp.continuousAt).div (by fun_prop) (by norm_num)
  have h0 : n77_m9_lam 0 = 1 / 2 := by simp [n77_m9_lam]
  have hev : ∀ᶠ c in 𝓝 (0 : ℝ), n77_m9_lam c < r :=
    hcont.eventually (gt_mem_nhds (by rw [h0]; exact hr))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (ε / 2) (3 / 10), lt_min (by positivity) (by norm_num), min_le_right _ _, ?_⟩
  refine hball ?_
  rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by positivity) (by norm_num))]
  exact (min_le_left _ _).trans_lt (by linarith)

/-! ### Convergence and holomorphy of `c̃_k` -/

lemma n77_m9_term_le {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 3 / 10) {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : r ≤ ‖z‖) (n k : ℕ) :
    ‖-(z⁻¹) ^ (n + 1) * n62_s_tk n k‖ ≤
      Real.exp c / (2 * r) * c⁻¹ ^ k * ((n : ℝ) ^ k * (n77_m9_lam c / r) ^ n) := by
  have hl := n77_m9_lam_pos hc
  have hz0 : 0 < ‖z‖ := hr.trans_le hz
  rw [norm_mul, norm_neg, norm_pow, norm_inv]
  have h1 : ‖z‖⁻¹ ^ (n + 1) ≤ r⁻¹ ^ (n + 1) :=
    pow_le_pow_left₀ (by positivity) (inv_anti₀ hr hz) _
  refine (mul_le_mul h1 (n77_m9_tk_le hc0 hc n k) (norm_nonneg _) (by positivity)).trans
    (le_of_eq ?_)
  have hc' := hc0.ne'
  have hr' := hr.ne'
  rw [div_pow, div_pow, pow_succ]; field_simp
  rw [one_div, one_div, inv_pow, inv_pow]; field_simp

/-- `Σ_n |z^{−n−1}τ_{n,k}|` converges for `|z| > ½`. -/
theorem n77_m9_ct_summable {z : ℂ} (hz : 1 / 2 < ‖z‖) (k : ℕ) :
    Summable fun n : ℕ ↦ ‖-(z⁻¹) ^ (n + 1) * n62_s_tk n k‖ := by
  obtain ⟨c, hc0, hc, hlam⟩ := n77_m9_exists_c hz
  have hl := n77_m9_lam_pos hc
  have hz0 : 0 < ‖z‖ := by linarith
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ n77_m9_term_le hc0 hc hz0 le_rfl n k) ?_
  exact (summable_natCast_pow_mul_geometric k (by positivity)
    ((div_lt_one hz0).2 hlam)).mul_left _

/-- `c̃_k` is holomorphic on `|z| > ½`. -/
theorem n77_m9_ct_diff (k : ℕ) : DifferentiableOn ℂ (n77_m9_ct k) {z : ℂ | 1 / 2 < ‖z‖} := by
  intro z hz
  obtain ⟨c, hc0, hc, hlam⟩ := n77_m9_exists_c (r := (1 / 2 + ‖z‖) / 2)
    (by simp only [mem_ofPred_eq] at hz; linarith)
  set r := (1 / 2 + ‖z‖) / 2
  have hr : 0 < r := by simp only [mem_ofPred_eq] at hz; simp only [r]; linarith
  have hl := n77_m9_lam_pos hc
  have hU : IsOpen {w : ℂ | r < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hzU : z ∈ {w : ℂ | r < ‖w‖} := by
    simp only [mem_ofPred_eq] at hz ⊢; simp only [r]; linarith
  have hd : DifferentiableOn ℂ (n77_m9_ct k) {w : ℂ | r < ‖w‖} := by
    refine differentiableOn_tsum_of_summable_norm
      ((summable_natCast_pow_mul_geometric k (by positivity)
        ((div_lt_one hr).2 hlam)).mul_left (Real.exp c / (2 * r) * c⁻¹ ^ k))
      (fun n ↦ ?_) hU (fun n w hw ↦ n77_m9_term_le hc0 hc hr (le_of_lt hw) n k)
    intro w hw
    have hw0 : w ≠ 0 := fun h ↦ by simp only [mem_ofPred_eq, h, norm_zero] at hw; linarith
    exact (((differentiableAt_inv hw0).pow _).neg.mul_const _).differentiableWithinAt
  exact (hd.differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

/-! ### The `θ`-operator on series in `1/u` -/

/-- One step: `θ(Σ γₙu^{−n}) = Σ (−n)γₙu^{−n}` on `|u| > R`. -/
lemma n77_m9_theta_step {γ : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hs : Summable fun n ↦ ‖γ n‖ * R⁻¹ ^ n) {u : ℂ} (hu : R < ‖u‖) :
    n62_t_th (fun v ↦ ∑' n, γ n * (v⁻¹) ^ n) u = ∑' n : ℕ, -(n : ℂ) * γ n * (u⁻¹) ^ n := by
  have hU : IsOpen {v : ℂ | R < ‖v‖} := isOpen_lt continuous_const continuous_norm
  have hne : ∀ v ∈ {v : ℂ | R < ‖v‖}, v ≠ 0 := fun v hv h ↦ by
    simp only [mem_ofPred_eq, h, norm_zero] at hv; linarith
  have hu0 := hne u hu
  have hle : ∀ (n : ℕ) (v : ℂ), v ∈ {v : ℂ | R < ‖v‖} → ‖γ n * (v⁻¹) ^ n‖ ≤ ‖γ n‖ * R⁻¹ ^ n := by
    intro n v hv
    rw [norm_mul, norm_pow, norm_inv]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (inv_anti₀ hR (le_of_lt hv)) n) (norm_nonneg _)
  have hd : ∀ n : ℕ, DifferentiableOn ℂ (fun v ↦ γ n * (v⁻¹) ^ n) {v : ℂ | R < ‖v‖} :=
    fun n v hv ↦ (((differentiableAt_inv (hne v hv)).pow n).const_mul _).differentiableWithinAt
  have h := hasSum_deriv_of_summable_norm hs hd hU hle hu
  have hder : ∀ n : ℕ, u * deriv (fun v ↦ γ n * (v⁻¹) ^ n) u = -(n : ℂ) * γ n * (u⁻¹) ^ n := by
    intro n
    have h1 : HasDerivAt (fun v : ℂ ↦ γ n * (v⁻¹) ^ n)
        (γ n * (n * (u⁻¹) ^ (n - 1) * -(u ^ 2)⁻¹)) u :=
      ((hasDerivAt_inv hu0).pow n).const_mul (γ n)
    rw [h1.deriv]
    rcases n with _ | m
    · simp
    · push_cast
      rw [pow_succ u⁻¹ m, sq, mul_inv]
      linear_combination (-((m : ℂ) + 1) * γ (m + 1) * (u⁻¹) ^ m * u⁻¹) * mul_inv_cancel₀ hu0
  unfold n62_t_th
  rw [← h.tsum_eq, ← tsum_mul_left]
  exact tsum_congr hder

/-- Iterated: `θʲ(Σ γₙu^{−n}) = Σ (−n)ʲγₙu^{−n}` on `|u| > R`. -/
lemma n77_m9_theta_iter {γ : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hs : ∀ j : ℕ, Summable fun n : ℕ ↦ (n : ℝ) ^ j * ‖γ n‖ * R⁻¹ ^ n) (j : ℕ) {u : ℂ}
    (hu : R < ‖u‖) :
    n62_t_th^[j] (fun v ↦ ∑' n, γ n * (v⁻¹) ^ n) u =
      ∑' n : ℕ, (-(n : ℂ)) ^ j * γ n * (u⁻¹) ^ n := by
  have hU : IsOpen {v : ℂ | R < ‖v‖} := isOpen_lt continuous_const continuous_norm
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have he : n62_t_th^[j] (fun v ↦ ∑' n, γ n * (v⁻¹) ^ n) =ᶠ[𝓝 u]
        fun v ↦ ∑' n : ℕ, ((-(n : ℂ)) ^ j * γ n) * (v⁻¹) ^ n := by
      filter_upwards [hU.mem_nhds hu] with v hv using ih hv
    have hsj : Summable fun n : ℕ ↦ ‖(-(n : ℂ)) ^ j * γ n‖ * R⁻¹ ^ n := by
      refine (hs j).congr fun n ↦ ?_
      rw [norm_mul, norm_pow, norm_neg, Complex.norm_natCast]
    change u * deriv (n62_t_th^[j] (fun v ↦ ∑' n : ℕ, γ n * (v⁻¹) ^ n)) u = _
    rw [he.deriv_eq]
    have := n77_m9_theta_step hR hsj hu
    unfold n62_t_th at this
    rw [this]
    refine tsum_congr fun n ↦ ?_
    ring

/-! ### The identity `(e^{(m+1)t} + e^{2(m+1)t})τ_{m+1}(t) = τ_m(t)` -/

/-- `E_{n,k} = [tᵏ]((e^{nt} + e^{2nt})·τₙ(t)) = Σ_{i≤k} (n^{k−i} + (2n)^{k−i})/(k−i)!·τ_{n,i}`. -/
def n77_m9_E (n k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (k + 1),
    (((n : ℂ) ^ (k - i) + (2 * n) ^ (k - i)) / (k - i).factorial) * n62_s_tk n i

lemma n77_m9_tau_an (n : ℕ) : AnalyticAt ℂ (n43_tau n) 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [n62_s_tau_zero]; exact analyticAt_const
  · exact (n43_lemmaT hn).1.1.analyticAt (ball_mem_nhds _ (by positivity))

lemma n77_m9_E_taylor (n k : ℕ) :
    taylorCoeff (fun t ↦ n43_tau n t * (cexp ((n : ℂ) * t) + cexp ((2 * n : ℂ) * t))) k =
      n77_m9_E n k := by
  have hA : AnalyticAt ℂ (fun t : ℂ ↦ cexp ((n : ℂ) * t) + cexp ((2 * n : ℂ) * t)) 0 := by
    fun_prop
  rw [← coeff_taylorSer, taylorSer_mul (n77_m9_tau_an n) hA, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i (taylorSer (n43_tau n)) *
      coeff j (taylorSer fun t ↦ cexp ((n : ℂ) * t) + cexp ((2 * n : ℂ) * t)))]
  unfold n77_m9_E
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [taylorSer_add (by fun_prop) (by fun_prop), map_add, coeff_taylorSer, coeff_taylorSer,
    coeff_taylorSer, taylorCoeff_cexp_const_mul, taylorCoeff_cexp_const_mul]
  rw [n62_s_tk]
  unfold taylorCoeff
  ring

lemma n77_m9_tau_succ (m : ℕ) {t : ℂ} (ht : ((m : ℝ) + 1) * ‖t‖ < π) :
    n43_tau (m + 1) t * (cexp (((m + 1 : ℕ) : ℂ) * t) + cexp ((2 * (m + 1 : ℕ) : ℂ) * t)) =
      n43_tau m t := by
  have hm : (m : ℝ) * ‖t‖ < π := by nlinarith [norm_nonneg t]
  have hp := n43_poch_ne (n := m) hm
  have h1 : 1 + cexp (-(((m : ℂ) + 1) * t)) ≠ 0 := by
    refine n43_one_add_exp_ne ?_
    rw [norm_mul, show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.norm_natCast]; push_cast; exact ht
  have hpoch : n43_poch t (m + 1) = n43_poch t m * (1 + cexp (-(((m : ℂ) + 1) * t))) := by
    unfold n43_poch; rw [Finset.prod_range_succ]
  set E := cexp (((m + 1 : ℕ) : ℂ) * t)
  set Ei := cexp (-(((m : ℂ) + 1) * t))
  have hEE : E * Ei = 1 := by
    rw [← Complex.exp_add]; push_cast; ring_nf; exact Complex.exp_zero
  have e1 : cexp ((2 * (m + 1 : ℕ) : ℂ) * t) = E * E := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hA : cexp (-((((m + 1 : ℕ) : ℂ) ^ 2 + ((m + 1 : ℕ) : ℂ)) * t)) =
      cexp (-(((m : ℂ) ^ 2 + m) * t)) * Ei * Ei := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [n43_tau, n43_tau, hpoch, e1, hA, div_mul_eq_mul_div,
    div_eq_div_iff (mul_ne_zero two_ne_zero (mul_ne_zero hp h1)) (mul_ne_zero two_ne_zero hp)]
  linear_combination (2 * n43_poch t m * cexp (-(((m : ℂ) ^ 2 + m) * t)) * (Ei * (1 + E) + 1)) *
    hEE

lemma n77_m9_E_succ (m k : ℕ) : n77_m9_E (m + 1) k = n62_s_tk m k := by
  rw [← n77_m9_E_taylor]
  have h : (fun t ↦ n43_tau (m + 1) t * (cexp (((m + 1 : ℕ) : ℂ) * t) +
      cexp ((2 * (m + 1 : ℕ) : ℂ) * t))) =ᶠ[𝓝 0] n43_tau m := by
    have hb : ball (0 : ℂ) (π / ((m : ℝ) + 1)) ∈ 𝓝 0 := ball_mem_nhds _ (by positivity)
    filter_upwards [hb] with t ht
    rw [mem_ball, dist_zero_right, lt_div_iff₀ (by positivity)] at ht
    exact n77_m9_tau_succ m (by linarith)
  have := taylorSer_congr h
  rw [← coeff_taylorSer, this, coeff_taylorSer]
  rfl

lemma n77_m9_E_zero (k : ℕ) : n77_m9_E 0 k = if k = 0 then 1 else 0 := by
  rw [← n77_m9_E_taylor]
  have h : (fun t ↦ n43_tau 0 t * (cexp (((0 : ℕ) : ℂ) * t) + cexp ((2 * (0 : ℕ) : ℂ) * t))) =
      fun _ ↦ 1 := by
    funext t; rw [n62_s_tau_zero]; simp; norm_num
  rw [h, ← coeff_taylorSer, taylorSer_const, coeff_C]

/-! ### Summability -/

/-- `Σ_n nᵖ·2ⁿ·|τ_{n,i}|·R^{−n}` converges for `R > 2λ(c)`. -/
lemma n77_m9_sum_aux {c R : ℝ} (hc0 : 0 < c) (hc : c ≤ 3 / 10) (hR : 2 * n77_m9_lam c < R)
    (p i : ℕ) : Summable fun n : ℕ ↦ (n : ℝ) ^ p * 2 ^ n * ‖n62_s_tk n i‖ * R⁻¹ ^ n := by
  have hl := n77_m9_lam_pos hc
  have hR0 : 0 < R := by linarith
  have hq : 2 * n77_m9_lam c / R < 1 := (div_lt_one hR0).2 hR
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((summable_natCast_pow_mul_geometric (p + i) (by positivity) hq).mul_left
      (Real.exp c / 2 * c⁻¹ ^ i))
  have h := n77_m9_tk_le hc0 hc n i
  calc (n : ℝ) ^ p * 2 ^ n * ‖n62_s_tk n i‖ * R⁻¹ ^ n
      ≤ (n : ℝ) ^ p * 2 ^ n * (Real.exp c / 2 * n77_m9_lam c ^ n * (n / c) ^ i) * R⁻¹ ^ n := by
        gcongr
    _ = _ := by
        have hc' := hc0.ne'
        have hR' := hR0.ne'
        rw [div_pow, div_pow, pow_add, mul_pow]; field_simp
        rw [one_div, one_div, inv_pow, inv_pow]; field_simp

/-! ### The recursion -/

/-- `G̃_k(u) = (−2πi)ᵏ·c̃_k(u/2)`. -/
def n77_m9_Gt (k : ℕ) (u : ℂ) : ℂ := (-2 * π * I) ^ k * n77_m9_ct k (u / 2)

/-- `βᵢ(n) = −2·(−2πi)ⁱ·2ⁿ·τ_{n,i}`, so that `u·G̃ᵢ(u) = Σ βᵢ(n)u^{−n}`. -/
def n77_m9_beta (i n : ℕ) : ℂ := -2 * (-2 * π * I) ^ i * 2 ^ n * n62_s_tk n i

lemma n77_m9_uGt {i : ℕ} {u : ℂ} (hu : u ≠ 0) :
    u * n77_m9_Gt i u = ∑' n, n77_m9_beta i n * (u⁻¹) ^ n := by
  unfold n77_m9_Gt n77_m9_ct n77_m9_beta
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [inv_div, div_eq_mul_inv, pow_succ, mul_pow (2 : ℂ) u⁻¹ n]
  linear_combination (-(2 ^ n * 2) * (-2 * π * I) ^ i * n62_s_tk n i * (u⁻¹) ^ n) *
    mul_inv_cancel₀ hu

lemma n77_m9_beta_sum {c R : ℝ} (hc0 : 0 < c) (hc : c ≤ 3 / 10) (hR : 2 * n77_m9_lam c < R)
    (i j : ℕ) : Summable fun n : ℕ ↦ (n : ℝ) ^ j * ‖n77_m9_beta i n‖ * R⁻¹ ^ n := by
  refine ((n77_m9_sum_aux hc0 hc hR j i).mul_left (2 * (2 * π) ^ i)).congr fun n ↦ ?_
  unfold n77_m9_beta
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, Complex.norm_ofNat]
  have : ‖(-2 * π * I : ℂ)‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]; ring
  rw [this]; ring

/-- The summability of `Σ_n nᵖ·2ⁿ·τ_{n,i}·u^{−n}` for `|u| ≥ R`. -/
lemma n77_m9_sum_u {c R : ℝ} (hc0 : 0 < c) (hc : c ≤ 3 / 10) (hR : 2 * n77_m9_lam c < R)
    (p i : ℕ) {u : ℂ} (hu : R ≤ ‖u‖) :
    Summable fun n : ℕ ↦ (n : ℂ) ^ p * 2 ^ n * n62_s_tk n i * (u⁻¹) ^ n := by
  have hR0 : 0 < R := lt_of_le_of_lt (by have := n77_m9_lam_pos hc; positivity) hR
  refine Summable.of_norm_bounded (n77_m9_sum_aux hc0 hc hR p i) fun n ↦ ?_
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_natCast,
    Complex.norm_ofNat, norm_inv]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (inv_anti₀ hR0 hu) n)
    (by positivity)

/-- **The recursion of `G_k`** for `G̃`: on `|u| > R > 2λ(c)`,
`(1 − u)G̃_k(u) = δ_{k0} + Σ_{i<k} h_{k−i}·θ^{k−i}(u·G̃ᵢ(u))`. -/
theorem n77_m9_Gt_rec {c R : ℝ} (hc0 : 0 < c) (hc : c ≤ 3 / 10) (hR : 2 * n77_m9_lam c < R)
    (k : ℕ) {u : ℂ} (hu : R < ‖u‖) :
    (1 - u) * n77_m9_Gt k u = (if k = 0 then 1 else 0) + ∑ i ∈ Finset.range k,
      n62_t_h (k - i) * n62_t_th^[k - i] (fun v ↦ v * n77_m9_Gt i v) u := by
  have hl := n77_m9_lam_pos hc
  have hR0 : 0 < R := by linarith
  have hU : IsOpen {v : ℂ | R < ‖v‖} := isOpen_lt continuous_const continuous_norm
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu; linarith
  set ω : ℂ := -2 * π * I with hω
  -- the θ-terms
  have hth : ∀ i ∈ Finset.range k, n62_t_th^[k - i] (fun v ↦ v * n77_m9_Gt i v) u =
      ∑' n : ℕ, (-(n : ℂ)) ^ (k - i) * n77_m9_beta i n * (u⁻¹) ^ n := by
    intro i _
    have heq : EqOn (fun v ↦ v * n77_m9_Gt i v) (fun v ↦ ∑' n, n77_m9_beta i n * (v⁻¹) ^ n)
        {v : ℂ | R < ‖v‖} := fun v hv ↦ n77_m9_uGt (fun h ↦ by
          simp only [mem_ofPred_eq, h, norm_zero] at hv; linarith)
    rw [n62_t_th_iter_congr hU heq (k - i) hu]
    exact n77_m9_theta_iter hR0 (n77_m9_beta_sum hc0 hc hR i) (k - i) hu
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [hth i hi]]
  -- per-`n` algebra
  have hterm : ∀ i ∈ Finset.range k, ∀ n : ℕ,
      n62_t_h (k - i) * ((-(n : ℂ)) ^ (k - i) * n77_m9_beta i n * (u⁻¹) ^ n) =
        -(ω ^ k) * ((((n : ℂ) ^ (k - i) + (2 * n) ^ (k - i)) / (k - i).factorial) *
          (2 ^ n * n62_s_tk n i * (u⁻¹) ^ n)) := by
    intro i hi n
    have hik : i ≤ k := (Finset.mem_range.1 hi).le
    have hωk : ω ^ k = ω ^ i * ω ^ (k - i) := by rw [← pow_add, Nat.add_sub_cancel' hik]
    have e1 : (2 * π * I) ^ (k - i) * (-(n : ℂ)) ^ (k - i) = ω ^ (k - i) * (n : ℂ) ^ (k - i) := by
      rw [← mul_pow, ← mul_pow]; congr 1; rw [hω]; ring
    have e2 : (4 * π * I) ^ (k - i) * (-(n : ℂ)) ^ (k - i) =
        ω ^ (k - i) * (2 * n : ℂ) ^ (k - i) := by
      rw [← mul_pow, ← mul_pow]; congr 1; rw [hω]; ring
    rw [hωk]
    unfold n62_t_h n77_m9_beta
    rw [← hω]
    generalize ((k - i).factorial : ℂ) = F
    linear_combination (-(ω ^ i * 2 ^ n * n62_s_tk n i * (u⁻¹) ^ n / F)) * (e1 + e2)
  have hsumi : ∀ i ∈ Finset.range k, Summable fun n : ℕ ↦
      n62_t_h (k - i) * ((-(n : ℂ)) ^ (k - i) * n77_m9_beta i n * (u⁻¹) ^ n) := by
    intro i hi
    refine Summable.congr ?_ fun n ↦ (hterm i hi n).symm
    have h1 := n77_m9_sum_u hc0 hc hR (k - i) i hu.le
    refine ((h1.mul_left (1 + 2 ^ (k - i))).mul_left
      (-(ω ^ k) / ((k - i).factorial : ℂ))).congr fun n ↦ ?_
    rw [mul_pow]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ (tsum_mul_left).symm, ← Summable.tsum_finsetSum hsumi]
  -- `Σ_{i<k} (…) = E_{n,k} − 2τ_{n,k}`
  have hE : ∀ n : ℕ, ∑ i ∈ Finset.range k,
      n62_t_h (k - i) * ((-(n : ℂ)) ^ (k - i) * n77_m9_beta i n * (u⁻¹) ^ n) =
        -(ω ^ k) * ((n77_m9_E n k - 2 * n62_s_tk n k) * 2 ^ n * (u⁻¹) ^ n) := by
    intro n
    rw [Finset.sum_congr rfl fun i hi ↦ hterm i hi n, ← Finset.mul_sum]
    congr 1
    unfold n77_m9_E
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, show ∀ S T : ℂ, S + (1 + 1) * T - 2 * T = S from fun S T ↦ by ring,
      Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [tsum_congr hE]
  -- the summable pieces
  set S := ∑' n : ℕ, n62_s_tk n k * 2 ^ n * (u⁻¹) ^ n with hSdef
  have hsT : Summable fun n : ℕ ↦ n62_s_tk n k * 2 ^ n * (u⁻¹) ^ n := by
    refine (n77_m9_sum_u hc0 hc hR 0 k hu.le).congr fun n ↦ ?_
    ring
  have hsE : Summable fun n : ℕ ↦ n77_m9_E n k * 2 ^ n * (u⁻¹) ^ n := by
    have : (fun n : ℕ ↦ n77_m9_E n k * 2 ^ n * (u⁻¹) ^ n) = fun n : ℕ ↦ ∑ i ∈ Finset.range (k + 1),
        ((1 + 2 ^ (k - i)) / (k - i).factorial : ℂ) *
          ((n : ℂ) ^ (k - i) * 2 ^ n * n62_s_tk n i * (u⁻¹) ^ n) := by
      funext n; unfold n77_m9_E; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow]; ring
    rw [this]
    exact summable_sum fun i _ ↦ (n77_m9_sum_u hc0 hc hR _ i hu.le).mul_left _
  -- the shift `E_{n+1,k} = τ_{n,k}`
  have hshift : ∑' n : ℕ, n77_m9_E n k * 2 ^ n * (u⁻¹) ^ n =
      (if k = 0 then 1 else 0) + 2 * u⁻¹ * S := by
    rw [hsE.tsum_eq_zero_add, n77_m9_E_zero, hSdef, ← tsum_mul_left]
    simp only [pow_zero, mul_one]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [n77_m9_E_succ]; ring
  have hlin : ∑' n : ℕ, -(ω ^ k) * ((n77_m9_E n k - 2 * n62_s_tk n k) * 2 ^ n * (u⁻¹) ^ n) =
      -(ω ^ k) * (∑' n : ℕ, n77_m9_E n k * 2 ^ n * (u⁻¹) ^ n - 2 * S) := by
    rw [tsum_mul_left, hSdef, ← tsum_mul_left (a := (2 : ℂ)), ← hsE.tsum_sub (hsT.mul_left 2)]
    congr 1; refine tsum_congr fun n ↦ ?_; ring
  rw [hlin, hshift]
  -- the left side
  have hct : n77_m9_ct k (u / 2) = -(2 * u⁻¹) * S := by
    unfold n77_m9_ct; rw [hSdef, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    rw [inv_div, div_eq_mul_inv, pow_succ, mul_pow (2 : ℂ) u⁻¹ n]; ring
  have hL : (1 - u) * n77_m9_Gt k u = ω ^ k * (-(2 * u⁻¹) * S + 2 * S) := by
    unfold n77_m9_Gt; rw [hct, ← hω]
    linear_combination (ω ^ k * 2 * S) * mul_inv_cancel₀ hu0
  rw [hL]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, ite_true]; ring
  · simp only [hk.ne', ite_false]; ring

/-- `G̃_k = G_k` on `|u| > R > 2λ(c)`. -/
theorem n77_m9_Gt_eq {c R : ℝ} (hc0 : 0 < c) (hc : c ≤ 3 / 10) (hR : 2 * n77_m9_lam c < R)
    (k : ℕ) : EqOn (n77_m9_Gt k) (n62_t_G k) {u : ℂ | R < ‖u‖} := by
  have hU : IsOpen {v : ℂ | R < ‖v‖} := isOpen_lt continuous_const continuous_norm
  have hR1 : 1 ≤ R := by
    have : 1 ≤ 2 * n77_m9_lam c := by
      unfold n77_m9_lam
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]
      have := Real.add_one_le_exp c; linarith
    linarith
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro u hu
    have hu1 : 1 - u ≠ 0 := fun h ↦ by
      have : u = 1 := by linear_combination -h
      simp only [mem_ofPred_eq, this, norm_one] at hu; linarith
    have hrec := n77_m9_Gt_rec hc0 hc hR k hu
    have hsum : ∑ i ∈ Finset.range k, n62_t_h (k - i) *
        n62_t_th^[k - i] (fun v ↦ v * n62_t_G i v) u = ∑ i ∈ Finset.range k, n62_t_h (k - i) *
          n62_t_th^[k - i] (fun v ↦ v * n77_m9_Gt i v) u := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have heq : EqOn (fun v ↦ v * n62_t_G i v) (fun v ↦ v * n77_m9_Gt i v)
          {v : ℂ | R < ‖v‖} := fun v hv ↦ by
        simp only; rw [ih i (Finset.mem_range.1 hi) hv]
      rw [n62_t_th_iter_congr hU heq (k - i) hu]
    rw [n62_t_G_eq, hsum, ← hrec]
    field_simp

/-! ### The identification and the bound -/

/-- **`c̃_k(z) = c_k(z)` for `|z| > ½`.** -/
theorem n77_m9_ct_eq (k : ℕ) {z : ℂ} (hz : 1 / 2 < ‖z‖) : n77_m9_ct k z = n77_m9_c k z := by
  obtain ⟨c, hc0, hc, hlam⟩ := n77_m9_exists_c (r := (1 / 2 + ‖z‖) / 2) (by linarith)
  have hmem : (2 * z : ℂ) ∈ {u : ℂ | 1 / 2 + ‖z‖ < ‖u‖} := by
    change 1 / 2 + ‖z‖ < ‖2 * z‖
    rw [norm_mul, Complex.norm_ofNat]; linarith
  have h := n77_m9_Gt_eq hc0 hc (R := 1 / 2 + ‖z‖) (by linarith) k hmem
  unfold n77_m9_Gt at h
  rw [mul_div_cancel_left₀ z two_ne_zero] at h
  have hω : (-2 * π * I : ℂ) ^ k ≠ 0 := by
    refine pow_ne_zero _ ?_
    simp [Real.pi_pos.ne', I_ne_zero]
  unfold n77_m9_c n62_t_c
  rw [← h]
  field_simp

/-- `λ = e^{0.3}/(1 + e^{−0.3}cos 0.3) ≤ 0.790458` (numerically `0.7904401`). -/
lemma n77_m9_lam_num : n43_lam ≤ 0.790458 := by
  have hE : Real.exp (3 / 10) ≤ 1.3498589 := by
    have h := Real.exp_bound (x := 3 / 10) (by norm_num [abs_of_pos]) (n := 7) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
    linarith [(abs_le.1 h).2]
  have hc1 : (1 : ℝ) - (3 / 40) ^ 2 / 2 ≤ Real.cos (3 / 40) := Real.one_sub_sq_div_two_le_cos
  have hc2 : Real.cos (3 / 20) = 2 * Real.cos (3 / 40) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; norm_num
  have hc3 : Real.cos (3 / 10) = 2 * Real.cos (3 / 20) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; norm_num
  have hc4 : (0.98876 : ℝ) ≤ Real.cos (3 / 20) := by rw [hc2]; nlinarith
  have hc5 : (0.955315 : ℝ) ≤ Real.cos (3 / 10) := by rw [hc3]; nlinarith
  have hEp := Real.exp_pos (3 / 10)
  have hEi : Real.exp (-(3 / 10)) = (Real.exp (3 / 10))⁻¹ := Real.exp_neg _
  have hmc : n43_mc = 1 + Real.cos (3 / 10) / Real.exp (3 / 10) := by
    rw [n43_mc, hEi]; ring
  unfold n43_lam
  rw [hmc, div_le_iff₀ (by positivity)]
  rw [show (0.790458 : ℝ) * (1 + Real.cos (3 / 10) / Real.exp (3 / 10)) =
    (0.790458 * (Real.exp (3 / 10) + Real.cos (3 / 10))) / Real.exp (3 / 10) by field_simp]
  rw [le_div_iff₀ hEp]
  nlinarith

/-- `A₀ = e^{0.3}/(2(1 − λ)) ≤ 3.221` and `B₀ = 1/(0.3(1 − λ)) ≤ 15.91`. -/
lemma n77_m9_A0B0 : Real.exp (3 / 10) / (2 * (1 - n43_lam)) ≤ 3.221 ∧
    1 / (3 / 10 * (1 - n43_lam)) ≤ 15.91 := by
  have hl := n77_m9_lam_num
  have hE : Real.exp (3 / 10) ≤ 1.3498589 := by
    have h := Real.exp_bound (x := 3 / 10) (by norm_num [abs_of_pos]) (n := 7) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
    linarith [(abs_le.1 h).2]
  constructor
  · rw [div_le_iff₀ (by linarith)]; nlinarith
  · rw [div_le_iff₀ (by linarith)]; nlinarith

/-- `|c_k(z)| ≤ A₀·k!·B₀ᵏ` for `|z| ≥ 1`, `A₀ = 3.221`, `B₀ = 15.91`. -/
theorem n77_m9_c_bound (k : ℕ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖n77_m9_c k z‖ ≤ 3.221 * k ! * 15.91 ^ k := by
  rw [← n77_m9_ct_eq k (by linarith)]
  have hcf : ∀ n k, ‖(-1) ^ n * (-(z⁻¹) ^ (n + 1) * n62_s_tk n k)‖ ≤
      Real.exp (3 / 10) / 2 * n43_lam ^ n * (n / (3 / 10)) ^ k := by
    intro n k
    rw [norm_mul, norm_mul, norm_neg, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_inv]
    have : ‖z‖⁻¹ ^ (n + 1) ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hz)
    calc ‖z‖⁻¹ ^ (n + 1) * ‖n62_s_tk n k‖ ≤ 1 * ‖n62_s_tk n k‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact n62_s_tk_le n k
  have h := n62_s_core_bound n62_s_M_nonneg n62_s_lam_nonneg n62_s_lam_lt hcf k
  have e : ∑' n : ℕ, (-1 : ℂ) ^ n * ((-1) ^ n * (-(z⁻¹) ^ (n + 1) * n62_s_tk n k)) =
      n77_m9_ct k z := by
    unfold n77_m9_ct
    refine tsum_congr fun n ↦ ?_
    rw [← mul_assoc, ← mul_pow, show (-1 : ℂ) * -1 = 1 by norm_num, one_pow, one_mul]
  rw [e] at h
  refine h.trans ?_
  obtain ⟨hA, hB⟩ := n77_m9_A0B0
  rw [div_div] at h ⊢
  have hB0 : 0 ≤ 1 / (3 / 10 * (1 - n43_lam)) := by
    have := n62_s_lam_lt; exact div_nonneg zero_le_one (by nlinarith)
  gcongr

/-- **v276 Lemma P376**: with `τ_{n,k} = [tᵏ]τₙ(t)`, `τₙ(t) = q^{n²+n}/(2(−q; q)ₙ)`, `q = e^{−t}`:
(1) for every `k` the series `c̃_k(z) = Σ_{n≥0} (−z^{−n−1})·τ_{n,k}` converges absolutely for
`|z| > ½` and defines a holomorphic function there; (2) `c̃_k(z) = c_k(z)` for `|z| > ½`, where
`c_k` is the coefficient of `tᵏ` in the trivial series `𝓕(z; t)` of v33 §4, and
`|c_k(z)| ≤ A₀·k!·B₀ᵏ` for `|z| = 1` (indeed `|z| ≥ 1`).

Scope: `c_k(z) = c_k^{(x)}(z)/(−2πi)ᵏ` with `c_k^{(x)} = N62.n62_t_c k`, the rational
continuation of v33's coefficients in `x` (`x = t/(−2πi)`); "locally uniformly" is replaced by
holomorphy of the sum; the constant is `A₀ = 3.221` (the text's `3.22` is rounded down: the exact
value is `e^{0.3}/(2(1 − λ)) = 3.22070`), `B₀ = 15.91`.
[formalises: v276 Lemma P376] -/
theorem n77_m9_lemP376 :
    (∀ k : ℕ, (∀ z : ℂ, 1 / 2 < ‖z‖ →
        Summable fun n : ℕ ↦ ‖-(z⁻¹) ^ (n + 1) * n62_s_tk n k‖) ∧
      DifferentiableOn ℂ (n77_m9_ct k) {z : ℂ | 1 / 2 < ‖z‖}) ∧
    (∀ k : ℕ, ∀ z : ℂ, 1 / 2 < ‖z‖ → n77_m9_ct k z = n77_m9_c k z) ∧
    ∀ k : ℕ, ∀ z : ℂ, ‖z‖ = 1 → ‖n77_m9_c k z‖ ≤ 3.221 * k ! * 15.91 ^ k :=
  ⟨fun k ↦ ⟨fun _ hz ↦ n77_m9_ct_summable hz k, n77_m9_ct_diff k⟩,
    fun k _ hz ↦ n77_m9_ct_eq k hz, fun k _ hz ↦ n77_m9_c_bound k hz.ge⟩

end MockTheta.N77
