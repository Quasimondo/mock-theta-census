module

public import MockTheta.N58TSeries
public import QSeries.Analytic.TaylorCoeffZero
public import QSeries.Analytic.PolyGrowthPowerSeries
import Mathlib.Tactic

/-!
# v33 §4: the coefficients `c_k(z)` of the trivial series and their continuation

The `n`-th term of `F(z; e^{2πix})` is `(2z)ⁿ·A_n(x)` with `A_n(x) = ∏_{j=1}^{n} h(jx)`,
`h(v) = (e^{2πiv} + e^{4πiv})/2`; its coefficient of `xᵏ` is `(2z)ⁿ·a_{k,n}`,
`a_{k,n} = [xᵏ]A_n` (`= π_k(n)` of the text). From `A_{n+1}(x) = A_n(x)·h((n+1)x)`:
`a_{k,n+1} = Σ_{i ≤ k} a_{i,n}·h_{k−i}·(n+1)^{k−i}`, `h_i = ((2πi)ⁱ + (4πi)ⁱ)/(2·i!)`. Hence
`G_k(u) = Σ_n a_{k,n}uⁿ` satisfies `(1 − u)·G_k(u) = δ_{k0} + Σ_{i<k} h_{k−i}·θ^{k−i}(u·G_i(u))`,
`θ = u·d/du`. We *define* `G_k` by this recursion (`G_0 = 1/(1 − u)`), so that `G_k` is
holomorphic on `ℂ \ {1}` (it is built from `1/(1 − u)` by `θ`, products with polynomials and
division by `1 − u`, hence rational), and prove `G_k(u) = Σ_n a_{k,n}uⁿ` for `|u| < 1`.
`c_k(z) = G_k(2z)`.

* `n62_t_a_succ`, `n62_t_a_zero`, `n62_t_a_bound` (`|a_{k,n}| ≤ e^{4π}(n+1)^{2k}`);
* `n62_t_G_eq`, `n62_t_G_diff` (holomorphy on `u ≠ 1`), `n62_t_G_series`;
* `n62_t_tau_eq`: `τ_n(x) = (2w(x))ⁿ·A_n(y(x))` for the terms `n58_T_tau` of v33 §4.
-/

@[expose] public section

open Complex Set Filter Topology Metric PowerSeries
open scoped QTheory Real

noncomputable section

namespace MockTheta.N62

open MockTheta.N58 QSeries.Analytic QSeries.Modular

/-- `h_i = ((2πi)ⁱ + (4πi)ⁱ)/(2·i!)`, the Taylor coefficients of `h`. -/
def n62_t_h (i : ℕ) : ℂ := ((2 * π * I) ^ i + (4 * π * I) ^ i) / (2 * i.factorial)

/-- `h(v) = (e^{2πiv} + e^{4πiv})/2`. -/
def n62_t_hf (v : ℂ) : ℂ := (cexp (2 * π * I * v) + cexp (4 * π * I * v)) / 2

/-- `A_n(v) = ∏_{j=1}^{n} h(jv)`. -/
def n62_t_A (n : ℕ) (v : ℂ) : ℂ := ∏ j ∈ Finset.range n, n62_t_hf (((j : ℂ) + 1) * v)

/-- `a_{k,n} = [vᵏ]A_n`. -/
def n62_t_a (k n : ℕ) : ℂ := taylorCoeff (n62_t_A n) k

lemma n62_t_hf_diff : Differentiable ℂ n62_t_hf := by
  unfold n62_t_hf; fun_prop

lemma n62_t_A_diff (n : ℕ) : Differentiable ℂ (n62_t_A n) := by
  unfold n62_t_A n62_t_hf; fun_prop

lemma n62_t_h_zero : n62_t_h 0 = 1 := by simp [n62_t_h]

lemma n62_t_hf_ser (c : ℂ) :
    taylorSer (fun v ↦ n62_t_hf (c * v)) = PowerSeries.mk fun i ↦ n62_t_h i * c ^ i := by
  ext i
  rw [coeff_taylorSer, coeff_mk, taylorCoeff]
  have he : (fun v ↦ n62_t_hf (c * v)) =
      fun v ↦ 2⁻¹ * (cexp ((2 * π * I * c) * v) + cexp ((4 * π * I * c) * v)) := by
    funext v; simp only [n62_t_hf]; ring_nf
  rw [he, iteratedDeriv_const_mul_field, iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  simp only [iteratedDeriv_cexp_const_mul, mul_zero, Complex.exp_zero, mul_one, n62_t_h]
  have h2 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  field_simp
  ring

lemma n62_t_a_zero (k : ℕ) : n62_t_a k 0 = if k = 0 then 1 else 0 := by
  have h : n62_t_A 0 = fun _ ↦ 1 := by funext v; simp [n62_t_A]
  rw [n62_t_a, h, ← coeff_taylorSer, taylorSer_const, coeff_C]

/-- **The recursion** `a_{k,n+1} = Σ_{i ≤ k} a_{i,n}·h_{k−i}·(n+1)^{k−i}`. -/
lemma n62_t_a_succ (k n : ℕ) : n62_t_a k (n + 1) =
    ∑ i ∈ Finset.range (k + 1), n62_t_a i n * (n62_t_h (k - i) * ((n : ℂ) + 1) ^ (k - i)) := by
  have h : n62_t_A (n + 1) = fun v ↦ n62_t_A n v * n62_t_hf (((n : ℂ) + 1) * v) := by
    funext v; simp [n62_t_A, Finset.prod_range_succ]
  have hA : AnalyticAt ℂ (n62_t_A n) 0 := (n62_t_A_diff n).analyticAt 0
  have hH : AnalyticAt ℂ (fun v ↦ n62_t_hf (((n : ℂ) + 1) * v)) 0 :=
    (n62_t_hf_diff.comp (by fun_prop : Differentiable ℂ fun v ↦ ((n : ℂ) + 1) * v)).analyticAt 0
  rw [n62_t_a, h, ← coeff_taylorSer, taylorSer_mul hA hH,
    n62_t_hf_ser, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ coeff i (taylorSer (n62_t_A n)) * coeff j (PowerSeries.mk fun i ↦
        n62_t_h i * ((n : ℂ) + 1) ^ i))]
  simp only [coeff_taylorSer, coeff_mk, n62_t_a]

lemma n62_t_norm_hf_le (w : ℂ) : ‖n62_t_hf w‖ ≤ Real.exp (4 * π * ‖w‖) := by
  have h1 : ∀ c : ℝ, 0 ≤ c → ‖cexp (c * I * w)‖ ≤ Real.exp (c * ‖w‖) := fun c hc ↦ by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have : (↑c * I * w).re = -(c * w.im) := by simp
    rw [this]
    have := neg_abs_le w.im
    have := abs_im_le_norm w
    nlinarith
  have e2 : cexp (2 * π * I * w) = cexp (((2 * π : ℝ) : ℂ) * I * w) := by push_cast; ring_nf
  have e4 : cexp (4 * π * I * w) = cexp (((4 * π : ℝ) : ℂ) * I * w) := by push_cast; ring_nf
  have hp := Real.pi_pos
  have a2 := h1 (2 * π) (by positivity)
  have a4 := h1 (4 * π) (by positivity)
  have hle : Real.exp (2 * π * ‖w‖) ≤ Real.exp (4 * π * ‖w‖) :=
    Real.exp_le_exp.2 (by nlinarith [norm_nonneg w])
  unfold n62_t_hf
  rw [norm_div, e2, e4]
  simp only [Complex.norm_ofNat]
  calc ‖cexp (((2 * π : ℝ) : ℂ) * I * w) + cexp (((4 * π : ℝ) : ℂ) * I * w)‖ / 2 ≤
      (Real.exp (4 * π * ‖w‖) + Real.exp (4 * π * ‖w‖)) / 2 := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add (a2.trans hle) a4)
    _ = Real.exp (4 * π * ‖w‖) := by ring

lemma n62_t_norm_A_le (n : ℕ) (v : ℂ) :
    ‖n62_t_A n v‖ ≤ Real.exp (4 * π * ((n : ℝ) * n * ‖v‖)) := by
  unfold n62_t_A
  rw [norm_prod]
  calc ∏ j ∈ Finset.range n, ‖n62_t_hf (((j : ℂ) + 1) * v)‖ ≤
      ∏ _j ∈ Finset.range n, Real.exp (4 * π * ((n : ℝ) * ‖v‖)) := by
        refine Finset.prod_le_prod₀ (h0 := fun _ _ ↦ norm_nonneg _) (h1 := fun j hj ↦ ?_)
        refine (n62_t_norm_hf_le _).trans (Real.exp_le_exp.2 ?_)
        have hj' : (j : ℝ) + 1 ≤ n := by
          have := Finset.mem_range.1 hj
          exact_mod_cast this
        rw [norm_mul]
        have : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by
          rw [show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
          push_cast; ring
        rw [this]
        have := Real.pi_pos
        have := norm_nonneg v
        gcongr
    _ = Real.exp (4 * π * ((n : ℝ) * n * ‖v‖)) := by
        rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
        ring_nf

/-- `|a_{k,n}| ≤ e^{4π}(n+1)^{2k}` (Cauchy's estimate on the disc of radius `1/(n+1)²`). -/
lemma n62_t_a_bound (k n : ℕ) : ‖n62_t_a k n‖ ≤ Real.exp (4 * π) * ((n : ℝ) + 1) ^ (2 * k) := by
  set ρ : ℝ := 1 / ((n : ℝ) + 1) ^ 2
  have hρ : 0 < ρ := by positivity
  have hM : ∀ y ∈ closedBall (0 : ℂ) ρ, ‖n62_t_A n y‖ ≤ Real.exp (4 * π) := by
    intro y hy
    rw [mem_closedBall, dist_zero_right] at hy
    refine (n62_t_norm_A_le n y).trans (Real.exp_le_exp.2 ?_)
    have h1 : (n : ℝ) * n * ‖y‖ ≤ 1 := by
      have hn : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
      have : (n : ℝ) * n * ρ ≤ 1 := by
        simp only [ρ]
        rw [mul_one_div, div_le_one hn]
        nlinarith
      calc (n : ℝ) * n * ‖y‖ ≤ (n : ℝ) * n * ρ := by gcongr
        _ ≤ 1 := this
    nlinarith [Real.pi_pos]
  have h := norm_iteratedDeriv_le_of_closedBall (n62_t_A_diff n).differentiableOn hρ
    (subset_univ _) hM k
  rw [n62_t_a, taylorCoeff, norm_div, Complex.norm_natCast]
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [div_le_iff₀ hf]
  calc ‖iteratedDeriv k (n62_t_A n) 0‖ ≤ k.factorial * Real.exp (4 * π) / ρ ^ k := h
    _ = Real.exp (4 * π) * ((n : ℝ) + 1) ^ (2 * k) * k.factorial := by
        simp only [ρ]
        rw [one_div, inv_pow, div_inv_eq_mul, pow_mul]
        ring

lemma n62_t_a_poly (k : ℕ) : PolyGrowth (n62_t_a k) :=
  ⟨Real.exp (4 * π), 2 * k, n62_t_a_bound k⟩

/-! ### The functions `G_k` -/

/-- `θ = u·d/du`. -/
def n62_t_th (f : ℂ → ℂ) : ℂ → ℂ := fun v ↦ v * deriv f v

/-- `G_k(u) = (δ_{k0} + Σ_{i<k} h_{k−i}·θ^{k−i}(u·G_i(u)))/(1 − u)`. -/
def n62_t_G : ℕ → ℂ → ℂ
  | k => fun u ↦ ((if k = 0 then 1 else 0) + ∑ i ∈ (Finset.range k).attach,
      n62_t_h (k - i) * n62_t_th^[k - i] (fun v ↦ v * n62_t_G i v) u) / (1 - u)
termination_by k => k
decreasing_by exact Finset.mem_range.1 i.2

/-- `c_k(z) = G_k(2z)`, the coefficient of `xᵏ` in the trivial series `𝓕(z; x)`. -/
def n62_t_c (k : ℕ) (z : ℂ) : ℂ := n62_t_G k (2 * z)

lemma n62_t_G_eq (k : ℕ) (u : ℂ) : n62_t_G k u = ((if k = 0 then 1 else 0) +
    ∑ i ∈ Finset.range k, n62_t_h (k - i) * n62_t_th^[k - i] (fun v ↦ v * n62_t_G i v) u) /
      (1 - u) := by
  rw [n62_t_G]
  simp only
  rw [Finset.sum_attach (Finset.range k)
    (fun i ↦ n62_t_h (k - i) * n62_t_th^[k - i] (fun v ↦ v * n62_t_G i v) u)]

lemma n62_t_th_iter_diff {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (j : ℕ) : DifferentiableOn ℂ (n62_t_th^[j] f) U := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact differentiableOn_id.mul (ih.deriv hU)

lemma n62_t_th_iter_congr {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (h : EqOn f g U) (j : ℕ) :
    EqOn (n62_t_th^[j] f) (n62_t_th^[j] g) U := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro v hv
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [n62_t_th]
    have he : n62_t_th^[j] f =ᶠ[𝓝 v] n62_t_th^[j] g := by
      filter_upwards [hU.mem_nhds hv] with w hw using ih hw
    rw [he.deriv_eq]

lemma n62_t_th_iter_series {b : ℕ → ℂ} (hb : PolyGrowth b) (j : ℕ) :
    EqOn (n62_t_th^[j] fun v ↦ ∑' n, b n * v ^ n)
      (fun u ↦ ∑' n : ℕ, (n : ℂ) ^ j * b n * u ^ n) (ball 0 1) := by
  induction j generalizing b with
  | zero => intro u _; simp
  | succ j ih =>
    intro u hu
    rw [Function.iterate_succ_apply']
    have hu' : ‖u‖ < 1 := by rwa [mem_ball, dist_zero_right] at hu
    have h1 := n62_t_th_iter_congr isOpen_ball (ih hb) 1 hu
    simp only [Function.iterate_one] at h1
    rw [h1]
    simp only [n62_t_th]
    have h2 := (hb.mul_pow j).theta hu'
    simp only [mul_assoc] at h2 ⊢
    rw [h2]
    refine tsum_congr fun n ↦ ?_
    ring

lemma n62_t_G_diff (k : ℕ) : DifferentiableOn ℂ (n62_t_G k) {u | u ≠ 1} := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hU : IsOpen {u : ℂ | u ≠ 1} := isOpen_ne
    have he : n62_t_G k = fun u ↦ ((if k = 0 then 1 else 0) + ∑ i ∈ Finset.range k,
        n62_t_h (k - i) * n62_t_th^[k - i] (fun v ↦ v * n62_t_G i v) u) / (1 - u) := by
      funext u; exact n62_t_G_eq k u
    rw [he]
    refine DifferentiableOn.div ?_ (by fun_prop) fun u hu ↦ sub_ne_zero.2 (Ne.symm hu)
    refine (differentiableOn_const _).add (DifferentiableOn.fun_sum fun i hi ↦ ?_)
    exact (differentiableOn_const _).mul (n62_t_th_iter_diff hU
      (differentiableOn_id.mul (ih i (Finset.mem_range.1 hi))) _)

/-- **The series** `G_k(u) = Σ_n a_{k,n}uⁿ` for `|u| < 1`. -/
theorem n62_t_G_series (k : ℕ) {u : ℂ} (hu : ‖u‖ < 1) :
    n62_t_G k u = ∑' n, n62_t_a k n * u ^ n := by
  induction k using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    have hu1 : 1 - u ≠ 0 := by
      intro h
      have : u = 1 := by linear_combination -h
      rw [this, norm_one] at hu
      exact lt_irrefl _ hu
    -- the terms `θ^{k−i}(u·G_i)`
    have hT : ∀ i ∈ Finset.range k, n62_t_th^[k - i] (fun v ↦ v * n62_t_G i v) u =
        ∑' n : ℕ, (n : ℂ) ^ (k - i) * seqShift (n62_t_a i) n * u ^ n := by
      intro i hi
      have hik := Finset.mem_range.1 hi
      have heq : EqOn (fun v ↦ v * n62_t_G i v) (fun v ↦ ∑' n, seqShift (n62_t_a i) n * v ^ n)
          (ball 0 1) := by
        intro v hv
        have hv' : ‖v‖ < 1 := by rwa [mem_ball, dist_zero_right] at hv
        simp only
        rw [ih i hik hv', (n62_t_a_poly i).mul_self hv']
      have hub : u ∈ ball (0 : ℂ) 1 := by rwa [mem_ball, dist_zero_right]
      rw [n62_t_th_iter_congr isOpen_ball heq _ hub,
        n62_t_th_iter_series (n62_t_a_poly i).shift _ hub]
    set d : ℕ → ℂ := fun n ↦ (if n = 0 then (if k = 0 then 1 else 0) else 0) +
      ∑ i ∈ Finset.range k, n62_t_h (k - i) * ((n : ℂ) ^ (k - i) * seqShift (n62_t_a i) n)
    have hs : ∀ i, Summable fun n : ℕ ↦ (n : ℂ) ^ (k - i) * seqShift (n62_t_a i) n * u ^ n :=
      fun i ↦ ((n62_t_a_poly i).shift.mul_pow _).summable hu
    have hnum : ((if k = 0 then 1 else 0) + ∑ i ∈ Finset.range k, n62_t_h (k - i) *
        n62_t_th^[k - i] (fun v ↦ v * n62_t_G i v) u) = ∑' n, d n * u ^ n := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [hT i hi]]
      simp only [d, add_mul, Finset.sum_mul]
      rw [(((PolyGrowth.single _).summable hu)).tsum_add, Summable.tsum_finsetSum,
        tsum_eq_single 0]
      · simp only [ite_true, pow_zero, mul_one]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← tsum_mul_left]
        exact tsum_congr fun n ↦ by ring
      · intro n hn; simp [hn]
      · intro i _
        refine ((hs i).mul_left (n62_t_h (k - i))).congr fun n ↦ ?_
        ring
      · refine summable_sum fun i _ ↦ ((hs i).mul_left (n62_t_h (k - i))).congr fun n ↦ ?_
        ring
    have hd : ∀ n, d n = n62_t_a k n - seqShift (n62_t_a k) n := by
      intro n
      rcases n with _ | m
      · simp only [d, ite_true, seqShift, sub_zero, n62_t_a_zero]
        rw [Finset.sum_eq_zero, add_zero]
        intro i hi
        simp
      · simp only [d, Nat.succ_ne_zero, ite_false, zero_add, seqShift, Nat.add_sub_cancel]
        rw [n62_t_a_succ, Finset.sum_range_succ, Nat.sub_self, n62_t_h_zero, pow_zero]
        push_cast
        rw [mul_one, mul_one, add_sub_cancel_right]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hS : (1 - u) * ∑' n, n62_t_a k n * u ^ n = ∑' n, d n * u ^ n := by
      rw [sub_mul, one_mul, (n62_t_a_poly k).mul_self hu,
        ← ((n62_t_a_poly k).summable hu).tsum_sub ((n62_t_a_poly k).shift.summable hu)]
      exact tsum_congr fun n ↦ by rw [hd n]; ring
    rw [n62_t_G_eq, hnum, ← hS]
    field_simp

/-- `G_0(u) = 1/(1 − u)`. -/
lemma n62_t_G_zero (u : ℂ) : n62_t_G 0 u = 1 / (1 - u) := by
  rw [n62_t_G_eq]; simp

/-! ### The terms of `F` -/

lemma n62_t_qpow_mul_qP (q : ℂ) (n : ℕ) :
    q ^ (n * (n + 1) / 2) * (-q; q)_n =
      ∏ j ∈ Finset.range n, (q ^ (j + 1) + q ^ (2 * (j + 1))) := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, qPochhammer, Finset.prod_range_succ, ← qPochhammer]
    have h : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
      have h2 : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
      rw [h2]
      have : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
      omega
    rw [h, pow_add]
    ring

/-- `τ_n(x) = (2w(x))ⁿ·A_n(y(x))`. -/
lemma n62_t_tau_eq (w y : ℂ → ℂ) (n : ℕ) (x : ℂ) :
    n58_T_tau w y n x = (2 * w x) ^ n * n62_t_A n (y x) := by
  have hq : ∀ j : ℕ, qOf (y x) ^ (j + 1) + qOf (y x) ^ (2 * (j + 1)) =
      2 * n62_t_hf (((j : ℂ) + 1) * y x) := by
    intro j
    simp only [n62_t_hf, qOf, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  calc n58_T_tau w y n x =
      w x ^ n * (qOf (y x) ^ (n * (n + 1) / 2) * (-qOf (y x); qOf (y x))_n) := by
        unfold n58_T_tau; ring
    _ = w x ^ n * ∏ j ∈ Finset.range n, (2 * n62_t_hf (((j : ℂ) + 1) * y x)) := by
        rw [n62_t_qpow_mul_qP]; simp_rw [hq]
    _ = (2 * w x) ^ n * n62_t_A n (y x) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, n62_t_A]; ring

end MockTheta.N62
