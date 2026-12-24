module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# v17 Lemma T: the residues `τₙ` as functions of `t`

Notation of v17 §1, §3: `q = e^{−t}`, `τₙ(t) = q^{n²+n}/(2(−q; q)ₙ)` (the `ψ₁*` version) and
`τ⁰ₙ(t) = q^{n²}/(2(−q; q)ₙ)` (the `ψ₀*` version), `(−q; q)ₙ = Π_{j=1}^{n}(1 + qʲ)`,
`c = 0.3`, `m_c = 1 + e^{−c}·cos c`, `λ = e^{c}/m_c`.

* `n43_one_add_exp_ne`: `1 + e^{−u} ≠ 0` for `|u| < π`; `n43_one_add_exp_ge_mc`:
  `|1 + e^{−u}| ≥ m_c` for `|u| ≤ c`;
* `n43_lemmaT`: for `n ≥ 1`, `τₙ` and `τ⁰ₙ` are holomorphic on `|t| < π/n`, bounded by
  `(e^{c}/2)·λⁿ` on `|t| ≤ c/n`, and their Taylor coefficients `τ_{n,k} = τₙ^{(k)}(0)/k!` satisfy
  `|τ_{n,k}| ≤ (e^{c}/2)·λⁿ·(n/c)ᵏ` (Cauchy's estimate on the circle `|t| = c/n`).
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N43

/-- `(−q; q)ₙ = Π_{j=1}^{n}(1 + e^{−jt})`. -/
def n43_poch (t : ℂ) (n : ℕ) : ℂ := ∏ j ∈ Finset.range n, (1 + cexp (-(((j : ℂ) + 1) * t)))

/-- `τₙ(t) = q^{n²+n}/(2(−q; q)ₙ)`, `q = e^{−t}`. -/
def n43_tau (n : ℕ) (t : ℂ) : ℂ := cexp (-(((n : ℂ) ^ 2 + n) * t)) / (2 * n43_poch t n)

/-- `τ⁰ₙ(t) = q^{n²}/(2(−q; q)ₙ)` (the `ψ₀*` version). -/
def n43_tau0 (n : ℕ) (t : ℂ) : ℂ := cexp (-((n : ℂ) ^ 2 * t)) / (2 * n43_poch t n)

/-- `m_c = 1 + e^{−c}·cos c`, `c = 0.3`. -/
def n43_mc : ℝ := 1 + Real.exp (-(3 / 10)) * Real.cos (3 / 10)

/-- `λ = e^{c}/m_c`. -/
def n43_lam : ℝ := Real.exp (3 / 10) / n43_mc

lemma n43_cos_c_pos : 0 < Real.cos (3 / 10) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

lemma n43_mc_pos : 1 ≤ n43_mc := by
  unfold n43_mc; have := n43_cos_c_pos; have := Real.exp_pos (-(3 / 10)); nlinarith

/-- `1 + e^{−u} ≠ 0` for `|u| < π`. -/
lemma n43_one_add_exp_ne {u : ℂ} (hu : ‖u‖ < π) : 1 + cexp (-u) ≠ 0 := by
  intro h
  have hE : cexp (-u) = -1 := eq_neg_of_add_eq_zero_right h
  have h1 : cexp (-u - π * I) = 1 := by
    rw [Complex.exp_sub, hE, Complex.exp_pi_mul_I]; norm_num
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
  have hu' : u = -(((2 * k + 1 : ℤ) : ℂ) * (π * I)) := by
    push_cast; linear_combination -hk
  rw [hu', norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast] at hu
  have : (1 : ℝ) ≤ |((2 * k + 1 : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |2 * k + 1| := by
      rcases le_or_gt 0 k with hk0 | hk0
      · rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg (by omega)]; omega
    exact_mod_cast this
  nlinarith [Real.pi_pos]

/-- `|1 + e^{−u}| ≥ Re(1 + e^{−u}) ≥ m_c` for `|u| ≤ c`. -/
lemma n43_one_add_exp_ge_mc {u : ℂ} (hu : ‖u‖ ≤ 3 / 10) : n43_mc ≤ ‖1 + cexp (-u)‖ := by
  refine le_trans ?_ (re_le_norm _)
  have hre : (1 + cexp (-u)).re = 1 + Real.exp (-u.re) * Real.cos u.im := by
    simp [Complex.exp_re, Real.cos_neg]
  rw [hre, n43_mc]
  have h1 : Real.exp (-(3 / 10)) ≤ Real.exp (-u.re) :=
    Real.exp_le_exp.2 (by linarith [re_le_norm u])
  have h2 : Real.cos (3 / 10) ≤ Real.cos u.im := by
    rw [← Real.cos_abs u.im]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three])
      ((abs_im_le_norm u).trans hu)
  have := n43_cos_c_pos
  have := Real.exp_pos (-(3 / 10))
  nlinarith

lemma n43_norm_jt {n j : ℕ} (hj : j < n) {t : ℂ} : ‖((j : ℂ) + 1) * t‖ ≤ n * ‖t‖ := by
  rw [norm_mul, show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
  gcongr; exact_mod_cast hj

lemma n43_poch_ne {n : ℕ} {t : ℂ} (ht : n * ‖t‖ < π) : n43_poch t n ≠ 0 := by
  unfold n43_poch
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  exact n43_one_add_exp_ne ((n43_norm_jt (Finset.mem_range.1 hj)).trans_lt ht)

lemma n43_poch_ge {n : ℕ} {t : ℂ} (ht : n * ‖t‖ ≤ 3 / 10) : n43_mc ^ n ≤ ‖n43_poch t n‖ := by
  unfold n43_poch
  rw [norm_prod]
  calc n43_mc ^ n = ∏ _j ∈ Finset.range n, n43_mc := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ by linarith [n43_mc_pos])
      fun j hj ↦ n43_one_add_exp_ge_mc ((n43_norm_jt (Finset.mem_range.1 hj)).trans ht)

lemma n43_differentiable_poch (n : ℕ) : Differentiable ℂ (fun t ↦ n43_poch t n) := by
  unfold n43_poch
  fun_prop

/-- The common bound: `|e^{−mt}/(2(−q; q)ₙ)| ≤ (e^{c}/2)λⁿ` if `m|t| ≤ c(n + 1)`, `n|t| ≤ c`. -/
lemma n43_bound_aux {n : ℕ} {t : ℂ} (m : ℂ) (hm : ‖m * t‖ ≤ 3 / 10 * (n + 1))
    (ht : n * ‖t‖ ≤ 3 / 10) :
    ‖cexp (-(m * t)) / (2 * n43_poch t n)‖ ≤ Real.exp (3 / 10) / 2 * n43_lam ^ n := by
  have hmc := n43_mc_pos
  have hP := n43_poch_ge ht
  have hP0 : 0 < ‖n43_poch t n‖ := lt_of_lt_of_le (by positivity) hP
  have hlam : 0 < n43_lam := by unfold n43_lam; positivity
  rw [norm_div, norm_mul, Complex.norm_exp, Complex.norm_ofNat, div_le_iff₀ (by positivity)]
  have h1 : Real.exp (-(m * t)).re ≤ Real.exp (3 / 10) ^ (n + 1) := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    rw [neg_re]; push_cast
    linarith [neg_le_abs (m * t).re, abs_re_le_norm (m * t)]
  have e : Real.exp (3 / 10) / 2 * n43_lam ^ n * (2 * n43_mc ^ n) =
      Real.exp (3 / 10) ^ (n + 1) := by
    unfold n43_lam; rw [div_pow]; field_simp; ring
  calc Real.exp (-(m * t)).re ≤ Real.exp (3 / 10) ^ (n + 1) := h1
    _ = Real.exp (3 / 10) / 2 * n43_lam ^ n * (2 * n43_mc ^ n) := e.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Cauchy's estimate on `|t| = c/n` from the bound on the closed disc. -/
lemma n43_coeff_aux {f : ℂ → ℂ} {n : ℕ} (hn : 1 ≤ n) {C : ℝ}
    (hd : DifferentiableOn ℂ f (ball 0 (π / n))) (hC : ∀ t, n * ‖t‖ ≤ 3 / 10 → ‖f t‖ ≤ C)
    (k : ℕ) : ‖iteratedDeriv k f 0 / k.factorial‖ ≤ C * (n / (3 / 10)) ^ k := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hR : (0 : ℝ) < 3 / 10 / n := by positivity
  have hsub : closedBall (0 : ℂ) (3 / 10 / n) ⊆ ball 0 (π / n) := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    rw [mem_ball, dist_zero_right]
    exact hz.trans_lt (div_lt_div_of_pos_right (by linarith [Real.pi_gt_three]) hn0)
  have hdc : DiffContOnCl ℂ f (ball 0 (3 / 10 / n)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hR.ne']
    exact hd.mono hsub
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hdc fun z hz ↦ by
    rw [mem_sphere_iff_norm, sub_zero] at hz
    refine hC z ?_
    rw [hz]; field_simp; rfl
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast k.factorial_pos)]
  refine h.trans (le_of_eq ?_)
  rw [show (3 / 10 / n : ℝ) = ((n : ℝ) / (3 / 10))⁻¹ by field_simp, inv_pow, div_inv_eq_mul]
  ring

/-- **Lemma T** of v17: let `c = 0.3`, `m_c = 1 + e^{−c}·cos c`, `λ = e^{c}/m_c`. For `n ≥ 1`,
`τₙ(t) = q^{n²+n}/(2(−q; q)ₙ)` (`q = e^{−t}`) is holomorphic for `|t| < π/n`,
`|τₙ(t)| ≤ (e^{c}/2)·λⁿ` for `|t| ≤ c/n`, and hence the Taylor coefficients
`τ_{n,k} = [tᵏ]τₙ = τₙ^{(k)}(0)/k!` satisfy `|τ_{n,k}| ≤ (e^{c}/2)·λⁿ·(n/c)ᵏ`. The same holds
for the `ψ₀*` version `τ⁰ₙ(t) = q^{n²}/(2(−q; q)ₙ)`.

Scope: `n ≥ 1` (for `n = 0`, `τ₀ = τ⁰₀ = ½` is constant, and the statement degenerates);
`[tᵏ]` is `iteratedDeriv k · 0 / k!`.
[formalises: v17 Lemma T] -/
theorem n43_lemmaT {n : ℕ} (hn : 1 ≤ n) :
    (DifferentiableOn ℂ (n43_tau n) (ball 0 (π / n)) ∧
      (∀ t : ℂ, ‖t‖ ≤ 3 / 10 / n → ‖n43_tau n t‖ ≤ Real.exp (3 / 10) / 2 * n43_lam ^ n) ∧
      ∀ k : ℕ, ‖iteratedDeriv k (n43_tau n) 0 / k.factorial‖ ≤
        Real.exp (3 / 10) / 2 * n43_lam ^ n * (n / (3 / 10)) ^ k) ∧
    (DifferentiableOn ℂ (n43_tau0 n) (ball 0 (π / n)) ∧
      (∀ t : ℂ, ‖t‖ ≤ 3 / 10 / n → ‖n43_tau0 n t‖ ≤ Real.exp (3 / 10) / 2 * n43_lam ^ n) ∧
      ∀ k : ℕ, ‖iteratedDeriv k (n43_tau0 n) 0 / k.factorial‖ ≤
        Real.exp (3 / 10) / 2 * n43_lam ^ n * (n / (3 / 10)) ^ k) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hball : ∀ t ∈ ball (0 : ℂ) (π / n), n43_poch t n ≠ 0 := fun t ht ↦ by
    rw [mem_ball, dist_zero_right, lt_div_iff₀ hn0] at ht
    exact n43_poch_ne (by linarith)
  have hd : DifferentiableOn ℂ (n43_tau n) (ball 0 (π / n)) := fun t ht ↦
    ((by fun_prop : Differentiable ℂ fun t : ℂ ↦ cexp (-(((n : ℂ) ^ 2 + n) * t))) t).div
      ((n43_differentiable_poch n t).const_mul 2) (mul_ne_zero two_ne_zero (hball t ht))
      |>.differentiableWithinAt
  have hd0 : DifferentiableOn ℂ (n43_tau0 n) (ball 0 (π / n)) := fun t ht ↦
    ((by fun_prop : Differentiable ℂ fun t : ℂ ↦ cexp (-((n : ℂ) ^ 2 * t))) t).div
      ((n43_differentiable_poch n t).const_mul 2) (mul_ne_zero two_ne_zero (hball t ht))
      |>.differentiableWithinAt
  have hb : ∀ t : ℂ, n * ‖t‖ ≤ 3 / 10 → ‖n43_tau n t‖ ≤ Real.exp (3 / 10) / 2 * n43_lam ^ n :=
    fun t ht ↦ by
      refine n43_bound_aux _ ?_ ht
      rw [norm_mul, show (n : ℂ) ^ 2 + n = ((n ^ 2 + n : ℕ) : ℂ) by push_cast; ring,
        Complex.norm_natCast]
      push_cast
      nlinarith [norm_nonneg t]
  have hb0 : ∀ t : ℂ, n * ‖t‖ ≤ 3 / 10 → ‖n43_tau0 n t‖ ≤ Real.exp (3 / 10) / 2 * n43_lam ^ n :=
    fun t ht ↦ by
      refine n43_bound_aux _ ?_ ht
      rw [norm_mul, show (n : ℂ) ^ 2 = ((n ^ 2 : ℕ) : ℂ) by push_cast; ring,
        Complex.norm_natCast]
      push_cast
      nlinarith [norm_nonneg t]
  have conv : ∀ t : ℂ, ‖t‖ ≤ 3 / 10 / n → n * ‖t‖ ≤ 3 / 10 := fun t ht ↦ by
    rw [le_div_iff₀ hn0] at ht; linarith
  exact ⟨⟨hd, fun t ht ↦ hb t (conv t ht), n43_coeff_aux hn hd hb⟩,
    ⟨hd0, fun t ht ↦ hb0 t (conv t ht), n43_coeff_aux hn hd0 hb0⟩⟩

end MockTheta.N43
