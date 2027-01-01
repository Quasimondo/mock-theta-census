module

public import MockTheta.N73FU
import Mathlib.Tactic

/-!
# General `K₀`-series in the setting of Lemma P71

For a countable index set `J`, coefficients `c_j` and frequencies `Q_j` the function
`g(x + iy) = √y·Σ_j c_j K₀(2π|Q_j|y)e(Q_j x)` (`n75_q_ser`). Suppose (`n75_q_Hyp`): `|Q_j| ≥ μ > 0`
and `Q_j ∈ κ + ℤ` whenever `c_j ≠ 0`, `Σ_j |c_j|e^{−ε|Q_j|} < ∞` for every `ε > 0`, and
`Σ_{Q_j = m+κ} |c_j| ≤ B|m + κ|`. Then:

* `n75_q_hexp`: `g(x + iy) = √y·Σ_m A_m K₀(2π|m + κ|y)e((m + κ)x)`, `A_m = Σ_{Q_j = m+κ} c_j`;
* `n75_q_A_zero`, `n75_q_A_le`: `A_m = 0` if `m + κ = 0`, `|A_m| ≤ B|m + κ|`;
* `n75_q_diff`: `g` is ℝ-differentiable on the upper half-plane (termwise);
* `n75_q_decay`: the halves `n65fF` are `O(e^{−πμ|Im z|})` for `|Im z| ≥ 1`.

These are the hypotheses of `MockTheta.N73.n73f_Setting` on one component, and the decay of
`MockTheta.N73.n73f_theorem104_a`.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic MockTheta.N65 MockTheta.N73
open scoped Real

noncomputable section

namespace MockTheta.N75

variable {J : Type*}

/-- The term `c_j·e(Q_j x)·√y K₀(2π|Q_j|y)` at `τ = x + iy`. -/
def n75_q_f (c : J → ℂ) (Q : J → ℝ) (j : J) (τ : ℂ) : ℂ :=
  c j * (cexp (2 * π * I * Q j * τ.re) * ((sqrtK0 (2 * π * |Q j|) τ.im : ℝ) : ℂ))

/-- The general `K₀`-series `√y·Σ_j c_j K₀(2π|Q_j|y)e(Q_j x)`. -/
def n75_q_ser (c : J → ℂ) (Q : J → ℝ) (τ : ℂ) : ℂ := ∑' j, n75_q_f c Q j τ

/-- The hypotheses on the coefficients and the frequencies. -/
structure n75_q_Hyp (c : J → ℂ) (Q : J → ℝ) (κ μ : ℝ) : Prop where
  hμ : 0 < μ
  hlow : ∀ j, c j ≠ 0 → μ ≤ |Q j|
  hcos : ∀ j, c j ≠ 0 → ∃ z : ℤ, Q j = κ + z
  hsum : ∀ ε : ℝ, 0 < ε → Summable fun j ↦ ‖c j‖ * Real.exp (-(ε * |Q j|))
  hfib : ∃ B : ℝ, ∀ (m : ℤ) (F : Finset J), (∀ j ∈ F, Q j = m + κ) →
    ∑ j ∈ F, ‖c j‖ ≤ B * |(m : ℝ) + κ|

/-- The Fourier coefficient `A_m = Σ_{Q_j = m+κ} c_j`. -/
def n75_q_A (c : J → ℂ) (Q : J → ℝ) (κ : ℝ) (m : ℤ) : ℂ := ∑' j : {j // Q j = m + κ}, c j

/-! ### Regrouping by frequency -/

lemma n75_q_choose_eq {Q : J → ℝ} {κ : ℝ} {j : J} {m : ℤ} (hj : Q j = m + κ)
    (h : ∃ z : ℤ, Q j = κ + z) : h.choose = m := by
  have := h.choose_spec
  have e : (h.choose : ℝ) = m := by linarith
  exact_mod_cast e

/-- The fibres of `Q` over `κ + ℤ`. -/
def n75_q_fibEquiv (Q : J → ℝ) (κ : ℝ) :
    (Σ m : ℤ, {j : J // Q j = m + κ}) ≃ {j : J | ∃ z : ℤ, Q j = κ + z} where
  toFun p := ⟨p.2.1, p.1, by have := p.2.2; linarith⟩
  invFun s :=
    have h : ∃ z : ℤ, Q s.1 = κ + z := s.2
    ⟨h.choose, s.1, by have := h.choose_spec; linarith⟩
  left_inv := by
    rintro ⟨m, j, hj⟩
    exact Sigma.subtype_ext (n75_q_choose_eq hj _) rfl
  right_inv s := rfl

@[simp] lemma n75_q_fibEquiv_apply (Q : J → ℝ) (κ : ℝ) (p : Σ m : ℤ, {j : J // Q j = m + κ}) :
    ((n75_q_fibEquiv Q κ p : J)) = p.2.1 := rfl

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

lemma n75_q_regroup {Q : J → ℝ} {κ : ℝ} {g : J → E} (hg : Summable g)
    (hκ : ∀ j, g j ≠ 0 → ∃ z : ℤ, Q j = κ + z) :
    ∑' j, g j = ∑' m : ℤ, ∑' j : {j // Q j = m + κ}, g j := by
  have hsupp : Function.support g ⊆ {j : J | ∃ z : ℤ, Q j = κ + z} := fun j hj ↦ hκ j hj
  rw [← tsum_subtype_eq_of_support_subset hsupp, ← (n75_q_fibEquiv Q κ).tsum_eq]
  simpa only [Function.comp_apply, n75_q_fibEquiv_apply] using
    ((n75_q_fibEquiv Q κ).summable_iff.2 (hg.subtype _)).tsum_sigma

lemma n75_q_regroup_summable {Q : J → ℝ} {κ : ℝ} {g : J → E} (hg : Summable g) :
    Summable fun m : ℤ ↦ ∑' j : {j // Q j = m + κ}, g j :=
  by simpa only [Function.comp_apply, n75_q_fibEquiv_apply] using
    ((n75_q_fibEquiv Q κ).summable_iff.2 (hg.subtype _)).sigma

/-! ### The coefficients -/

variable {c : J → ℂ} {Q : J → ℝ} {κ μ : ℝ}

lemma n75_q_fib_summable (h : n75_q_Hyp c Q κ μ) (m : ℤ) :
    Summable fun j : {j // Q j = m + κ} ↦ ‖c j‖ := by
  have hs := ((h.hsum 1 one_pos).subtype (fun j ↦ Q j = m + κ)).mul_left
    (Real.exp |(m : ℝ) + κ|)
  refine hs.congr fun j ↦ ?_
  have hj : Q j = m + κ := j.2
  simp only [Function.comp_apply, hj, one_mul]
  rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

lemma n75_q_A_zero (h : n75_q_Hyp c Q κ μ) (m : ℤ) (hm : (m : ℝ) + κ = 0) :
    n75_q_A c Q κ m = 0 := by
  rw [n75_q_A]
  refine (tsum_congr fun j ↦ ?_).trans tsum_zero
  by_contra hc
  have := h.hlow j hc
  rw [j.2, hm, abs_zero] at this
  linarith [h.hμ]

lemma n75_q_fib_le (h : n75_q_Hyp c Q κ μ) :
    ∃ B : ℝ, ∀ m : ℤ, ∑' j : {j // Q j = m + κ}, ‖c j‖ ≤ B * |(m : ℝ) + κ| := by
  obtain ⟨B, hB⟩ := h.hfib
  refine ⟨B, fun m ↦ Real.tsum_le_of_sum_le (fun j ↦ norm_nonneg _) fun s ↦ ?_⟩
  have := hB m (s.map (Function.Embedding.subtype _)) (by
    intro j hj
    obtain ⟨j', -, rfl⟩ := Finset.mem_map.1 hj
    exact j'.2)
  rwa [Finset.sum_map] at this

lemma n75_q_A_le (h : n75_q_Hyp c Q κ μ) :
    ∃ B : ℝ, ∀ m : ℤ, ‖n75_q_A c Q κ m‖ ≤ B * |(m : ℝ) + κ| ^ (1 : ℝ) := by
  obtain ⟨B, hB⟩ := n75_q_fib_le h
  refine ⟨B, fun m ↦ ?_⟩
  rw [Real.rpow_one]
  exact (norm_tsum_le_tsum_norm (n75_q_fib_summable h m)).trans (hB m)

/-- The bound of the fibre sums from a bound `D·(16√(8|q|) + 8)`. -/
lemma n75_q_hfib_of {μ : ℝ} (hμ : 0 < μ) (hlow : ∀ j, c j ≠ 0 → μ ≤ |Q j|) {D : ℝ}
    (hD : 0 ≤ D) (h : ∀ (m : ℤ) (F : Finset J), (∀ j ∈ F, Q j = m + κ) →
      ∑ j ∈ F, ‖c j‖ ≤ D * (16 * √(8 * |(m : ℝ) + κ|) + 8)) :
    ∃ B : ℝ, ∀ (m : ℤ) (F : Finset J), (∀ j ∈ F, Q j = m + κ) →
      ∑ j ∈ F, ‖c j‖ ≤ B * |(m : ℝ) + κ| := by
  refine ⟨D * (16 * √8 / √μ + 8 / μ), fun m F hF ↦ ?_⟩
  set q := |(m : ℝ) + κ|
  by_cases hq : μ ≤ q
  · refine (h m F hF).trans ?_
    have hsμ : 0 < √μ := Real.sqrt_pos.2 hμ
    have hq0 : 0 ≤ q := abs_nonneg _
    have h1 : √(8 * q) ≤ √8 / √μ * q := by
      rw [Real.sqrt_mul (by norm_num), div_mul_eq_mul_div, le_div_iff₀ hsμ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have := Real.sqrt_le_sqrt hq
      have e := Real.mul_self_sqrt hq0
      nlinarith [Real.sqrt_nonneg q]
    have h2 : 8 ≤ 8 / μ * q := by rw [div_mul_eq_mul_div, le_div_iff₀ hμ]; linarith
    have : 16 * √(8 * q) + 8 ≤ (16 * √8 / √μ + 8 / μ) * q := by
      have e : (16 * √8 / √μ + 8 / μ) * q = 16 * (√8 / √μ * q) + 8 / μ * q := by ring
      rw [e]; linarith
    calc D * (16 * √(8 * q) + 8) ≤ D * ((16 * √8 / √μ + 8 / μ) * q) :=
          mul_le_mul_of_nonneg_left this hD
      _ = _ := by ring
  · push Not at hq
    have h0 : ∑ j ∈ F, ‖c j‖ = 0 := Finset.sum_eq_zero fun j hj ↦ by
      by_contra hc
      have := hlow j (fun h0 ↦ hc (by rw [h0, norm_zero]))
      rw [hF j hj] at this; linarith
    rw [h0]; have := Real.sqrt_pos.2 hμ; positivity

lemma n75_q_A_ne (h : n75_q_Hyp c Q κ μ) (m : ℤ) (hA : n75_q_A c Q κ m ≠ 0) :
    μ ≤ |(m : ℝ) + κ| := by
  by_contra hlt
  push Not at hlt
  apply hA
  rw [n75_q_A]
  refine (tsum_congr fun j ↦ ?_).trans tsum_zero
  by_contra hc
  have := h.hlow j hc
  rw [j.2] at this
  linarith

/-! ### The majorant -/

/-- `‖c_j‖(1 + α_j²)(K₀ + K₁)(α_j t) ≤ M_j` for `t ≥ y₁ > 0`, `α_j = 2π|Q_j|`, `M` summable. -/
lemma n75_q_key (h : n75_q_Hyp c Q κ μ) {y₁ : ℝ} (hy₁ : 0 < y₁) :
    ∃ M : J → ℝ, Summable M ∧ (∀ j, 0 ≤ M j) ∧ ∀ j t, y₁ ≤ t →
      ‖c j‖ * ((1 + (2 * π * |Q j|) ^ 2) *
        (coshMoment 0 (2 * π * |Q j| * t) + coshMoment 1 (2 * π * |Q j| * t))) ≤ M j := by
  have hμ := h.hμ
  set σ := 2 * π * μ * y₁ with hσ
  have hσ0 : 0 < σ := by positivity
  set C := Real.exp σ * (coshMoment 0 σ + coshMoment 1 σ) * (1 + 8 / y₁ ^ 2) with hC
  have hC0 : 0 ≤ C := by
    have := coshMoment_nonneg 0 σ; have := coshMoment_nonneg 1 σ; positivity
  refine ⟨fun j ↦ C * (‖c j‖ * Real.exp (-(π * y₁ * |Q j|))),
    (h.hsum (π * y₁) (by positivity)).mul_left C, fun j ↦ by positivity, fun j t ht ↦ ?_⟩
  by_cases hc : c j = 0
  · simp only [hc, norm_zero, zero_mul]; positivity
  set α := 2 * π * |Q j| with hα
  have hQ := h.hlow j hc
  have hα0 : 0 < α := by have := hμ.trans_le hQ; positivity
  have hασ : σ ≤ α * t := by
    rw [hσ, hα]
    have : μ * y₁ ≤ |Q j| * t := mul_le_mul hQ ht hy₁.le (abs_nonneg _)
    nlinarith [Real.pi_pos]
  have hK : ∀ i, coshMoment i (α * t) ≤ Real.exp σ * coshMoment i σ * Real.exp (-(α * y₁)) := by
    intro i
    have hm := mul_le_mul_of_nonneg_left ht hα0.le
    calc coshMoment i (α * t) ≤ Real.exp (-(α * t - σ)) * coshMoment i σ :=
          coshMoment_le_exp i hσ0 hασ
      _ ≤ Real.exp (σ + -(α * y₁)) * coshMoment i σ := by
          gcongr
          · exact coshMoment_nonneg _ _
          · linarith
      _ = _ := by rw [Real.exp_add]; ring
  set x := α * y₁ / 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hpoly : 1 + α ^ 2 ≤ (1 + 8 / y₁ ^ 2) * Real.exp x := by
    have h2 := Real.pow_div_factorial_le_exp (x := x) hx0 2
    have h1 := Real.one_le_exp hx0
    rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num] at h2
    have : α ^ 2 = 4 * x ^ 2 / y₁ ^ 2 := by rw [hx]; field_simp; ring
    rw [this]
    have : 4 * x ^ 2 / y₁ ^ 2 ≤ 8 / y₁ ^ 2 * Real.exp x := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]; linarith
    nlinarith
  have hexp : Real.exp (-(α * y₁)) * Real.exp x = Real.exp (-(π * y₁ * |Q j|)) := by
    rw [← Real.exp_add]; congr 1; rw [hx, hα]; ring
  have hsum : coshMoment 0 (α * t) + coshMoment 1 (α * t) ≤
      Real.exp σ * (coshMoment 0 σ + coshMoment 1 σ) * Real.exp (-(α * y₁)) := by
    linarith [hK 0, hK 1]
  have hs0 := add_nonneg (coshMoment_nonneg 0 (α * t)) (coshMoment_nonneg 1 (α * t))
  have h0 := coshMoment_nonneg 0 σ
  have h1 := coshMoment_nonneg 1 σ
  calc ‖c j‖ * ((1 + α ^ 2) * (coshMoment 0 (α * t) + coshMoment 1 (α * t)))
      ≤ ‖c j‖ * ((1 + 8 / y₁ ^ 2) * Real.exp x *
          (Real.exp σ * (coshMoment 0 σ + coshMoment 1 σ) * Real.exp (-(α * y₁)))) := by
        gcongr
    _ = C * (‖c j‖ * (Real.exp (-(α * y₁)) * Real.exp x)) := by rw [hC]; ring
    _ = _ := by rw [hexp]

/-! ### Real differentiability -/

/-- The derivative of the term (a real-linear map `ℂ → ℂ`). -/
def n75_q_fD (c : J → ℂ) (Q : J → ℝ) (j : J) (τ : ℂ) : ℂ →L[ℝ] ℂ :=
  c j • (cexp (2 * π * I * Q j * τ.re) • ((sqrtK0D (2 * π * |Q j|) τ.im : ℝ) : ℂ) •
      (ofRealCLM.comp imCLM) +
    ((sqrtK0 (2 * π * |Q j|) τ.im : ℝ) : ℂ) • (2 * π * I * Q j * cexp (2 * π * I * Q j * τ.re)) •
      (ofRealCLM.comp reCLM))

lemma n75_q_hasDerivAt_E (q x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ cexp (2 * π * I * q * x))
      (2 * π * I * q * cexp (2 * π * I * q * x)) x := by
  have h := (((hasDerivAt_id x).ofReal_comp).const_mul (2 * π * I * q)).cexp
  exact h.congr_deriv (by simp only [id, ofReal_one, mul_one]; ring)

lemma n75_q_hasFDerivAt_f (j : J) (hα : 0 < 2 * π * |Q j|) {τ : ℂ} (hτ : 0 < τ.im) :
    HasFDerivAt (n75_q_f c Q j) (n75_q_fD c Q j τ) τ := by
  have hc : HasFDerivAt (fun τ : ℂ ↦ cexp (2 * π * I * Q j * τ.re))
      ((2 * π * I * Q j * cexp (2 * π * I * Q j * τ.re)) • (ofRealCLM.comp reCLM)) τ := by
    have h := (n75_q_hasDerivAt_E (Q j) τ.re).hasFDerivAt.comp τ reCLM.hasFDerivAt
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [mul_comm]
  have hd : HasFDerivAt (fun τ : ℂ ↦ ((sqrtK0 (2 * π * |Q j|) τ.im : ℝ) : ℂ))
      (((sqrtK0D (2 * π * |Q j|) τ.im : ℝ) : ℂ) • (ofRealCLM.comp imCLM)) τ := by
    have h := ((hasDerivAt_sqrtK0 hα hτ).ofReal_comp).hasFDerivAt.comp τ imCLM.hasFDerivAt
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [mul_comm]
  exact (hc.mul hd).const_mul (c j)

lemma n75_q_norm_E (q x : ℝ) : ‖cexp (2 * π * I * q * x)‖ = 1 := by
  rw [show (2 * π * I * q * x : ℂ) = ((2 * π * q * x : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma n75_q_norm_fD_le (j : J) (τ : ℂ) : ‖n75_q_fD c Q j τ‖ ≤ ‖c j‖ *
    (|sqrtK0D (2 * π * |Q j|) τ.im| + |sqrtK0 (2 * π * |Q j|) τ.im| * (2 * π * |Q j|)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hre := abs_re_le_norm v
  have him := abs_im_le_norm v
  simp only [n75_q_fD, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, reCLM_apply, imCLM_apply, ofRealCLM_apply, smul_eq_mul]
  rw [norm_mul, mul_assoc ‖c j‖]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (c j))
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, n75_q_norm_E, norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
    abs_of_pos Real.pi_pos, norm_I, mul_one, one_mul]
  set α := 2 * π * |Q j|
  have p1 := abs_nonneg (sqrtK0D α τ.im)
  have p2 := abs_nonneg (sqrtK0 α τ.im)
  have p3 : 0 ≤ α := by positivity
  have h1 := mul_le_mul_of_nonneg_left him p1
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hre p3) p2
  have e : 2 * π * |Q j| * |sqrtK0 α τ.im| * |v.re| = |sqrtK0 α τ.im| * (α * |v.re|) := by
    simp only [α]; ring
  nlinarith

lemma n75_q_norm_f_le (j : J) {τ : ℂ} {y₂ : ℝ} (h2 : τ.im ≤ y₂) :
    ‖n75_q_f c Q j τ‖ ≤ ‖c j‖ * (√y₂ * coshMoment 0 (2 * π * |Q j| * τ.im)) := by
  rw [n75_q_f, norm_mul, norm_mul, n75_q_norm_E, one_mul, norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_sqrtK0_le h2) (norm_nonneg _)

/-- Absolute convergence on the upper half-plane. -/
lemma n75_q_summable (h : n75_q_Hyp c Q κ μ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun j ↦ n75_q_f c Q j τ := by
  obtain ⟨M, hM, hM0, hMb⟩ := n75_q_key h hτ
  refine (hM.mul_left (√τ.im)).of_norm_bounded fun j ↦ ?_
  refine (n75_q_norm_f_le j le_rfl).trans ?_
  have hb := hMb j τ.im le_rfl
  set α := 2 * π * |Q j|
  have h0 := coshMoment_nonneg 0 (α * τ.im)
  have h1 := coshMoment_nonneg 1 (α * τ.im)
  have hW := norm_nonneg (c j)
  have hs := Real.sqrt_nonneg τ.im
  have : coshMoment 0 (α * τ.im) ≤ (1 + α ^ 2) * (coshMoment 0 (α * τ.im) +
      coshMoment 1 (α * τ.im)) := by nlinarith [sq_nonneg α]
  calc ‖c j‖ * (√τ.im * coshMoment 0 (α * τ.im))
      = √τ.im * (‖c j‖ * coshMoment 0 (α * τ.im)) := by ring
    _ ≤ √τ.im * M j := by
        refine mul_le_mul_of_nonneg_left ?_ hs
        exact (mul_le_mul_of_nonneg_left this hW).trans hb

/-- The series is ℝ-differentiable on the upper half-plane. -/
lemma n75_q_diff (h : n75_q_Hyp c Q κ μ) :
    DifferentiableOn ℝ (n75_q_ser c Q) {z | 0 < z.im} := by
  intro τ₀ hτ₀
  simp only [Set.mem_ofPred_eq] at hτ₀
  set y₁ := τ₀.im / 2
  set y₂ := 2 * τ₀.im
  have hy₁ : 0 < y₁ := by positivity
  set s : Set ℂ := {τ | y₁ < τ.im} ∩ {τ | τ.im < y₂}
  have hs : IsOpen s := (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt continuous_im continuous_const)
  have hsc : IsPreconnected s :=
    ((convex_halfSpace_im_gt y₁).inter (convex_halfSpace_im_lt y₂)).isPreconnected
  have hτs : τ₀ ∈ s := ⟨by simp only [Set.mem_ofPred_eq, y₁]; linarith,
    by simp only [Set.mem_ofPred_eq, y₂]; linarith⟩
  have hpos : ∀ τ ∈ s, 0 < τ.im := fun τ hτ ↦ hy₁.trans hτ.1
  obtain ⟨M, hM, hM0, hMb⟩ := n75_q_key h hy₁
  set C := (2 * √y₁)⁻¹ + √y₂
  have hbd : ∀ j τ, τ ∈ s → ‖n75_q_fD c Q j τ‖ ≤ C * M j := by
    intro j τ hτ
    have hτ1 : y₁ ≤ τ.im := hτ.1.le
    have hτ2 : τ.im ≤ y₂ := hτ.2.le
    refine (n75_q_norm_fD_le j τ).trans ?_
    set α := 2 * π * |Q j|
    have hα0 : 0 ≤ α := by positivity
    have h1 := abs_sqrtK0D_le hα0 hy₁ hτ1 hτ2
    have h2 := abs_sqrtK0_le (α := α) hτ2
    have hK0 := coshMoment_nonneg 0 (α * τ.im)
    have hK1 := coshMoment_nonneg 1 (α * τ.im)
    have hW := norm_nonneg (c j)
    have hMn := hMb j τ.im hτ1
    have hs1 : 0 ≤ (2 * √y₁)⁻¹ := by positivity
    have hs2 : 0 ≤ √y₂ := Real.sqrt_nonneg _
    have hαα : α ≤ 1 + α ^ 2 := by nlinarith [sq_nonneg (α - 1)]
    have key : |sqrtK0D α τ.im| + |sqrtK0 α τ.im| * α ≤
        C * ((1 + α ^ 2) * (coshMoment 0 (α * τ.im) + coshMoment 1 (α * τ.im))) := by
      have e1 : |sqrtK0 α τ.im| * α ≤ √y₂ * coshMoment 0 (α * τ.im) * α :=
        mul_le_mul_of_nonneg_right h2 hα0
      have hA : 0 ≤ coshMoment 0 (α * τ.im) + coshMoment 1 (α * τ.im) := by linarith
      have e2 : (2 * √y₁)⁻¹ * coshMoment 0 (α * τ.im) ≤
          (2 * √y₁)⁻¹ * ((1 + α ^ 2) * (coshMoment 0 (α * τ.im) + coshMoment 1 (α * τ.im))) := by
        refine mul_le_mul_of_nonneg_left ?_ hs1; nlinarith [sq_nonneg α]
      have e3 : α * √y₂ * coshMoment 1 (α * τ.im) + √y₂ * coshMoment 0 (α * τ.im) * α ≤
          √y₂ * ((1 + α ^ 2) * (coshMoment 0 (α * τ.im) + coshMoment 1 (α * τ.im))) := by
        have : α * (coshMoment 0 (α * τ.im) + coshMoment 1 (α * τ.im)) ≤
            (1 + α ^ 2) * (coshMoment 0 (α * τ.im) + coshMoment 1 (α * τ.im)) :=
          mul_le_mul_of_nonneg_right hαα hA
        nlinarith [mul_le_mul_of_nonneg_left this hs2]
      simp only [C]; nlinarith
    calc ‖c j‖ * (|sqrtK0D α τ.im| + |sqrtK0 α τ.im| * α)
        ≤ ‖c j‖ * (C * ((1 + α ^ 2) * (coshMoment 0 (α * τ.im) + coshMoment 1 (α * τ.im)))) :=
          mul_le_mul_of_nonneg_left key hW
      _ = C * (‖c j‖ * ((1 + α ^ 2) *
          (coshMoment 0 (α * τ.im) + coshMoment 1 (α * τ.im)))) := by ring
      _ ≤ C * M j := mul_le_mul_of_nonneg_left hMn (by positivity)
  have hfd : ∀ j τ, τ ∈ s → HasFDerivAt (n75_q_f c Q j) (n75_q_fD c Q j τ) τ := by
    intro j τ hτ
    by_cases hc : c j = 0
    · have e1 : n75_q_f c Q j = fun _ ↦ 0 := by funext τ; simp [n75_q_f, hc]
      have e2 : n75_q_fD c Q j τ = 0 := by simp [n75_q_fD, hc]
      rw [e1, e2]; exact hasFDerivAt_const 0 τ
    · have hα : 0 < 2 * π * |Q j| := by have := h.hμ.trans_le (h.hlow j hc); positivity
      exact n75_q_hasFDerivAt_f j hα (hpos τ hτ)
  have hD := hasFDerivAt_tsum_of_isPreconnected (hM.mul_left C) hs hsc hfd hbd hτs
    (n75_q_summable h hτ₀) hτs
  exact hD.differentiableAt.differentiableWithinAt

/-! ### The Fourier expansion -/

/-- **The Fourier expansion** (the hypothesis `hexp` of Lemma P71 with `s = ½`). -/
lemma n75_q_hexp (h : n75_q_Hyp c Q κ μ) (x y : ℝ) (hy : 0 < y) :
    n75_q_ser c Q (x + y * I) = (Real.sqrt y : ℂ) * ∑' m : ℤ,
      n75_q_A c Q κ m * besselK ((1 / 2 : ℂ) - 1 / 2) ((2 * π * |(m : ℝ) + κ| * y : ℝ) : ℂ) *
        cexp (2 * π * I * (((m : ℝ) + κ : ℝ) : ℂ) * x) := by
  have him : (x + y * I).im = y := by simp
  have hre : (x + y * I).re = x := by simp
  have hs := n75_q_summable h (τ := x + y * I) (by rwa [him])
  rw [n75_q_ser, n75_q_regroup hs (fun j hj ↦ h.hcos j fun hc ↦ hj (by simp [n75_q_f, hc])),
    ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [sub_self, n73f_besselK_zero, n75_q_A, ← tsum_mul_right, ← tsum_mul_right, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  have hj : Q j = m + κ := j.2
  rw [n75_q_f, him, hre, hj, sqrtK0, ← n65e_K0_eq]
  push_cast
  ring_nf

/-! ### The decay of the halves -/

lemma n75_q_norm_cexp (l : ℝ) (z : ℂ) :
    ‖cexp (2 * π * I * ((l : ℝ) : ℂ) * z)‖ = Real.exp (-(2 * π * l * z.im)) := by
  rw [Complex.norm_exp]; congr 1; simp [mul_re, mul_im]

/-- **The decay**: `‖F(z)‖ ≤ C·e^{−πμ|Im z|}` for `|Im z| ≥ 1`. -/
lemma n75_q_decay {ι : Type*} {κv : ι → ℝ} {Av : ι → ℤ → ℂ} {i : ι}
    (h : n75_q_Hyp c Q (κv i) μ) (hA : ∀ m, Av i m = n75_q_A c Q (κv i) m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ |z.im| →
      ‖n65fF κv Av (1 / 2) i z‖ ≤ C * Real.exp (-(π * μ * |z.im|)) := by
  set κ := κv i
  set g : J → ℝ := fun j ↦ ‖c j‖ * Real.exp (-(π * |Q j|))
  have hg : Summable g := h.hsum π Real.pi_pos
  set S : ℤ → ℝ := fun m ↦ ∑' j : {j // Q j = m + κ}, g j
  have hS : Summable S := n75_q_regroup_summable hg
  have hSb : ∀ m : ℤ, ‖Av i m‖ * Real.exp (-(π * |(m : ℝ) + κ|)) ≤ S m := by
    intro m
    have e : S m = (∑' j : {j // Q j = m + κ}, ‖c j‖) * Real.exp (-(π * |(m : ℝ) + κ|)) := by
      simp only [S, g]
      rw [← tsum_mul_right]
      refine tsum_congr fun j ↦ ?_
      rw [j.2]
    rw [e, hA]
    gcongr
    exact norm_tsum_le_tsum_norm (n75_q_fib_summable h m)
  have hS0 : ∀ m, 0 ≤ S m := fun m ↦ tsum_nonneg fun j ↦ by positivity
  refine ⟨∑' m, S m, tsum_nonneg hS0, fun z hz ↦ ?_⟩
  set y := |z.im|
  -- the bound for one term
  have hterm : ∀ (m : ℤ) (l : ℝ), l = (m : ℝ) + κ → 0 < l * z.im →
      ‖Av i m * cexp (2 * π * I * ((l : ℝ) : ℂ) * z)‖ ≤
        Real.exp (-(π * μ * y)) * S m := by
    intro m l hl hlz
    rw [norm_mul, n75_q_norm_cexp]
    by_cases hA0 : Av i m = 0
    · rw [hA0, norm_zero, zero_mul]; exact mul_nonneg (Real.exp_pos _).le (hS0 m)
    have hμl : μ ≤ |l| := by rw [hl]; exact n75_q_A_ne h m (by rwa [← hA])
    have hly : l * z.im = |l| * y := by
      rw [← abs_mul, abs_of_pos hlz]
    have hy1 : 1 ≤ y := hz
    have hexp : Real.exp (-(2 * π * l * z.im)) ≤
        Real.exp (-(π * μ * y)) * Real.exp (-(π * |l|)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : |l| ≤ |l| * y := le_mul_of_one_le_right (abs_nonneg _) hy1
      have h2 : μ * y ≤ |l| * y := mul_le_mul_of_nonneg_right hμl (by linarith)
      have e : 2 * π * l * z.im = 2 * π * (|l| * y) := by rw [← hly]; ring
      rw [e]; nlinarith [Real.pi_pos]
    calc ‖Av i m‖ * Real.exp (-(2 * π * l * z.im))
        ≤ ‖Av i m‖ * (Real.exp (-(π * μ * y)) * Real.exp (-(π * |l|))) :=
          mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
      _ = Real.exp (-(π * μ * y)) * (‖Av i m‖ * Real.exp (-(π * |l|))) := by ring
      _ ≤ Real.exp (-(π * μ * y)) * S m := by
          rw [hl]; exact mul_le_mul_of_nonneg_left (hSb m) (Real.exp_pos _).le
  have hHas : HasSum (fun m ↦ Real.exp (-(π * μ * y)) * S m)
      (Real.exp (-(π * μ * y)) * ∑' m, S m) := hS.hasSum.mul_left _
  rw [mul_comm (∑' m, S m)]
  have hz0 : z.im ≠ 0 := by intro h0; simp [y, h0] at hz; linarith
  rcases hz0.lt_or_gt with hneg | hpos
  · rw [n65fF, if_neg (by linarith), norm_neg]
    refine tsum_of_norm_bounded hHas fun m ↦ ?_
    split_ifs with hm
    · rw [show (1 / 2 : ℂ) - 1 / 2 = 0 by ring, cpow_zero, one_mul]
      exact hterm m _ rfl (mul_pos_of_neg_of_neg hm hneg)
    · rw [norm_zero]; exact mul_nonneg (Real.exp_pos _).le (hS0 m)
  · rw [n65fF, if_pos hpos]
    refine tsum_of_norm_bounded hHas fun m ↦ ?_
    split_ifs with hm
    · rw [show (1 / 2 : ℂ) - 1 / 2 = 0 by ring, cpow_zero, one_mul]
      exact hterm m _ rfl (mul_pos hm hpos)
    · rw [norm_zero]; exact mul_nonneg (Real.exp_pos _).le (hS0 m)

end MockTheta.N75
