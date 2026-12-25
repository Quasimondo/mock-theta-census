module

public import MockTheta.N73CK
public import QSeries.Modular.WeberEllipticZero
import Mathlib.Tactic

/-!
# v70 Lemma P31 (b): expansions of `ℰ`, `ℰ̃`, `h₁`, `h̃₁` and the zeros of `ℰ`

* `ℰ = 1 + 24q + …`, `ℰ̃ = 1 + 24p + …`, `h₁ = 1 + 6q + …`, `h̃₁ = p^{−3/8}(1 − 3p + …)` in the
  shapes `n73c_Sh` (`q = e^{2πiτ}`, `p = e^{πiσ}`): the second coefficient of `(q; q)_∞` is
  `−1` (`(q; q)_∞ = (1 − q)(q²; q)_∞` and `|(q²; q)_∞ − 1| ≤ 2e²|q|²`);
* `h₁` has no zeros (`n73c_h1_ne`);
* `ℰ(τ) = ℰ̃(2τ) = η(2τ)⁴·c·(𝔣₁⁸ − 𝔣₂⁸)(2τ + 1)` with `c = e^{πi/3}` (from `θ₂⁴ + θ₃⁴ = ℰ̃`,
  `n73c_calEt_eq_weber`, and the shifts of `𝔣₁`, `𝔣₂`), so the zeros of `ℰ` are the preimages under
  `τ ↦ 2τ + 1` of the zeros `Γ_θ·i` of `𝔣₁⁸ − 𝔣₂⁸`, all simple
  (`QSeries.Modular.weberF1_sub_weberF2_eq_zero_iff`, `deriv_weberF1_sub_weberF2_ne_zero`);
  `τ ↦ 2τ + 1` conjugates `Γ₀(2) = ⟨τ ↦ τ + 1, τ ↦ τ/(1 − 2τ)⟩` onto `Γ_θ = ⟨S, T²⟩` and maps
  `τ₀ = (−1 + i)/2` to `i`.
-/

@[expose] public section

open Complex Set Filter Metric QSeries.Modular MockTheta.N60
open scoped Real Topology MatrixGroups

noncomputable section

namespace MockTheta.N73

/-! ### Second coefficients -/

/-- `(q²; q)_∞`. -/
def n73c_p31T (τ : ℂ) : ℂ := qPochhammerInf (qOf τ * qOf τ) (qOf τ)

/-- `(q; q)_∞`. -/
def n73c_p31U (τ : ℂ) : ℂ := qPochhammerInf (qOf τ) (qOf τ)

lemma n73c_p31_qOf (τ : ℂ) : cexp (2 * π * I * τ / ((1 : ℕ) : ℂ)) = qOf τ := by simp [qOf]

lemma n73c_p31_exp_zero (τ : ℂ) : cexp (2 * π * I * ((0 : ℝ) : ℂ) * τ) = 1 := by simp

lemma n73c_p31_Sh_T : n73c_Sh 0 1 1 n73c_p31T := by
  refine ⟨fun x ↦ qPochhammerInf (x * x) x, fun x hx ↦ ?_, by simp [qPochhammerInf_zero_zero],
    fun τ _ ↦ ?_⟩
  · exact ((QSeries.Analytic.differentiableAt_qPochhammerInf_prod (mem_ball_zero_iff.1 hx)).comp
      (f := fun x : ℂ ↦ (x * x, x)) x
      ((differentiableAt_id.mul differentiableAt_id).prodMk differentiableAt_id))
      |>.differentiableWithinAt
  · rw [n73c_p31_qOf, n73c_p31_exp_zero, one_mul]; rfl

lemma n73c_p31_Sh_U : n73c_Sh 0 1 1 n73c_p31U := by
  refine ⟨fun x ↦ qPochhammerInf x x, differentiableOn_qPochhammerInf_self,
    qPochhammerInf_zero_zero, fun τ _ ↦ ?_⟩
  rw [n73c_p31_qOf, n73c_p31_exp_zero, one_mul]; rfl

/-- `(q²; q)_∞ − 1 = O(q²)`: its coefficient at `q¹` is `0`. -/
lemma n73c_p31_Sh_T_sub : n73c_Sh 1 1 0 (fun τ ↦ n73c_p31T τ - 1) := by
  have h0 : n73c_Sh 0 1 0 (fun τ ↦ n73c_p31T τ - 1) :=
    (n73c_p31_Sh_T.sub (n73c_Sh.const 1 1)).congr_c (by ring)
  obtain ⟨c', hc'⟩ := h0.raise one_pos
  have hc'1 : n73c_Sh 1 1 c' (fun τ ↦ n73c_p31T τ - 1) := hc'.congr_l (by norm_num)
  suffices hc : c' = 0 by rw [hc] at hc'1; exact hc'1
  have ht := hc'1.tendsto one_pos
  have hz : Tendsto (fun τ ↦ cexp (-(2 * π * I * ((1 : ℝ) : ℂ) * τ)) * (n73c_p31T τ - 1))
      (comap Complex.im atTop) (𝓝 0) := by
    have hb : Tendsto (fun τ : ℂ ↦ 2 * Real.exp 2 * Real.exp (-(2 * π * τ.im)))
        (comap Complex.im atTop) (𝓝 0) := by
      have : Tendsto (fun τ : ℂ ↦ Real.exp (-(2 * π * τ.im))) (comap Complex.im atTop) (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_comap.const_mul_atTop (by positivity : (0 : ℝ) < 2 * π))
      simpa using this.const_mul (2 * Real.exp 2)
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [preimage_mem_comap (Ici_mem_atTop (1 : ℝ))] with τ hτ
    have hτ : 1 ≤ τ.im := hτ
    have hq := norm_qOf_le_half hτ
    have hqq : ‖qOf τ * qOf τ‖ ≤ 1 := by rw [norm_mul]; nlinarith [norm_nonneg (qOf τ)]
    have hb := QSeries.Analytic.norm_qPochhammerInf_sub_one_le_mul hqq hq
    rw [norm_mul]
    have e1 : ‖cexp (-(2 * π * I * ((1 : ℝ) : ℂ) * τ))‖ = Real.exp (2 * π * τ.im) := by
      rw [Complex.norm_exp]; congr 1; simp [mul_re, mul_im]
    rw [e1, n73c_p31T]
    have e2 : ‖qOf τ‖ = Real.exp (-(2 * π * τ.im)) := by rw [norm_qOf]; ring_nf
    rw [norm_mul, e2] at hb
    calc Real.exp (2 * π * τ.im) * ‖qPochhammerInf (qOf τ * qOf τ) (qOf τ) - 1‖
        ≤ Real.exp (2 * π * τ.im) * (2 * Real.exp 2 *
          (Real.exp (-(2 * π * τ.im)) * Real.exp (-(2 * π * τ.im)))) := by gcongr
      _ = 2 * Real.exp 2 * Real.exp (-(2 * π * τ.im)) := by
        rw [show Real.exp (2 * π * τ.im) * (2 * Real.exp 2 * (Real.exp (-(2 * π * τ.im)) *
          Real.exp (-(2 * π * τ.im)))) = 2 * Real.exp 2 * Real.exp (-(2 * π * τ.im)) *
          (Real.exp (2 * π * τ.im) * Real.exp (-(2 * π * τ.im))) by ring,
          ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  exact tendsto_nhds_unique ht hz

/-- `(q; q)_∞ = 1 − q + …`. -/
lemma n73c_p31_Sh_U_sub : n73c_Sh 1 1 (-1) (fun τ ↦ n73c_p31U τ - 1) := by
  have hq : n73c_Sh 1 1 1 qOf := (n73c_Sh.exp 1 1).congr fun τ _ ↦ by simp [qOf]
  have h1q : n73c_Sh 0 1 1 (fun τ ↦ 1 - qOf τ) :=
    ((n73c_Sh.const 1 1).sub ((hq.lower one_pos).congr_l (by norm_num))).congr_c (by ring)
  have := ((h1q.mul n73c_p31_Sh_T_sub).congr_l (by norm_num)).sub hq
  refine (this.congr_c (by ring)).congr fun τ hτ ↦ ?_
  have hU : n73c_p31U τ = (1 - qOf τ) * n73c_p31T τ :=
    QSeries.Analytic.qPochhammerInf_eq_one_sub_mul _ (norm_qOf_lt_one hτ)
  rw [hU]; ring

/-- `y − 1 = O(x^l)` gives `yⁿ − 1 = O(x^l)` with `n` times the coefficient. -/
lemma n73c_p31_pow_sub {l : ℝ} {m : ℕ} {a : ℂ} {y : ℂ → ℂ} (hy : n73c_Sh 0 m 1 y)
    (h : n73c_Sh l m a (fun τ ↦ y τ - 1)) (n : ℕ) :
    n73c_Sh l m (n * a) (fun τ ↦ y τ ^ n - 1) := by
  induction n with
  | zero => exact ⟨fun _ ↦ 0, differentiableOn_const 0, by simp, fun τ _ ↦ by simp⟩
  | succ n ih =>
    have := (((hy.pow n).mul h).congr_l (by ring : (n : ℝ) * 0 + l = l)).add ih
    refine (this.congr_c (by push_cast; ring)).congr fun τ _ ↦ by ring

/-! ### The expansions -/

/-- `ℰ = 1 + 24q + …`. -/
lemma n73c_p31_Sh_calE_sub : n73c_Sh 1 1 24 (fun τ ↦ n73c_calE τ - 1) := by
  have h2 := ((n73c_Sh_e2_sub.dbl.lower one_pos).congr_l
    (by norm_num : (2 : ℝ) * 1 - 1 / ((1 : ℕ) : ℝ) = 1)).const_mul 2
  have := h2.sub n73c_Sh_e2_sub
  refine (this.congr_c (by ring)).congr fun τ _ ↦ by simp only [n73c_calE]; ring

lemma n73c_p31_U_ne {τ : ℂ} (hτ : 0 < τ.im) : n73c_p31U τ ≠ 0 := by
  have h := n73c_eta_ne hτ
  rw [eta_eq_qPochhammerInf hτ] at h
  exact right_ne_zero_of_mul h

lemma n73c_p31_h1_eq {τ : ℂ} (hτ : 0 < τ.im) :
    n73c_h1 τ = n73c_p31U (2 * τ) ^ 3 / n73c_p31U τ ^ 6 := by
  have h2 : 0 < (2 * τ).im := by simpa using hτ
  rw [n73c_h1, eta_eq_qPochhammerInf h2, eta_eq_qPochhammerInf hτ, mul_pow, mul_pow]
  have : cexp (2 * π * I * (2 * τ) / 24) ^ 3 = cexp (2 * π * I * τ / 24) ^ 6 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [this, mul_div_mul_left _ _ (pow_ne_zero 6 (Complex.exp_ne_zero _))]; rfl

lemma n73c_p31_h1t_eq {σ : ℂ} (hσ : 0 < σ.im) :
    n73c_h1t σ = cexp (2 * π * I * ((-3 / 16 : ℝ) : ℂ) * σ) *
      (n73c_p31U (σ / 2) ^ 3 / n73c_p31U σ ^ 6) := by
  have h2 : 0 < (σ / 2).im := by simpa using half_pos hσ
  rw [n73c_h1t, eta_eq_qPochhammerInf h2, eta_eq_qPochhammerInf hσ, mul_pow, mul_pow]
  have : cexp (2 * π * I * (σ / 2) / 24) ^ 3 =
      cexp (2 * π * I * ((-3 / 16 : ℝ) : ℂ) * σ) * cexp (2 * π * I * σ / 24) ^ 6 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast
    ring
  rw [this]
  have := pow_ne_zero 6 (Complex.exp_ne_zero (2 * π * I * σ / 24))
  have := pow_ne_zero 6 (n73c_p31_U_ne hσ)
  simp only [n73c_p31U]
  field_simp

/-- `h₁ = 1 + 6q + …`. -/
lemma n73c_p31_Sh_h1_sub : n73c_Sh 1 1 6 (fun τ ↦ n73c_h1 τ - 1) := by
  have hU2 : n73c_Sh 0 1 1 (fun τ ↦ n73c_p31U (2 * τ)) :=
    n73c_p31_Sh_U.dbl.congr_l (by norm_num)
  have hU2s : n73c_Sh 1 1 0 (fun τ ↦ n73c_p31U (2 * τ) - 1) :=
    (n73c_p31_Sh_U_sub.dbl.lower one_pos).congr_l (by norm_num)
  have a := n73c_p31_pow_sub hU2 hU2s 3
  have b := n73c_p31_pow_sub n73c_p31_Sh_U n73c_p31_Sh_U_sub 6
  have d := (a.sub b).div (n73c_p31_Sh_U.pow 6) one_pos
    (fun τ hτ ↦ pow_ne_zero 6 (n73c_p31_U_ne hτ)) (by norm_num)
  refine ((d.congr_l (by norm_num)).congr_c (by norm_num)).congr fun τ hτ ↦ ?_
  rw [n73c_p31_h1_eq hτ]
  have hU := n73c_p31_U_ne hτ
  field_simp
  ring

/-- `h̃₁ = p^{−3/8}(1 − 3p + …)`, `p = e^{πiσ}`. -/
lemma n73c_p31_Sh_h1t_sub :
    n73c_Sh (5 / 16) 2 (-3) (fun σ ↦ n73c_h1t σ - cexp (2 * π * I * ((-3 / 16 : ℝ) : ℂ) * σ)) := by
  have hUh : n73c_Sh 0 2 1 (fun σ ↦ n73c_p31U (σ / 2)) :=
    n73c_p31_Sh_U.half.congr_l (by norm_num)
  have hUhs : n73c_Sh (1 / 2) 2 (-1) (fun σ ↦ n73c_p31U (σ / 2) - 1) := n73c_p31_Sh_U_sub.half
  have hU2 : n73c_Sh 0 2 1 n73c_p31U := n73c_p31_Sh_U.two
  have hUs2 : n73c_Sh (1 / 2) 2 0 (fun σ ↦ n73c_p31U σ - 1) :=
    (n73c_p31_Sh_U_sub.two.lower two_pos).congr_l (by norm_num)
  have a := n73c_p31_pow_sub hUh hUhs 3
  have b := n73c_p31_pow_sub hU2 hUs2 6
  have d := (a.sub b).div (hU2.pow 6) two_pos
    (fun τ hτ ↦ pow_ne_zero 6 (n73c_p31_U_ne hτ)) (by norm_num)
  have e := (n73c_Sh.exp (-3 / 16) 2).mul d
  refine ((e.congr_l (by norm_num)).congr_c (by norm_num)).congr fun σ hσ ↦ ?_
  rw [n73c_p31_h1t_eq hσ]
  have hU := n73c_p31_U_ne hσ
  field_simp
  ring

/-! ### The zeros of `ℰ` -/

/-- `τ ↦ τ/(1 − 2τ)`. -/
def n73c_p31Ep : SL(2, ℤ) := ⟨!![1, 0; -2, 1], by simp [Matrix.det_fin_two]⟩

/-- `τ ↦ τ/(1 + 2τ)`. -/
def n73c_p31Epi : SL(2, ℤ) := ⟨!![1, 0; 2, 1], by simp [Matrix.det_fin_two]⟩

/-- `Γ₀(2)` as the group generated by `τ ↦ τ + 1` and `τ ↦ τ/(1 − 2τ)` ((Γ₂) of v70). -/
def n73c_Gamma0Two : Subgroup SL(2, ℤ) := Subgroup.closure {ModularGroup.T, n73c_p31Ep}

/-- `τ₀ = (−1 + i)/2`. -/
def n73c_tau0 : UpperHalfPlane := ⟨(-1 + I) / 2, by simp⟩

/-- `τ ↦ 2τ + 1`. -/
def n73c_p31phi (τ : UpperHalfPlane) : UpperHalfPlane :=
  ⟨2 * (τ : ℂ) + 1, by simpa using τ.im_pos⟩

lemma n73c_p31phi_coe (τ : UpperHalfPlane) : (n73c_p31phi τ : ℂ) = 2 * (τ : ℂ) + 1 := rfl

lemma n73c_p31_Ep_mul : n73c_p31Ep * n73c_p31Epi = 1 := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [n73c_p31Ep, n73c_p31Epi, Matrix.mul_apply, Fin.sum_univ_two]

lemma n73c_p31_coe_Ep (τ : UpperHalfPlane) :
    ((n73c_p31Ep • τ : UpperHalfPlane) : ℂ) = τ / (-2 * τ + 1) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [n73c_p31Ep]

lemma n73c_p31_coe_Epi (τ : UpperHalfPlane) :
    ((n73c_p31Epi • τ : UpperHalfPlane) : ℂ) = τ / (2 * τ + 1) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [n73c_p31Epi]

lemma n73c_p31_coe_Tz (n : ℤ) (u : UpperHalfPlane) :
    ((ModularGroup.T ^ n • u : UpperHalfPlane) : ℂ) = n + u := by
  rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd]; simp

lemma n73c_p31_coe_S (u : UpperHalfPlane) :
    ((ModularGroup.S • u : UpperHalfPlane) : ℂ) = (-(u : ℂ))⁻¹ := by
  rw [UpperHalfPlane.modular_S_smul]

lemma n73c_p31_ne1 (τ : UpperHalfPlane) : -2 * (τ : ℂ) + 1 ≠ 0 := fun h ↦ by
  have := congrArg im h; simp at this; linarith [τ.im_pos]

lemma n73c_p31_ne2 (τ : UpperHalfPlane) : 2 * (τ : ℂ) + 1 ≠ 0 := fun h ↦ by
  have := congrArg im h; simp at this; linarith [τ.im_pos]

lemma n73c_p31phi_T (τ : UpperHalfPlane) :
    n73c_p31phi (ModularGroup.T • τ) = (ModularGroup.T ^ 2) • n73c_p31phi τ := by
  ext1
  rw [n73c_p31phi_coe, ← zpow_natCast, n73c_p31_coe_Tz, n73c_p31phi_coe,
    UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
  push_cast; ring

lemma n73c_p31phi_Ep (τ : UpperHalfPlane) :
    n73c_p31phi (n73c_p31Ep • τ) =
      (ModularGroup.S * ModularGroup.T ^ (-2 : ℤ)) • n73c_p31phi τ := by
  ext1
  rw [mul_smul, n73c_p31phi_coe, n73c_p31_coe_Ep, n73c_p31_coe_S, n73c_p31_coe_Tz,
    n73c_p31phi_coe]
  push_cast
  have h1 := n73c_p31_ne1 τ
  have h3 : 1 - (τ : ℂ) * 2 ≠ 0 := by intro h; apply h1; linear_combination h
  have h4 : -1 + (τ : ℂ) * 2 ≠ 0 := by intro h; apply h1; linear_combination -h
  rw [show -(-2 + (2 * (τ : ℂ) + 1)) = -2 * τ + 1 by ring, mul_div_assoc', div_add_one h1,
    inv_eq_one_div]
  congr 1; ring

lemma n73c_p31phi_Si (τ : UpperHalfPlane) :
    n73c_p31phi ((ModularGroup.T ^ (-1 : ℤ) * n73c_p31Epi) • τ) =
      ModularGroup.S • n73c_p31phi τ := by
  ext1
  rw [mul_smul, n73c_p31phi_coe, n73c_p31_coe_Tz, n73c_p31_coe_Epi, n73c_p31_coe_S,
    n73c_p31phi_coe]
  have h2 := n73c_p31_ne2 τ
  have h3 : -(2 * (τ : ℂ) + 1) ≠ 0 := neg_ne_zero.2 h2
  field_simp
  push_cast; ring

lemma n73c_p31_L1 : ∀ g ∈ n73c_Gamma0Two, ∃ γ ∈ thetaGroup,
    ∀ τ, n73c_p31phi (g • τ) = γ • n73c_p31phi τ := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨_, T_sq_mem_thetaGroup, n73c_p31phi_T⟩
    · refine ⟨_, thetaGroup.mul_mem S_mem_thetaGroup ?_, n73c_p31phi_Ep⟩
      have := T_zpow_two_mul_mem_thetaGroup (-1)
      simpa using this
  | one => exact ⟨1, thetaGroup.one_mem, fun τ ↦ by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨γ₁, h₁, e₁⟩ := hx
    obtain ⟨γ₂, h₂, e₂⟩ := hy
    exact ⟨γ₁ * γ₂, thetaGroup.mul_mem h₁ h₂, fun τ ↦ by rw [mul_smul, e₁, e₂, mul_smul]⟩
  | inv x _ hx =>
    obtain ⟨γ, hγ, e⟩ := hx
    refine ⟨γ⁻¹, thetaGroup.inv_mem hγ, fun τ ↦ ?_⟩
    have := e (x⁻¹ • τ)
    rw [smul_inv_smul] at this
    rw [this, inv_smul_smul]

lemma n73c_p31_L2 : ∀ γ ∈ thetaGroup, ∃ g ∈ n73c_Gamma0Two,
    ∀ τ, n73c_p31phi (g • τ) = γ • n73c_p31phi τ := by
  intro γ hγ
  induction hγ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · refine ⟨_, n73c_Gamma0Two.mul_mem ?_ ?_, n73c_p31phi_Si⟩
      · rw [zpow_neg_one]
        exact n73c_Gamma0Two.inv_mem (Subgroup.subset_closure (Set.mem_insert _ _))
      · rw [eq_inv_of_mul_eq_one_right n73c_p31_Ep_mul]
        exact n73c_Gamma0Two.inv_mem
          (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · exact ⟨_, Subgroup.subset_closure (Set.mem_insert _ _), n73c_p31phi_T⟩
  | one => exact ⟨1, n73c_Gamma0Two.one_mem, fun τ ↦ by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨g₁, h₁, e₁⟩ := hx
    obtain ⟨g₂, h₂, e₂⟩ := hy
    exact ⟨g₁ * g₂, n73c_Gamma0Two.mul_mem h₁ h₂, fun τ ↦ by rw [mul_smul, e₁, e₂, mul_smul]⟩
  | inv x _ hx =>
    obtain ⟨g, hg, e⟩ := hx
    refine ⟨g⁻¹, n73c_Gamma0Two.inv_mem hg, fun τ ↦ ?_⟩
    have := e (g⁻¹ • τ)
    rw [smul_inv_smul] at this
    rw [this, inv_smul_smul]

lemma n73c_p31phi_tau0 : n73c_p31phi n73c_tau0 = UpperHalfPlane.I := by
  ext1; rw [n73c_p31phi_coe, UpperHalfPlane.coe_I]; simp [n73c_tau0]; ring

lemma n73c_p31phi_inj {τ τ' : UpperHalfPlane} (h : n73c_p31phi τ = n73c_p31phi τ') : τ = τ' := by
  ext1
  have := congrArg (fun u : UpperHalfPlane ↦ (u : ℂ)) h
  simp only [n73c_p31phi_coe] at this
  linear_combination this / 2

lemma n73c_p31_orbit (τ : UpperHalfPlane) :
    (∃ γ ∈ thetaGroup, γ • UpperHalfPlane.I = n73c_p31phi τ) ↔
      ∃ g ∈ n73c_Gamma0Two, g • n73c_tau0 = τ := by
  constructor
  · rintro ⟨γ, hγ, e⟩
    obtain ⟨g, hg, eg⟩ := n73c_p31_L2 γ hγ
    refine ⟨g, hg, n73c_p31phi_inj ?_⟩
    rw [eg, n73c_p31phi_tau0, e]
  · rintro ⟨g, hg, e⟩
    obtain ⟨γ, hγ, eγ⟩ := n73c_p31_L1 g hg
    refine ⟨γ, hγ, ?_⟩
    rw [← n73c_p31phi_tau0, ← eγ, e]

/-- `ℰ(τ)·e^{−πi/3} = η(2τ)⁴·(𝔣₁⁸ − 𝔣₂⁸)(2τ + 1)`. -/
lemma n73c_p31_calE_weber {τ : ℂ} (hτ : 0 < τ.im) :
    n73c_calE τ * cexp (-(π * I / 24)) ^ 8 =
      ModularForm.eta (2 * τ) ^ 4 * (weberF1 (2 * τ + 1) ^ 8 - weberF2 (2 * τ + 1) ^ 8) := by
  have h2 : 0 < (2 * τ).im := by simpa using hτ
  have hE : n73c_calE τ = n73c_calEt (2 * τ) := by
    simp only [n73c_calE, n73c_calEt]; rw [mul_div_cancel_left₀ _ two_ne_zero]
  rw [hE, n73c_calEt_eq_weber h2, weberF1_add_one, weberF2_add_one, mul_pow, mul_pow, n73c_c8]
  ring

theorem n73c_p31_calE_zero_iff (τ : UpperHalfPlane) :
    n73c_calE τ = 0 ↔ ∃ g ∈ n73c_Gamma0Two, g • n73c_tau0 = τ := by
  rw [← n73c_p31_orbit, ← weberF1_sub_weberF2_eq_zero_iff, n73c_p31phi_coe]
  have h := n73c_p31_calE_weber τ.im_pos
  have hc : cexp (-(π * I / 24)) ^ 8 ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have hη : ModularForm.eta (2 * (τ : ℂ)) ^ 4 ≠ 0 :=
    pow_ne_zero _ (n73c_eta_ne (by simpa using τ.im_pos))
  constructor
  · intro h0; rw [h0, zero_mul] at h; exact (mul_eq_zero.1 h.symm).resolve_left hη
  · intro h0; rw [h0, mul_zero] at h; exact (mul_eq_zero.1 h).resolve_right hc

theorem n73c_p31_deriv_calE_ne (τ : UpperHalfPlane) (h0 : n73c_calE τ = 0) :
    deriv n73c_calE τ ≠ 0 := by
  set c := cexp (-(π * I / 24)) ^ 8 with hcdef
  have hc : c ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  set Y : ℂ → ℂ := fun u ↦ weberF1 u ^ 8 - weberF2 u ^ 8 with hY
  have hτ := τ.im_pos
  have h2 : 0 < (2 * (τ : ℂ)).im := by simpa using hτ
  have hY0 : Y (n73c_p31phi τ) = 0 := (weberF1_sub_weberF2_eq_zero_iff _).2
    ((n73c_p31_orbit τ).2 ((n73c_p31_calE_zero_iff τ).1 h0))
  have hYd := deriv_weberF1_sub_weberF2_ne_zero hY0
  have hev : n73c_calE =ᶠ[𝓝 (τ : ℂ)] fun z ↦ ModularForm.eta (2 * z) ^ 4 * Y (2 * z + 1) / c :=
    Filter.eventually_of_mem (n73c_upper_open.mem_nhds hτ) fun z hz ↦ by
      rw [eq_div_iff hc]; exact n73c_p31_calE_weber hz
  rw [hev.deriv_eq]
  have hu : 0 < (2 * (τ : ℂ) + 1).im := by simpa using hτ
  have hYa : HasDerivAt Y (deriv Y (2 * τ + 1)) (2 * τ + 1) :=
    (((differentiableAt_weberF1 hu).pow 8).sub ((differentiableAt_weberF2 hu).pow 8)).hasDerivAt
  have hl : HasDerivAt (fun z : ℂ ↦ 2 * z + 1) 2 τ := by
    simpa using ((hasDerivAt_id (τ : ℂ)).const_mul 2).add_const 1
  have hYc := hYa.comp (τ : ℂ) hl
  have hηd : DifferentiableAt ℂ (fun z : ℂ ↦ ModularForm.eta (2 * z) ^ 4) τ := by
    have := ((n73c_Sh_eta.differentiableOn one_pos).differentiableAt
      (n73c_upper_open.mem_nhds h2))
    exact (this.comp (τ : ℂ) (differentiableAt_id.const_mul 2)).pow 4
  have hall := (hηd.hasDerivAt.mul hYc).div_const c
  have key : deriv (fun z ↦ ModularForm.eta (2 * z) ^ 4 * Y (2 * z + 1) / c) τ =
      (deriv (fun z ↦ ModularForm.eta (2 * z) ^ 4) τ * Y (2 * τ + 1) +
        ModularForm.eta (2 * (τ : ℂ)) ^ 4 * (deriv Y (2 * τ + 1) * 2)) / c := hall.deriv
  rw [key]
  have hY0' : Y (2 * τ + 1) = 0 := hY0
  rw [hY0', mul_zero, zero_add]
  have hη : ModularForm.eta (2 * (τ : ℂ)) ^ 4 ≠ 0 := pow_ne_zero _ (n73c_eta_ne h2)
  exact div_ne_zero (mul_ne_zero hη (mul_ne_zero hYd two_ne_zero)) hc

/-- **Lemma P31 (b)** of v70: `ℰ = 1 + 24q + …`, `ℰ̃ = 1 + 24p + …`, `h₁ = 1 + 6q + …`,
`h̃₁ = p^{−3/8}(1 − 3p + …)`; `h₁` has no zeros; `ℰ` has simple zeros at the points of
`Γ₀(2)·τ₀`, `τ₀ = (−1 + i)/2`, and no others.

Scope: `q = e^{2πiτ}`, `p = e^{πiσ}`; "`y = c₀ + c₁x + …`" is stated as
`y − c₀x^{λ} = x^{λ + 1/m}(c₁ + O(x^{1/m}))` in the shapes `n73c_Sh` (holomorphic in `x` on the
unit disc). `Γ₀(2)` is the group generated by `τ ↦ τ + 1` and `τ ↦ τ/(1 − 2τ)`
(`n73c_Gamma0Two`), as in (Γ₂) of v70 (that it is all of `Γ₀(2)` is not formalised). The zeros
are found without (V): `ℰ(τ) = ℰ̃(2τ)` is `η(2τ)⁴·e^{πi/3}·(𝔣₁⁸ − 𝔣₂⁸)(2τ + 1)`, and the zeros of
`𝔣₁⁸ − 𝔣₂⁸` are the simple zeros on `Γ_θ·i` (Hauptmodul argument for `Γ_θ`).
[formalises: v70 Lemma P31 (b)] -/
theorem n73c_lemmaP31_b :
    n73c_Sh 1 1 24 (fun τ ↦ n73c_calE τ - 1) ∧ n73c_Sh (1 / 2) 2 24 (fun σ ↦ n73c_calEt σ - 1) ∧
    n73c_Sh 1 1 6 (fun τ ↦ n73c_h1 τ - 1) ∧
    n73c_Sh (5 / 16) 2 (-3) (fun σ ↦ n73c_h1t σ - cexp (2 * π * I * ((-3 / 16 : ℝ) : ℂ) * σ)) ∧
    (∀ τ : ℂ, 0 < τ.im → n73c_h1 τ ≠ 0) ∧
    (∀ τ : UpperHalfPlane, n73c_calE τ = 0 ↔ ∃ g ∈ n73c_Gamma0Two, g • n73c_tau0 = τ) ∧
    (∀ τ : UpperHalfPlane, n73c_calE τ = 0 → deriv n73c_calE τ ≠ 0) :=
  ⟨n73c_p31_Sh_calE_sub, n73c_Sh_calEt_sub, n73c_p31_Sh_h1_sub, n73c_p31_Sh_h1t_sub,
    fun _ hτ ↦ n73c_h1_ne hτ, n73c_p31_calE_zero_iff, n73c_p31_deriv_calE_ne⟩

/-- **Lemma P31** of v70, all parts: (a) and (c) for every `τ` with `Im τ > 0`
(`n73c_lemmaP31_ac`) and (b) (`n73c_lemmaP31_b`).

Scope: as in `n73c_lemmaP31_ac` and `n73c_lemmaP31_b`.
[formalises: v70 Lemma P31] -/
theorem n73c_lemmaP31 :
    (∀ τ : ℂ, 0 < τ.im →
      (n73c_calE τ = -(1 / 2) * (-1 / τ) ^ 2 * n73c_calEt (-1 / τ) ∧
        n73c_h1 τ = (2 : ℂ) ^ (-(3 / 2) : ℂ) * (-I * (-1 / τ)) ^ (-(3 / 2) : ℂ) *
          n73c_h1t (-1 / τ)) ∧
      (Matrix.mulVec n73c_KMat ![rrH (-1 / τ), rrG (-1 / τ)] = ![-rrH τ, rrG τ] ∧
        Matrix.mulVec n73c_KMat ![n73c_D rrH (-1 / τ), n73c_D rrG (-1 / τ)] =
          τ ^ 2 • ![n73c_D (fun z ↦ -rrH z) τ, n73c_D rrG τ])) ∧
    (n73c_Sh 1 1 24 (fun τ ↦ n73c_calE τ - 1) ∧ n73c_Sh (1 / 2) 2 24 (fun σ ↦ n73c_calEt σ - 1) ∧
    n73c_Sh 1 1 6 (fun τ ↦ n73c_h1 τ - 1) ∧
    n73c_Sh (5 / 16) 2 (-3) (fun σ ↦ n73c_h1t σ - cexp (2 * π * I * ((-3 / 16 : ℝ) : ℂ) * σ)) ∧
    (∀ τ : ℂ, 0 < τ.im → n73c_h1 τ ≠ 0) ∧
    (∀ τ : UpperHalfPlane, n73c_calE τ = 0 ↔ ∃ g ∈ n73c_Gamma0Two, g • n73c_tau0 = τ) ∧
    (∀ τ : UpperHalfPlane, n73c_calE τ = 0 → deriv n73c_calE τ ≠ 0)) :=
  ⟨fun _ hτ ↦ n73c_lemmaP31_ac hτ, n73c_lemmaP31_b⟩

end MockTheta.N73
