module

public import MockTheta.N58TProp
public import MockTheta.N62TSubst
public import QSeries.Analytic.ParamTaylorCoeff
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-!
# Proposition T of v33 for every `a` with `z ≠ ½`

The identities of formal power series of Proposition T (v33 §4) were proved in `N58TProp` for
`|z| < ½`, with `𝓕` the boundary Taylor series of the functions `F(·; ·)` of `x`. Here `𝓕` is
the trivial series `Σ_k c_k(z)xᵏ` with the rational continuation `c_k` (`n62_t_c`), substituted
as in the text (`n62_t_Fs`), and the identities are extended to all `a` with `z = e^{2πia} ≠ ½`
by the identity theorem in `a`: every coefficient of both sides is holomorphic in `a` on
`{a : z ≠ ½}` (the complement of the countable set `a ∈ i·log 2/(2π) + ℤ`, hence connected),
and the two sides agree on the open set `|z| < ½` (`N58TProp` and `n62_t_bridge`).

* `n62_t_Fs_bser`: for `|w(0)| < ½`, `𝓕(w; y)` is the boundary Taylor series of
  `F(w(x); e^{2πi y(x)})` (the objects of `n58_propT_series`);
* `n62_t_propT_Om3`: the two identities for the continuation `n54_f_Om3` and `z ≠ ½`;
* `n62_t_propT`: **Proposition T**.
-/

@[expose] public section

open Complex Set Filter Topology Metric PowerSeries
open scoped QTheory Real

noncomputable section

namespace MockTheta.N62

open MockTheta.N21 MockTheta.N27 MockTheta.N33 MockTheta.N54 MockTheta.N58 QSeries.Modular
  QSeries.Analytic

lemma n62_t_tser_eq (f : ℂ → ℂ) : n58_T_tser f = taylorSer f := rfl

/-! ### Holomorphy of the coefficients in `a` -/

lemma n62_t_coeff_mul_diff {P Q : ℂ → PowerSeries ℂ} {U : Set ℂ}
    (hP : ∀ m, DifferentiableOn ℂ (fun a ↦ coeff m (P a)) U)
    (hQ : ∀ m, DifferentiableOn ℂ (fun a ↦ coeff m (Q a)) U) (m : ℕ) :
    DifferentiableOn ℂ (fun a ↦ coeff m (P a * Q a)) U := by
  simp_rw [coeff_mul]
  exact DifferentiableOn.fun_sum fun p _ ↦ (hP p.1).mul (hQ p.2)

lemma n62_t_coeff_add_diff {P Q : ℂ → PowerSeries ℂ} {U : Set ℂ}
    (hP : ∀ m, DifferentiableOn ℂ (fun a ↦ coeff m (P a)) U)
    (hQ : ∀ m, DifferentiableOn ℂ (fun a ↦ coeff m (Q a)) U) (m : ℕ) :
    DifferentiableOn ℂ (fun a ↦ coeff m (P a + Q a)) U := by
  simp_rw [map_add]
  exact (hP m).add (hQ m)

lemma n62_t_coeff_Fs_diff {w : ℂ → ℂ → ℂ} {y : ℂ → ℂ} {S : Set (ℂ × ℂ)} (hS : IsOpen S)
    (hw : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ w p.1 p.2) S) (hw2 : ∀ p ∈ S, w p.1 p.2 ≠ 1 / 2)
    (hy : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ y p.2) S) {U : Set ℂ}
    (hU : ∀ a ∈ U, (a, (0 : ℂ)) ∈ S) (m : ℕ) :
    DifferentiableOn ℂ (fun a ↦ coeff m (n62_t_Fs (w a) y)) U := by
  simp only [n62_t_Fs, coeff_mk]
  refine DifferentiableOn.fun_sum fun k _ ↦ ?_
  refine differentiableOn_taylorCoeff_param (f := fun a x ↦ n62_t_c k (w a x) * y x ^ k) hS ?_
    hU m
  exact ((n62_t_c_diff k).comp hw fun p hp ↦ hw2 p hp).mul (hy.pow k)

lemma n62_t_coeff_tser_diff (i j : Fin 3) (m : ℕ) :
    DifferentiableOn ℂ (fun a ↦ coeff m (n58_T_tser fun x ↦ n54_f_Om3 x a i j)) univ := by
  simp only [n62_t_tser_eq, coeff_taylorSer]
  exact differentiableOn_taylorCoeff_param (f := fun a x ↦ n54_f_Om3 x a i j)
    (isOpen_univ.prod n58_T_isOpen_D) (n54_f_Om3_holo i j)
    (fun a _ ↦ ⟨mem_univ _, n58_T_zero_mem_D⟩) m

/-- The parameter domain `{a : e^{2πia} ≠ ½}`. -/
def n62_t_U : Set ℂ := {a | cexp (2 * π * I * a) ≠ 1 / 2}

lemma n62_t_U_open : IsOpen n62_t_U := isOpen_ne_fun (by fun_prop) continuous_const

lemma n62_t_U_preconn : IsPreconnected n62_t_U := by
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hc : {a : ℂ | cexp (2 * π * I * a) = 1 / 2}.Countable := by
    refine (countable_range fun n : ℤ ↦ Complex.log (1 / 2) / (2 * π * I) + n).mono ?_
    intro a ha
    have he : cexp (2 * π * I * a) = cexp (Complex.log (1 / 2)) := by
      rw [ha, exp_log (by norm_num)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    refine ⟨n, ?_⟩
    simp only
    field_simp
    linear_combination -hn
  have hr : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have := (Set.Countable.isConnected_compl_of_one_lt_rank hr hc).isPreconnected
  simpa [n62_t_U, compl_ofPred] using this

lemma n62_t_I_mem : I ∈ {a : ℂ | ‖cexp (2 * π * I * a)‖ < 1 / 2} := n58_T_norm_lt_at_I

lemma n62_t_U_of_small {a : ℂ} (h : ‖cexp (2 * π * I * a)‖ < 1 / 2) : a ∈ n62_t_U :=
  n62_t_ne_half h

/-- **Extension by the identity theorem**: power series in `x` depending on `a` whose
coefficients are holomorphic on `{z ≠ ½}` and which agree for `|z| < ½` agree for `z ≠ ½`. -/
lemma n62_t_ext {L R : ℂ → PowerSeries ℂ}
    (hL : ∀ m, DifferentiableOn ℂ (fun a ↦ coeff m (L a)) n62_t_U)
    (hR : ∀ m, DifferentiableOn ℂ (fun a ↦ coeff m (R a)) n62_t_U)
    (hsmall : ∀ a, ‖cexp (2 * π * I * a)‖ < 1 / 2 → L a = R a) {a : ℂ} (ha : a ∈ n62_t_U) :
    L a = R a := by
  ext m
  have hopen : IsOpen {b : ℂ | ‖cexp (2 * π * I * b)‖ < 1 / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have hev : (fun b ↦ coeff m (L b)) =ᶠ[𝓝 I] fun b ↦ coeff m (R b) := by
    filter_upwards [hopen.mem_nhds n62_t_I_mem] with b hb using by rw [hsmall b hb]
  exact ((hL m).analyticOnNhd n62_t_U_open).eqOn_of_preconnected_of_eventuallyEq
    ((hR m).analyticOnNhd n62_t_U_open) n62_t_U_preconn (n62_t_U_of_small n62_t_I_mem) hev ha

/-! ### `|z| < ½` -/

lemma n62_t_mk_eq {w y : ℂ → ℂ} (hw : DifferentiableOn ℂ w (ball 0 (1 / 4)))
    (hy : DifferentiableOn ℂ y (ball 0 (1 / 4))) (hy0 : y 0 = 0) (hw0 : ‖w 0‖ < 1 / 2) :
    PowerSeries.mk (fun k ↦ (∑' n, iteratedDeriv k (n58_T_tau w y n) 0) / k.factorial) =
      n62_t_Fs w y := by
  ext k
  rw [coeff_mk]
  exact n62_t_bridge (by norm_num) hw hy hy0 hw0 k

lemma n62_t_zq_holo (z : ℂ) : DifferentiableOn ℂ (fun x ↦ z * qOf x) (ball 0 (1 / 4)) :=
  (differentiableOn_const _).mul (n58_T_qOf_holo differentiableOn_id)

lemma n62_t_small {a : ℂ} (hz : ‖cexp (2 * π * I * a)‖ < 1 / 2) (j : Fin 3) {wL : ℂ → ℂ}
    (hwL : DifferentiableOn ℂ wL (ball 0 (1 / 4))) (hwL0 : wL 0 = cexp (2 * π * I * a))
    (hid : ∀ x : ℂ, 0 < x.im → n21_F (qOf (x / (1 + 2 * x))) (wL x) = n54_f_Om3 x a 0 j +
      n21_F (qOf x) (cexp (2 * π * I * a)) * n54_f_Om3 x a 1 j +
      n21_F (qOf x) (cexp (2 * π * I * a) * qOf x) * n54_f_Om3 x a 2 j) :
    n62_t_Fs wL (fun x ↦ x / (1 + 2 * x)) = n58_T_tser (fun x ↦ n54_f_Om3 x a 0 j) +
      n62_t_Fs (fun _ ↦ cexp (2 * π * I * a)) (fun x ↦ x) *
        n58_T_tser (fun x ↦ n54_f_Om3 x a 1 j) +
      n62_t_Fs (fun x ↦ cexp (2 * π * I * a) * qOf x) (fun x ↦ x) *
        n58_T_tser (fun x ↦ n54_f_Om3 x a 2 j) := by
  obtain ⟨-, -, -, hP⟩ := n58_T_core hz j hwL hwL0 hid
  rwa [n62_t_mk_eq hwL n58_T_xp_holo (by simp) (by rw [hwL0]; exact hz),
    n62_t_mk_eq (y := fun x ↦ x) (differentiableOn_const _) differentiableOn_id rfl hz,
    n62_t_mk_eq (y := fun x ↦ x) (n62_t_zq_holo _) differentiableOn_id rfl
      (by simpa [qOf] using hz)] at hP

/-- For `|w(0)| < ½` (and `y` as in v33 §4), `𝓕(w; y)` is the boundary Taylor series of
`F(w(x); e^{2πi y(x)})` at `x = 0` (limits from `Im x > 0`). -/
lemma n62_t_Fs_bser {w y : ℂ → ℂ} (hw : DifferentiableOn ℂ w (ball 0 (1 / 4)))
    (hy : DifferentiableOn ℂ y (ball 0 (1 / 4))) (hy0 : y 0 = 0) (hw0 : ‖w 0‖ < 1 / 2)
    (hyi : ∀ x ∈ ball (0 : ℂ) (1 / 4), ∀ ρ : ℝ, 0 ≤ ρ → -ρ ≤ x.im → -(4 * ρ) ≤ (y x).im) :
    n58_T_HasBT (fun x ↦ n21_F (qOf (y x)) (w x)) ∧
      n58_T_bser (fun x ↦ n21_F (qOf (y x)) (w x)) = n62_t_Fs w y := by
  obtain ⟨ε, hε, -, -, ht⟩ := n58_T_F_boundary (by norm_num : (0 : ℝ) < 1 / 4) hw hy hw0 hyi
  obtain ⟨hB, -, hE⟩ := n58_T_bc_of_tendsto fun k ↦ n58_T_nhds_eq hε ▸ ht k
  exact ⟨hB, hE.trans (n62_t_mk_eq hw hy hy0 hw0)⟩

/-! ### All `a` with `z ≠ ½` -/

lemma n62_t_S1_open : IsOpen ({p : ℂ × ℂ | 1 + 2 * p.2 ≠ 0} ∩
    (fun p : ℂ × ℂ ↦ cexp (2 * π * I * (p.1 / (1 + 2 * p.2)))) ⁻¹' {z | z ≠ 1 / 2}) := by
  refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_ne_fun (by fun_prop) continuous_const)
    isOpen_ne
  intro p hp
  have h : 1 + 2 * p.2 ≠ 0 := hp
  exact (by fun_prop (disch := exact h) :
    ContinuousAt (fun p : ℂ × ℂ ↦ cexp (2 * π * I * (p.1 / (1 + 2 * p.2)))) p).continuousWithinAt

lemma n62_t_S2_open : IsOpen ({p : ℂ × ℂ | 1 + 2 * p.2 ≠ 0} ∩
    (fun p : ℂ × ℂ ↦ cexp (2 * π * I * (p.1 / (1 + 2 * p.2))) * qOf (p.2 / (1 + 2 * p.2))) ⁻¹'
      {z | z ≠ 1 / 2}) := by
  refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_ne_fun (by fun_prop) continuous_const)
    isOpen_ne
  intro p hp
  have h : 1 + 2 * p.2 ≠ 0 := hp
  unfold qOf
  exact (by fun_prop (disch := exact h) : ContinuousAt (fun p : ℂ × ℂ ↦
    cexp (2 * π * I * (p.1 / (1 + 2 * p.2))) * cexp (2 * π * I * (p.2 / (1 + 2 * p.2)))) p
    ).continuousWithinAt

lemma n62_t_coeff_L1_diff (m : ℕ) : DifferentiableOn ℂ (fun a ↦ coeff m (n62_t_Fs
    (fun x ↦ cexp (2 * π * I * (a / (1 + 2 * x)))) (fun x ↦ x / (1 + 2 * x)))) n62_t_U := by
  refine n62_t_coeff_Fs_diff (w := fun a x ↦ cexp (2 * π * I * (a / (1 + 2 * x)))) n62_t_S1_open
    ?_ (fun p hp ↦ hp.2) ?_ (fun a ha ↦ ⟨by simp, by simpa [n62_t_U] using ha⟩) m
  · intro p hp
    have h : 1 + 2 * p.2 ≠ 0 := hp.1
    exact (by fun_prop (disch := exact h) : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ cexp (2 * π * I * (p.1 / (1 + 2 * p.2)))) p).differentiableWithinAt
  · intro p hp
    have h : 1 + 2 * p.2 ≠ 0 := hp.1
    exact (by fun_prop (disch := exact h) : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ p.2 / (1 + 2 * p.2)) p).differentiableWithinAt

lemma n62_t_coeff_L2_diff (m : ℕ) : DifferentiableOn ℂ (fun a ↦ coeff m (n62_t_Fs
    (fun x ↦ cexp (2 * π * I * (a / (1 + 2 * x))) * qOf (x / (1 + 2 * x)))
    (fun x ↦ x / (1 + 2 * x)))) n62_t_U := by
  refine n62_t_coeff_Fs_diff
    (w := fun a x ↦ cexp (2 * π * I * (a / (1 + 2 * x))) * qOf (x / (1 + 2 * x)))
    n62_t_S2_open ?_ (fun p hp ↦ hp.2) ?_ (fun a ha ↦ ⟨by simp, by simpa [qOf, n62_t_U] using ha⟩) m
  · intro p hp
    have h : 1 + 2 * p.2 ≠ 0 := hp.1
    unfold qOf
    exact (by fun_prop (disch := exact h) : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦
      cexp (2 * π * I * (p.1 / (1 + 2 * p.2))) * cexp (2 * π * I * (p.2 / (1 + 2 * p.2)))) p
      ).differentiableWithinAt
  · intro p hp
    have h : 1 + 2 * p.2 ≠ 0 := hp.1
    exact (by fun_prop (disch := exact h) : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ p.2 / (1 + 2 * p.2)) p).differentiableWithinAt

lemma n62_t_coeff_F1_diff (m : ℕ) : DifferentiableOn ℂ (fun a ↦ coeff m (n62_t_Fs
    (fun _ ↦ cexp (2 * π * I * a)) (fun x ↦ x))) n62_t_U :=
  n62_t_coeff_Fs_diff (w := fun a _ ↦ cexp (2 * π * I * a))
    (S := {p : ℂ × ℂ | cexp (2 * π * I * p.1) ≠ 1 / 2})
    (isOpen_ne_fun (by fun_prop) continuous_const) (by fun_prop) (fun p hp ↦ hp) (by fun_prop)
    (fun a ha ↦ ha) m

lemma n62_t_coeff_F2_diff (m : ℕ) : DifferentiableOn ℂ (fun a ↦ coeff m (n62_t_Fs
    (fun x ↦ cexp (2 * π * I * a) * qOf x) (fun x ↦ x))) n62_t_U :=
  n62_t_coeff_Fs_diff (w := fun a x ↦ cexp (2 * π * I * a) * qOf x)
    (S := {p : ℂ × ℂ | cexp (2 * π * I * p.1) * qOf p.2 ≠ 1 / 2})
    (isOpen_ne_fun (by unfold qOf; fun_prop) continuous_const) (by unfold qOf; fun_prop)
    (fun p hp ↦ hp) (by fun_prop) (fun a ha ↦ by simpa [qOf, n62_t_U] using ha) m

lemma n62_t_coeff_R_diff (j : Fin 3) {w : ℂ → ℂ → ℂ}
    (hw : ∀ m, DifferentiableOn ℂ (fun a ↦ coeff m (n62_t_Fs (w a) (fun x ↦ x))) n62_t_U)
    {v : ℂ → ℂ → ℂ}
    (hv : ∀ m, DifferentiableOn ℂ (fun a ↦ coeff m (n62_t_Fs (v a) (fun x ↦ x))) n62_t_U)
    (m : ℕ) : DifferentiableOn ℂ (fun a ↦ coeff m (n58_T_tser (fun x ↦ n54_f_Om3 x a 0 j) +
      n62_t_Fs (w a) (fun x ↦ x) * n58_T_tser (fun x ↦ n54_f_Om3 x a 1 j) +
      n62_t_Fs (v a) (fun x ↦ x) * n58_T_tser (fun x ↦ n54_f_Om3 x a 2 j))) n62_t_U := by
  have hT : ∀ i m, DifferentiableOn ℂ (fun a ↦ coeff m (n58_T_tser fun x ↦ n54_f_Om3 x a i j))
      n62_t_U := fun i m ↦ (n62_t_coeff_tser_diff i j m).mono (subset_univ _)
  refine n62_t_coeff_add_diff (n62_t_coeff_add_diff (hT 0) ?_) ?_ m
  · exact n62_t_coeff_mul_diff hw (hT 1)
  · exact n62_t_coeff_mul_diff hv (hT 2)

/-- The two identities of Proposition T for the continuation `n54_f_Om3` and `z ≠ ½`. -/
theorem n62_t_propT_Om3 {a : ℂ} (ha : cexp (2 * π * I * a) ≠ 1 / 2) :
    n62_t_Fs (fun x ↦ cexp (2 * π * I * (a / (1 + 2 * x)))) (fun x ↦ x / (1 + 2 * x)) =
        n58_T_tser (fun x ↦ n54_f_Om3 x a 0 1) +
        n62_t_Fs (fun _ ↦ cexp (2 * π * I * a)) (fun x ↦ x) *
          n58_T_tser (fun x ↦ n54_f_Om3 x a 1 1) +
        n62_t_Fs (fun x ↦ cexp (2 * π * I * a) * qOf x) (fun x ↦ x) *
          n58_T_tser (fun x ↦ n54_f_Om3 x a 2 1) ∧
    n62_t_Fs (fun x ↦ cexp (2 * π * I * (a / (1 + 2 * x))) * qOf (x / (1 + 2 * x)))
        (fun x ↦ x / (1 + 2 * x)) =
        n58_T_tser (fun x ↦ n54_f_Om3 x a 0 2) +
        n62_t_Fs (fun _ ↦ cexp (2 * π * I * a)) (fun x ↦ x) *
          n58_T_tser (fun x ↦ n54_f_Om3 x a 1 2) +
        n62_t_Fs (fun x ↦ cexp (2 * π * I * a) * qOf x) (fun x ↦ x) *
          n58_T_tser (fun x ↦ n54_f_Om3 x a 2 2) := by
  have hR : ∀ j : Fin 3, ∀ m, DifferentiableOn ℂ (fun a ↦ coeff m
      (n58_T_tser (fun x ↦ n54_f_Om3 x a 0 j) +
        n62_t_Fs (fun _ ↦ cexp (2 * π * I * a)) (fun x ↦ x) *
          n58_T_tser (fun x ↦ n54_f_Om3 x a 1 j) +
        n62_t_Fs (fun x ↦ cexp (2 * π * I * a) * qOf x) (fun x ↦ x) *
          n58_T_tser (fun x ↦ n54_f_Om3 x a 2 j))) n62_t_U := fun j ↦
    n62_t_coeff_R_diff j n62_t_coeff_F1_diff n62_t_coeff_F2_diff
  exact ⟨n62_t_ext n62_t_coeff_L1_diff (hR 1) (fun b hb ↦ n62_t_small hb 1 (n58_T_zp_holo b)
      (by simp) fun x hx ↦ n58_T_row1 hx b) ha,
    n62_t_ext n62_t_coeff_L2_diff (hR 2) (fun b hb ↦ n62_t_small hb 2 (n58_T_col1_holo b)
      (by simp [qOf]) fun x hx ↦ n58_T_row2 hx b) ha⟩

/-- **Proposition T** of v33. Let `c_k(z) = Σ_{n≥0} (2z)ⁿπ_k(n)` (`(2z)ⁿπ_k(n)` the coefficient of
`xᵏ` in the `n`-th term `zⁿq^{n(n+1)/2}(−q; q)_n` of `F(z; e^{2πix})`), continued to `z ≠ ½`, and
`𝓕(z; x) = Σ_k c_k(z)xᵏ`. Let `Ω` be the continuation of `Ω_γ(a, x) = 𝐒(a, x)⁻¹·𝐒(a′, x′)` to
`ℂ \ (−∞, −½]`. Then for every `a` with `z = e^{2πia} ≠ ½`, as formal power series in `x`,
`𝓕(z′; x′) = Ω₁₂ + 𝓕(z; x)·Ω₂₂ + 𝓕(zq; x)·Ω₃₂`, `𝓕(z′q′; x′) = Ω₁₃ + 𝓕(z; x)·Ω₂₃ + 𝓕(zq; x)·Ω₃₃`
(`x′ = x/(1 + 2x)`, `z′ = e^{2πia/(1+2x)}`, `q = e^{2πix}`, `q′ = e^{2πix′}`, `Ωᵢⱼ` the Taylor
series at `0` of the entries of `Ω(a, ·)`), and `(1 − 2z)·Ω₁ⱼ(a, 0) = 1 − Ω₂ⱼ(a, 0) − Ω₃ⱼ(a, 0)`.

Scope: `c_k` is `n62_t_c k` (a recursion in `θ = z·d/dz` starting from `1/(1 − 2z)`, proved
holomorphic on `z ≠ ½` and equal to the series for `|z| < ½`), and `𝓕(w; y) = n62_t_Fs w y` is
`Σ_k c_k(w(x))·y(x)ᵏ` expanded at `x = 0`, which for `|z| < ½` is the boundary Taylor series
(`n58_T_bser`, limits from `Im x > 0`) of `F(z; q)`, `F(zq; q)`, `F(z′; q′)`, `F(z′q′; q′)`.
`Ω` is any function holomorphic on `ℂ × (ℂ \ (−∞, −½])` equal to `𝐒(a, x)⁻¹·𝐒(a′, x′)` for
`Im x > 0` (indices 0-based), and the order-0 identity is proved for every `a`, also `z = ½`.
Not formalised: the rationality of `c_k` (stated before the proposition, not part of it).
[formalises: v33 Proposition T] -/
theorem n62_t_propT :
    (∀ k : ℕ, DifferentiableOn ℂ (n62_t_c k) {z | z ≠ 1 / 2}) ∧
    (∀ (k : ℕ) (z : ℂ), ‖z‖ < 1 / 2 → n62_t_c k z = ∑' n : ℕ,
      taylorCoeff (fun x ↦ qOf x ^ (n * (n + 1) / 2) * z ^ n * (-qOf x; qOf x)_n) k) ∧
    (∀ z : ℂ, n62_t_c 0 z = 1 / (1 - 2 * z)) ∧
    (∀ z : ℂ, n62_t_Fs (fun _ ↦ z) (fun x ↦ x) = PowerSeries.mk fun k ↦ n62_t_c k z) ∧
    (∀ a : ℂ, ‖cexp (2 * π * I * a)‖ < 1 / 2 →
      n58_T_bser (fun x ↦ n21_F (qOf x) (cexp (2 * π * I * a))) =
        n62_t_Fs (fun _ ↦ cexp (2 * π * I * a)) (fun x ↦ x) ∧
      n58_T_bser (fun x ↦ n21_F (qOf x) (cexp (2 * π * I * a) * qOf x)) =
        n62_t_Fs (fun x ↦ cexp (2 * π * I * a) * qOf x) (fun x ↦ x) ∧
      n58_T_bser (fun x ↦ n21_F (qOf (x / (1 + 2 * x))) (cexp (2 * π * I * (a / (1 + 2 * x))))) =
        n62_t_Fs (fun x ↦ cexp (2 * π * I * (a / (1 + 2 * x)))) (fun x ↦ x / (1 + 2 * x)) ∧
      n58_T_bser (fun x ↦ n21_F (qOf (x / (1 + 2 * x)))
          (cexp (2 * π * I * (a / (1 + 2 * x))) * qOf (x / (1 + 2 * x)))) =
        n62_t_Fs (fun x ↦ cexp (2 * π * I * (a / (1 + 2 * x))) * qOf (x / (1 + 2 * x)))
          (fun x ↦ x / (1 + 2 * x))) ∧
    ∀ Ω : ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ,
      (∀ i j : Fin 3, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ Ω p.2 p.1 i j)
        (univ ×ˢ {x : ℂ | x.im ≠ 0 ∨ -(1 / 2) < x.re})) →
      (∀ x a : ℂ, 0 < x.im →
        Ω x a = (n33_S x a)⁻¹ * n33_S (x / (1 + 2 * x)) (a / (1 + 2 * x))) →
      (∀ a : ℂ,
        (1 - 2 * cexp (2 * π * I * a)) * Ω 0 a 0 1 = 1 - Ω 0 a 1 1 - Ω 0 a 2 1 ∧
        (1 - 2 * cexp (2 * π * I * a)) * Ω 0 a 0 2 = 1 - Ω 0 a 1 2 - Ω 0 a 2 2) ∧
      ∀ a : ℂ, cexp (2 * π * I * a) ≠ 1 / 2 →
        n62_t_Fs (fun x ↦ cexp (2 * π * I * (a / (1 + 2 * x)))) (fun x ↦ x / (1 + 2 * x)) =
            n58_T_tser (fun x ↦ Ω x a 0 1) +
            n62_t_Fs (fun _ ↦ cexp (2 * π * I * a)) (fun x ↦ x) * n58_T_tser (fun x ↦ Ω x a 1 1) +
            n62_t_Fs (fun x ↦ cexp (2 * π * I * a) * qOf x) (fun x ↦ x) *
              n58_T_tser (fun x ↦ Ω x a 2 1) ∧
        n62_t_Fs (fun x ↦ cexp (2 * π * I * (a / (1 + 2 * x))) * qOf (x / (1 + 2 * x)))
            (fun x ↦ x / (1 + 2 * x)) =
            n58_T_tser (fun x ↦ Ω x a 0 2) +
            n62_t_Fs (fun _ ↦ cexp (2 * π * I * a)) (fun x ↦ x) * n58_T_tser (fun x ↦ Ω x a 1 2) +
            n62_t_Fs (fun x ↦ cexp (2 * π * I * a) * qOf x) (fun x ↦ x) *
              n58_T_tser (fun x ↦ Ω x a 2 2) := by
  refine ⟨n62_t_c_diff, fun k z hz ↦ n62_t_c_series k hz, fun z ↦ by
    rw [n62_t_c, n62_t_G_zero], n62_t_Fs_triv, fun a hz ↦ ⟨?_, ?_, ?_, ?_⟩,
    fun Ω hΩ hΩe ↦ ⟨n58_propT_order0.2 Ω hΩ hΩe, fun a ha ↦ ?_⟩⟩
  · exact (n62_t_Fs_bser (y := fun x ↦ x) (differentiableOn_const _) differentiableOn_id rfl hz
      fun x _ ρ hρ h ↦ n58_T_hyi_id x ρ hρ h).2
  · exact (n62_t_Fs_bser (y := fun x ↦ x) (n62_t_zq_holo _) differentiableOn_id rfl
      (by simpa [qOf] using hz) fun x _ ρ hρ h ↦ n58_T_hyi_id x ρ hρ h).2
  · exact (n62_t_Fs_bser (n58_T_zp_holo a) n58_T_xp_holo (by simp) (by simpa using hz)
      fun x hx ρ hρ h ↦ n58_T_hyi_xp hx ρ hρ h).2
  · exact (n62_t_Fs_bser (n58_T_col1_holo a) n58_T_xp_holo (by simp) (by simpa [qOf] using hz)
      fun x hx ρ hρ h ↦ n58_T_hyi_xp hx ρ hρ h).2
  · simp only [n58_T_tser_congr hΩ hΩe a]
    exact n62_t_propT_Om3 ha

end MockTheta.N62
