module

public import MockTheta.N58TSeries
import Mathlib.Tactic

/-!
# Proposition T of v33: the Taylor series at `x = 0` and the perturbative series

Notation of v33 §4: `q = e^{2πix}`, `z = e^{2πia}`, `x′ = x/(1 + 2x)`, `a′ = a/(1 + 2x)`,
`z′ = e^{2πia′} = z·e^{−4πiax/(1+2x)}`, `q′ = e^{2πix′}`; `F(z; q) = n21_F q z`;
`Ω_γ(a, x) = 𝐒(a, x)⁻¹·𝐒(a′, x′)` (Theorem 21 of v30), continued to `ℂ \ (−∞, −½]` by Theorem 23
of v32 (`n54_f_Om3`).

* `n58_T_bc φ k`: the *boundary Taylor coefficient* `lim φ⁽ᵏ⁾(x)/k!` as `x → 0`, `Im x > 0`;
  `n58_T_HasBT φ`: all these limits exist; `n58_T_bser φ`: the formal series `Σ n58_T_bc φ k·Xᵏ`;
* `n58_T_tser f`: the Taylor series of `f` at `0`;
* `n58_propT_order0`: the order-0 identities `(1 − 2z)·Ω₁ⱼ(a, 0) = 1 − Ω₂ⱼ(a, 0) − Ω₃ⱼ(a, 0)`,
  `j = 2, 3`, for every `a` (and `F(z; q) → 1/(1 − 2z)` as `x → 0`, `Im x > 0`, `|z| < ½`);
* `n58_propT_series`: the identities of formal power series of Proposition T for `|z| < ½`.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped QTheory Real

noncomputable section

namespace MockTheta.N58

open MockTheta.N21 MockTheta.N27 MockTheta.N33 MockTheta.N54 QSeries.Modular QSeries.Analytic

/-- The boundary Taylor coefficient `lim_{x → 0, Im x > 0} φ⁽ᵏ⁾(x)/k!` (complex derivatives). -/
def n58_T_bc (φ : ℂ → ℂ) (k : ℕ) : ℂ :=
  limUnder (𝓝[{x : ℂ | 0 < x.im}] 0) fun x ↦ iteratedDeriv k φ x / k.factorial

/-- All boundary Taylor coefficients of `φ` at `0` exist (as limits). -/
def n58_T_HasBT (φ : ℂ → ℂ) : Prop :=
  ∀ k : ℕ, Tendsto (fun x ↦ iteratedDeriv k φ x / k.factorial) (𝓝[{x : ℂ | 0 < x.im}] 0)
    (𝓝 (n58_T_bc φ k))

/-- The formal series of boundary Taylor coefficients. -/
def n58_T_bser (φ : ℂ → ℂ) : PowerSeries ℂ := PowerSeries.mk (n58_T_bc φ)

/-- The Taylor series at `0`. -/
def n58_T_tser (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦ iteratedDeriv k f 0 / k.factorial

/-! ### The domain `ℂ \ (−∞, −½]` and the continuation -/

lemma n58_T_isOpen_D : IsOpen n54_f_D :=
  (isOpen_ne_fun continuous_im continuous_const).union (isOpen_lt continuous_const continuous_re)

lemma n58_T_isPreconnected_D : IsPreconnected n54_f_D := by
  have hm : (0 : ℂ) ∈ n54_f_D := Or.inr (by norm_num)
  have hs : StarConvex ℝ (0 : ℂ) n54_f_D := by
    intro y hy s t hs ht hst
    rw [smul_zero, zero_add]
    by_cases ht0 : t = 0
    · subst ht0; simpa using hm
    rcases hy with hy | hy
    · left
      simp only [smul_im]
      exact mul_ne_zero ht0 hy
    · right
      simp only [smul_re, smul_eq_mul]
      have : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      nlinarith
  exact (hs.isPathConnected hm).isConnected.isPreconnected

lemma n58_T_zero_mem_D : (0 : ℂ) ∈ n54_f_D := Or.inr (by norm_num)

lemma n58_T_Om3_holo_x (a : ℂ) (i j : Fin 3) :
    DifferentiableOn ℂ (fun x ↦ n54_f_Om3 x a i j) n54_f_D :=
  (n54_f_Om3_holo i j).comp (f := fun x : ℂ ↦ (a, x)) (by fun_prop)
    fun _ hx ↦ ⟨mem_univ _, hx⟩

/-- Every continuation of `Ω_γ` to `ℂ × (ℂ \ (−∞, −½])` is `n54_f_Om3`. -/
lemma n58_T_Om_eq {Ω : ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (hΩ : ∀ i j : Fin 3, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ Ω p.2 p.1 i j)
      (univ ×ˢ {x : ℂ | x.im ≠ 0 ∨ -(1 / 2) < x.re}))
    (hΩe : ∀ x a : ℂ, 0 < x.im →
      Ω x a = (n33_S x a)⁻¹ * n33_S (x / (1 + 2 * x)) (a / (1 + 2 * x)))
    {x : ℂ} (hx : x ∈ n54_f_D) (a : ℂ) : Ω x a = n54_f_Om3 x a :=
  n54_f_eqOn (F := Ω) (G := n54_f_Om3) n58_T_isOpen_D n58_T_isPreconnected_D (Or.inl (by simp)) hΩ
    n54_f_Om3_holo (fun x a hx ↦ (hΩe x a hx).trans (n54_f_Om3_eq hx a)) hx a

lemma n58_T_tser_congr {Ω : ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (hΩ : ∀ i j : Fin 3, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ Ω p.2 p.1 i j)
      (univ ×ˢ {x : ℂ | x.im ≠ 0 ∨ -(1 / 2) < x.re}))
    (hΩe : ∀ x a : ℂ, 0 < x.im →
      Ω x a = (n33_S x a)⁻¹ * n33_S (x / (1 + 2 * x)) (a / (1 + 2 * x))) (a : ℂ)
    (i j : Fin 3) : n58_T_tser (fun x ↦ Ω x a i j) = n58_T_tser (fun x ↦ n54_f_Om3 x a i j) := by
  have he : (fun x ↦ Ω x a i j) =ᶠ[𝓝 0] fun x ↦ n54_f_Om3 x a i j := by
    filter_upwards [n58_T_isOpen_D.mem_nhds n58_T_zero_mem_D] with x hx
    rw [n58_T_Om_eq hΩ hΩe hx a]
  ext k
  simp only [n58_T_tser, PowerSeries.coeff_mk]
  rw [(he.iteratedDeriv k).eq_of_nhds]

/-! ### The first row of Theorem 21 (γ) -/

lemma n58_T_row {x : ℂ} (hx : 0 < x.im) (a : ℂ) (j : Fin 3) :
    n27_d_Jq (n54_f_xp x) (n54_f_ap x a) 0 j = n54_f_Om3 x a 0 j +
      n21_F (qOf x) (cexp (2 * π * I * a)) * n54_f_Om3 x a 1 j +
      n21_F (qOf x) (cexp (2 * π * I * a) * qOf x) * n54_f_Om3 x a 2 j := by
  rw [n54_f_gamma hx a, n54_f_Om3_eq hx a]
  simp [Matrix.mul_apply, Fin.sum_univ_three, n54_f_Lam, n27_d_Jq]

lemma n58_T_row1 {x : ℂ} (hx : 0 < x.im) (a : ℂ) :
    n21_F (qOf (x / (1 + 2 * x))) (cexp (2 * π * I * (a / (1 + 2 * x)))) = n54_f_Om3 x a 0 1 +
      n21_F (qOf x) (cexp (2 * π * I * a)) * n54_f_Om3 x a 1 1 +
      n21_F (qOf x) (cexp (2 * π * I * a) * qOf x) * n54_f_Om3 x a 2 1 := by
  rw [← n58_T_row hx a 1]
  simp [n27_d_Jq, n54_f_xp, n54_f_ap]

lemma n58_T_row2 {x : ℂ} (hx : 0 < x.im) (a : ℂ) :
    n21_F (qOf (x / (1 + 2 * x)))
        (cexp (2 * π * I * (a / (1 + 2 * x))) * qOf (x / (1 + 2 * x))) =
      n54_f_Om3 x a 0 2 + n21_F (qOf x) (cexp (2 * π * I * a)) * n54_f_Om3 x a 1 2 +
      n21_F (qOf x) (cexp (2 * π * I * a) * qOf x) * n54_f_Om3 x a 2 2 := by
  rw [← n58_T_row hx a 2]
  simp [n27_d_Jq, n54_f_xp, n54_f_ap]

/-! ### The moduli `x` and `x′` -/

lemma n58_T_hyi_id (x : ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ) (h : -ρ ≤ x.im) : -(4 * ρ) ≤ x.im := by
  linarith

lemma n58_T_one_add_norm {x : ℂ} (hx : x ∈ ball (0 : ℂ) (1 / 4)) : 1 / 2 < ‖1 + 2 * x‖ := by
  rw [mem_ball, dist_zero_right] at hx
  have h1 : ‖(1 : ℂ)‖ ≤ ‖1 + 2 * x‖ + ‖2 * x‖ := by
    calc ‖(1 : ℂ)‖ = ‖(1 + 2 * x) + -(2 * x)‖ := by ring_nf
      _ ≤ ‖1 + 2 * x‖ + ‖-(2 * x)‖ := norm_add_le _ _
      _ = ‖1 + 2 * x‖ + ‖2 * x‖ := by rw [norm_neg]
  rw [norm_mul, norm_one] at h1
  norm_num at h1
  linarith

lemma n58_T_one_add_ne {x : ℂ} (hx : x ∈ ball (0 : ℂ) (1 / 4)) : 1 + 2 * x ≠ 0 := by
  intro h
  have := n58_T_one_add_norm hx
  rw [h, norm_zero] at this
  linarith

lemma n58_T_hyi_xp {x : ℂ} (hx : x ∈ ball (0 : ℂ) (1 / 4)) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (h : -ρ ≤ x.im) : -(4 * ρ) ≤ (x / (1 + 2 * x)).im := by
  have e : (x / (1 + 2 * x)).im = x.im / normSq (1 + 2 * x) := n54_f_im_xp x
  have hN : 1 / 4 < normSq (1 + 2 * x) := by
    rw [Complex.normSq_eq_norm_sq]
    have := n58_T_one_add_norm hx
    nlinarith
  rw [e, le_div_iff₀ (by linarith)]
  nlinarith

lemma n58_T_xp_holo : DifferentiableOn ℂ (fun x : ℂ ↦ x / (1 + 2 * x)) (ball 0 (1 / 4)) :=
  fun x hx ↦ DifferentiableAt.differentiableWithinAt
    (by fun_prop (disch := exact n58_T_one_add_ne hx))

lemma n58_T_zp_holo (a : ℂ) :
    DifferentiableOn ℂ (fun x : ℂ ↦ cexp (2 * π * I * (a / (1 + 2 * x)))) (ball 0 (1 / 4)) :=
  fun x hx ↦ DifferentiableAt.differentiableWithinAt
    (by fun_prop (disch := exact n58_T_one_add_ne hx))

lemma n58_T_qOf_holo {y : ℂ → ℂ} {U : Set ℂ} (hy : DifferentiableOn ℂ y U) :
    DifferentiableOn ℂ (fun x ↦ qOf (y x)) U := by
  unfold qOf; fun_prop

/-! ### The core: comparison of boundary Taylor series for `|z| < ½` -/

lemma n58_T_neBot_H : (𝓝[{x : ℂ | 0 < x.im}] 0).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have hc : Continuous fun t : ℝ ↦ (t : ℂ) * I := by fun_prop
  have h : Tendsto (fun t : ℝ ↦ (t : ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simpa using ht

lemma n58_T_nhds_eq {ε : ℝ} (hε : 0 < ε) :
    𝓝[{x : ℂ | 0 < x.im} ∩ ball 0 ε] 0 = 𝓝[{x : ℂ | 0 < x.im}] 0 :=
  nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hε))

/-- The core of the proof, for one column: `L = Ω₁ⱼ + F(z; q)·Ω₂ⱼ + F(zq; q)·Ω₃ⱼ` above the axis
gives the identity of boundary Taylor series. -/
lemma n58_T_core {a : ℂ} (hz : ‖cexp (2 * π * I * a)‖ < 1 / 2) (j : Fin 3) {wL : ℂ → ℂ}
    (hwL : DifferentiableOn ℂ wL (ball 0 (1 / 4))) (hwL0 : wL 0 = cexp (2 * π * I * a))
    (hid : ∀ x : ℂ, 0 < x.im → n21_F (qOf (x / (1 + 2 * x))) (wL x) = n54_f_Om3 x a 0 j +
      n21_F (qOf x) (cexp (2 * π * I * a)) * n54_f_Om3 x a 1 j +
      n21_F (qOf x) (cexp (2 * π * I * a) * qOf x) * n54_f_Om3 x a 2 j) :
    (∀ k, Tendsto (iteratedDeriv k fun x ↦ n21_F (qOf (x / (1 + 2 * x))) (wL x))
      (𝓝[{x : ℂ | 0 < x.im}] 0)
      (𝓝 (∑' n, iteratedDeriv k (n58_T_tau wL (fun x ↦ x / (1 + 2 * x)) n) 0))) ∧
    (∀ k, Tendsto (iteratedDeriv k fun x ↦ n21_F (qOf x) (cexp (2 * π * I * a)))
      (𝓝[{x : ℂ | 0 < x.im}] 0)
      (𝓝 (∑' n, iteratedDeriv k (n58_T_tau (fun _ ↦ cexp (2 * π * I * a)) (fun x ↦ x) n) 0))) ∧
    (∀ k, Tendsto (iteratedDeriv k fun x ↦ n21_F (qOf x) (cexp (2 * π * I * a) * qOf x))
      (𝓝[{x : ℂ | 0 < x.im}] 0)
      (𝓝 (∑' n, iteratedDeriv k
        (n58_T_tau (fun x ↦ cexp (2 * π * I * a) * qOf x) (fun x ↦ x) n) 0))) ∧
    PowerSeries.mk (fun k ↦ (∑' n, iteratedDeriv k
        (n58_T_tau wL (fun x ↦ x / (1 + 2 * x)) n) 0) / k.factorial) =
      n58_T_tser (fun x ↦ n54_f_Om3 x a 0 j) +
      PowerSeries.mk (fun k ↦ (∑' n, iteratedDeriv k
        (n58_T_tau (fun _ ↦ cexp (2 * π * I * a)) (fun x ↦ x) n) 0) / k.factorial) *
        n58_T_tser (fun x ↦ n54_f_Om3 x a 1 j) +
      PowerSeries.mk (fun k ↦ (∑' n, iteratedDeriv k
        (n58_T_tau (fun x ↦ cexp (2 * π * I * a) * qOf x) (fun x ↦ x) n) 0) / k.factorial) *
        n58_T_tser (fun x ↦ n54_f_Om3 x a 2 j) := by
  set z := cexp (2 * π * I * a)
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨ε₁, hε₁, -, hd₁, ht₁⟩ := n58_T_F_boundary (w := wL) (y := fun x ↦ x / (1 + 2 * x)) h4
    hwL n58_T_xp_holo (by rw [hwL0]; exact hz) (fun x hx ρ hρ h ↦ n58_T_hyi_xp hx ρ hρ h)
  obtain ⟨ε₂, hε₂, -, hd₂, ht₂⟩ := n58_T_F_boundary (w := fun _ ↦ z) (y := fun x ↦ x) h4
    (differentiableOn_const _) differentiableOn_id hz (fun x _ ρ hρ h ↦ n58_T_hyi_id x ρ hρ h)
  obtain ⟨ε₃, hε₃, -, hd₃, ht₃⟩ := n58_T_F_boundary (w := fun x ↦ z * qOf x) (y := fun x ↦ x) h4
    ((differentiableOn_const _).mul (n58_T_qOf_holo differentiableOn_id)) differentiableOn_id
    (by simpa [qOf] using hz) (fun x _ ρ hρ h ↦ n58_T_hyi_id x ρ hρ h)
  set ε := min (min ε₁ ε₂) ε₃
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) hε₃
  set V : Set ℂ := {x : ℂ | 0 < x.im} ∩ ball 0 ε
  have hVi : ∀ {δ : ℝ}, ε ≤ δ → V ⊆ {x : ℂ | 0 < x.im} ∩ ball 0 δ := fun h ↦
    inter_subset_inter_right _ (ball_subset_ball h)
  have hV₁ := hVi (δ := ε₁) ((min_le_left _ _).trans (min_le_left _ _))
  have hV₂ := hVi (δ := ε₂) ((min_le_left _ _).trans (min_le_right _ _))
  have hV₃ := hVi (δ := ε₃) (min_le_right _ _)
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_im).inter isOpen_ball
  have hVD : V ⊆ n54_f_D := fun x hx ↦ Or.inl (ne_of_gt hx.1)
  have : (𝓝[V] (0 : ℂ)).NeBot := by
    rw [n58_T_nhds_eq hε]; exact n58_T_neBot_H
  refine ⟨fun k ↦ n58_T_nhds_eq hε₁ ▸ ht₁ k, fun k ↦ n58_T_nhds_eq hε₂ ▸ ht₂ k,
    fun k ↦ n58_T_nhds_eq hε₃ ▸ ht₃ k, ?_⟩
  exact powerSeries_eq_of_boundary_limits hV n58_T_isOpen_D hVD n58_T_zero_mem_D
    (fun x hx ↦ hid x hx.1) (hd₂.mono hV₂) (hd₃.mono hV₃) (n58_T_Om3_holo_x a 0 j)
    (n58_T_Om3_holo_x a 1 j) (n58_T_Om3_holo_x a 2 j)
    (fun k ↦ (ht₁ k).mono_left (nhdsWithin_mono _ hV₁))
    (fun k ↦ (ht₂ k).mono_left (nhdsWithin_mono _ hV₂))
    (fun k ↦ (ht₃ k).mono_left (nhdsWithin_mono _ hV₃))

/-! ### Order 0 -/

lemma n58_T_col1_holo (a : ℂ) : DifferentiableOn ℂ
    (fun x : ℂ ↦ cexp (2 * π * I * (a / (1 + 2 * x))) * qOf (x / (1 + 2 * x))) (ball 0 (1 / 4)) :=
  (n58_T_zp_holo a).mul (n58_T_qOf_holo n58_T_xp_holo)

lemma n58_T_order0_small {a : ℂ} (hz : ‖cexp (2 * π * I * a)‖ < 1 / 2) (j : Fin 3) {wL : ℂ → ℂ}
    (hwL : DifferentiableOn ℂ wL (ball 0 (1 / 4))) (hwL0 : wL 0 = cexp (2 * π * I * a))
    (hid : ∀ x : ℂ, 0 < x.im → n21_F (qOf (x / (1 + 2 * x))) (wL x) = n54_f_Om3 x a 0 j +
      n21_F (qOf x) (cexp (2 * π * I * a)) * n54_f_Om3 x a 1 j +
      n21_F (qOf x) (cexp (2 * π * I * a) * qOf x) * n54_f_Om3 x a 2 j) :
    (1 - 2 * cexp (2 * π * I * a)) * n54_f_Om3 0 a 0 j =
      1 - n54_f_Om3 0 a 1 j - n54_f_Om3 0 a 2 j := by
  obtain ⟨-, -, -, hP⟩ := n58_T_core hz j hwL hwL0 hid
  have h := congrArg (PowerSeries.coeff 0) hP
  rw [map_add, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul] at h
  simp only [PowerSeries.coeff_mk, n58_T_tser, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    Nat.factorial_zero, Nat.cast_one, div_one] at h
  rw [n58_T_tau_zero (by simp) (by rw [hwL0]; exact hz), n58_T_tau_zero rfl hz,
    n58_T_tau_zero rfl (by simpa [qOf] using hz), hwL0] at h
  simp only [iteratedDeriv_zero, qOf, mul_zero, Complex.exp_zero, mul_one] at h
  have hne : 1 - 2 * cexp (2 * π * I * a) ≠ 0 := by
    intro h0
    have : ‖2 * cexp (2 * π * I * a)‖ = 1 := by
      rw [show 2 * cexp (2 * π * I * a) = 1 by linear_combination -h0, norm_one]
    rw [norm_mul] at this
    norm_num at this
    linarith
  field_simp at h
  linear_combination -h

lemma n58_T_norm_lt_at_I : ‖cexp (2 * π * I * I)‖ < 1 / 2 := by
  rw [Complex.norm_exp]
  have e : (2 * π * I * I).re = -(2 * π) := by simp
  rw [e]
  have h1 : Real.exp (-(2 * π)) ≤ Real.exp (-1) :=
    Real.exp_le_exp.2 (by linarith [Real.pi_gt_three])
  have h2 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
  linarith

lemma n58_T_order0_ext {j : Fin 3}
    (hsmall : ∀ a : ℂ, ‖cexp (2 * π * I * a)‖ < 1 / 2 →
      (1 - 2 * cexp (2 * π * I * a)) * n54_f_Om3 0 a 0 j =
        1 - n54_f_Om3 0 a 1 j - n54_f_Om3 0 a 2 j) (a : ℂ) :
    (1 - 2 * cexp (2 * π * I * a)) * n54_f_Om3 0 a 0 j =
      1 - n54_f_Om3 0 a 1 j - n54_f_Om3 0 a 2 j := by
  set g : ℂ → ℂ := fun a ↦ (1 - 2 * cexp (2 * π * I * a)) * n54_f_Om3 0 a 0 j -
    (1 - n54_f_Om3 0 a 1 j - n54_f_Om3 0 a 2 j)
  have hd : ∀ i, DifferentiableOn ℂ (fun a ↦ n54_f_Om3 0 a i j) univ := fun i ↦
    (n54_f_Om3_holo i j).comp (f := fun a : ℂ ↦ (a, (0 : ℂ))) (by fun_prop)
      fun _ _ ↦ ⟨mem_univ _, n58_T_zero_mem_D⟩
  have he : DifferentiableOn ℂ (fun a : ℂ ↦ cexp (2 * π * I * a)) univ := by fun_prop
  have hg : AnalyticOnNhd ℂ g univ := by
    refine DifferentiableOn.analyticOnNhd ?_ isOpen_univ
    exact (((differentiableOn_const 1).sub ((differentiableOn_const 2).mul he)).mul (hd 0)).sub
      (((differentiableOn_const 1).sub (hd 1)).sub (hd 2))
  have hopen : IsOpen {b : ℂ | ‖cexp (2 * π * I * b)‖ < 1 / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have hev : g =ᶠ[𝓝 I] 0 := by
    filter_upwards [hopen.mem_nhds n58_T_norm_lt_at_I] with b hb
    simp only [g, Pi.zero_apply]
    rw [hsmall b hb]
    ring
  have := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ I)
    hev (mem_univ a)
  simp only [g, Pi.zero_apply] at this
  linear_combination this

lemma n58_T_order0_Om3 (a : ℂ) :
    (1 - 2 * cexp (2 * π * I * a)) * n54_f_Om3 0 a 0 1 =
      1 - n54_f_Om3 0 a 1 1 - n54_f_Om3 0 a 2 1 ∧
    (1 - 2 * cexp (2 * π * I * a)) * n54_f_Om3 0 a 0 2 =
      1 - n54_f_Om3 0 a 1 2 - n54_f_Om3 0 a 2 2 :=
  ⟨n58_T_order0_ext (fun b hb ↦ n58_T_order0_small hb 1 (n58_T_zp_holo b) (by simp)
      fun x hx ↦ n58_T_row1 hx b) a,
    n58_T_order0_ext (fun b hb ↦ n58_T_order0_small hb 2 (n58_T_col1_holo b) (by simp [qOf])
      fun x hx ↦ n58_T_row2 hx b) a⟩

lemma n58_T_F_tendsto {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    Tendsto (fun x ↦ n21_F (qOf x) z) (𝓝[{x : ℂ | 0 < x.im}] 0) (𝓝 (1 / (1 - 2 * z))) := by
  obtain ⟨ε, hε, -, -, ht⟩ := n58_T_F_boundary (w := fun _ ↦ z) (y := fun x ↦ x)
    (show (0 : ℝ) < 1 / 4 by norm_num) (differentiableOn_const _) differentiableOn_id hz
    (fun x _ ρ hρ h ↦ n58_T_hyi_id x ρ hρ h)
  have h := ht 0
  rw [n58_T_tau_zero rfl hz, iteratedDeriv_zero, n58_T_nhds_eq hε] at h
  rw [one_div]
  exact h

/-- **Proposition T** of v33 at order 0. For `|z| < ½`, `F(z; q) → 1/(1 − 2z)` as `x → 0` with
`Im x > 0` (`q = e^{2πix}`). Let `Ω` be the continuation of `Ω_γ(a, x) = 𝐒(a, x)⁻¹·𝐒(a′, x′)` to
`ℂ \ (−∞, −½]` (Theorems 22, 23). Then for every `a`, with `z = e^{2πia}`:
`(1 − 2z)·Ω₁₂(a, 0) = 1 − Ω₂₂(a, 0) − Ω₃₂(a, 0)` and
`(1 − 2z)·Ω₁₃(a, 0) = 1 − Ω₂₃(a, 0) − Ω₃₃(a, 0)`.

Scope: `Ω` is any function holomorphic (entrywise, jointly in `(a, x)`) on
`ℂ × (ℂ \ (−∞, −½])` that equals `𝐒(a, x)⁻¹·𝐒(a′, x′)` (`𝐒 = n33_S`) for `Im x > 0`; one exists
by `n54_f_theorem22`/`n54_f_theorem23` and it is unique. Indices are 0-based in Lean
(`Ω₁₂` is `Ω 0 a 0 1`). The identities are proved for every `a`, including `z = ½` (where they
say `Ω₂ⱼ(a, 0) + Ω₃ⱼ(a, 0) = 1`), which is more than the text's `z ≠ ½`. Proof: the limit
`x → 0` in the first row of Theorem 21 (γ) for `|z| < ½`, then the identity theorem in `a`.
[formalises: v33 Proposition T (order 0)] -/
theorem n58_propT_order0 :
    (∀ z : ℂ, ‖z‖ < 1 / 2 →
      Tendsto (fun x ↦ n21_F (qOf x) z) (𝓝[{x : ℂ | 0 < x.im}] 0) (𝓝 (1 / (1 - 2 * z)))) ∧
    ∀ Ω : ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ,
      (∀ i j : Fin 3, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ Ω p.2 p.1 i j)
        (univ ×ˢ {x : ℂ | x.im ≠ 0 ∨ -(1 / 2) < x.re})) →
      (∀ x a : ℂ, 0 < x.im →
        Ω x a = (n33_S x a)⁻¹ * n33_S (x / (1 + 2 * x)) (a / (1 + 2 * x))) →
      ∀ a : ℂ,
        (1 - 2 * cexp (2 * π * I * a)) * Ω 0 a 0 1 = 1 - Ω 0 a 1 1 - Ω 0 a 2 1 ∧
        (1 - 2 * cexp (2 * π * I * a)) * Ω 0 a 0 2 = 1 - Ω 0 a 1 2 - Ω 0 a 2 2 := by
  refine ⟨fun z hz ↦ n58_T_F_tendsto hz, fun Ω hΩ hΩe a ↦ ?_⟩
  rw [n58_T_Om_eq hΩ hΩe n58_T_zero_mem_D a]
  exact n58_T_order0_Om3 a

/-! ### All orders for `|z| < ½` -/

lemma n58_T_bc_of_tendsto {φ : ℂ → ℂ} {A : ℕ → ℂ}
    (h : ∀ k, Tendsto (iteratedDeriv k φ) (𝓝[{x : ℂ | 0 < x.im}] 0) (𝓝 (A k))) :
    n58_T_HasBT φ ∧ (∀ k, n58_T_bc φ k = A k / k.factorial) ∧
      n58_T_bser φ = PowerSeries.mk fun k ↦ A k / k.factorial := by
  have := n58_T_neBot_H
  have hk : ∀ k, n58_T_bc φ k = A k / k.factorial := fun k ↦ ((h k).div_const _).limUnder_eq
  refine ⟨fun k ↦ ?_, hk, ?_⟩
  · rw [hk k]; exact (h k).div_const _
  · ext k; simp [n58_T_bser, hk k]

/-- **Proposition T** of v33 for `|z| < ½`, all orders. Let `Ω` be the continuation of `Ω_γ` to
`ℂ \ (−∞, −½]`, `a` with `|z| < ½`, `z = e^{2πia}`. Then the functions `F(z; q)`, `F(zq; q)`,
`F(z′; q′)`, `F(z′q′; q′)` of `x` (`q = e^{2πix}`, `x′ = x/(1 + 2x)`, `z′ = e^{2πia/(1+2x)}`,
`q′ = e^{2πix′}`) have boundary Taylor series at `x = 0` from the upper half-plane (every
`φ⁽ᵏ⁾(x)/k!` has a limit as `x → 0`, `Im x > 0`); the coefficients of `𝓕(z; x)` are
`c_k(z) = Σ_n [xᵏ](zⁿ·q^{n(n+1)/2}(−q; q)_n)`; and, as formal power series in `x`,
`𝓕(z′; x′) = Ω₁₂ + 𝓕(z; x)·Ω₂₂ + 𝓕(zq; x)·Ω₃₂`, `𝓕(z′q′; x′) = Ω₁₃ + 𝓕(z; x)·Ω₂₃ + 𝓕(zq; x)·Ω₃₃`,
with `Ωᵢⱼ` the Taylor series of the entries of `Ω(a, ·)` at `0`.

Scope: `Ω` as in `n58_propT_order0`; indices 0-based. Only `|z| < ½` (`Im a > log 2/(2π)`),
where the series `c_k(z)` converge; the extension to all `z ≠ ½` (meromorphy of `c_k` in `z`,
rationality) is not formalised (order 0 for all `a` is `n58_propT_order0`). Each `𝓕` is the
series of boundary Taylor coefficients `n58_T_bc` (limits of complex derivatives from
`Im x > 0`) of the corresponding function; `𝓕(zq; x)`, `𝓕(z′; x′)`, `𝓕(z′q′; x′)` are those of
the composite functions `F(zq; q)`, `F(z′; q′)`, `F(z′q′; q′)` of `x`, not formal substitutions
into `𝓕`; `[xᵏ]` of the `n`-th term is its `k`-th derivative at `0` over `k!`.
[formalises: v33 Proposition T (all orders for |z| < ½)] -/
theorem n58_propT_series :
    ∀ Ω : ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ,
      (∀ i j : Fin 3, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ Ω p.2 p.1 i j)
        (univ ×ˢ {x : ℂ | x.im ≠ 0 ∨ -(1 / 2) < x.re})) →
      (∀ x a : ℂ, 0 < x.im →
        Ω x a = (n33_S x a)⁻¹ * n33_S (x / (1 + 2 * x)) (a / (1 + 2 * x))) →
      ∀ a : ℂ, ‖cexp (2 * π * I * a)‖ < 1 / 2 →
        n58_T_HasBT (fun x ↦ n21_F (qOf x) (cexp (2 * π * I * a))) ∧
        n58_T_HasBT (fun x ↦ n21_F (qOf x) (cexp (2 * π * I * a) * qOf x)) ∧
        n58_T_HasBT (fun x ↦ n21_F (qOf (x / (1 + 2 * x))) (cexp (2 * π * I * (a / (1 + 2 * x))))) ∧
        n58_T_HasBT (fun x ↦ n21_F (qOf (x / (1 + 2 * x)))
          (cexp (2 * π * I * (a / (1 + 2 * x))) * qOf (x / (1 + 2 * x)))) ∧
        (∀ k : ℕ, n58_T_bc (fun x ↦ n21_F (qOf x) (cexp (2 * π * I * a))) k =
          (∑' n : ℕ, iteratedDeriv k (fun x ↦ qOf x ^ (n * (n + 1) / 2) *
            cexp (2 * π * I * a) ^ n * (-qOf x; qOf x)_n) 0) / k.factorial) ∧
        n58_T_bser (fun x ↦ n21_F (qOf (x / (1 + 2 * x))) (cexp (2 * π * I * (a / (1 + 2 * x))))) =
          n58_T_tser (fun x ↦ Ω x a 0 1) +
          n58_T_bser (fun x ↦ n21_F (qOf x) (cexp (2 * π * I * a))) *
            n58_T_tser (fun x ↦ Ω x a 1 1) +
          n58_T_bser (fun x ↦ n21_F (qOf x) (cexp (2 * π * I * a) * qOf x)) *
            n58_T_tser (fun x ↦ Ω x a 2 1) ∧
        n58_T_bser (fun x ↦ n21_F (qOf (x / (1 + 2 * x)))
            (cexp (2 * π * I * (a / (1 + 2 * x))) * qOf (x / (1 + 2 * x)))) =
          n58_T_tser (fun x ↦ Ω x a 0 2) +
          n58_T_bser (fun x ↦ n21_F (qOf x) (cexp (2 * π * I * a))) *
            n58_T_tser (fun x ↦ Ω x a 1 2) +
          n58_T_bser (fun x ↦ n21_F (qOf x) (cexp (2 * π * I * a) * qOf x)) *
            n58_T_tser (fun x ↦ Ω x a 2 2) := by
  intro Ω hΩ hΩe a hz
  obtain ⟨hL1, h1, h2, hP1⟩ := n58_T_core hz 1 (n58_T_zp_holo a) (by simp)
    fun x hx ↦ n58_T_row1 hx a
  obtain ⟨hL2, -, -, hP2⟩ := n58_T_core hz 2 (n58_T_col1_holo a) (by simp [qOf])
    fun x hx ↦ n58_T_row2 hx a
  obtain ⟨b1, c1, e1⟩ := n58_T_bc_of_tendsto h1
  obtain ⟨b2, -, e2⟩ := n58_T_bc_of_tendsto h2
  obtain ⟨bL1, -, eL1⟩ := n58_T_bc_of_tendsto hL1
  obtain ⟨bL2, -, eL2⟩ := n58_T_bc_of_tendsto hL2
  simp only [n58_T_tser_congr hΩ hΩe a]
  exact ⟨b1, b2, bL1, bL2, c1, by rw [eL1, e1, e2, hP1], by rw [eL2, e1, e2, hP2]⟩

end MockTheta.N58
