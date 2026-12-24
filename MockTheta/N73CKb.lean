module

public import MockTheta.N73CK
public import MockTheta.N73CTheorem57
import Mathlib.Tactic

/-!
# v70 Corollary K (b)

Of the solutions `v = Φ̃ + E₁(Z)u + E₂(Z)Zũ` of the law of v36 (`E₁`, `E₂` entire), those that
have a partner `A` of the shape with `(A, D₀·v(σ + 1))` satisfying `(Ψ)` are exactly `Φ̃ + c·u`.
`n73c_E_unique`: `E₁(Z)u + E₂(Z)Zũ = k·u` on `ℍ` forces `E₁ = k`, `E₂ = 0`.
-/

@[expose] public section

open Complex Set Filter Metric QSeries.Modular MockTheta.N6 MockTheta.N60
open scoped Real Topology

noncomputable section

namespace MockTheta.N73

/-! ### Uniqueness of `E₁`, `E₂` -/

lemma n73c_weberZR_ne {r : ℂ} (hr : ‖r‖ < 1) (hr0 : r ≠ 0) : weberZR r ≠ 0 := by
  rw [weberZR]
  exact div_ne_zero hr0 (pow_ne_zero _ (QSeries.AppellLerch.qPochhammerInf_neg_sq_ne_zero hr))

lemma n73c_weberZR_zero : weberZR 0 = 0 := by simp [weberZR]

/-- An entire function that is constant on `weberZR` of a neighbourhood of `0` is constant. -/
lemma n73c_const_of_comp {E : ℂ → ℂ} (hE : Differentiable ℂ E) {k : ℂ}
    (h : ∀ᶠ r in 𝓝 (0 : ℂ), E (weberZR r) = k) : ∀ z, E z = k := by
  have hd : DifferentiableOn ℂ weberZR (ball 0 1) := fun r hr ↦
    (differentiableAt_weberZR (mem_ball_zero_iff.1 hr)).differentiableWithinAt
  have ha : AnalyticAt ℂ weberZR 0 := hd.analyticAt (ball_mem_nhds 0 one_pos)
  have hs : HasStrictDerivAt weberZR 1 0 := by
    have := ha.hasStrictDerivAt
    rwa [hasDerivAt_weberZR_zero.deriv] at this
  have hm := hs.map_nhds_eq one_ne_zero
  rw [n73c_weberZR_zero] at hm
  have h' : ∀ᶠ z in 𝓝 (0 : ℂ), E z = k := by
    rw [← hm]; exact h
  intro z
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (f := E) (g := fun _ ↦ k)
    (fun z _ ↦ hE.analyticAt z) (fun _ _ ↦ analyticAt_const) isPreconnected_univ
    (mem_univ 0) h' (mem_univ z)

/-- A function continuous at `0` that vanishes on a punctured neighbourhood vanishes near `0`. -/
lemma n73c_eventually_of_punctured {f : ℂ → ℂ} (hf : ContinuousAt f 0) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ r : ℂ, r ≠ 0 → ‖r‖ < δ → f r = 0) : ∀ᶠ r in 𝓝 (0 : ℂ), f r = 0 := by
  have h0 : f 0 = 0 := by
    have ht : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds 0 hδ), self_mem_nhdsWithin]
        with r hr hr0
      exact (h r hr0 (mem_ball_zero_iff.1 hr)).symm
    exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds) ht
  filter_upwards [ball_mem_nhds 0 hδ] with r hr
  by_cases hr0 : r = 0
  · rw [hr0, h0]
  · exact h r hr0 (mem_ball_zero_iff.1 hr)

lemma n73c_dR_ne : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ r : ℂ, ‖r‖ < δ →
    n73c_a1 r * n73c_b2 r - n73c_a2 r * n73c_b1 r ≠ 0 := by
  obtain ⟨-, -, ⟨ha1, ha2, hb1, hb2, a10, a20, b10, b20, -⟩, -⟩ := n73c_lemmaP29
  have hc : ContinuousAt (fun r ↦ n73c_a1 r * n73c_b2 r - n73c_a2 r * n73c_b1 r) 0 := by
    have hn : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds 0 one_pos
    exact (((ha1.continuousOn.continuousAt hn).mul (hb2.continuousOn.continuousAt hn)).sub
      ((ha2.continuousOn.continuousAt hn).mul (hb1.continuousOn.continuousAt hn)))
  have h0 : n73c_a1 0 * n73c_b2 0 - n73c_a2 0 * n73c_b1 0 ≠ 0 := by
    rw [a10, a20, b10, b20]; norm_num
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hc.eventually_ne h0)
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun r hr ↦ hball ?_⟩
  rw [dist_zero_right]; exact hr.trans_le (min_le_left _ _)

/-- `E₁(Z)u + E₂(Z)Zũ = k·u` on `ℍ` with `E₁`, `E₂` entire forces `E₁ = k`, `E₂ = 0`. -/
theorem n73c_E_unique {E₁ E₂ : ℂ → ℂ} (hE₁ : Differentiable ℂ E₁) (hE₂ : Differentiable ℂ E₂)
    {k : ℂ} (h : ∀ τ : ℂ, 0 < τ.im →
      E₁ (weberZ τ) • n73c_u τ + (E₂ (weberZ τ) * weberZ τ) • n73c_ut τ = k • n73c_u τ) :
    (∀ z, E₁ z = k) ∧ ∀ z, E₂ z = 0 := by
  obtain ⟨δ, hδ, hδ1, hdR⟩ := n73c_dR_ne
  have key : ∀ r : ℂ, r ≠ 0 → ‖r‖ < δ → E₁ (weberZR r) - k = 0 ∧ E₂ (weberZR r) = 0 := by
    intro r hr0 hr
    have hr1 : ‖r‖ < 1 := hr.trans_le hδ1
    obtain ⟨τ, hτ, hτr⟩ := n73c_Sh.exists_tau two_pos (mem_ball_zero_iff.2 hr1) hr0
    have hτr' : cexp (π * I * τ) = r := by
      rw [← hτr]; congr 1; push_cast; ring
    obtain ⟨e1, e2, e3, e4⟩ := n73c_v_expansions hτ
    have hZ : weberZ τ = weberZR r := by rw [n73c_weberZ_eq, hτr']
    have h0 := congrFun (h τ hτ) 0
    have h1 := congrFun (h τ hτ) 1
    simp only [n73c_u, n73c_ut, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
    rw [e1, e3, hτr', hZ] at h0
    rw [e2, e4, hτr', hZ] at h1
    set a := E₁ (weberZR r) - k
    set b := E₂ (weberZR r) * weberZR r
    have ex0 := Complex.exp_ne_zero (π * I * (-1 / 120 : ℝ) * τ)
    have ex1 := Complex.exp_ne_zero (π * I * (-49 / 120 : ℝ) * τ)
    have c0 : (a - b / 2) * n73c_a1 r + 60 * (a + b) * n73c_b1 r = 0 := by
      have : cexp (π * I * (-1 / 120 : ℝ) * τ) *
          ((a - b / 2) * n73c_a1 r + 60 * (a + b) * n73c_b1 r) = 0 := by
        simp only [a, b]; linear_combination h0
      exact (mul_eq_zero.1 this).resolve_left ex0
    have c1 : (a - b / 2) * n73c_a2 r + 60 * (a + b) * n73c_b2 r = 0 := by
      have : cexp (π * I * (-49 / 120 : ℝ) * τ) *
          ((a - b / 2) * n73c_a2 r + 60 * (a + b) * n73c_b2 r) = 0 := by
        simp only [a, b]; linear_combination h1
      exact (mul_eq_zero.1 this).resolve_left ex1
    have hd := hdR r hr
    have hx : (a - b / 2) * (n73c_a1 r * n73c_b2 r - n73c_a2 r * n73c_b1 r) = 0 := by
      linear_combination n73c_b2 r * c0 - n73c_b1 r * c1
    have hy : (60 * (a + b)) * (n73c_a1 r * n73c_b2 r - n73c_a2 r * n73c_b1 r) = 0 := by
      linear_combination n73c_a1 r * c1 - n73c_a2 r * c0
    have hx' := (mul_eq_zero.1 hx).resolve_right hd
    have hy' := (mul_eq_zero.1 hy).resolve_right hd
    have hb : b = 0 := by linear_combination (1 / 90) * hy' - (2 / 3) * hx'
    have ha : a = 0 := by linear_combination hx' + (1 / 2) * hb
    exact ⟨ha, (mul_eq_zero.1 hb).resolve_right (n73c_weberZR_ne hr1 hr0)⟩
  have hc : ∀ {E : ℂ → ℂ}, Differentiable ℂ E → ContinuousAt (fun r ↦ E (weberZR r)) 0 :=
    fun hE ↦ (hE.continuous.continuousAt).comp
      (differentiableAt_weberZR (by simp)).continuousAt
  refine ⟨n73c_const_of_comp hE₁ ?_, n73c_const_of_comp hE₂ ?_⟩
  · have := n73c_eventually_of_punctured ((hc hE₁).sub continuousAt_const) hδ
      fun r hr0 hr ↦ (key r hr0 hr).1
    filter_upwards [this] with r hr
    exact sub_eq_zero.1 hr
  · exact n73c_eventually_of_punctured (hc hE₂) hδ fun r hr0 hr ↦ (key r hr0 hr).2

/-! ### Corollary K (b) -/

lemma n73c_D0_add (x y : Fin 2 → ℂ) : n73c_D0 (x + y) = n73c_D0 x + n73c_D0 y := by
  ext i; fin_cases i <;> simp [n73c_D0] <;> ring

lemma n73c_D0_smul (c : ℂ) (x : Fin 2 → ℂ) : n73c_D0 (c • x) = c • n73c_D0 x := by
  ext i; fin_cases i <;> simp [n73c_D0] <;> ring

lemma n73c_D0_inj {x y : Fin 2 → ℂ} (h : n73c_D0 x = n73c_D0 y) : x = y := by
  ext i; fin_cases i
  · have := congrFun h 0
    simp only [n73c_D0, Matrix.cons_val_zero] at this
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) this
  · have := congrFun h 1
    simp only [n73c_D0, Matrix.cons_val_one, Matrix.cons_val_zero] at this
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) this

lemma n73c_PhiShape_add {v w : ℂ → Fin 2 → ℂ} (hv : n73c_PhiShape v) (hw : n73c_PhiShape w) :
    n73c_PhiShape (fun τ ↦ v τ + w τ) := by
  obtain ⟨c₁, c₂, h₁, h₂, e⟩ := hv
  obtain ⟨d₁, d₂, k₁, k₂, f⟩ := hw
  refine ⟨fun r ↦ c₁ r + d₁ r, fun r ↦ c₂ r + d₂ r, h₁.add k₁, h₂.add k₂, fun τ hτ ↦ ?_⟩
  obtain ⟨e0, e1⟩ := e τ hτ
  obtain ⟨f0, f1⟩ := f τ hτ
  simp only [Pi.add_apply, e0, e1, f0, f1]
  constructor <;> ring

lemma n73c_PhiShape_congr {v w : ℂ → Fin 2 → ℂ} (hv : n73c_PhiShape v)
    (h : ∀ τ : ℂ, 0 < τ.im → w τ = v τ) : n73c_PhiShape w := by
  obtain ⟨c₁, c₂, h₁, h₂, e⟩ := hv
  exact ⟨c₁, c₂, h₁, h₂, fun τ hτ ↦ by rw [h τ hτ]; exact e τ hτ⟩

lemma n73c_exp_shift (σ : ℂ) : cexp (π * I * (σ + 1)) = -cexp (2 * π * I * σ / (2 : ℕ)) := by
  rw [show π * I * (σ + 1) = 2 * π * I * σ / (2 : ℕ) + π * I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I]; ring

/-- `D₀·v(σ + 1)` has the shape of `B` when `v` has the shape of `Φ̃`. -/
lemma n73c_shape_D0_shift {v : ℂ → Fin 2 → ℂ} (hv : n73c_PhiShape v) :
    n60e_Shape (-1 / 240) 2 (fun σ ↦ n73c_D0 (v (σ + 1)) 0) ∧
      n60e_Shape (71 / 240) 2 (fun σ ↦ n73c_D0 (v (σ + 1)) 1) := by
  obtain ⟨c₁, c₂, h₁, h₂, e⟩ := hv
  have hn : ∀ {c : ℂ → ℂ}, DifferentiableOn ℂ c (ball 0 1) →
      DifferentiableOn ℂ (fun x ↦ c (-x)) (ball 0 1) := fun hc ↦
    hc.comp (differentiableOn_neg _) fun x hx ↦ by simpa using hx
  refine ⟨⟨fun x ↦ c₁ (-x), hn h₁, fun σ hσ ↦ ?_⟩, ⟨fun x ↦ -c₂ (-x), (hn h₂).neg, fun σ hσ ↦ ?_⟩⟩
  · have hσ1 : 0 < (σ + 1).im := by simpa using hσ
    simp only [n73c_D0, Matrix.cons_val_zero]
    rw [(e _ hσ1).1, n73c_exp_shift, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  · have hσ1 : 0 < (σ + 1).im := by simpa using hσ
    simp only [n73c_D0, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [(e _ hσ1).2, n73c_exp_shift, ← mul_assoc, ← Complex.exp_add,
      show 49 * ↑π * I / 120 + ↑π * I * ↑(71 / 120 : ℝ) * (σ + 1) =
        2 * ↑π * I * ↑(71 / 240 : ℝ) * σ + π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring

lemma n73c_LawPsi_congr {A B B' : ℂ → Fin 2 → ℂ} (h : n73c_LawPsi A B)
    (e : ∀ s : ℂ, 0 < s.im → B s = B' s) : n73c_LawPsi A B' := by
  intro τ hτ
  rw [← e _ (im_neg_inv_pos hτ)]; exact h τ hτ

/-- **Corollary K** (b) of v70 (given Theorem 57 of v69 and Theorem 16 of v24, both proved).
Let `v = Φ̃ + E₁(Z)u + E₂(Z)Zũ` with `E₁`, `E₂` entire. There is an `A` of the shape such that
`(A, D₀·v(σ + 1))` satisfies `(Ψ)` if and only if `E₁` is constant and `E₂ = 0`.

Scope: `v` is given on `Im τ > 0`; "of the shape" for `A` is `n60e_Shape (11/60) 1`,
`n60e_Shape (−1/60) 1` of its components (the shape of `B = D₀·v(σ + 1)` is automatic,
`n73c_shape_D0_shift`); `(Ψ)` is `n73c_LawPsi`; `Z = weberZ`. The independence of `u`, `ũ` is
used near the cusp (`r → 0`, from the leading coefficients of Lemma P29) rather than at every point
outside `Γ_θ·i`.
[formalises: v70 Corollary K (b)] -/
theorem n73c_corollaryK_b {E₁ E₂ : ℂ → ℂ} (hE₁ : Differentiable ℂ E₁)
    (hE₂ : Differentiable ℂ E₂) {v : ℂ → Fin 2 → ℂ}
    (hv : ∀ τ : ℂ, 0 < τ.im → v τ = n73a_Phi τ +
      (E₁ (weberZ τ) • n73c_u τ + (E₂ (weberZ τ) * weberZ τ) • n73c_ut τ)) :
    (∃ A : ℂ → Fin 2 → ℂ, n60e_Shape (11 / 60) 1 (fun τ ↦ A τ 0) ∧
      n60e_Shape (-1 / 60) 1 (fun τ ↦ A τ 1) ∧
      n73c_LawPsi A (fun σ ↦ n73c_D0 (v (σ + 1)))) ↔
    (∃ k : ℂ, ∀ z, E₁ z = k) ∧ ∀ z, E₂ z = 0 := by
  obtain ⟨-, -, t3, t4, -⟩ := n73c_theorem60
  constructor
  · rintro ⟨A, hA0, hA1, hL⟩
    have hvs : n73c_PhiShape v := n73c_PhiShape_congr
      (n73c_PhiShape_add n73c_Phi_shape (n73c_theorem57_mpr hE₁ hE₂).1) hv
    obtain ⟨hB0, hB1⟩ := n73c_shape_D0_shift hvs
    obtain ⟨c, -, hB⟩ := t4 A _ ⟨hA0, hA1, hB0, hB1⟩ hL
    have hE : ∀ τ : ℂ, 0 < τ.im → E₁ (weberZ τ) • n73c_u τ +
        (E₂ (weberZ τ) * weberZ τ) • n73c_ut τ = (c / 12) • n73c_u τ := by
      intro τ hτ
      have hs : 0 < (τ - 1).im := by simpa using hτ
      have h1 := hB (τ - 1) hs
      obtain ⟨k1, k2⟩ := n73c_corollaryK_a hs
      simp only [sub_add_cancel] at h1 k1 k2
      rw [k1, k2, smul_smul, ← n73c_D0_smul, ← n73c_D0_add] at h1
      have h2 := n73c_D0_inj h1
      rw [hv τ hτ] at h2
      rw [add_left_cancel h2]; congr 1; ring
    obtain ⟨h1, h2⟩ := n73c_E_unique hE₁ hE₂ hE
    exact ⟨⟨c / 12, h1⟩, h2⟩
  · rintro ⟨⟨k, hk⟩, h2⟩
    refine ⟨fun τ ↦ n73c_Apsi τ + (12 * k) • n73c_Ah τ, (t3 (12 * k)).1.1, (t3 (12 * k)).1.2.1,
      n73c_LawPsi_congr (t3 (12 * k)).2 fun s hs ↦ ?_⟩
    have hs1 : 0 < (s + 1).im := by simpa using hs
    obtain ⟨k1, k2⟩ := n73c_corollaryK_a hs
    rw [hv _ hs1, hk, h2, zero_mul, zero_smul, add_zero, n73c_D0_add, n73c_D0_smul, ← k2, k1,
      smul_smul]
    congr 2; ring

/-- **Corollary K** of v70, whole: (a) `diag(1, −1)·B_h(σ) = (1/12)·D₀·u(σ + 1)` and
`B^φ(σ) = D₀·Φ̃(σ + 1)`; (b) for `v = Φ̃ + E₁(Z)u + E₂(Z)Zũ` with `E₁`, `E₂` entire, a partner `A`
of the shape with `(A, D₀·v(σ + 1))` satisfying `(Ψ)` exists if and only if `E₁` is constant and
`E₂ = 0`.

Scope: as in `n73c_corollaryK_a` and `n73c_corollaryK_b`; the classical relations of the
hypothesis are proved, `θ₂⁴ + θ₃⁴ = ℰ̃` as `n73c_calEt_eq_weber`.
[formalises: v70 Corollary K] -/
theorem n73c_corollaryK :
    (∀ σ : ℂ, 0 < σ.im → n73c_dg n73c_Bh σ = (1 / 12 : ℂ) • n73c_D0 (n73c_u (σ + 1)) ∧
      n73c_Bphi σ = n73c_D0 (n73a_Phi (σ + 1))) ∧
    ∀ E₁ E₂ : ℂ → ℂ, Differentiable ℂ E₁ → Differentiable ℂ E₂ → ∀ v : ℂ → Fin 2 → ℂ,
      (∀ τ : ℂ, 0 < τ.im → v τ = n73a_Phi τ +
        (E₁ (weberZ τ) • n73c_u τ + (E₂ (weberZ τ) * weberZ τ) • n73c_ut τ)) →
      ((∃ A : ℂ → Fin 2 → ℂ, n60e_Shape (11 / 60) 1 (fun τ ↦ A τ 0) ∧
        n60e_Shape (-1 / 60) 1 (fun τ ↦ A τ 1) ∧
        n73c_LawPsi A (fun σ ↦ n73c_D0 (v (σ + 1)))) ↔
      (∃ k : ℂ, ∀ z, E₁ z = k) ∧ ∀ z, E₂ z = 0) :=
  ⟨fun _ hσ ↦ n73c_corollaryK_a hσ, fun _ _ hE₁ hE₂ _ hv ↦ n73c_corollaryK_b hE₁ hE₂ hv⟩

end MockTheta.N73
