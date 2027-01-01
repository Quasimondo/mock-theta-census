module

public import MockTheta.N73AThm33
public import MockTheta.N26P4
import Mathlib.Tactic

/-!
# Lemmas P5 (i), P6 and Theorem 34 of v52/v53: the other side of `(ψ₁, ψ₀)`

Notation of v52: `g^{AB}(z) = Σ_{n≥1} n·χ^{AB}(n)·e^{πin²z/120}` (`N26.n26_p4_gAB`),
`Θ^{AB}(τ) = Σ_{n≥1} χ^{AB}(n)·e^{−πin²τ/120} = (Θ_A, −Θ_B)ᵀ` for `Im τ < 0` (`n73a_ThetaAB`),
`J₀ = [0, −1; 1, 0]`, `κ = e^{−πi/4}/(2√120)`, `c₀(x) = e^{πi/4}/√(2x)` (`= eichlerC (2x)`),
`M(x) = (60t/π)^{1/2}·𝐋(10t)` (`N16.n16_M`, the kernel integrals by Theorem 17 of v24),
`Π(τ′) = ∫₀^{i∞} g^{AB}(z)(z + τ′)^{−1/2} dz` (`n73a_PiAB`).

* `n73a_h_hyp`: `h(w) = g^{AB}(2w)` satisfies the hypotheses of Proposition P7 with
  `ρ = −𝒮J₀` (Lemma P4);
* `n73a_PiAB_eq`: `Π(τ′) = √2·∫₀^{i∞} h(w)(w + τ′/2)^{−1/2} dw`; its continuation to the cut
  plane is `n73a_Pi` (the ray through `−τ′/2` below the axis);
* `n73a_lemmaP5_i`: **Lemma P5 (i)**; `n73a_lemmaP6`: **Lemma P6**; `n73a_thm34`:
  **Theorem 34** in vector form.
-/

@[expose] public section

open Complex Set MeasureTheory Matrix QSeries.Modular ComplexConjugate
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.N26 MockTheta.N60 MockTheta.N65 MockTheta.N16

/-- `h(w) = g^{AB}(2w)`. -/
def n73a_h (w : ℂ) : Fin 2 → ℂ := n26_p4_gAB (2 * w)

/-- `ρ = −𝒮J₀`. -/
def n73a_rho : Matrix (Fin 2) (Fin 2) ℂ := -(n26_p4_S * n26_p4_J0)

/-- `Π(τ′) = ∫₀^{i∞} g^{AB}(z)(z + τ′)^{−1/2} dz` (imaginary axis, principal root). -/
def n73a_PiAB (τ' : ℂ) : Fin 2 → ℂ := eichlerN n26_p4_gAB 1 τ' I

/-- `Θ^{AB}(τ) = Σ_{n≥1} χ^{AB}(n)·e^{−πin²τ/120}` (`Im τ < 0`). -/
def n73a_ThetaAB (τ : ℂ) : Fin 2 → ℂ := fun i ↦
  ∑' n : ℕ, n26_p4_chiAB n i * cexp (-(π * I * (n : ℂ) ^ 2 * τ / 120))

theorem n73a_h_zero (w : ℂ) : n73a_h w 0 = oddCharTheta 60 n26_p4_cA w := by
  rw [n73a_h, n26_p4_gAB_zero]; congr 1; ring

theorem n73a_h_one (w : ℂ) : n73a_h w 1 = -oddCharTheta 60 n26_p4_cB w := by
  rw [n73a_h, n26_p4_gAB_one]; congr 2; ring

theorem n73a_cA_norm (n : ℤ) : ‖n26_p4_cA n‖ ≤ 1 := by
  unfold n26_p4_cA n26_p4_chiA; split_ifs <;> simp

theorem n73a_cB_norm (n : ℤ) : ‖n26_p4_cB n‖ ≤ 1 := by
  unfold n26_p4_cB n26_p4_chiB; split_ifs <;> simp

theorem n73a_SJ_sq : (n26_p4_S * n26_p4_J0) * (n26_p4_S * n26_p4_J0) = 1 := by
  have key : ∀ v, (n26_p4_S * n26_p4_J0) *ᵥ ((n26_p4_S * n26_p4_J0) *ᵥ v) = v := by
    intro v
    have hs := n65b_sin_sq
    have hk : ((2 / √5 : ℝ) : ℂ) ^ 2 * (((Real.sin (π / 5) : ℝ) : ℂ) ^ 2 +
        ((Real.sin (2 * π / 5) : ℝ) : ℂ) ^ 2) = 1 := by
      have : (2 / √5) ^ 2 * (Real.sin (π / 5) ^ 2 + Real.sin (2 * π / 5) ^ 2) = 1 := by
        rw [hs, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      exact_mod_cast this
    rw [n26_p4_SJ_mulVec, n26_p4_SJ_mulVec]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linear_combination v 0 * hk
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val_zero]
      linear_combination v 1 * hk
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_single, Pi.single_apply] at this
  simpa [Matrix.one_apply, eq_comm] using this

theorem n73a_rho_sq : n73a_rho * n73a_rho = 1 := by
  rw [n73a_rho, Matrix.neg_mul, Matrix.mul_neg, neg_neg, n73a_SJ_sq]

theorem n73a_J0_SJ : n26_p4_J0 * (n26_p4_S * n26_p4_J0) = n26_p4_S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, n26_p4_S, n26_p4_J0]

/-- `h` satisfies the hypotheses of Proposition P7 with `ρ = −𝒮J₀`. -/
theorem n73a_h_hyp : EichlerHyp n73a_h n73a_rho where
  holo := by
    rw [differentiableOn_pi]
    intro i
    have hA := differentiableOn_theta (M := 60) (by norm_num)
      (a := fun n : ℕ ↦ n26_p4_cA n) (fun n ↦ n73a_cA_norm n)
    have hB := differentiableOn_theta (M := 60) (by norm_num)
      (a := fun n : ℕ ↦ n26_p4_cB n) (fun n ↦ n73a_cB_norm n)
    simp only [Nat.cast_ofNat] at hA hB
    fin_cases i
    · refine hA.congr fun w _ ↦ ?_
      simp only [Fin.zero_eta, n73a_h_zero, oddCharTheta, Nat.cast_ofNat]
    · refine hB.neg.congr fun w _ ↦ ?_
      simp only [Fin.mk_one, n73a_h_one, oddCharTheta, Nat.cast_ofNat, Pi.neg_apply]
  law := fun w hw ↦ by
    have hw2 : 0 < (2 * w).im := by simpa using hw
    have h := n26_p4_law hw2
    have hw0 : -I * w ≠ 0 := mul_ne_zero (by simp) (fun h0 ↦ by simp [h0] at hw)
    have hc : (-I * w) ^ ((3 : ℂ) / 2) * (-I * w) ^ (-(3 : ℂ) / 2) = 1 := by
      rw [neg_div, Complex.cpow_neg, mul_inv_cancel₀ (Complex.cpow_ne_zero_iff.2 (Or.inl hw0))]
    rw [show -I * (2 * w) / 2 = -I * w by ring, show -4 / (2 * w) = 2 * (-1 / w) by ring] at h
    have h2 : (n26_p4_S * n26_p4_J0) *ᵥ n26_p4_gAB (2 * w) =
        (-I * w) ^ (-(3 : ℂ) / 2) • n26_p4_gAB (2 * (-1 / w)) := by
      rw [h, Matrix.mulVec_smul, Matrix.mulVec_mulVec, n73a_SJ_sq, Matrix.one_mulVec]
    unfold n73a_h
    rw [n73a_rho, Matrix.neg_mulVec, smul_neg, neg_neg, h2, smul_smul, hc, one_smul]
  decay := by
    obtain ⟨CA, hCA, hA⟩ := oddCharTheta_norm_le (M := 60) (by norm_num) n73a_cA_norm one_pos
    obtain ⟨CB, hCB, hB⟩ := oddCharTheta_norm_le (M := 60) (by norm_num) n73a_cB_norm one_pos
    refine ⟨CA + CB, π / 60, by positivity, fun w hw ↦ ?_⟩
    have a := hA w hw
    have b := hB w hw
    rw [Nat.cast_ofNat, show -π * w.im / 60 = -(π / 60) * w.im by ring] at a b
    have hP : 0 ≤ Real.exp (-(π / 60) * w.im) := (Real.exp_pos _).le
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    fin_cases i
    · simp only [Fin.zero_eta, n73a_h_zero]; nlinarith
    · simp only [Fin.mk_one, n73a_h_one, norm_neg]; nlinarith

/-! ## `Π` through `h` -/

theorem n73a_two_cpow : (2 : ℂ) * (2 : ℂ) ^ (-(1 / 2 : ℂ)) = ((√2 : ℝ) : ℂ) := by
  rw [cpow_neg_half_eq, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, sqrt_ofReal two_pos]
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  field_simp
  exact_mod_cast (Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)).symm

/-- `Π(τ′) = √2·∫₀^{i∞} h(w)(w + τ′/2)^{−1/2} dw` (substitution `z = 2w`). -/
theorem n73a_PiAB_eq (τ' : ℂ) :
    n73a_PiAB τ' = ((√2 : ℝ) : ℂ) • eichlerN n73a_h 1 (τ' / 2) I := by
  unfold n73a_PiAB eichlerN
  rw [one_smul, one_smul]
  set G : ℝ → Fin 2 → ℂ := fun t ↦ (I * (I * t + τ') ^ (-(1 / 2 : ℂ))) • n26_p4_gAB (I * t)
    with hG
  have hsub := integral_comp_mul_left_Ioi G 0 (show (0 : ℝ) < 2 by norm_num)
  rw [mul_zero] at hsub
  have e : ∀ s : ℝ, G (2 * s) = (2 : ℂ) ^ (-(1 / 2 : ℂ)) •
      ((I * (I * s + τ' / 2) ^ (-(1 / 2 : ℂ))) • n73a_h (I * s)) := fun s ↦ by
    simp only [hG, n73a_h]
    rw [show I * ((2 * s : ℝ) : ℂ) + τ' = 2 * (I * s + τ' / 2) by push_cast; ring,
      show I * ((2 * s : ℝ) : ℂ) = 2 * (I * s) by push_cast; ring, smul_smul]
    congr 1
    rw [mul_cpow ?_ (-(1 / 2 : ℂ))]
    · ring
    · rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, arg_ofReal_of_nonneg (by norm_num), zero_add]
      exact ⟨neg_pi_lt_arg _, arg_le_pi _⟩
  simp_rw [e] at hsub
  rw [integral_smul] at hsub
  have h2 : (2 : ℝ)⁻¹ ≠ 0 := by norm_num
  have : ∫ t in Ioi (0 : ℝ), G t = (2 : ℝ) • ((2 : ℂ) ^ (-(1 / 2 : ℂ)) •
      ∫ s in Ioi (0 : ℝ), (I * (I * s + τ' / 2) ^ (-(1 / 2 : ℂ))) • n73a_h (I * s)) := by
    rw [hsub, smul_smul]; norm_num
  rw [this, ← Complex.coe_smul, smul_smul, Complex.ofReal_ofNat, n73a_two_cpow]

/-- The continuation of `Π` to the cut plane: `√2·P_h(τ′/2)` (the imaginary axis for
`Im τ′ ≥ 0`, the ray through `−τ′/2` below the axis). -/
def n73a_Pi (τ' : ℂ) : Fin 2 → ℂ := ((√2 : ℝ) : ℂ) • eichlerP n73a_h 1 (τ' / 2)

theorem n73a_Pi_up {τ' : ℂ} (hτ : 0 ≤ τ'.im) : n73a_Pi τ' = n73a_PiAB τ' := by
  have him : (τ' / 2).im = τ'.im / 2 := by simp
  rw [n73a_Pi, n73a_PiAB_eq, eichlerP_of_im_nonneg _ (by rw [him]; linarith)]

theorem n73a_Pi_diff : DifferentiableOn ℂ n73a_Pi slitPlane := by
  have h := differentiableOn_eichlerP n73a_h_hyp 1
  have hmap : MapsTo (fun x : ℂ ↦ x / 2) slitPlane slitPlane := by
    intro x hx
    rcases hx with hx | hx
    · left
      have : (x / 2).re = x.re / 2 := by simp
      rw [this]; positivity
    · right
      have : (x / 2).im = x.im / 2 := by simp
      rw [this]; exact div_ne_zero hx two_ne_zero
  have h2 := (h.comp (differentiableOn_id.div_const (2 : ℂ)) hmap).const_smul ((√2 : ℝ) : ℂ)
  exact h2.congr fun x _ ↦ rfl

/-! ## Constants -/

theorem n73a_sqrt60 : √60 * √120 = 60 * √2 := by
  rw [← Real.sqrt_mul (by norm_num), show (60 : ℝ) * 120 = 60 ^ 2 * 2 by norm_num,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- `(60t/π)^{1/2}·π e^{−πi/4}/(6√2·10t) = 2κ·c₀(x)` for `Im x > 0`. -/
theorem n73a_constM {x : ℂ} (hx : 0 < x.im) :
    (60 * n16_t x / π) ^ (1 / 2 : ℂ) *
      (π * cexp (-(π * I / 4)) / (6 * ((√2 : ℝ) : ℂ) * (10 * n16_t x))) =
      2 * n60a_kappa * eichlerC (2 * x) := by
  have hx2 : 0 < (2 * x).im := by simpa using hx
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, zero_im] at hx; exact lt_irrefl _ hx
  set X := -I * (2 * x) with hX
  have hX0 : X ≠ 0 := mul_ne_zero (by simp) (mul_ne_zero two_ne_zero hx0)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e1 : 60 * n16_t x / π = ((60 : ℝ) : ℂ) * X := by
    rw [n16_t, hX]; push_cast; field_simp
  have e2 : 10 * n16_t x = 10 * π * X := by rw [n16_t, hX]; ring
  have hr : (((60 : ℝ) : ℂ) * X) ^ (1 / 2 : ℂ) = ((√60 : ℝ) : ℂ) * X ^ (1 / 2 : ℂ) := by
    have harg : (((60 : ℝ) : ℂ)).arg + X.arg ∈ Ioc (-π) π := by
      rw [arg_ofReal_of_nonneg (by norm_num), zero_add]
      exact ⟨neg_pi_lt_arg _, arg_le_pi _⟩
    rw [mul_cpow harg, cpow_half_eq ((60 : ℝ) : ℂ), sqrt_ofReal (by norm_num)]
  have hq : X ^ (1 / 2 : ℂ) = X * X ^ (-(1 / 2 : ℂ)) := by
    have := cpow_add (1 : ℂ) (-(1 / 2 : ℂ)) hX0
    rw [cpow_one] at this
    rw [← this]; norm_num
  rw [e1, e2, hr, hq, ← n73a_negI_eichlerC hx2, ← hX, n60a_kappa]
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have h120 : ((√120 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num)).ne'
  have hs : ((√60 : ℝ) : ℂ) * ((√120 : ℝ) : ℂ) = 60 * ((√2 : ℝ) : ℂ) := by
    exact_mod_cast n73a_sqrt60
  field_simp
  linear_combination X ^ (-(1 / 2 : ℂ)) * hs

/-! ## Lemma P5 (i) and Lemma P6 -/

theorem n73a_eichlerN_one (h' : ℂ → Fin 2 → ℂ) (k u ω : ℂ) :
    eichlerN h' k u ω = k • eichlerN h' 1 u ω := by
  unfold eichlerN; rw [one_smul]

/-- **Lemma P5 (i)** of v52: for `Im x > 0`, `M(x) = 2κ·c₀(x)·𝒮·Π(−1/x)`.

Scope: `M = N16.n16_M` (the Mordell form `(60t/π)^{1/2}·𝐋(10t)` of the kernel integrals,
Theorem 17 of v24, proved in Lean), `c₀(x) = e^{πi/4}(2x)^{−1/2} = eichlerC (2x)`,
`Π = n73a_PiAB` (imaginary axis, principal root); the statement is the text's.

[formalises: v52 Lemma P5 (i)] -/
theorem n73a_lemmaP5_i {x : ℂ} (hx : 0 < x.im) :
    n16_M x = (2 * n60a_kappa * eichlerC (2 * x)) • (n26_p4_S *ᵥ n73a_PiAB (-1 / x)) := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, zero_im] at hx; exact lt_irrefl _ hx
  have hre : 0 < (10 * n16_t x).re := by
    rw [n16_t]; simp; nlinarith [Real.pi_pos]
  have L := n65b_L_formula hre
  rw [show 20 * π * I / (10 * n16_t x) = -1 / x by
    rw [n16_t]; field_simp; ring] at L
  rw [n73a_M_eq, n73a_L, L, n73a_eichlerN_one, Matrix.mulVec_smul, smul_smul,
    n73a_constM hx]
  rfl

/-- `c₀(x)·𝒮·Π(−1/x) = J₀·Π(4x)` above the axis. -/
theorem n73a_P6_i {x : ℂ} (hx : 0 < x.im) :
    eichlerC (2 * x) • (n26_p4_S *ᵥ n73a_PiAB (-1 / x)) = n26_p4_J0 *ᵥ n73a_PiAB (4 * x) := by
  have hx2 : 0 < (2 * x).im := by simpa using hx
  have hl := eichlerN_above_law n73a_h_hyp n73a_rho_sq 1 hx2
  rw [n73a_PiAB_eq, n73a_PiAB_eq, show -1 / x / 2 = -1 / (2 * x) by ring,
    show 4 * x / 2 = 2 * x by ring, hl, n73a_rho]
  simp only [Matrix.neg_mulVec, smul_neg, neg_neg, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, n73a_J0_SJ]
  exact smul_comm _ _ _

/-- **Lemma P6** of v53: (i) for `Im x > 0`, `c₀(x)·𝒮·Π(−1/x) = J₀·Π(4x)`; (ii)
`M(x) = 2κ·J₀·Π(4x)` for all `x ∈ ℂ ∖ (−∞, 0]`.

Scope: `c₀(x) = eichlerC (2x)`, `Π = n73a_PiAB` above the axis; on the cut plane `Π(4x)` is
the continued period integral `n73a_Pi (4x)` (`= Π(4x)` for `Im x ≥ 0`, the ray through `−4x`
below). The given input "holomorphy of `M` on the cut plane" (the kernel integrals of v35) is
the hypothesis that `M` is a holomorphic function on `slitPlane` equal to `N16.n16_M` (the
form of Theorem 17 of v24) above the axis.

[formalises: v53 Lemma P6] -/
theorem n73a_lemmaP6 :
    (∀ x : ℂ, 0 < x.im →
      eichlerC (2 * x) • (n26_p4_S *ᵥ n73a_PiAB (-1 / x)) = n26_p4_J0 *ᵥ n73a_PiAB (4 * x)) ∧
    ∀ M : ℂ → Fin 2 → ℂ, DifferentiableOn ℂ M slitPlane →
      (∀ x : ℂ, 0 < x.im → M x = n16_M x) →
      ∀ x ∈ slitPlane, M x = (2 * n60a_kappa) • (n26_p4_J0 *ᵥ n73a_Pi (4 * x)) := by
  refine ⟨fun x hx ↦ n73a_P6_i hx, fun M hM hMu ↦ ?_⟩
  set F : ℂ → Fin 2 → ℂ := fun x ↦ (2 * n60a_kappa) • (n26_p4_J0 *ᵥ n73a_Pi (4 * x)) with hF
  have hFd : DifferentiableOn ℂ F slitPlane := by
    have h4 : MapsTo (fun x : ℂ ↦ 4 * x) slitPlane slitPlane := by
      intro x hx
      rcases hx with hx | hx
      · left
        simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, Nat.ofNat_pos,
          mul_pos_iff_of_pos_left] at hx ⊢
        exact hx
      · right; simpa using hx
    exact (differentiableOn_mulVec (n73a_Pi_diff.comp
      (differentiableOn_id.const_mul 4) h4)).const_smul (c := 2 * n60a_kappa)
  have hd := (hM.sub hFd).analyticOnNhd isOpen_slitPlane
  have hI : I ∈ slitPlane := Or.inr (by simp)
  have h0 := hd.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_slitPlane hI
    (by
      filter_upwards [isOpen_upper.mem_nhds (show (0 : ℝ) < I.im by simp)] with v hv
      have hv' : 0 < v.im := hv
      simp only [Pi.sub_apply, Pi.zero_apply, hF]
      rw [hMu v hv', n73a_lemmaP5_i hv', n73a_Pi_up (by simpa using hv'.le), ← n73a_P6_i hv',
        smul_smul, sub_self])
  intro x hx
  have := h0 hx
  simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
  exact this

/-! ## Theorem 34 -/

theorem n73a_chiAB_norm (n : ℕ) (i : Fin 2) : ‖n26_p4_chiAB n i‖ ≤ 1 := by
  fin_cases i
  · simpa [n26_p4_chiAB, n26_p4_cA] using n73a_cA_norm n
  · simpa [n26_p4_chiAB, n26_p4_cB] using n73a_cB_norm n

theorem n73a_chiAB_zero (i : Fin 2) : n26_p4_chiAB ((0 : ℕ) : ℤ) i = 0 := by
  fin_cases i <;> simp [n26_p4_chiAB, n26_p4_chiA, n26_p4_chiB]

/-- The Eichler integral of `h` from `−u`: `∫_{−u}^{−u+i∞} h(w)(w + u)^{−1/2} dw
= e^{πi/4}·√60·Θ^{AB}(2u)` for `Im u < 0`. -/
theorem n73a_G_h {u : ℂ} (hu : u.im < 0) :
    eichlerQ n73a_h 1 (-u) u = (cexp (π * I / 4) * ((√60 : ℝ) : ℂ)) • n73a_ThetaAB (2 * u) := by
  have hint := integrableOn_vert n73a_h_hyp (a := -u) (u := u) (by simpa using hu) (by simp)
  ext i
  unfold eichlerQ
  rw [one_smul, eval_integral (fun j ↦ (Integrable.eval hint) j)]
  simp only [Pi.smul_apply, smul_eq_mul]
  have e : ∀ s : ℝ, n73a_h (-u + I * s) i = ∑' n : ℕ, (n : ℂ) * n26_p4_chiAB n i *
      cexp (π * I * (n : ℂ) ^ 2 * (-u + I * s) / ((60 : ℕ) : ℂ)) := fun s ↦ by
    simp only [n73a_h, n26_p4_gAB]
    refine tsum_congr fun n ↦ ?_
    congr 2; push_cast; ring
  simp_rw [e]
  rw [integral_theta_vert (M := 60) (by norm_num) (a := fun n : ℕ ↦ n26_p4_chiAB n i)
    (fun n ↦ n73a_chiAB_norm n i) (n73a_chiAB_zero i) hu, n73a_ThetaAB]
  congr 1
  refine tsum_congr fun n ↦ ?_
  congr 2; push_cast; ring

/-- **Theorem 34** of v52 (Observation F2 of v38), vector form: for `Im x < 0`,
`Ψ̂°(x) = −M(x) + 2c₀(x)·𝒮·½Θ^{AB}(−1/x) = −(Θ_B(4x), Θ_A(4x))ᵀ = −J₀·Θ^{AB}(4x)`.

Scope: `M` is any holomorphic function on the cut plane equal to `N16.n16_M` above the axis
(the kernel integrals, given as in `n73a_lemmaP6`); `Ψ̂ = 2·N15.n15_Psi`, so `Ψ̂°` is the
text's definition with the other side `½Θ^{AB}(−1/x)` of the `φ`-pair; `c₀(x) = eichlerC (2x)`.
Not formalised: the first form `2κ·c₀(x)·𝒮·Y(−1/x)` (the segment integral `Y`) and the
reading `ψ₀° = −½A(Q²)`, `ψ₁° = −½QB(Q²)` in the Rogers–Ramanujan functions.

[formalises: v52 Theorem 34 (vector form)] -/
theorem n73a_thm34 (M : ℂ → Fin 2 → ℂ) (hM : DifferentiableOn ℂ M slitPlane)
    (hMu : ∀ x : ℂ, 0 < x.im → M x = n16_M x) {x : ℂ} (hx : x.im < 0) :
    -M x + eichlerC (2 * x) • (n26_p4_S *ᵥ n73a_ThetaAB (-1 / x)) =
      -(n26_p4_J0 *ᵥ n73a_ThetaAB (4 * x)) := by
  have hx2 : (2 * x).im < 0 := by simp; linarith
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, zero_im] at hx; exact lt_irrefl _ hx
  have hMx := n73a_lemmaP6.2 M hM hMu x (mem_slitPlane_of_im_ne hx.ne)
  have hb := eichler_below n73a_h_hyp 1 hx2
  have hm : -(-1 / (2 * x)) = -(2 * (-1 / (2 * x)) / 2) := by ring
  rw [n73a_G_h hx2, show -(-1 / (2 * x)) = -(-1 / (2 * x)) from rfl,
    n73a_G_h (im_neg_one_div_neg hx2), show 2 * (-1 / (2 * x)) = -1 / x by field_simp,
    show 2 * (2 * x) = 4 * x by ring] at hb
  rw [hMx, n73a_Pi, show 4 * x / 2 = 2 * x by ring, eichlerP_of_im_neg _ hx2]
  have hN : eichlerN n73a_h 1 (2 * x) (-(2 * x)) =
      (cexp (π * I / 4) * ((√60 : ℝ) : ℂ)) • n73a_ThetaAB (4 * x) +
        eichlerC (2 * x) • ((n26_p4_S * n26_p4_J0) *ᵥ
          ((cexp (π * I / 4) * ((√60 : ℝ) : ℂ)) • n73a_ThetaAB (-1 / x))) := by
    rw [hb, n73a_rho, Matrix.neg_mulVec, smul_neg]; abel
  have hk : 2 * n60a_kappa * ((√2 : ℝ) : ℂ) * (cexp (π * I / 4) * ((√60 : ℝ) : ℂ)) = 1 := by
    have h120 : ((√120 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num)).ne'
    have hs : ((√2 : ℝ) : ℂ) * ((√60 : ℝ) : ℂ) = ((√120 : ℝ) : ℂ) := by
      rw [← ofReal_mul, ← Real.sqrt_mul (by norm_num)]; norm_num
    have he : cexp (-(π * I / 4)) * cexp (π * I / 4) = 1 := by rw [← Complex.exp_add]; simp
    unfold n60a_kappa
    field_simp
    linear_combination (((√2 : ℝ) : ℂ) * ((√60 : ℝ) : ℂ)) * he + hs
  rw [hN]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, n73a_J0_SJ]
  linear_combination (norm := module) hk • (-(n26_p4_J0 *ᵥ n73a_ThetaAB (4 * x) +
    eichlerC (2 * x) • (n26_p4_S *ᵥ n73a_ThetaAB (-1 / x))))

/-- **Observation F2** of v38 (= Theorem 34 of v52), vector form: for `Im x < 0`,
`Ψ̂°(x) = −(Θ_B(4x), Θ_A(4x))ᵀ = −J₀·Θ^{AB}(4x)`.

Scope: as in `n73a_thm34`; the reading `ψ₀° = −½A(Q²)`, `ψ₁° = −½QB(Q²)` and the numerical
details of v38 are not restated.

[formalises: v38 Observation F2 (vector form)] -/
theorem n73a_obsF2 (M : ℂ → Fin 2 → ℂ) (hM : DifferentiableOn ℂ M slitPlane)
    (hMu : ∀ x : ℂ, 0 < x.im → M x = n16_M x) {x : ℂ} (hx : x.im < 0) :
    -M x + eichlerC (2 * x) • (n26_p4_S *ᵥ n73a_ThetaAB (-1 / x)) =
      -(n26_p4_J0 *ᵥ n73a_ThetaAB (4 * x)) :=
  n73a_thm34 M hM hMu hx

end MockTheta.N73

end
