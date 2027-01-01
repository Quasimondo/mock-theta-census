module

public import MockTheta.N77AG3Amp
import Mathlib.Tactic

/-!
# v285 Theorem 328 (1), step 5: Laplace's method on the bottom side

`Ψ(x) = Φ_{−1}(x − iL) + π²/20` is holomorphic near `[−π/2, π/2]`, `Ψ(0) = Ψ′(0) = 0`,
`Ψ″(0) = −√5/(2φ) = PhiPP(y₀)`, `y₀ = w₀/(1 − w₀) = −1/φ` (Lemma P401 (2)), and
`Re(Ψ(v)/τ) ≤ −v²/(8|τ|)` on `|v| ≤ π/2` for `|σ| ≤ 1` (bottom bound of Lemma P401 (2)). With the
amplitude expansion of `N77AG3Amp`, `V190.laplace_bound_J` (Lemma P190 to order `J`) on
`[−π/2, π/2]` gives `∫ 𝒜e^{Ψ/τ} = (2πτ/β)^{1/2}Σ_{j<J} c_jτ^j + O(|τ|^{J+1/2})`.
-/

@[expose] public section

open Complex Set Filter Topology Finset MeasureTheory

noncomputable section

namespace MockTheta.N77

open scoped Real
open QSeries.Analytic MockTheta.V189 MockTheta.N66 MockTheta.N69 MockTheta.V190

/-- `β = −Φ″(−iL) = −PhiPP(y₀)`, `y₀ = w₀/(1 − w₀)`. -/
def n77_ag3_beta : ℂ := -PhiPP (n77_ag3_w0 / (1 - n77_ag3_w0))

lemma n77_ag3_y0 : n77_ag3_w0 / (1 - n77_ag3_w0) = -((Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
  have hφ := Real.goldenRatio_pos
  have e : n77_ag3_w0 / (1 - n77_ag3_w0) =
      ((-Real.goldenRatio / (1 + Real.goldenRatio) : ℝ) : ℂ) := by
    rw [n77_ag3_w0]; push_cast; ring
  rw [e, ← ofReal_neg]
  congr 1
  rw [neg_div, neg_inj, show 1 + Real.goldenRatio = Real.goldenRatio ^ 2 by
    linarith [Real.goldenRatio_sq], pow_two, div_mul_eq_div_div, div_self hφ.ne', one_div]

lemma n77_ag3_beta_eq : n77_ag3_beta = (√5 : ℂ) / (2 * Real.goldenRatio) := by
  have hφ := Real.goldenRatio_pos
  rw [n77_ag3_beta, n77_ag3_y0, PhiPP]
  have e : ((√5 : ℝ) : ℂ) / (2 * Real.goldenRatio) = ((√5 / (2 * Real.goldenRatio) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, show -(-1 - -((Real.goldenRatio⁻¹ : ℝ) : ℂ) / 2) =
    ((1 - Real.goldenRatio⁻¹ / 2 : ℝ) : ℂ) by push_cast; ring]
  congr 1
  have h5 : √5 = 2 * Real.goldenRatio - 1 := by rw [Real.goldenRatio]; ring
  rw [h5]; field_simp

lemma n77_ag3_zB_zero : n77_ag3_zB 0 = -(n77_ab2_L : ℂ) * I := by
  simp [n77_ag3_zB]

lemma n77_ag3_slit_zB {x : ℂ} (hx : 1 + cexp (I * n77_ag3_zB x) ∈ slitPlane) :
    HasDerivAt n77_ag3_Psi (n77_ab2_Phi1 (n77_ag3_zB x)) x := by
  have h := n77_ab2_hasDerivAt_Phic hx
  have hz : HasDerivAt n77_ag3_zB 1 x := (hasDerivAt_id x).add_const (((-n77_ab2_L : ℝ) : ℂ) * I)
  have := (h.comp x hz).add_const ((π : ℂ) ^ 2 / 20)
  rw [mul_one] at this
  exact this

lemma n77_ag3_isOpen : IsOpen {x : ℂ | 1 + cexp (I * n77_ag3_zB x) ∈ slitPlane} :=
  isOpen_slitPlane.preimage (by unfold n77_ag3_zB; fun_prop)

lemma n77_ag3_mem0 : (0 : ℂ) ∈ {x : ℂ | 1 + cexp (I * n77_ag3_zB x) ∈ slitPlane} := by
  show 1 + cexp (I * n77_ag3_zB 0) ∈ slitPlane
  rw [n77_ag3_zB_zero]; exact n77_ab2_saddle_slit

lemma n77_ag3_ev : ∀ᶠ x in 𝓝 (0 : ℂ), 1 + cexp (I * n77_ag3_zB x) ∈ slitPlane :=
  n77_ag3_isOpen.mem_nhds n77_ag3_mem0

lemma n77_ag3_analyticAt_Psi : AnalyticAt ℂ n77_ag3_Psi 0 :=
  analyticAt_iff_eventually_differentiableAt.2
    (n77_ag3_ev.mono fun _ hx ↦ (n77_ag3_slit_zB hx).differentiableAt)

lemma n77_ag3_Psi_zero : n77_ag3_Psi 0 = 0 := by
  rw [n77_ag3_Psi, n77_ag3_zB_zero, n77_ab2_P401b.1]; ring

lemma n77_ag3_deriv_Psi_zero : deriv n77_ag3_Psi 0 = 0 := by
  have h := (n77_ag3_slit_zB n77_ag3_mem0).deriv
  rw [h, n77_ag3_zB_zero]
  exact (n77_ab2_hasDerivAt_Phic n77_ab2_saddle_slit).unique n77_ab2_P401b.2.1

lemma n77_ag3_deriv2_Psi_zero : deriv (deriv n77_ag3_Psi) 0 = -n77_ag3_beta := by
  have he : deriv n77_ag3_Psi =ᶠ[𝓝 0] fun x ↦ n77_ab2_Phi1 (n77_ag3_zB x) :=
    n77_ag3_ev.mono fun x hx ↦ (n77_ag3_slit_zB hx).deriv
  rw [he.deriv_eq]
  have h := n77_ab2_P401b.2.2.1
  have hz : HasDerivAt n77_ag3_zB 1 0 :=
    (hasDerivAt_id (0 : ℂ)).add_const (((-n77_ab2_L : ℝ) : ℂ) * I)
  rw [← n77_ag3_zB_zero] at h
  rw [show (fun x ↦ n77_ab2_Phi1 (n77_ag3_zB x)) = n77_ab2_Phi1 ∘ n77_ag3_zB from rfl,
    (h.comp 0 hz).deriv, n77_ag3_beta_eq]
  push_cast; ring

lemma n77_ag3_cont_Psi :
    ContinuousOn (fun v : ℝ ↦ n77_ag3_Psi v) (Icc (-(π / 2)) (π / 2)) := fun v hv ↦ by
  have hx : 1 + cexp (I * n77_ag3_zB v) ∈ slitPlane :=
    n77_ag3_slit (n77_ag3_zB_D (abs_le.2 hv))
  exact ((n77_ag3_slit_zB hx).continuousAt.comp
    Complex.continuous_ofReal.continuousAt).continuousWithinAt

/-- `Re(Ψ(v)/τ) ≤ −v²/(8|τ|)` on `|v| ≤ π/2`, `τ = t(1 + iσ)`, `|σ| ≤ 1`. -/
lemma n77_ag3_re_Psi {t σ : ℝ} (ht : 0 < t) (hσ : |σ| ≤ 1) {v : ℝ} (hv : |v| ≤ π / 2) :
    (n77_ag3_Psi v / ((t : ℂ) * (1 + σ * I))).re ≤
      -(1 / 8) * v ^ 2 / ‖(t : ℂ) * (1 + σ * I)‖ := by
  have hb := n77_ab2_bottom hv hσ
  have e : n77_ag3_zB v = (v : ℂ) - n77_ab2_L * I := by simp [n77_ag3_zB]; ring
  rw [re_div_sector _ ht, n77_ag3_Psi, e]
  set m := ‖(t : ℂ) * (1 + σ * I)‖
  have hm2 : m ^ 2 = t ^ 2 * (1 + σ ^ 2) := by
    simp only [m]; rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; ring
  have hm0 : 0 < m := norm_pos_iff.2 (by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith)
  have hσ2 : σ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg σ]
  have hd : (0 : ℝ) < 1 + σ ^ 2 := by positivity
  have hkey : 5 * (t * (1 + σ ^ 2)) ≤ 8 * m := by
    have h1 : (5 * (t * (1 + σ ^ 2))) ^ 2 ≤ (8 * m) ^ 2 := by
      have e8 : (8 * m) ^ 2 = 64 * m ^ 2 := by ring
      rw [e8, hm2]; nlinarith [sq_nonneg t, mul_pos (pow_pos ht 2) hd]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
  have hre : (n77_ab2_Phic ((v : ℂ) - n77_ab2_L * I) + π ^ 2 / 20).re +
      σ * (n77_ab2_Phic ((v : ℂ) - n77_ab2_L * I) + π ^ 2 / 20).im ≤ -(v ^ 2 / 5) := by
    have h20 : ((π : ℂ) ^ 2 / 20) = ((π ^ 2 / 20 : ℝ) : ℂ) := by push_cast; ring
    rw [add_re, add_im, h20, ofReal_re, ofReal_im]
    linarith
  rw [div_le_div_iff₀ (by positivity) hm0]
  nlinarith [sq_nonneg v]

/-! ### Laplace's method -/

/-- The sector of `τ = t(1 + iσ)`, `0 < t ≤ 1/20`, `|σ| ≤ 1`. -/
def n77_ag3_T : Set ℂ := {τ | 0 < τ.re ∧ |τ.im| ≤ τ.re ∧ τ.re ≤ 1 / 20}

lemma n77_ag3_T_repr {τ : ℂ} (h : τ ∈ n77_ag3_T) :
    τ = ((τ.re : ℝ) : ℂ) * (1 + ((τ.im / τ.re : ℝ) : ℂ) * I) ∧ |τ.im / τ.re| ≤ 1 := by
  have h0 := h.1
  refine ⟨?_, ?_⟩
  · apply Complex.ext
    · simp
    · simp; field_simp
  · rw [abs_div, abs_of_pos h0, div_le_one h0]; exact h.2.1

lemma n77_ag3_T_mem {t σ : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 20) (hσ : |σ| ≤ 1) :
    (t : ℂ) * (1 + σ * I) ∈ n77_ag3_T := by
  refine ⟨by simp [ht], ?_, by simpa using ht2⟩
  simp only [mul_im, ofReal_re, add_im, one_im, mul_im, ofReal_im, I_im, I_re, mul_re, add_re,
    one_re]
  simp only [zero_mul, mul_one, sub_zero, zero_add, mul_zero, add_zero]
  rw [abs_mul, abs_of_pos ht]; nlinarith [abs_nonneg σ]

lemma n77_ag3_T_norm {τ : ℂ} (h : τ ∈ n77_ag3_T) : ‖τ‖ ≤ 1 := by
  have := Complex.norm_le_abs_re_add_abs_im τ
  rw [abs_of_pos h.1] at this; linarith [h.2.1, h.2.2]

/-- **Laplace's method** on the bottom side, to order `J`. -/
theorem n77_ag3_lap (J : ℕ) : ∃ C : ℝ, ∀ τ ∈ n77_ag3_T,
    ‖(∫ v in (-(π / 2))..(π / 2), n77_ag3_A v τ * cexp (n77_ag3_Psi v / τ)) -
      (2 * π * τ / n77_ag3_beta) ^ (1 / 2 : ℂ) *
        ∑ j ∈ Finset.range J, lapCoef n77_ag3_Psi n77_ag3_beta n77_ag3_aB j * τ ^ j‖ ≤
      C * (‖τ‖ ^ J * √‖τ‖) := by
  have hne : ∀ τ ∈ n77_ag3_T, τ ≠ 0 := fun τ h h0 ↦ by
    have := h.1; rw [h0, Complex.zero_re] at this; exact lt_irrefl _ this
  obtain ⟨C1, hC1⟩ := laplace_bound_J (Ψ := n77_ag3_Psi) (𝔞 := n77_ag3_aB) (A := n77_ag3_A)
    (β := n77_ag3_beta) (δ := π / 2) (κ := 1 / 8) (T := n77_ag3_T) (by positivity)
    (by norm_num) n77_ag3_cont_Psi n77_ag3_cont_aB n77_ag3_analyticAt_Psi
    n77_ag3_analyticAt_aB n77_ag3_Psi_zero n77_ag3_deriv_Psi_zero n77_ag3_deriv2_Psi_zero hne
    (fun τ h v hv ↦ by
      obtain ⟨e, hσ⟩ := n77_ag3_T_repr h
      rw [e]; exact n77_ag3_re_Psi h.1 hσ hv)
    (fun τ h ↦ by
      obtain ⟨e, hσ⟩ := n77_ag3_T_repr h
      intro v hv
      have hD := n77_ag3_zB_D (abs_le.2 hv)
      have hP : n77_ag3_P τ (n77_ag3_zB v) ≠ 0 := by
        rw [e]; exact n77_ag3_P_ne hD h.1 hσ
      have hτ : 0 < τ.re := h.1
      have hF := (n77_ag3_F_diffAt hτ hP).continuousAt.comp
        (x := (v : ℂ)) (by unfold n77_ag3_zB; fun_prop)
      have hΨ := n77_ag3_cont_Psi v hv
      unfold n77_ag3_A
      refine ContinuousWithinAt.mul ?_ ?_
      · exact continuousWithinAt_const.mul
          (hF.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
      · exact ((hΨ.div_const τ).neg).cexp)
    (fun K ↦ by
      obtain ⟨CK, hCK⟩ := n77_ag3_amp_bound K
      refine ⟨CK, fun τ h v hv ↦ ?_⟩
      obtain ⟨e, hσ⟩ := n77_ag3_T_repr h
      have hτ1 := n77_ag3_T_norm h
      rw [e] at hτ1 ⊢
      exact hCK _ _ h.1 hσ hτ1 v hv) J
  exact ⟨C1, fun τ h ↦ (hC1 τ h (n77_ag3_T_norm h)).2⟩

end MockTheta.N77
