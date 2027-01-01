module

public import MockTheta.N77Q15T317h
public import MockTheta.N77Q15C12
import Mathlib.Tactic

/-!
# v280 Corollary 148 for `ψ₁*`

* `n77_q15_GJ`, `n77_q15_GJI`: `iPe^{−πia}J(a/b)` and `iPe^{−πia}(J − I)(a/b)` with the cut-plane
  state integrals (v30 Proposition E), holomorphic on the cut plane;
* `n77_q15_Fp_eq`: on the sector of a Theorem 307-type patch, the patch function is this
  cut-plane function (identity theorem, the uniqueness clause of `n77_q10_T307F`);
* `n77_q15_cor148_one`, `n77_q15_cor148_two`: the three-sector formula on `(−90°, −19°]` and the
  central-sector formula on `[−16°, −10.5°]` for `ψ₁*`, from Theorem 316 (1) and the `ψ₁*` formula
  of the v12 Corollary (`n77_q15_cor12_psi1`).
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic QSeries.Borel
  QSeries.Modular
open scoped Real Nat QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N21 MockTheta.N24 MockTheta.N29 MockTheta.N33 MockTheta.N62

/-- `iPe^{−πia}J(a/b)` on the cut plane. -/
def n77_q15_GJ (a : ℝ) (x : ℂ) : ℂ :=
  I * n33_P x * cexp (-(π * I * a)) * n33_FJ x ((a : ℂ) / z9_b x)

/-- `iPe^{−πia}(J − I)(a/b)` on the cut plane. -/
def n77_q15_GJI (a : ℝ) (x : ℂ) : ℂ :=
  I * n33_P x * cexp (-(π * I * a)) * (n33_FJ x ((a : ℂ) / z9_b x) - n33_FI x ((a : ℂ) / z9_b x))

lemma n77_q15_FIJ_diff (a : ℝ) {x : ℂ} (hx : x ∈ slitPlane) :
    DifferentiableAt ℂ (fun s : ℂ ↦ n33_FI s ((a : ℂ) / z9_b s)) x ∧
    DifferentiableAt ℂ (fun s : ℂ ↦ n33_FJ s ((a : ℂ) / z9_b s)) x := by
  have hb : DifferentiableAt ℂ z9_b x := n33_differentiableAt_b hx
  have hb0 : z9_b x ≠ 0 := MockTheta.Z7.z7_sqrt_ne (slitPlane_ne_zero hx)
  have hu : DifferentiableAt ℂ (fun s : ℂ ↦ ((a : ℂ) / z9_b s)) x :=
    (differentiableAt_const _).div hb hb0
  have hm : (x, (a : ℂ) / z9_b x) ∈ slitPlane ×ˢ (univ : Set ℂ) := ⟨hx, mem_univ _⟩
  have hU : slitPlane ×ˢ (univ : Set ℂ) ∈ 𝓝 (x, (a : ℂ) / z9_b x) :=
    (isOpen_slitPlane.prod isOpen_univ).mem_nhds hm
  have hI := (n33_holo.1.differentiableAt hU).comp x (differentiableAt_id.prodMk hu)
  have hJ := (n33_holo.2.differentiableAt hU).comp x (differentiableAt_id.prodMk hu)
  exact ⟨hI, hJ⟩

lemma n77_q15_GJ_diff (a : ℝ) : DifferentiableOn ℂ (n77_q15_GJ a) slitPlane := by
  intro x hx
  have hP := n33_differentiableAt_P hx
  have hJ := (n77_q15_FIJ_diff a hx).2
  exact ((((hP.const_mul I).mul_const _).mul hJ)).differentiableWithinAt

lemma n77_q15_GJI_diff (a : ℝ) : DifferentiableOn ℂ (n77_q15_GJI a) slitPlane := by
  intro x hx
  have hP := n33_differentiableAt_P hx
  obtain ⟨hI, hJ⟩ := n77_q15_FIJ_diff a hx
  exact ((((hP.const_mul I).mul_const _).mul (hJ.sub hI))).differentiableWithinAt

lemma n77_q15_real_eq {x : ℝ} (hx : 0 < x) (u : ℂ) :
    n29_FI (π / 18) x u = n33_FI x u ∧ n29_FJ (π / 18) x u = n33_FJ x u := by
  have hs : (x : ℂ) ∈ slitPlane := by rw [mem_slitPlane_iff]; left; simpa using hx
  have harg := n33_arg_b_real (x := (x : ℂ)) (by simpa using hx) (by simp)
  exact n33_eq hs (by positivity) (by rw [harg, abs_zero]; linarith [Real.pi_pos]) u

lemma n77_q15_GJ_real (a : ℝ) {x : ℝ} (hx : 0 < x) : n77_q15_GJ a x = n77_m9_tgtJ a x := by
  rw [n77_q15_GJ, n77_m9_tgtJ, (n77_q15_real_eq hx _).2]

lemma n77_q15_GJI_real (a : ℝ) {x : ℝ} (hx : 0 < x) : n77_q15_GJI a x = n77_m9_tgtJI a x := by
  rw [n77_q15_GJI, n77_m9_tgtJI, (n77_q15_real_eq hx _).1, (n77_q15_real_eq hx _).2]

/-- On the closed direction range of a patch: the Borel sum along `arg t` equals the
cut-plane function `G` at `x = it/2π` for `0 < |t| < R`. -/
theorem n77_q15_bs_G {P : List (ℤ × ℤ × ℤ)} {S : Set ℝ} {c : ℝ → ℝ} {tgt : ℝ → ℝ → ℂ}
    {e1 e2 : ℤ} (he1 : -360 ≤ e1) (he2 : e2 ≤ 360) (h7 : n77_q10_T307F P S c tgt e1 e2)
    {θm θp : ℝ} (h8 : n77_q10_T308F P S c tgt θm θp) {a : ℝ} (ha : a ∈ S) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G slitPlane) (hGr : ∀ x : ℝ, 0 < x → G x = tgt a x) :
    ∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧ ∃ B : ℂ → ℂ,
      DifferentiableOn ℂ B {ξ : ℂ | ∃ θ ∈ Icc θm θp, cexp (-(θ * I)) * ξ ∈ borelStrip ρ} ∧
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
        (k ! : ℂ)) (B ξ)) ∧
      ∀ t : ℂ, t ≠ 0 → ‖t‖ < R → arg t ∈ Icc θm θp → n77_q10_hd e1 ≤ arg t →
        arg t + π ≤ n77_q10_hd e2 → G (I * t / (2 * π)) = borelSum (arg t) B t := by
  have hpi := Real.pi_pos
  obtain ⟨x1, A7, B7, t7, hx1, -, -, -, -, hF7⟩ := h7
  obtain ⟨A8, σ, R1, -, hσ, hR1, hF8⟩ := h8
  obtain ⟨-, -, hU, -⟩ := hF7 a ha
  obtain ⟨B, hBd, hBs, -, hBe, -⟩ := hF8 a ha
  set R := min (min R1 (2 * π * x1)) R1 with hR
  have hR0 : 0 < R := lt_min (lt_min hR1 (by positivity)) hR1
  refine ⟨R, σ⁻¹, hR0, inv_pos.2 hσ, B, hBd, hBs, ?_⟩
  intro t ht0 htR hθ h1 h2
  have hn : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have hrot : cexp (-(arg t * I)) * t = (‖t‖ : ℂ) := by
    have e := norm_mul_exp_arg_mul_I t
    conv_lhs => arg 2; rw [← e]
    rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hdisc : ∀ R' : ℝ, 0 < R' → ‖t‖ < R' → cexp (-(arg t * I)) * t ∈ borelDisc R' := by
    intro R' hR' hlt
    rw [hrot, mem_borelDisc_iff, ← ofReal_inv, ofReal_re]
    rw [one_div]; exact inv_strictAnti₀ hn hlt
  have hR1' : ‖t‖ < R1 := htR.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hRx : min R1 (2 * π * x1) ≤ 2 * π * x1 := min_le_right _ _
  have hsec := n77_q10_disc_sec he1 he2 (lt_min hR1 (by positivity)) hRx h1 h2
    (hdisc _ (lt_min hR1 (by positivity)) (htR.trans_le (min_le_left _ _)))
  have e1 := hBe (arg t) hθ t (hdisc R1 hR1 hR1')
  have e2 := hU G (hG.mono fun x hx ↦ hx.1) (fun x hx _ ↦ hGr x hx) hsec
  rw [← e1, e2]

/-- `iPe^{−πi/2}J(1/(2b)) = PJ(1/(2b))` on the cut plane. -/
lemma n77_q15_GJ_half (x : ℂ) :
    n77_q15_GJ (1 / 2) x = n33_P x * n33_FJ x (1 / (2 * z9_b x)) := by
  have e : cexp (-(π * I * ((1 / 2 : ℝ) : ℂ))) = -I := by
    rw [show -(π * I * ((1 / 2 : ℝ) : ℂ)) = -(π / 2 * I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, inv_I]
  have e2 : ((1 / 2 : ℝ) : ℂ) / z9_b x = 1 / (2 * z9_b x) := by push_cast; ring
  rw [n77_q15_GJ, e, e2]
  linear_combination (-n33_P x * n33_FJ x (1 / (2 * z9_b x))) * I_mul_I

lemma n77_q15_GJI_half (x : ℂ) :
    n77_q15_GJI (1 / 2) x =
      n33_P x * (n33_FJ x (1 / (2 * z9_b x)) - n33_FI x (1 / (2 * z9_b x))) := by
  have e : cexp (-(π * I * ((1 / 2 : ℝ) : ℂ))) = -I := by
    rw [show -(π * I * ((1 / 2 : ℝ) : ℂ)) = -(π / 2 * I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, inv_I]
  have e2 : ((1 / 2 : ℝ) : ℂ) / z9_b x = 1 / (2 * z9_b x) := by push_cast; ring
  rw [n77_q15_GJI, e, e2]
  linear_combination (-n33_P x * (n33_FJ x (1 / (2 * z9_b x)) - n33_FI x (1 / (2 * z9_b x)))) *
    I_mul_I

/-- The `ψ₁*` formula of the v12 Corollary with the cut-plane `J` (`Im x > 0`). -/
lemma n77_q15_psi1_cut {x : ℂ} (hx : 0 < x.im) :
    n21_F (qOf x) (-1) = n33_P x * n33_FJ x (1 / (2 * z9_b x)) +
      n24_kappa x / 2 * (n24_B2 x * (n21_p x * n21_W (n21_p x) (n21_p x ^ 2)) -
        n24_B4 x * n21_W (n21_p x) 1) := by
  have hs : x ∈ slitPlane := by rw [mem_slitPlane_iff]; right; exact hx.ne'
  obtain ⟨h0, h1⟩ := n33_d0_adm hs
  have h1' : n33_d0 x < π / 2 - arg (z9_b x) := lt_of_lt_of_le h1 (by
    have := le_abs_self (arg (z9_b x)); linarith)
  have hJ : n33_FJ x (1 / (2 * z9_b x)) = n21_J x (n33_d0 x) (1 / (2 * z9_b x)) := by
    rw [n33_FJ, n29_FJ, ite_eq_left hx]
  have hPP : n33_P x = n21_P x := (n21_m_P hx).symm
  rw [hJ, hPP]; exact n77_q15_cor12_psi1 hx h0 h1'

lemma n77_q15_im_pos {t : ℂ} (ht0 : t ≠ 0) (h1 : -(π / 2) < arg t) (h2 : arg t < π / 2) :
    0 < (I * t / (2 * π)).im := by
  have hpi := Real.pi_pos
  have hre : 0 < t.re := by
    rcases (abs_arg_lt_pi_div_two_iff.1 (abs_lt.2 ⟨h1, h2⟩)) with h | h
    · exact h
    · exact absurd h ht0
  have : (I * t / (2 * π)).im = t.re / (2 * π) := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im,
      mul_im, I_re, I_im]
    ring
  rw [this]; positivity

/-- **v280 Corollary 148 (1) for `ψ₁*`**: there are `R > 0` and the Borel transform `B₁` of `Φ₁`
(continued to the strips around the rays `[−164°, −19°]`) such that for `0 < |t| < R`,
`−90° < arg t ≤ −19°` (`x = it/2π`, `q = e(x)`, `p = e(−1/(2x))`):
`ψ₁*(q) = 𝒮_{arg t}[B₁](t) + (κ/2)[𝓑₂·p·W₃(p) − 𝓑₄·W(p)]`.
Scope: `ψ₁*(q) = Ψ(−1)` is `n21_F q (−1)`; the Borel transform is the one of Theorem 316 (1)
(`n77_q14_thm316_one_Jh`); the `ψ₀*` formula is not covered.
[formalises: v280 Corollary 148 (1, the ψ₁* formula)] -/
theorem n77_q15_cor148_one :
    ∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧ ∃ B : ℂ → ℂ,
      DifferentiableOn ℂ B {ξ : ℂ | ∃ θ ∈ Icc (n77_m9_deg (-164)) (n77_m9_deg (-19)),
        cexp (-(θ * I)) * ξ ∈ borelStrip ρ} ∧
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (-1) * ξ ^ k / (k ! : ℂ)) (B ξ)) ∧
      ∀ t : ℂ, t ≠ 0 → ‖t‖ < R → -(π / 2) < arg t → arg t ≤ n77_m9_deg (-19) →
        n21_F (qOf (I * t / (2 * π))) (-1) = borelSum (arg t) B t +
          n24_kappa (I * t / (2 * π)) / 2 *
            (n24_B2 (I * t / (2 * π)) * (n21_p (I * t / (2 * π)) *
              n21_W (n21_p (I * t / (2 * π))) (n21_p (I * t / (2 * π)) ^ 2)) -
            n24_B4 (I * t / (2 * π)) * n21_W (n21_p (I * t / (2 * π))) 1) := by
  have hpi := Real.pi_pos
  obtain ⟨R, ρ, hR, hρ, B, hBd, hBs, hB⟩ := n77_q15_bs_G (e1 := -328) (e2 := 322)
    (by norm_num) (by norm_num) n77_q14_T307FJh n77_q14_thm316_one_Jh (a := 1 / 2)
    ⟨le_rfl, le_rfl⟩ (n77_q15_GJ_diff _) (fun x hx ↦ n77_q15_GJ_real _ hx)
  rw [n77_q15_z_half] at hBs
  refine ⟨R, ρ, hR, hρ, B, hBd, hBs, fun t ht0 htR h1 h2 ↦ ?_⟩
  have hd : n77_m9_deg (-19) < π / 2 := by unfold n77_m9_deg; push_cast; linarith
  have e := hB t ht0 htR ⟨by unfold n77_m9_deg; push_cast; linarith, h2⟩
    (by unfold n77_q10_hd; push_cast; linarith)
    (by unfold n77_m9_deg at h2; unfold n77_q10_hd; push_cast at h2 ⊢; linarith)
  rw [n77_q15_GJ_half] at e
  rw [n77_q15_psi1_cut (n77_q15_im_pos ht0 h1 (h2.trans_lt hd)), e]

/-- **v280 Corollary 148 (2) for `ψ₁*`**: there are `R > 0` and the Borel transform `B₁` of `Φ₁`
(continued to the strips around the rays `[−16°, −10.5°]`) such that for `0 < |t| < R`,
`−16° ≤ arg t ≤ −10.5°`: `ψ₁*(q) = 𝒮_{arg t}[B₁](t) + (κ/2)[𝓑₂(1 + p·W₃(p)) − 𝓑₄·W(p)]`.
Scope: `ψ₁*(q) = n21_F q (−1)`; the Borel transform is the one of Theorem 316 (1)
(`n77_q13_thm316_one_JIh`); the `ψ₀*` formula is not covered.
[formalises: v280 Corollary 148 (2, the ψ₁* formula)] -/
theorem n77_q15_cor148_two :
    ∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧ ∃ B : ℂ → ℂ,
      DifferentiableOn ℂ B {ξ : ℂ | ∃ θ ∈ Icc (n77_m9_deg (-16)) (n77_q10_hd (-21)),
        cexp (-(θ * I)) * ξ ∈ borelStrip ρ} ∧
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (-1) * ξ ^ k / (k ! : ℂ)) (B ξ)) ∧
      ∀ t : ℂ, t ≠ 0 → ‖t‖ < R → n77_m9_deg (-16) ≤ arg t → arg t ≤ n77_q10_hd (-21) →
        n21_F (qOf (I * t / (2 * π))) (-1) = borelSum (arg t) B t +
          n24_kappa (I * t / (2 * π)) / 2 *
            (n24_B2 (I * t / (2 * π)) * (1 + n21_p (I * t / (2 * π)) *
              n21_W (n21_p (I * t / (2 * π))) (n21_p (I * t / (2 * π)) ^ 2)) -
            n24_B4 (I * t / (2 * π)) * n21_W (n21_p (I * t / (2 * π))) 1) := by
  have hpi := Real.pi_pos
  obtain ⟨R, ρ, hR, hρ, B, hBd, hBs, hB⟩ := n77_q15_bs_G (e1 := -32) (e2 := 339)
    (by norm_num) (by norm_num) n77_q13_T307FJIh n77_q13_thm316_one_JIh (a := 1 / 2)
    ⟨le_rfl, le_rfl⟩ (n77_q15_GJI_diff _) (fun x hx ↦ n77_q15_GJI_real _ hx)
  rw [n77_q15_z_half] at hBs
  refine ⟨R, ρ, hR, hρ, B, hBd, hBs, fun t ht0 htR h1 h2 ↦ ?_⟩
  unfold n77_m9_deg at h1; unfold n77_q10_hd at h2; push_cast at h1 h2
  have e := hB t ht0 htR ⟨by unfold n77_m9_deg; push_cast; linarith,
    by unfold n77_q10_hd; push_cast; linarith⟩
    (by unfold n77_q10_hd; push_cast; linarith) (by unfold n77_q10_hd; push_cast; linarith)
  rw [n77_q15_GJI_half] at e
  have him := n77_q15_im_pos ht0 (by linarith) (by linarith)
  rw [n77_q15_psi1_cut him, ← e]
  have hI := n77_q15_PI_B2 him
  linear_combination hI

end MockTheta.N77
