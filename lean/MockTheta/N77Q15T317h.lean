module

public import MockTheta.N77Q14Refl1
public import MockTheta.N77Q13T317L
public import MockTheta.N24C
public import MockTheta.N21M2
import Mathlib.Tactic

/-!
# v280 Theorem 317 (1) for `ψ₁*`: the exact Stokes jump across `−17.15°`

* `n77_q15_jumpL_h`, `n77_q15_T317C_h`: the `J-half` patch on `[−164°, −19°]` and the `JI-half`
  patch on `[−16°, −10.5°]` (Theorem 316 (1)) give, on `C_R(−19°) ∩ C_R(−16°)`,
  `𝒮_{−19°}[B₁] − 𝒮_{−16°}[B₁] = PI(1/(2b))` (`x = it/2π`, `I` the cut-plane state integral),
  `I(1/(2b)) ≠ 0` at small real `x > 0`, and no continuation across `[−19°, −16°]`;
* `n77_q15_PI_B2`: `PI(1/(2b)) = (κ/2)𝓑₂` for `Re t > 0` (v12 Theorem C);
* `n77_q15_jump_refl`, `n77_q15_nocont_refl`: the Schwarz-reflected jump on
  `C_R(16°) ∩ C_R(19°)` and the conjugate singularity.
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic QSeries.Borel
  QSeries.Modular
open scoped Real Nat ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N21 MockTheta.N24 MockTheta.N29 MockTheta.N33 MockTheta.N62

/-- The overlap `C_R(−19°) ∩ C_R(−16°)` data at `a = ½`. -/
theorem n77_q15_T317C_h :
    n77_q13_T317C (1 / 2) (n77_m9_deg (-19)) (n77_m9_deg (-16)) := by
  have hP := n77_q14_thm316_one_Jh
  have hQ := n77_q13_thm316_one_JIh
  simp only [← n77_q10_hd_deg] at hP hQ ⊢
  exact n77_q13_T317C_hd (c := 2 * -17) n77_q14_T307FJh n77_q13_T307FJIh hP hQ
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma n77_q15_sin_deg_neg {k : ℤ} (h1 : -180 < k) (h2 : k < 0) :
    Real.sin (n77_m9_deg k) < 0 := by
  rw [← n77_q10_hd_deg]; exact n77_q13_sin_neg (by omega) (by omega)

/-- The jump with the literal cut-plane `PI(1/(2b))` on `C_R(−19°) ∩ C_R(−16°)`. -/
theorem n77_q15_jumpL_h : n77_q13_JumpL (1 / 2) (n77_m9_deg (-19)) (n77_m9_deg (-16)) :=
  n77_q13_JumpL_of (n77_q15_sin_deg_neg (by norm_num) (by norm_num))
    (n77_q15_sin_deg_neg (by norm_num) (by norm_num)) n77_q15_T317C_h.1

/-- At `a = ½`: `iPe^{−πi/2}I(1/(2b)) = PI(1/(2b))`. -/
lemma n77_q15_tgtI_half (t : ℂ) : n77_q13_tgtI (1 / 2) t =
    n33_P (I * t / (2 * π)) * n33_FI (I * t / (2 * π)) (1 / (2 * z9_b (I * t / (2 * π)))) := by
  have e : cexp (-(π * I * ((1 / 2 : ℝ) : ℂ))) = -I := by
    rw [show -(π * I * ((1 / 2 : ℝ) : ℂ)) = -(π / 2 * I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, inv_I]
  have e2 : ((1 / 2 : ℝ) : ℂ) / z9_b (I * t / (2 * π)) = 1 / (2 * z9_b (I * t / (2 * π))) := by
    push_cast; ring
  rw [n77_q13_tgtI, e, e2]
  have : I * n33_P (I * t / (2 * π)) * -I = n33_P (I * t / (2 * π)) := by
    rw [show I * n33_P (I * t / (2 * π)) * -I = -(I * I) * n33_P (I * t / (2 * π)) by ring,
      I_mul_I, neg_neg, one_mul]
  rw [this]

/-- **v12 Theorem C at the jump**: `PI(1/(2b)) = (κ/2)𝓑₂` above the axis (`Im x > 0`). -/
theorem n77_q15_PI_B2 {x : ℂ} (hx : 0 < x.im) :
    n33_P x * n33_FI x (1 / (2 * z9_b x)) = n24_kappa x / 2 * n24_B2 x := by
  have hs : x ∈ slitPlane := by rw [mem_slitPlane_iff]; right; exact hx.ne'
  obtain ⟨h0, h1⟩ := n33_d0_adm hs
  have h1' : n33_d0 x < π / 2 - arg (z9_b x) := lt_of_lt_of_le h1 (by
    have := le_abs_self (arg (z9_b x)); linarith)
  obtain ⟨hB2, -, -, -, hk⟩ := n24_thmC_special hx h0 h1'
  have hI : n33_FI x (1 / (2 * z9_b x)) = n21_I x (n33_d0 x) (1 / (2 * z9_b x)) := by
    rw [n33_FI, n29_FI, if_pos hx]
  have hPP : n33_P x = n21_P x := (n21_m_P hx).symm
  rw [hI, hB2, hPP]
  have hP := n21_P_ne hx
  rw [show n21_P x * (n21_c x * qOf (-1 / x / 16) * n24_B2 x) =
    n21_P x * (n21_c x * qOf (-1 / x / 16)) * n24_B2 x by ring, hk]
  field_simp

/-- At `t` with `Re t > 0` (`x = it/2π` above the axis): the jump value is `(κ/2)𝓑₂`. -/
theorem n77_q15_tgtI_B2 {t : ℂ} (ht : 0 < t.re) :
    n77_q13_tgtI (1 / 2) t = n24_kappa (I * t / (2 * π)) / 2 * n24_B2 (I * t / (2 * π)) := by
  rw [n77_q15_tgtI_half]
  refine n77_q15_PI_B2 ?_
  have hpi := Real.pi_pos
  have : (I * t / (2 * π)).im = t.re / (2 * π) := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im,
      mul_im, I_re, I_im]
    ring
  rw [this]; positivity

/-! ### Membership in the overlaps -/

lemma n77_q15_pos_mem {R θ s : ℝ} (hR : 0 < R) (hs : 0 < s) (hsc : s < R * Real.cos θ) :
    cexp (-(θ * I)) * (s : ℂ) ∈ borelDisc R := by
  have hc : 0 < Real.cos θ := by
    by_contra h; push Not at h; nlinarith
  rw [mem_borelDisc_iff, mul_inv, ← Complex.exp_neg, neg_neg, ← ofReal_inv,
    Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  rw [show ((Real.cos θ : ℂ) + Real.sin θ * I) * ((s⁻¹ : ℝ) : ℂ) =
    ((Real.cos θ * s⁻¹ : ℝ) : ℂ) + ((Real.sin θ * s⁻¹ : ℝ) : ℂ) * I by push_cast; ring]
  rw [add_re, ofReal_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
  simp only [mul_zero, zero_mul, sub_zero, add_zero]
  rw [div_lt_iff₀ hR, ← div_eq_mul_inv, div_mul_eq_mul_div, lt_div_iff₀ hs]
  linarith

lemma n77_q15_conj_ovl {R θm θp : ℝ} {t : ℂ} :
    conj t ∈ n77_q13_ovl R (-θp) (-θm) ↔ t ∈ n77_q13_ovl R θm θp := by
  unfold n77_q13_ovl
  simp only [mem_ofPred_eq]
  have e : ∀ θ : ℝ, cexp (-(((-θ : ℝ) : ℂ) * I)) * conj t ∈ borelDisc R ↔
      cexp (-(θ * I)) * t ∈ borelDisc R := fun θ ↦ conj_mem_rot_borelDisc
  have e1 := e θm; have e2 := e θp
  push_cast at e1 e2 ⊢
  rw [e1, e2, and_comm]

/-! ### Reflection of Borel continuations with real coefficients -/

lemma n77_q15_conj_cont {θ ρ : ℝ} {c : ℕ → ℂ} (hc : ∀ k, conj (c k) = c k) {B : ℂ → ℂ}
    (hB : DifferentiableOn ℂ B {ξ : ℂ | cexp (-(θ * I)) * ξ ∈ borelStrip ρ})
    (hs : ∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ c k * ξ ^ k / (k ! : ℂ)) (B ξ)) :
    DifferentiableOn ℂ (borelConj B) {ξ : ℂ | cexp (-(((-θ : ℝ) : ℂ) * I)) * ξ ∈ borelStrip ρ} ∧
    ∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ c k * ξ ^ k / (k ! : ℂ)) (borelConj B ξ) := by
  refine ⟨(differentiableOn_borelConj (isOpen_rot_borelStrip θ ρ) hB).mono fun ξ hξ ↦ ?_,
    hasSum_conj_borel hc hs⟩
  simp only [mem_ofPred_eq] at hξ ⊢
  rw [← conj_mem_rot_borelStrip, Complex.conj_conj]
  exact hξ

lemma n77_q15_c_real_half (k : ℕ) : conj (n77_m9_c k (cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ)))) =
    n77_m9_c k (cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ))) :=
  n77_q14_c_real_Sh (1 / 2) ⟨le_rfl, le_rfl⟩ k

/-- **The reflected jump** on `C_R(16°) ∩ C_R(19°)` from a jump on `C_R(−19°) ∩ C_R(−16°)`. -/
theorem n77_q15_jump_refl_of {a θm θp : ℝ}
    (hr : ∀ k, conj (n77_m9_c k (cexp (2 * π * I * a))) = n77_m9_c k (cexp (2 * π * I * a)))
    {R : ℝ} {V : ℂ → ℂ}
    (hJ : ∀ ρ : ℝ, 0 < ρ → ∀ Bm Bp : ℂ → ℂ,
      DifferentiableOn ℂ Bm {ξ : ℂ | cexp (-(θm * I)) * ξ ∈ borelStrip ρ} →
      DifferentiableOn ℂ Bp {ξ : ℂ | cexp (-(θp * I)) * ξ ∈ borelStrip ρ} →
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
        (k ! : ℂ)) (Bm ξ)) →
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
        (k ! : ℂ)) (Bp ξ)) →
      ∀ t ∈ n77_q13_ovl R θm θp, borelSum θm Bm t - borelSum θp Bp t = V t) :
    ∀ ρ : ℝ, 0 < ρ → ∀ Bm Bp : ℂ → ℂ,
      DifferentiableOn ℂ Bm {ξ : ℂ | cexp (-(((-θp : ℝ) : ℂ) * I)) * ξ ∈ borelStrip ρ} →
      DifferentiableOn ℂ Bp {ξ : ℂ | cexp (-(((-θm : ℝ) : ℂ) * I)) * ξ ∈ borelStrip ρ} →
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
        (k ! : ℂ)) (Bm ξ)) →
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
        (k ! : ℂ)) (Bp ξ)) →
      ∀ t ∈ n77_q13_ovl R (-θp) (-θm),
        borelSum (-θp) Bm t - borelSum (-θm) Bp t = -conj (V (conj t)) := by
  intro ρ hρ Bm Bp hBm hBp hsm hsp t ht
  obtain ⟨dm, sm⟩ := n77_q15_conj_cont hr hBm hsm
  obtain ⟨dp, sp⟩ := n77_q15_conj_cont hr hBp hsp
  rw [neg_neg] at dm dp
  have ht' : conj t ∈ n77_q13_ovl R θm θp := by
    have := (n77_q15_conj_ovl (R := R) (θm := -θp) (θp := -θm) (t := t)).2 ht
    simpa only [neg_neg] using this
  have h := hJ ρ hρ _ _ dp dm sp sm (conj t) ht'
  have e1 := borelSum_conj θm (borelConj Bp) t
  have e2 := borelSum_conj θp (borelConj Bm) t
  have bb : ∀ B : ℂ → ℂ, borelConj (borelConj B) = B := fun B ↦ by
    funext ξ; simp [borelConj]
  rw [bb] at e1 e2
  rw [e1, e2, ← h, map_sub]
  ring

/-- **The conjugate singularity**: no continuation across the reflected closed sector. -/
theorem n77_q15_nocont_refl {a θm θp : ℝ}
    (hr : ∀ k, conj (n77_m9_c k (cexp (2 * π * I * a))) = n77_m9_c k (cexp (2 * π * I * a)))
    (h : n77_q13_NoCont a θm θp) : n77_q13_NoCont a (-θp) (-θm) := by
  rintro ⟨Bh, ρ, C, K, hρ, hd, hb, hs⟩
  apply h
  have hU : IsOpen {ξ : ℂ | ∃ θ ∈ Icc (-θp) (-θm), cexp (-(θ * I)) * ξ ∈ borelStrip ρ} := by
    have : {ξ : ℂ | ∃ θ ∈ Icc (-θp) (-θm), cexp (-(θ * I)) * ξ ∈ borelStrip ρ} =
        ⋃ θ ∈ Icc (-θp) (-θm), {ξ : ℂ | cexp (-(θ * I)) * ξ ∈ borelStrip ρ} := by
      ext ξ; simp
    rw [this]; exact isOpen_biUnion fun θ _ ↦ isOpen_rot_borelStrip θ _
  refine ⟨borelConj Bh, ρ, C, K, hρ, (differentiableOn_borelConj hU hd).mono ?_, ?_,
    hasSum_conj_borel hr hs⟩
  · rintro ξ ⟨θ, hθ, hξ⟩
    refine ⟨-θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, ?_⟩
    rw [conj_mem_rot_borelStrip]; exact hξ
  · intro θ hθ r hr0
    have h1 := hb (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ r hr0
    unfold borelConj
    rw [Complex.norm_conj, map_mul, Complex.conj_ofReal, conj_exp_mul_I]
    exact h1

/-- The Theorem 317 (1) package for `ψ₁*` on one `R`: the jump on `C_R(−19°) ∩ C_R(−16°)`, the
reflected jump on `C_R(16°) ∩ C_R(19°)`, and the real points in the overlaps. -/
def n77_q15_T317h : Prop :=
  ∃ R : ℝ, 0 < R ∧
    (∀ ρ : ℝ, 0 < ρ → ∀ Bm Bp : ℂ → ℂ,
      DifferentiableOn ℂ Bm {ξ : ℂ | cexp (-(n77_m9_deg (-19) * I)) * ξ ∈ borelStrip ρ} →
      DifferentiableOn ℂ Bp {ξ : ℂ | cexp (-(n77_m9_deg (-16) * I)) * ξ ∈ borelStrip ρ} →
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (-1) * ξ ^ k / (k ! : ℂ)) (Bm ξ)) →
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (-1) * ξ ^ k / (k ! : ℂ)) (Bp ξ)) →
      ∀ t ∈ n77_q13_ovl R (n77_m9_deg (-19)) (n77_m9_deg (-16)),
        borelSum (n77_m9_deg (-19)) Bm t - borelSum (n77_m9_deg (-16)) Bp t =
          n33_P (I * t / (2 * π)) *
            n33_FI (I * t / (2 * π)) (1 / (2 * z9_b (I * t / (2 * π))))) ∧
    (∀ ρ : ℝ, 0 < ρ → ∀ Bm Bp : ℂ → ℂ,
      DifferentiableOn ℂ Bm {ξ : ℂ | cexp (-(n77_m9_deg 16 * I)) * ξ ∈ borelStrip ρ} →
      DifferentiableOn ℂ Bp {ξ : ℂ | cexp (-(n77_m9_deg 19 * I)) * ξ ∈ borelStrip ρ} →
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (-1) * ξ ^ k / (k ! : ℂ)) (Bm ξ)) →
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (-1) * ξ ^ k / (k ! : ℂ)) (Bp ξ)) →
      ∀ t ∈ n77_q13_ovl R (n77_m9_deg 16) (n77_m9_deg 19),
        borelSum (n77_m9_deg 16) Bm t - borelSum (n77_m9_deg 19) Bp t =
          -conj (n33_P (I * conj t / (2 * π)) *
            n33_FI (I * conj t / (2 * π)) (1 / (2 * z9_b (I * conj t / (2 * π)))))) ∧
    (∀ s : ℝ, 0 < s → s < R * Real.cos (n77_m9_deg 19) →
      (s : ℂ) ∈ n77_q13_ovl R (n77_m9_deg (-19)) (n77_m9_deg (-16)) ∧
      (s : ℂ) ∈ n77_q13_ovl R (n77_m9_deg 16) (n77_m9_deg 19)) ∧
    (∀ x : ℝ, 0 < x → 2 * π * x < R * Real.sin (n77_m9_deg 16) →
      n62_s_t x ∈ n77_q13_ovl R (n77_m9_deg (-19)) (n77_m9_deg (-16)))

lemma n77_q15_z_half : cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
  rw [show 2 * π * I * ((1 / 2 : ℝ) : ℂ) = π * I by push_cast; ring, Complex.exp_pi_mul_I]

lemma n77_q15_cos_le {j k : ℤ} (h0 : 0 ≤ j) (h1 : j ≤ k) (h2 : k ≤ 90) :
    Real.cos (n77_m9_deg k) ≤ Real.cos (n77_m9_deg j) := by
  have hpi := Real.pi_pos
  unfold n77_m9_deg
  have hj : (0 : ℝ) ≤ j := by exact_mod_cast h0
  have hjk : (j : ℝ) ≤ k := by exact_mod_cast h1
  have hk : (k : ℝ) ≤ 90 := by exact_mod_cast h2
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 180)]; nlinarith
  · rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 180)]
    exact mul_le_mul_of_nonneg_right hjk hpi.le

theorem n77_q15_T317h_holds : n77_q15_T317h := by
  have hpi := Real.pi_pos
  obtain ⟨R, hR, hJ⟩ := n77_q15_jumpL_h
  have hr := n77_q15_c_real_half
  rw [n77_q15_z_half] at hr hJ
  refine ⟨R, hR, fun ρ hρ Bm Bp h1 h2 h3 h4 t ht ↦ ?_, fun ρ hρ Bm Bp h1 h2 h3 h4 t ht ↦ ?_,
    fun s hs hsR ↦ ?_, fun x hx hxR ↦ ?_⟩
  · rw [hJ ρ hρ Bm Bp h1 h2 h3 h4 t ht, n77_q15_tgtI_half]
  · have e1 : -n77_m9_deg (-16) = n77_m9_deg 16 := by unfold n77_m9_deg; push_cast; ring
    have e2 : -n77_m9_deg (-19) = n77_m9_deg 19 := by unfold n77_m9_deg; push_cast; ring
    have h := n77_q15_jump_refl_of (a := 1 / 2) (by rw [n77_q15_z_half]; exact hr) (by
      rw [n77_q15_z_half]; exact hJ)
    rw [e1, e2, n77_q15_z_half] at h
    rw [h ρ hρ Bm Bp h1 h2 h3 h4 t ht, n77_q15_tgtI_half]
  · have c1 : Real.cos (n77_m9_deg 19) ≤ Real.cos (n77_m9_deg 16) :=
      n77_q15_cos_le (by norm_num) (by norm_num) (by norm_num)
    have n1 : Real.cos (n77_m9_deg (-19)) = Real.cos (n77_m9_deg 19) := by
      rw [← Real.cos_neg]; congr 1; unfold n77_m9_deg; push_cast; ring
    have n2 : Real.cos (n77_m9_deg (-16)) = Real.cos (n77_m9_deg 16) := by
      rw [← Real.cos_neg]; congr 1; unfold n77_m9_deg; push_cast; ring
    have hc : 0 ≤ R := hR.le
    have l16 : s < R * Real.cos (n77_m9_deg 16) :=
      hsR.trans_le (mul_le_mul_of_nonneg_left c1 hc)
    refine ⟨⟨n77_q15_pos_mem hR hs (by rw [n1]; exact hsR),
      n77_q15_pos_mem hR hs (by rw [n2]; exact l16)⟩,
      ⟨n77_q15_pos_mem hR hs l16, n77_q15_pos_mem hR hs hsR⟩⟩
  · have s19 := n77_q15_sin_deg_neg (k := -19) (by norm_num) (by norm_num)
    have n1 : Real.sin (n77_m9_deg (-16)) = -Real.sin (n77_m9_deg 16) := by
      rw [← Real.sin_neg]; congr 1; unfold n77_m9_deg; push_cast; ring
    have n2 : Real.sin (n77_m9_deg (-19)) = -Real.sin (n77_m9_deg 19) := by
      rw [← Real.sin_neg]; congr 1; unfold n77_m9_deg; push_cast; ring
    have hsn : Real.sin (n77_m9_deg 16) ≤ Real.sin (n77_m9_deg 19) := by
      unfold n77_m9_deg
      refine Real.sin_le_sin_of_le_of_le_pi_div_two (by push_cast; nlinarith)
        (by push_cast; nlinarith) (by push_cast; nlinarith)
    have s16 : 0 < Real.sin (n77_m9_deg 16) := by
      have := n77_q15_sin_deg_neg (k := -16) (by norm_num) (by norm_num)
      linarith
    refine ⟨n77_q13_real_mem hR (by linarith) hx ?_, n77_q13_real_mem hR (by linarith) hx ?_⟩
    · rw [n2, lt_div_iff₀ (by positivity)]; nlinarith
    · rw [n1, lt_div_iff₀ (by positivity)]; nlinarith

/-- **v280 Theorem 317 (1) for `ψ₁*`** (`Φ₁`, `a = ½`, Borel transform `B₁ = B(−1; ·)`): there
is `R > 0` such that for all Borel continuations along the directions and every
`t ∈ C_R(−19°) ∩ C_R(−16°)`, `𝒮_{−19°}[B₁](t) − 𝒮_{−16°}[B₁](t) = PI(1/(2b))` (`x = it/2π`), which
is `(κ/2)𝓑₂` when `Re t > 0`; for `t ∈ C_R(16°) ∩ C_R(19°)`,
`𝒮_{16°}[B₁](t) − 𝒮_{19°}[B₁](t) = −conj(PI(1/(2b))(t̄))`; the overlaps contain all `0 < t <
R cos 19°`, and the first one all `t = −2πix` with `0 < 2πx < R sin 16°`; `I(1/(2b)) ≠ 0` for
small real `x > 0`; and `B₁` has no continuation of exponential type to a neighbourhood of
`[−19°, −16°]` nor of `[16°, 19°]`.
Scope: `I` off the real axis is the cut-plane state integral `n33_FI` (v30 Proposition E); the
`𝓑₂` form is stated for `Re t > 0` (`Im x > 0`, where `𝓑₂` is defined by convergent series);
"at least one singularity in the open wedge" is the non-existence of a continuation of
exponential type to a neighbourhood of the closed wedge; the non-vanishing for small `t > 0` and
the `ψ₀*` jump are not covered.
[formalises: v280 Theorem 317 (1, the ψ₁* part)] -/
theorem n77_q15_thm317_one_psi1 :
    n77_q15_T317h ∧
    (∀ t : ℂ, 0 < t.re → n33_P (I * t / (2 * π)) *
      n33_FI (I * t / (2 * π)) (1 / (2 * z9_b (I * t / (2 * π)))) =
        n24_kappa (I * t / (2 * π)) / 2 * n24_B2 (I * t / (2 * π))) ∧
    (∃ x₂ : ℝ, 0 < x₂ ∧ ∀ x : ℝ, 0 < x → x ≤ x₂ →
      n29_FI (π / 18) x (((1 / 2 : ℝ) : ℂ) / z9_b x) ≠ 0) ∧
    n77_q13_NoCont (1 / 2) (n77_m9_deg (-19)) (n77_m9_deg (-16)) ∧
    n77_q13_NoCont (1 / 2) (n77_m9_deg 16) (n77_m9_deg 19) := by
  obtain ⟨-, hI, hS⟩ := n77_q15_T317C_h
  have hR := n77_q15_nocont_refl n77_q15_c_real_half hS
  have e1 : -n77_m9_deg (-16) = n77_m9_deg 16 := by unfold n77_m9_deg; push_cast; ring
  have e2 : -n77_m9_deg (-19) = n77_m9_deg 19 := by unfold n77_m9_deg; push_cast; ring
  rw [e1, e2] at hR
  refine ⟨n77_q15_T317h_holds, fun t ht ↦ ?_, hI, hS, hR⟩
  rw [← n77_q15_tgtI_half]; exact n77_q15_tgtI_B2 ht

end MockTheta.N77
