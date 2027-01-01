module

public import MockTheta.N77Q16C148
public import MockTheta.N77Q15T317h
public import MockTheta.N77M9Sing
import Mathlib.Tactic

/-!
# v280 Theorem 317 (1) for `ψ₀*`; Theorem 317 (1) and Theorem 317 whole

At `a = ½` for `Φ₀` (coefficients `a⁰_k`): the jump
`𝒮_{−19°}[B₀] − 𝒮_{−16°}[B₀] = P q^{1/2} I(b + 1/(2b))` on `C_R(−19°) ∩ C_R(−16°)` (from the two
`ψ₀*` parts of Theorem 316 (1)), its value `−i q^{1/4}(κ/2)𝓑₁` above the axis, the reflected jump
on `C_R(16°) ∩ C_R(19°)`, `I(b + 1/(2b)) ≠ 0` at small real `x > 0` (v26 §2, `n51_dec_thm7_exp`),
and no continuation of exponential type across `[−19°, −16°]` nor `[16°, 19°]`.
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic QSeries.Borel
  QSeries.Modular
open scoped Real Nat ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N21 MockTheta.N24 MockTheta.N29 MockTheta.N33 MockTheta.N51
  MockTheta.N62

/-- Uniqueness of the Borel sum along `θ` for continuations of the `a⁰_k` series. -/
lemma n77_q16_bs_eq {θ σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) {Θ : Set ℝ} (hθ : θ ∈ Θ)
    {B0 B : ℂ → ℂ}
    (hB0 : DifferentiableOn ℂ B0 {ξ : ℂ | ∃ θ ∈ Θ, cexp (-(θ * I)) * ξ ∈ borelStrip σ⁻¹})
    (hs0 : ∀ ξ ∈ ball (0 : ℂ) σ⁻¹, HasSum (fun k ↦ n62_s_a0 k * ξ ^ k / (k ! : ℂ)) (B0 ξ))
    (hB : DifferentiableOn ℂ B {ξ : ℂ | cexp (-(θ * I)) * ξ ∈ borelStrip ρ})
    (hs : ∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n62_s_a0 k * ξ ^ k / (k ! : ℂ)) (B ξ))
    (t : ℂ) : borelSum θ B t = borelSum θ B0 t := by
  refine n77_m9_borelSum_unique (ρ := min ρ σ⁻¹) (lt_min hρ (inv_pos.2 hσ))
    (hB.mono fun ξ hξ ↦ ?_) (hB0.mono fun ξ hξ ↦ ⟨_, hθ, ?_⟩) (fun ξ hξ ↦ ?_) _
  · obtain ⟨r, hr, h⟩ := hξ; exact ⟨r, hr, h.trans_le (min_le_left _ _)⟩
  · obtain ⟨r, hr, h⟩ := hξ; exact ⟨r, hr, h.trans_le (min_le_right _ _)⟩
  · have h1 := mem_ball.2 ((mem_ball.1 hξ).trans_le (min_le_left _ _))
    have h2 := mem_ball.2 ((mem_ball.1 hξ).trans_le (min_le_right _ _))
    exact (hs ξ h1).unique (hs0 ξ h2)

/-- The `ψ₀*` jump value `P q^{1/2} I(b + 1/(2b))` at `x = it/2π`. -/
def n77_q16_V0 (t : ℂ) : ℂ :=
  n33_P (I * t / (2 * π)) * qOf (I * t / (2 * π) / 2) *
    n33_FI (I * t / (2 * π)) (z9_b (I * t / (2 * π)) + 1 / (2 * z9_b (I * t / (2 * π))))

/-- The jump of a pair of continuations of the `a⁰_k` series along `θ₋`, `θ₊` on the overlap. -/
def n77_q16_Jump0 (R θm θp : ℝ) (V : ℂ → ℂ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ Bm Bp : ℂ → ℂ,
    DifferentiableOn ℂ Bm {ξ : ℂ | cexp (-(θm * I)) * ξ ∈ borelStrip ρ} →
    DifferentiableOn ℂ Bp {ξ : ℂ | cexp (-(θp * I)) * ξ ∈ borelStrip ρ} →
    (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n62_s_a0 k * ξ ^ k / (k ! : ℂ)) (Bm ξ)) →
    (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n62_s_a0 k * ξ ^ k / (k ! : ℂ)) (Bp ξ)) →
    ∀ t ∈ n77_q13_ovl R θm θp, borelSum θm Bm t - borelSum θp Bp t = V t

/-- **The `ψ₀*` jump on `C_R(−19°) ∩ C_R(−16°)`.** -/
theorem n77_q16_jump0 : ∃ R : ℝ, 0 < R ∧
    n77_q16_Jump0 R (n77_m9_deg (-19)) (n77_m9_deg (-16)) n77_q16_V0 := by
  have hpi := Real.pi_pos
  obtain ⟨A1, σ1, R1, -, hσ1, hR1, B1, hB1d, hB1s, -, hB1e⟩ := n77_q16_thm316_one_J0
  obtain ⟨A2, σ2, R2, -, hσ2, hR2, B2, hB2d, hB2s, -, hB2e⟩ := n77_q16_thm316_one_JI0
  have hm : n77_m9_deg (-19) ∈ Icc (n77_m9_deg (-164)) (n77_m9_deg (-19)) :=
    ⟨n77_m9_deg_le (by norm_num), le_rfl⟩
  have hp : n77_m9_deg (-16) ∈ Icc (n77_m9_deg (-16)) (n77_q10_hd (-21)) :=
    ⟨le_rfl, by rw [← n77_q10_hd_deg]; exact n77_q10_hd_le (by norm_num)⟩
  set R := min R1 R2
  have hR : 0 < R := lt_min hR1 hR2
  refine ⟨R, hR, fun ρ hρ Bm Bp hBm hBp hsm hsp t ht ↦ ?_⟩
  have dm := n77_q13_disc_mono hR (min_le_left _ _) ht.1
  have dp := n77_q13_disc_mono hR (min_le_right _ _) ht.2
  rw [n77_q16_bs_eq hσ1 hρ hm hB1d hB1s hBm hsm, n77_q16_bs_eq hσ2 hρ hp hB2d hB2s hBp hsp,
    ← hB1e _ hm t dm, ← hB2e _ hp t dp, n77_q16_GJ, n77_q16_GJI, n77_q16_V0]
  ring

/-- **The reflected jump** on `C_R(−θ₊) ∩ C_R(−θ₋)` (the `a⁰_k` are real). -/
theorem n77_q16_jump0_refl {R θm θp : ℝ} {V : ℂ → ℂ} (hJ : n77_q16_Jump0 R θm θp V) :
    n77_q16_Jump0 R (-θp) (-θm) (fun t ↦ -conj (V (conj t))) := by
  intro ρ hρ Bm Bp hBm hBp hsm hsp t ht
  obtain ⟨dm, sm⟩ := n77_q15_conj_cont n77_q16_a0_real hBm hsm
  obtain ⟨dp, sp⟩ := n77_q15_conj_cont n77_q16_a0_real hBp hsp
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
  simp only
  rw [e1, e2, ← h, map_sub]
  ring

/-- **`I(b + 1/(2b)) ≠ 0` at small real `x > 0`** (v26 §2, Theorem 7 with the factor `e^w`). -/
lemma n77_q16_FI0_ne : ∃ x₂ : ℝ, 0 < x₂ ∧ ∀ x : ℝ, 0 < x → x ≤ x₂ →
    n29_FI (π / 18) x (z9_b x + 1 / (2 * z9_b x)) ≠ 0 := by
  have hpi := Real.pi_pos
  obtain ⟨W, hW, hWi⟩ := n77_m9_W_ex (a := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C, x₁, hx₁, h⟩ := n51_dec_thm7_exp (by norm_num) (by norm_num) hW hWi
    (δ := π / 18) (by positivity) (by linarith)
  refine ⟨min x₁ (1 / (2 * (|C| + 1))), lt_min hx₁ (by positivity), fun x hx hxx h0 ↦ ?_⟩
  have hb := h x hx (hxx.trans (min_le_left _ _))
  have hu : z9_b (x : ℂ) + (((1 / 2 : ℝ) : ℂ)) / z9_b x = z9_b x + 1 / (2 * z9_b x) := by
    push_cast; ring
  rw [hu, h0, zero_sub, norm_neg] at hb
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hb0 : z9_b x ≠ 0 := MockTheta.Z7.z7_sqrt_ne hx0
  have h1W : 1 + W ≠ 0 := n51_dw_one_ne hWi
  have h2W : 1 + 2 * W ≠ 0 := fun e ↦ by
    have : (1 + 2 * W).im = 0 := by rw [e]; simp
    simp at this; linarith
  have hpic : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hM : W * n51_dM (1 / 2) W x ≠ 0 := by
    refine mul_ne_zero (n51_dw_ne hWi) ?_
    unfold n51_dM
    refine mul_ne_zero (mul_ne_zero (by simp [hpic, hb0]) ?_) (Complex.exp_ne_zero _)
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    left
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpic)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpic) I_ne_zero) hx0)) h1W) h2W
  have hn := norm_pos_iff.2 hM
  have hxC : C * x < 1 := by
    have h2 : x ≤ 1 / (2 * (|C| + 1)) := hxx.trans (min_le_right _ _)
    have h3 : C * x ≤ |C| * x := mul_le_mul_of_nonneg_right (le_abs_self C) hx.le
    have h4 : |C| * x ≤ |C| / (2 * (|C| + 1)) := by
      rw [mul_comm]; calc x * |C| ≤ 1 / (2 * (|C| + 1)) * |C| :=
            mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
        _ = _ := by ring
    have h5 : |C| / (2 * (|C| + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [abs_nonneg C]
    linarith
  nlinarith

/-- No continuation of exponential type of the `a⁰_k` Borel series to a neighbourhood of the
closed sector `[θ₋, θ₊]`. -/
def n77_q16_NoCont0 (θm θp : ℝ) : Prop :=
  ¬ ∃ (Bh : ℂ → ℂ) (ρ C K : ℝ), 0 < ρ ∧
    DifferentiableOn ℂ Bh {ξ : ℂ | ∃ θ ∈ Icc θm θp, cexp (-(θ * I)) * ξ ∈ borelStrip ρ} ∧
    (∀ θ ∈ Icc θm θp, ∀ r : ℝ, 0 ≤ r → ‖Bh (r * cexp (θ * I))‖ ≤ C * Real.exp (K * r)) ∧
    (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n62_s_a0 k * ξ ^ k / (k ! : ℂ)) (Bh ξ))

/-- **The `ψ₀*` singularity in `[−19°, −16°]`.** -/
theorem n77_q16_nocont0 : n77_q16_NoCont0 (n77_m9_deg (-19)) (n77_m9_deg (-16)) := by
  rintro ⟨Bh, ρ, C, K, hρ, hd, hb, hs⟩
  have hpi := Real.pi_pos
  obtain ⟨R, hR, hjump⟩ := n77_q16_jump0
  obtain ⟨x₂, hx₂, hI⟩ := n77_q16_FI0_ne
  set θm := n77_m9_deg (-19)
  set θp := n77_m9_deg (-16)
  have hsA : 0 < -Real.sin θm := by
    have := n77_q15_sin_deg_neg (k := -19) (by norm_num) (by norm_num); linarith
  have hsB : 0 < -Real.sin θp := by
    have := n77_q15_sin_deg_neg (k := -16) (by norm_num) (by norm_num); linarith
  have hmp : θm ≤ θp := n77_m9_deg_le (by norm_num)
  have hΔ : θp - θm ≤ π / 2 := by
    simp only [θm, θp]; unfold n77_m9_deg; push_cast; linarith
  set ms := min (-Real.sin θm) (-Real.sin θp)
  have hms : 0 < ms := lt_min hsA hsB
  set x := min (min x₂ (R * ms / (4 * π))) (ms / (4 * π * (|K| + 1)))
  have hx : 0 < x := lt_min (lt_min hx₂ (by positivity)) (by positivity)
  have hxa : x ≤ R * ms / (4 * π) := (min_le_left _ _).trans (min_le_right _ _)
  have hxb : x ≤ ms / (4 * π * (|K| + 1)) := min_le_right _ _
  have hmem : ∀ θ : ℝ, Real.sin θ < 0 → ms ≤ -Real.sin θ →
      cexp (-(θ * I)) * n62_s_t x ∈ borelDisc R := fun θ hs0 hms' ↦ by
    refine n77_q13_real_mem hR hs0 hx ?_
    rw [lt_div_iff₀ (by positivity)]
    have : 4 * π * x ≤ R * ms := by rw [le_div_iff₀ (by positivity)] at hxa; linarith
    nlinarith [mul_le_mul_of_nonneg_left hms' hR.le]
  have hK : ∀ θ : ℝ, ms ≤ -Real.sin θ → |K| < (cexp (θ * I) / n62_s_t x).re := fun θ hs' ↦ by
    rw [n77_m9_re_ray hx, lt_div_iff₀ (by positivity)]
    have h1 : 4 * π * (|K| + 1) * x ≤ ms := by
      rw [le_div_iff₀ (by positivity)] at hxb; linarith
    nlinarith [abs_nonneg K]
  have hstrip : ∀ θ ∈ Icc θm θp, DifferentiableOn ℂ Bh
      {ξ : ℂ | cexp (-(θ * I)) * ξ ∈ borelStrip ρ} := fun θ hθ ↦ hd.mono fun ξ hξ ↦ ⟨θ, hθ, hξ⟩
  have hj := hjump ρ hρ Bh Bh (hstrip θm ⟨le_rfl, hmp⟩) (hstrip θp ⟨hmp, le_rfl⟩) hs hs
    (n62_s_t x) ⟨hmem θm (by linarith) (min_le_left _ _),
      hmem θp (by linarith) (min_le_right _ _)⟩
  have r := n77_q13_rot hρ hd hb le_rfl hmp le_rfl hΔ (hK θm (min_le_left _ _))
    (hK θp (min_le_right _ _))
  rw [r, sub_self, n77_q16_V0, n77_q10_it_t, ← (n77_q15_real_eq hx _).1] at hj
  have hP : n33_P x ≠ 0 := by
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    unfold n33_P QSeries.Modular.qOf
    refine div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
      (mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne') ?_)
    exact MockTheta.Z7.z7_sqrt_ne hx0
  have hq : qOf ((x : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
  have hxx : x ≤ x₂ := (min_le_left _ _).trans (min_le_left _ _)
  exact hI x hx hxx (by
    have := hj.symm
    simpa [hP, hq] using this)

/-- **The conjugate `ψ₀*` singularity in `[16°, 19°]`.** -/
theorem n77_q16_nocont0_refl {θm θp : ℝ} (h : n77_q16_NoCont0 θm θp) :
    n77_q16_NoCont0 (-θp) (-θm) := by
  rintro ⟨Bh, ρ, C, K, hρ, hd, hb, hs⟩
  apply h
  have hU : IsOpen {ξ : ℂ | ∃ θ ∈ Icc (-θp) (-θm), cexp (-(θ * I)) * ξ ∈ borelStrip ρ} := by
    have : {ξ : ℂ | ∃ θ ∈ Icc (-θp) (-θm), cexp (-(θ * I)) * ξ ∈ borelStrip ρ} =
        ⋃ θ ∈ Icc (-θp) (-θm), {ξ : ℂ | cexp (-(θ * I)) * ξ ∈ borelStrip ρ} := by
      ext ξ; simp
    rw [this]; exact isOpen_biUnion fun θ _ ↦ isOpen_rot_borelStrip θ _
  refine ⟨borelConj Bh, ρ, C, K, hρ, (differentiableOn_borelConj hU hd).mono ?_, ?_,
    hasSum_conj_borel n77_q16_a0_real hs⟩
  · rintro ξ ⟨θ, hθ, hξ⟩
    refine ⟨-θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, ?_⟩
    rw [conj_mem_rot_borelStrip]; exact hξ
  · intro θ hθ r hr0
    have h1 := hb (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ r hr0
    unfold borelConj
    rw [Complex.norm_conj, map_mul, Complex.conj_ofReal, conj_exp_mul_I]
    exact h1

/-- **v280 Theorem 317 (1) for `ψ₀*`** (`Φ₀`, coefficients `a⁰_k`): there is `R > 0` such that for
all Borel continuations along the directions and every `t ∈ C_R(−19°) ∩ C_R(−16°)`,
`𝒮_{−19°}[B₀](t) − 𝒮_{−16°}[B₀](t) = q^{1/2}PI(b + 1/(2b))` (`x = it/2π`), which is
`−i q^{1/4}(κ/2)𝓑₁` when `Re t > 0`; for `t ∈ C_R(16°) ∩ C_R(19°)` the jump
`𝒮_{16°}[B₀](t) − 𝒮_{19°}[B₀](t)` is `−conj(q^{1/2}PI(b + 1/(2b))(t̄))`; the overlaps contain
all `0 < t < R cos 19°`, and the first one all `t = −2πix` with `0 < 2πx < R sin 16°`;
`I(b + 1/(2b)) ≠ 0` for small real `x > 0`; and `B₀` has no continuation of exponential type to a
neighbourhood of `[−19°, −16°]` nor of `[16°, 19°]`.
Scope: `I` off the real axis is the cut-plane state integral `n33_FI`; the `𝓑₁` form is stated
for `Re t > 0`; "at least one singularity in the open wedge" is the non-existence of a
continuation of exponential type to a neighbourhood of the closed wedge; the non-vanishing for
small `t > 0` (via v279 Theorem 313) is not covered.
[formalises: v280 Theorem 317 (1, the ψ₀* part)] -/
theorem n77_q16_thm317_one_psi0 :
    (∃ R : ℝ, 0 < R ∧ n77_q16_Jump0 R (n77_m9_deg (-19)) (n77_m9_deg (-16)) n77_q16_V0 ∧
      n77_q16_Jump0 R (n77_m9_deg 16) (n77_m9_deg 19) (fun t ↦ -conj (n77_q16_V0 (conj t))) ∧
      (∀ s : ℝ, 0 < s → s < R * Real.cos (n77_m9_deg 19) →
        (s : ℂ) ∈ n77_q13_ovl R (n77_m9_deg (-19)) (n77_m9_deg (-16)) ∧
        (s : ℂ) ∈ n77_q13_ovl R (n77_m9_deg 16) (n77_m9_deg 19)) ∧
      (∀ x : ℝ, 0 < x → 2 * π * x < R * Real.sin (n77_m9_deg 16) →
        n62_s_t x ∈ n77_q13_ovl R (n77_m9_deg (-19)) (n77_m9_deg (-16)))) ∧
    (∀ t : ℂ, 0 < t.re → n77_q16_V0 t = -I * qOf (I * t / (2 * π) / 4) *
      (n24_kappa (I * t / (2 * π)) / 2) * n24_B1 (I * t / (2 * π))) ∧
    (∃ x₂ : ℝ, 0 < x₂ ∧ ∀ x : ℝ, 0 < x → x ≤ x₂ →
      n29_FI (π / 18) x (z9_b x + 1 / (2 * z9_b x)) ≠ 0) ∧
    n77_q16_NoCont0 (n77_m9_deg (-19)) (n77_m9_deg (-16)) ∧
    n77_q16_NoCont0 (n77_m9_deg 16) (n77_m9_deg 19) := by
  have hpi := Real.pi_pos
  have e1 : -n77_m9_deg (-16) = n77_m9_deg 16 := by unfold n77_m9_deg; push_cast; ring
  have e2 : -n77_m9_deg (-19) = n77_m9_deg 19 := by unfold n77_m9_deg; push_cast; ring
  obtain ⟨R, hR, hJ⟩ := n77_q16_jump0
  have hJr := n77_q16_jump0_refl hJ
  rw [e1, e2] at hJr
  have hNr := n77_q16_nocont0_refl n77_q16_nocont0
  rw [e1, e2] at hNr
  refine ⟨⟨R, hR, hJ, hJr, fun s hs hsR ↦ ?_, fun x hx hxR ↦ ?_⟩, fun t ht ↦ ?_, n77_q16_FI0_ne,
    n77_q16_nocont0, hNr⟩
  · have c1 : Real.cos (n77_m9_deg 19) ≤ Real.cos (n77_m9_deg 16) :=
      n77_q15_cos_le (by norm_num) (by norm_num) (by norm_num)
    have n1 : Real.cos (n77_m9_deg (-19)) = Real.cos (n77_m9_deg 19) := by
      rw [← Real.cos_neg]; congr 1
    have n2 : Real.cos (n77_m9_deg (-16)) = Real.cos (n77_m9_deg 16) := by
      rw [← Real.cos_neg]; congr 1
    have l16 : s < R * Real.cos (n77_m9_deg 16) :=
      hsR.trans_le (mul_le_mul_of_nonneg_left c1 hR.le)
    exact ⟨⟨n77_q15_pos_mem hR hs (by rw [n1]; exact hsR),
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
  · have him : 0 < (I * t / (2 * π)).im := by
      have : (I * t / (2 * π)).im = t.re / (2 * π) := by
        rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im,
          mul_im, I_re, I_im]
        ring
      rw [this]; positivity
    rw [n77_q16_V0]; exact n77_q16_PI_B1 him

/-- **v280 Theorem 317 (1)** without the non-vanishing at small `t > 0`: the `ψ₁*` part
(`n77_q15_thm317_one_psi1`) and the `ψ₀*` part (`n77_q16_thm317_one_psi0`).
Scope: as in the two parts; the claim `PI(1/(2b)) ≠ 0`, `q^{1/2}PI(b + 1/(2b)) ≠ 0` for small
`t > 0` (`arg x = 90°`, via v279 Theorem 313 and analytic continuation in the text) is not
covered; the singularities in the wedges are derived from the non-vanishing at small real `x > 0`.
[formalises: v280 Theorem 317 (1, except the non-vanishing for small t > 0)] -/
theorem n77_q16_thm317_one :
    (n77_q15_T317h ∧
    (∀ t : ℂ, 0 < t.re → n33_P (I * t / (2 * π)) *
      n33_FI (I * t / (2 * π)) (1 / (2 * z9_b (I * t / (2 * π)))) =
        n24_kappa (I * t / (2 * π)) / 2 * n24_B2 (I * t / (2 * π))) ∧
    (∃ x₂ : ℝ, 0 < x₂ ∧ ∀ x : ℝ, 0 < x → x ≤ x₂ →
      n29_FI (π / 18) x (((1 / 2 : ℝ) : ℂ) / z9_b x) ≠ 0) ∧
    n77_q13_NoCont (1 / 2) (n77_m9_deg (-19)) (n77_m9_deg (-16)) ∧
    n77_q13_NoCont (1 / 2) (n77_m9_deg 16) (n77_m9_deg 19)) ∧
    ((∃ R : ℝ, 0 < R ∧ n77_q16_Jump0 R (n77_m9_deg (-19)) (n77_m9_deg (-16)) n77_q16_V0 ∧
      n77_q16_Jump0 R (n77_m9_deg 16) (n77_m9_deg 19) (fun t ↦ -conj (n77_q16_V0 (conj t))) ∧
      (∀ s : ℝ, 0 < s → s < R * Real.cos (n77_m9_deg 19) →
        (s : ℂ) ∈ n77_q13_ovl R (n77_m9_deg (-19)) (n77_m9_deg (-16)) ∧
        (s : ℂ) ∈ n77_q13_ovl R (n77_m9_deg 16) (n77_m9_deg 19)) ∧
      (∀ x : ℝ, 0 < x → 2 * π * x < R * Real.sin (n77_m9_deg 16) →
        n62_s_t x ∈ n77_q13_ovl R (n77_m9_deg (-19)) (n77_m9_deg (-16)))) ∧
    (∀ t : ℂ, 0 < t.re → n77_q16_V0 t = -I * qOf (I * t / (2 * π) / 4) *
      (n24_kappa (I * t / (2 * π)) / 2) * n24_B1 (I * t / (2 * π))) ∧
    (∃ x₂ : ℝ, 0 < x₂ ∧ ∀ x : ℝ, 0 < x → x ≤ x₂ →
      n29_FI (π / 18) x (z9_b x + 1 / (2 * z9_b x)) ≠ 0) ∧
    n77_q16_NoCont0 (n77_m9_deg (-19)) (n77_m9_deg (-16)) ∧
    n77_q16_NoCont0 (n77_m9_deg 16) (n77_m9_deg 19)) :=
  ⟨n77_q15_thm317_one_psi1, n77_q16_thm317_one_psi0⟩

end MockTheta.N77
