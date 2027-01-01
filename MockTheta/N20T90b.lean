module

public import MockTheta.N20T90P51
import Mathlib.Tactic

/-!
# Theorem 90 (b) (v89): the two regularised sums solve the equation of the member `E = −1`

Notation of `MockTheta.N20T90`, `MockTheta.N20T90P51`. Results:

* `n20_lam_div`: (λ1) of v89, `λ(t/B) = λ(t) + 1`;
* `n20c_differentiableAt_R`: `z ↦ R_μ(z)` is holomorphic off the poles;
* `n20c_hasDerivAt_R_dir`: `μ ↦ R_μ(z)` is differentiable, with
  `∂_μR_μ = −J⁵·j(−μ²z)·ρ(1/z)/(j(−μz)²·j(μ)²)` (from Lemma P51 (ii) at `E = −1`);
* `n20_theorem90_b`: `L₋₁𝒢̃_μ = 1` and `L₋₁𝒰_μ = 1`.
-/

@[expose] public section

namespace MockTheta.N20

open Finset Filter Topology QSeries.AppellLerch QSeries.Identities QSeries.Analytic
  MockTheta.N14 MockTheta.V89

variable {B μ : ℂ}

/-! ### (λ1) -/

/-- (λ1) of v89: `λ(t/B) = λ(t) + 1` for `t ∉ B^ℤ`. -/
theorem n20_lam_div (hB0 : B ≠ 0) (hB : ‖B‖ < 1) {t : ℂ} (ht : t ≠ 0)
    (hj : jTheta B t ≠ 0) : n20_lam B (t / B) = n20_lam B t + 1 := by
  have htB : t / B ≠ 0 := div_ne_zero ht hB0
  have e : B * (t / B) = t := by field_simp
  have hd : HasDerivAt (jTheta B) (deriv (jTheta B) t) (B * (t / B)) := by
    rw [e]; exact (differentiableAt_jTheta hB ht).hasDerivAt
  have h1 : HasDerivAt (fun w : ℂ ↦ jTheta B (B * w)) (deriv (jTheta B) t * (B * 1)) (t / B) :=
    hd.comp (t / B) ((hasDerivAt_id' (t / B)).const_mul B)
  have h2 := ((hasDerivAt_id' (t / B)).fun_mul h1).fun_neg
  have hev : jTheta B =ᶠ[𝓝 (t / B)] fun w ↦ -(w * jTheta B (B * w)) := by
    filter_upwards [eventually_ne_nhds htB] with w hw
    rw [jTheta_mul_q hB0 hB hw]
    field_simp
  have h3 := h2.congr_of_eventuallyEq hev
  have h4 := jTheta_mul_q hB0 hB htB
  rw [e] at h4
  have h5 : jTheta B (t / B) = -(t / B * jTheta B t) := by
    rw [h4]; field_simp
  rw [n20_lam, n20_lam, h3.deriv, e, h5]
  field_simp
  ring

/-! ### Holomorphy in `z` -/

/-- `z ↦ N(E, z)` is holomorphic on `ℂ ∖ {0}`. -/
theorem n20c_differentiableOn_KNum (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (E : ℂ) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) : DifferentiableOn ℂ (n20c_KNum B E μ) {0}ᶜ := by
  obtain ⟨M, hM0, hM⟩ := n20c_exists_norm_phiHat_le hB0 hB hμ0 hμ ‖E‖
  intro z₀ hz₀
  have hz₀' : z₀ ≠ 0 := hz₀
  have hr : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀'
  set U : Set ℂ := {z | ‖z₀‖ / 2 < ‖z‖ ∧ ‖z‖ < 2 * ‖z₀‖} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hzU : z₀ ∈ U := ⟨by linarith, by linarith⟩
  have hU0 : ∀ z ∈ U, z ≠ 0 := fun z hz ↦ norm_pos_iff.mp ((by positivity : (0:ℝ) < ‖z₀‖ / 2).trans
    hz.1)
  have ha : μ * (z₀ / 2) ≠ 0 := mul_ne_zero hμ0 (div_ne_zero hz₀' two_ne_zero)
  have hb : μ * (2 * z₀) ≠ 0 := mul_ne_zero hμ0 (mul_ne_zero two_ne_zero hz₀')
  have hsum := ((n20_summable_tri hB0 hB ha).add (n20_summable_tri hB0 hB hb)).mul_left M
  have hd : DifferentiableOn ℂ (n20c_KNum B E μ) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsum (fun n ↦ ?_) hUo fun n z hz ↦ ?_
    · intro z hz
      have hμz : μ * z ≠ 0 := mul_ne_zero hμ0 (hU0 z hz)
      exact (((differentiableAt_id.const_mul μ).zpow (Or.inl hμz)).const_mul _).const_mul _
        |>.differentiableWithinAt
    · have hμn : 0 < ‖μ‖ := norm_pos_iff.mpr hμ0
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr (hU0 z hz)
      rw [norm_mul, norm_mul, norm_zpow, norm_zpow, norm_mul]
      refine mul_le_mul (hM E le_rfl _) ?_ (by positivity) hM0
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_ofNat]
      rcases le_or_gt 0 n with hn | hn
      · have h1 : (‖μ‖ * ‖z‖) ^ (-n) ≤ (‖μ‖ * (‖z₀‖ / 2)) ^ (-n) := by
          rw [zpow_neg, zpow_neg]
          exact inv_anti₀ (by positivity)
            (zpow_le_zpow_left₀ hn (by positivity) (by nlinarith [hz.1]))
        have h2 : (0 : ℝ) ≤ (‖μ‖ * (2 * ‖z₀‖)) ^ (-n) := by positivity
        linarith
      · have h1 : (‖μ‖ * ‖z‖) ^ (-n) ≤ (‖μ‖ * (2 * ‖z₀‖)) ^ (-n) :=
          zpow_le_zpow_left₀ (by omega) (by positivity) (by nlinarith [hz.2])
        have h2 : (0 : ℝ) ≤ (‖μ‖ * (‖z₀‖ / 2)) ^ (-n) := by positivity
        linarith
  exact ((hd z₀ hzU).differentiableAt (hUo.mem_nhds hzU)).differentiableWithinAt

/-- `w ↦ j(f(w))` is differentiable where `f` is and `f ≠ 0`. -/
theorem n20c_differentiableAt_jTheta_comp (hB : ‖B‖ < 1) {f : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℂ f x) (h0 : f x ≠ 0) :
    DifferentiableAt ℂ (fun w ↦ jTheta B (f w)) x :=
  (differentiableAt_jTheta hB h0).comp x hf

/-- `z ↦ K(z; μ, E)` is holomorphic off the poles. -/
theorem n20c_differentiableAt_K (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (E : ℂ) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (μ * z) ≠ 0) :
    DifferentiableAt ℂ (n20_K B E μ) z := by
  have hN : DifferentiableAt ℂ (n20c_KNum B E μ) z :=
    ((n20c_differentiableOn_KNum hB0 hB E hμ0 hμ) z hz).differentiableAt
      (isOpen_compl_singleton.mem_nhds hz)
  have hΘ : DifferentiableAt ℂ (fun w ↦ jTheta B (-(μ * w))) z :=
    n20c_differentiableAt_jTheta_comp hB (differentiableAt_id.const_mul μ).neg
      (neg_ne_zero.mpr (mul_ne_zero hμ0 hz))
  have h : DifferentiableAt ℂ (fun w ↦ n20c_KNum B E μ w / (w * jTheta B (-(μ * w)))) z :=
    hN.fun_div (differentiableAt_id.fun_mul hΘ) (mul_ne_zero hz hθ)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hz] with w hw
  exact n20c_K_eq_div hB0 hB E hμ0 hw

/-- `z ↦ R_μ(z)` is holomorphic off the poles. -/
theorem n20c_differentiableAt_R (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (μ * z) ≠ 0) :
    DifferentiableAt ℂ (n20_R B μ) z :=
  (n20c_differentiableAt_K hB0 hB (-1) hμ0 hμ hz hθ).div_const _

/-- `θ₁(c·z/B) ≠ 0` if `θ₁(cz) ≠ 0`. -/
theorem n20c_theta_div_ne (hB0 : B ≠ 0) (hB : ‖B‖ < 1) {c z : ℂ} (hc : c ≠ 0) (hz : z ≠ 0)
    (h : n20_theta B (c * z) ≠ 0) : n20_theta B (c * (z / B)) ≠ 0 := by
  rw [← mul_div_assoc, n20_theta_div hB0 hB (mul_ne_zero hc hz)]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero hc hz) hB0) h

/-! ### Lemma P62 for `R_μ` -/

/-- Lemma P62 of v89 for `u = R_μ` and the `q`-logarithm `λ(−cz)`:
`L₋₁[(z∂_z + λ(−cz))R_μ] = (z/B²)σ²R_μ`. -/
theorem n20c_L_log (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ B ^ k)
    {c : ℂ} (hc : c ≠ 0) {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (μ * z) ≠ 0)
    (hθc : n20_theta B (c * z) ≠ 0) :
    ve_L B (fun w ↦ w * deriv (n20_R B μ) w + n20_lam B (-(c * w)) * n20_R B μ w) z =
      z / B ^ 2 * n20_R B μ (z / B ^ 2) := by
  set U : Set ℂ := {w | w ≠ 0 ∧ n20_theta B (μ * w) ≠ 0 ∧ n20_theta B (c * w) ≠ 0} with hUdef
  have hUo : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨hw, h1, h2⟩
    have c1 : ContinuousAt (fun w ↦ jTheta B (-(μ * w))) w :=
      (n20c_differentiableAt_jTheta_comp hB (differentiableAt_id.const_mul μ).neg
        (neg_ne_zero.mpr (mul_ne_zero hμ0 hw))).continuousAt
    have c2 : ContinuousAt (fun w ↦ jTheta B (-(c * w))) w :=
      (n20c_differentiableAt_jTheta_comp hB (differentiableAt_id.const_mul c).neg
        (neg_ne_zero.mpr (mul_ne_zero hc hw))).continuousAt
    filter_upwards [eventually_ne_nhds hw, c1.eventually_ne h1, c2.eventually_ne h2]
      with x hx1 hx2 hx3
    exact ⟨hx1, hx2, hx3⟩
  have hσ : ∀ w ∈ U, w / B ∈ U := fun w hw ↦
    ⟨div_ne_zero hw.1 hB0, n20c_theta_div_ne hB0 hB hμ0 hw.1 hw.2.1,
      n20c_theta_div_ne hB0 hB hc hw.1 hw.2.2⟩
  have hu : DifferentiableOn ℂ (n20_R B μ) U := fun w hw ↦
    (n20c_differentiableAt_R hB0 hB hμ0 hμ hw.1 hw.2.1).differentiableWithinAt
  have hL : ∀ w ∈ U, ve_L B (n20_R B μ) w = 0 := fun w hw ↦
    n20c_L_R hB0 hB hμ0 hμ hw.1 hw.2.1
  have hℓ : ∀ w ∈ U, (fun w ↦ n20_lam B (-(c * w))) (w / B) =
      (fun w ↦ n20_lam B (-(c * w))) w + 1 := fun w hw ↦ by
    change n20_lam B (-(c * (w / B))) = n20_lam B (-(c * w)) + 1
    rw [show -(c * (w / B)) = -(c * w) / B by ring]
    exact n20_lam_div hB0 hB (neg_ne_zero.mpr (mul_ne_zero hc hw.1)) hw.2.2
  exact lemmaP62 hB0 hUo hσ hu hL hℓ ⟨hz, hθ, hθc⟩

/-- `L₋₁𝒰_μ = 1` off the poles. -/
theorem n20c_L_U (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ B ^ k)
    {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (μ * z) ≠ 0) : ve_L B (n20_U B μ) z = 1 := by
  have h1 := n20c_L_K1 hB0 hB hμ0 hμ hz hθ
  have h2 := n20c_L_log hB0 hB hμ0 hμ hμ0 hz hθ hθ
  have h3 := n20c_L_R hB0 hB hμ0 hμ hz hθ
  simp only [ve_L, n20_U] at h1 h2 h3 ⊢
  linear_combination h1 - h2 + (n20_lam B μ - 1 / 2) * h3

/-! ### The derivative in the direction -/

/-- The conditions on a direction are open. -/
theorem n20c_eventually_dir (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) {w : ℂ} (hw : w ≠ 0) (hθ : n20_theta B (μ * w) ≠ 0) :
    ∀ᶠ m in 𝓝 μ, m ≠ 0 ∧ (∀ k : ℤ, m ≠ B ^ k) ∧ n20_theta B (m * w) ≠ 0 := by
  have c1 : ContinuousAt (jTheta B) μ := (differentiableAt_jTheta hB hμ0).continuousAt
  have c2 : ContinuousAt (fun m ↦ jTheta B (-(m * w))) μ :=
    (n20c_differentiableAt_jTheta_comp hB (differentiableAt_id.mul_const w).neg
      (neg_ne_zero.mpr (mul_ne_zero hμ0 hw))).continuousAt
  filter_upwards [eventually_ne_nhds hμ0, c1.eventually_ne (jTheta_ne_zero hB0 hB hμ0 hμ),
    c2.eventually_ne hθ] with m h1 h2 h3
  exact ⟨h1, fun k h ↦ h2 (by rw [h, jTheta_zpow hB0 hB]), h3⟩

/-- `j′(1) = −(B; B)∞³`. -/
theorem n20c_hasDerivAt_jTheta_one (hB : ‖B‖ < 1) :
    HasDerivAt (jTheta B) (-(qPochhammerInf B B ^ 3)) 1 := by
  have h := ((hasDerivAt_id' (1 : ℂ)).const_sub 1).fun_mul
    (differentiableAt_jThetaHat hB one_ne_zero).hasDerivAt
  have e : jTheta B = fun z ↦ (1 - z) * jThetaHat B z := funext fun z ↦ jTheta_eq hB z
  rw [e]
  convert h using 1
  rw [jThetaHat_one]
  ring

/-- `μ ↦ R_μ(z)` is differentiable off the poles, with
`∂_μR_μ(z) = −J⁵·j(−μ²z)·ρ(1/z)/(j(−μz)²·j(μ)²)`. -/
theorem n20c_hasDerivAt_R_dir (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) {w : ℂ} (hw : w ≠ 0) (hθ : n20_theta B (μ * w) ≠ 0) :
    HasDerivAt (fun m ↦ n20_R B m w)
      (-(qPochhammerInf B B ^ 5 * jTheta B (-(μ * μ * w)) * n20_rho B (1 / w) /
        (jTheta B (-(μ * w)) ^ 2 * jTheta B μ ^ 2))) μ := by
  have hJ := qPochhammerInf_self_ne_zero hB
  have hj1 : jTheta B (-(μ * w)) ≠ 0 := hθ
  have hj3 := jTheta_ne_zero hB0 hB hμ0 hμ
  obtain ⟨G, hGdef⟩ : ∃ G : ℂ → ℂ, G = fun m ↦ μ * qPochhammerInf B B ^ 3 *
      jTheta B (-(m * μ * w)) /
        (jTheta B (-(m * w)) * jTheta B (-(μ * w)) * jTheta B m * jTheta B μ) := ⟨_, rfl⟩
  have hG : DifferentiableAt ℂ G μ := by
    rw [hGdef]
    refine DifferentiableAt.fun_div ?_ ?_ ?_
    · exact (n20c_differentiableAt_jTheta_comp hB
        ((differentiableAt_id.mul_const μ).mul_const w).neg
        (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hμ0 hμ0) hw))).const_mul _
    · exact (((n20c_differentiableAt_jTheta_comp hB (differentiableAt_id.mul_const w).neg
        (neg_ne_zero.mpr (mul_ne_zero hμ0 hw))).mul_const _).fun_mul
          (differentiableAt_jTheta hB hμ0)).mul_const _
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hj1 hj1) hj3) hj3
  have hGμ : G μ = μ * qPochhammerInf B B ^ 3 * jTheta B (-(μ * μ * w)) /
      (jTheta B (-(μ * w)) * jTheta B (-(μ * w)) * jTheta B μ * jTheta B μ) := by rw [hGdef]
  have hjq : HasDerivAt (fun m : ℂ ↦ jTheta B (m / μ))
      (-(qPochhammerInf B B ^ 3) * (1 / μ)) μ := by
    have hj'' : HasDerivAt (jTheta B) (-(qPochhammerInf B B ^ 3)) (μ / μ) := by
      rw [div_self hμ0]; exact n20c_hasDerivAt_jTheta_one hB
    exact HasDerivAt.comp (h := fun m : ℂ ↦ m / μ) μ hj'' ((hasDerivAt_id' μ).div_const μ)
  have hX := hjq.fun_mul hG.hasDerivAt
  have hev : (fun m ↦ n20_R B m w) =ᶠ[𝓝 μ] fun m ↦ n20_R B μ w +
      jTheta B (m / μ) * G m * (n20_rho B (1 / w) / qPochhammerInf B B) := by
    filter_upwards [n20c_eventually_dir hB0 hB hμ0 hμ hw hθ] with m ⟨hm0, hm, hmθ⟩
    have h := n20c_K_sub hB0 hB (-1) hm0 hm hμ0 hμ hw hmθ hθ
    rw [neg_neg] at h
    have h' : n20_K B (-1) m w = n20_K B (-1) μ w +
        μ * qPochhammerInf B B ^ 3 * jTheta B (m / μ) * jTheta B (-(m * μ * w)) /
          (jTheta B (-(m * w)) * jTheta B (-(μ * w)) * jTheta B m * jTheta B μ) *
          n20_rho B (1 / w) := by linear_combination h
    simp only [n20_R]
    rw [h', hGdef]
    ring
  have hfin := ((hX.mul_const (n20_rho B (1 / w) / qPochhammerInf B B)).const_add
    (n20_R B μ w)).congr_of_eventuallyEq hev
  convert hfin using 1
  rw [div_self hμ0, jTheta_one hB, hGμ]
  generalize jTheta B (-(μ * w)) = j1 at hj1 ⊢
  generalize jTheta B μ = j3 at hj3 ⊢
  generalize jTheta B (-(μ * μ * w)) = j5
  field_simp
  ring

/-- `L₋₁(∂_μR_μ) = 0` off the poles. -/
theorem n20c_L_dR (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ B ^ k)
    {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (μ * z) ≠ 0) :
    ve_L B (fun w ↦ deriv (fun m ↦ n20_R B m w) μ) z = 0 := by
  have hz1 : z / B ≠ 0 := div_ne_zero hz hB0
  have hz2 : z / B ^ 2 ≠ 0 := div_ne_zero hz (pow_ne_zero 2 hB0)
  have hθ1 := n20c_theta_div_ne hB0 hB hμ0 hz hθ
  have hθ2 : n20_theta B (μ * (z / B ^ 2)) ≠ 0 := by
    have := n20c_theta_div_ne hB0 hB hμ0 hz1 hθ1
    rwa [div_div, ← pow_two] at this
  have d0 := n20c_hasDerivAt_R_dir hB0 hB hμ0 hμ hz hθ
  have d1 := n20c_hasDerivAt_R_dir hB0 hB hμ0 hμ hz1 hθ1
  have d2 := n20c_hasDerivAt_R_dir hB0 hB hμ0 hμ hz2 hθ2
  have hL := (d0.fun_sub (d1.const_mul (z / B))).fun_add (d2.const_mul (z / B ^ 2))
  have h0 : HasDerivAt (fun m ↦ n20_R B m z - z / B * n20_R B m (z / B) +
      z / B ^ 2 * n20_R B m (z / B ^ 2)) 0 μ :=
    (hasDerivAt_const μ (0 : ℂ)).congr_of_eventuallyEq (by
      filter_upwards [n20c_eventually_dir hB0 hB hμ0 hμ hz hθ] with m ⟨hm0, hm, hmθ⟩
      exact n20c_L_R hB0 hB hm0 hm hz hmθ)
  have key := hL.unique h0
  simp only [ve_L]
  rw [d0.deriv, d1.deriv, d2.deriv]
  exact key

/-- `L₋₁𝒢̃_μ = 1` off the poles and off the lattice. -/
theorem n20c_L_Gt (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ B ^ k)
    {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (μ * z) ≠ 0) (hz1 : n20_theta B z ≠ 0) :
    ve_L B (n20_Gt B μ) z = 1 := by
  have h1 := n20c_L_K1 hB0 hB hμ0 hμ hz hθ
  have h2 := n20c_L_log hB0 hB hμ0 hμ one_ne_zero hz hθ (by rwa [one_mul])
  have h3 := n20c_L_dR hB0 hB hμ0 hμ hz hθ
  simp only [ve_L, n20_Gt, one_mul] at h1 h2 h3 ⊢
  linear_combination h1 - h2 + μ * h3

/-- **Theorem 90 (b)** (v89): for every direction `μ ∉ B^ℤ`, `L₋₁𝒢̃_μ = 1` and `L₋₁𝒰_μ = 1`.

Scope: `B, μ, z ∈ ℂ`, `0 < |B| < 1`, `μ ≠ 0`, `μ ∉ B^ℤ`; pointwise in `z`, for `z ≠ 0` off the
spiral of the direction, `θ₁(μz) ≠ 0` (`n20_theta`), and for `𝒢̃_μ` also off the lattice,
`θ₁(z) ≠ 0` (there `λ(−z)` has its poles; by (c) of the text `𝒢̃_μ` has no poles on the spiral,
which is not used or proved here). `𝒢̃_μ`, `𝒰_μ` are `n20_Gt`, `n20_U`: the definitions of v89
with `K₁`, `R_μ` as `n20_K1`, `n20_R`, `λ` as `n20_lam` (`t·j′(t)/j(t)` with `deriv`), and
`z∂_z`, `μ∂_μ` as `deriv` in `z` and in `μ`. `L₋₁` is `MockTheta.V89.ve_L`:
`L₋₁u(z) = u(z) − (z/B)u(z/B) + (z/B²)u(z/B²)`.
[formalises: v89 Theorem 90 (b)] -/
theorem n20_theorem90_b (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ B ^ k)
    {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (μ * z) ≠ 0) :
    (n20_theta B z ≠ 0 → ve_L B (n20_Gt B μ) z = 1) ∧ ve_L B (n20_U B μ) z = 1 :=
  ⟨fun hz1 ↦ n20c_L_Gt hB0 hB hμ0 hμ hz hθ hz1, n20c_L_U hB0 hB hμ0 hμ hz hθ⟩

end MockTheta.N20
