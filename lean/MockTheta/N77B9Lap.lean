module

public import MockTheta.N77B9Pf
public import MockTheta.LemmaP190
import Mathlib.Tactic

/-!
# v231 Observation M96 (b): Laplace's method at the saddle to second order (`m = 1`)

On the line `Im X = y*` through the saddle `X* = −log w` of `V_α`, at `m = 1`, `ζ = 1`: by
`N77B9Pf`, `e^{−V_α(X* + v)/t}F_z((X* + v)/t) = P(t)·𝔞(X* + v)·e^{E(t, −e^{−X*−v})}`, and
`E = t·g₁ + O(t³)` with `g₁(X) = y/(12(1 − y))`, `y = −e^{−X}` (`n77_b9_g1`). Lemma P190 of v190
(`laplace_bound_J` with `J = 2`) applied to the amplitude `𝔞₀ + τ𝔞₁` (`𝔞₀ = 𝔞(X* + v)`,
`𝔞₁ = 𝔞₀g₁`, `n77_b9_am`), together with `|e^E − 1 − tg₁| = O(t²)` on the window, gives

`∫_{(s*−δ)/t}^{(s*+δ)/t} F_z(x + iy*/t) dx = t⁻¹e^{V_α(X*)/t}P(t)((2πt/β)^{1/2}(c₀ + c₁t) + e)`,
`|e| ≤ Ct^{5/2}`, with `c_j = lapCoef Ψ β 𝔞 j` (`n77_b9_window`).
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.V189 MockTheta.V190 MockTheta.Z8 MockTheta.Z10 QSeries.Analytic

/-- `g₁(X) = y/(12(1 − y))`, `y = −e^{−X}`. -/
def n77_b9_g1 (X : ℂ) : ℂ := -cexp (-X) / (1 - -cexp (-X)) / 12

/-- The amplitudes `𝔞₀(v) = 𝔞(X* + v)`, `𝔞₁ = 𝔞₀·g₁(X* + v)`, `𝔞_k = 0` for `k ≥ 2`. -/
def n77_b9_am (Xs : ℂ) : ℕ → ℂ → ℂ
  | 0 => fun v ↦ z8_a 1 1 0 (Xs + v)
  | 1 => fun v ↦ z8_a 1 1 0 (Xs + v) * n77_b9_g1 (Xs + v)
  | _ => fun _ ↦ 0

/-- The amplitude `𝔞₀(v) + τ𝔞₁(v)`. -/
def n77_b9_A1 (Xs : ℂ) (v : ℝ) (τ : ℂ) : ℂ := n77_b9_am Xs 0 v + τ * n77_b9_am Xs 1 v

lemma n77_b9_one_add_ne {X : ℂ} (hX : 0 < X.re) : 1 - -cexp (-X) ≠ 0 := by
  intro h
  have h1 : cexp (-X) = -1 := by linear_combination h
  have := congrArg norm h1
  rw [Complex.norm_exp, norm_neg, norm_one, Real.exp_eq_one_iff] at this
  simp at this; linarith

lemma n77_b9_differentiableAt_g1 {X : ℂ} (hX : 0 < X.re) : DifferentiableAt ℂ n77_b9_g1 X := by
  have h := n77_b9_one_add_ne hX
  unfold n77_b9_g1
  have : DifferentiableAt ℂ (fun X : ℂ ↦ -cexp (-X) / (1 - -cexp (-X))) X :=
    DifferentiableAt.div (by fun_prop) (by fun_prop) h
  exact this.div_const _

lemma n77_b9_differentiableAt_am (Xs : ℂ) (k : ℕ) {v : ℂ} (hv : 0 < (Xs + v).re) :
    DifferentiableAt ℂ (n77_b9_am Xs k) v := by
  have ha : DifferentiableAt ℂ (fun v ↦ z8_a 1 1 0 (Xs + v)) v :=
    (z8_differentiableAt_a one_pos (by simp) 0 hv).comp v
      ((differentiableAt_const _).add differentiableAt_id)
  match k with
  | 0 => exact ha
  | 1 =>
    exact ha.mul ((n77_b9_differentiableAt_g1 hv).comp v
      ((differentiableAt_const _).add differentiableAt_id))
  | k + 2 => exact differentiableAt_const _

lemma n77_b9_sum_am (Xs : ℂ) (v τ : ℂ) (K : ℕ) :
    ∑ k ∈ range (K + 2), n77_b9_am Xs k v * τ ^ k =
      n77_b9_am Xs 0 v + τ * n77_b9_am Xs 1 v := by
  induction K with
  | zero => simp [Finset.sum_range_succ]; ring
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    simp [n77_b9_am]

/-- The second-order expansion of the amplitude on the window: for `X = X* + v` with
`Re X ≥ s₁ > 0`, `|e^{E(t, −e^{−X})} − 1 − tg₁(X)| ≤ Ct²`. -/
lemma n77_b9_expE_sub {s₁ : ℝ} (hs₁ : 0 < s₁) :
    ∃ C, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ X : ℂ, s₁ ≤ X.re →
      ‖cexp (n77_b9_E t (-cexp (-X))) - 1 - t * n77_b9_g1 X‖ ≤ C * t ^ 2 := by
  set c := Real.exp (-s₁) with hcd
  have hc : c < 1 := by rw [hcd, Real.exp_lt_one_iff]; linarith
  have hc0 : 0 < c := Real.exp_pos _
  set K := n77_b9_Kc c / 100
  have hK : 0 ≤ K := by
    have := n77_b9_summable_Kc hc0.le hc
    exact div_nonneg (tsum_nonneg fun n ↦ by positivity) (by norm_num)
  set G := c / (1 - c) / 12
  have hG : 0 ≤ G := by have : 0 < 1 - c := by linarith
                        positivity
  set B := G + K
  refine ⟨K + B ^ 2 * Real.exp B, fun t ht ht1 X hX ↦ ?_⟩
  set y := -cexp (-X) with hyd
  have hy : ‖y‖ ≤ c := by
    rw [hyd, norm_neg, Complex.norm_exp, hcd]; gcongr; simp; linarith
  obtain ⟨-, hE⟩ := n77_b9_E_bound ht hc hy
  set E := n77_b9_E t y
  have hg : t / 12 * (y / (1 - y)) = t * n77_b9_g1 X := by
    rw [n77_b9_g1, ← hyd]; push_cast; ring
  rw [hg] at hE
  have hg1 : ‖n77_b9_g1 X‖ ≤ G := by
    rw [n77_b9_g1, ← hyd, norm_div, norm_div, Complex.norm_ofNat]
    have h1 : 1 - c ≤ ‖1 - y‖ := by
      have := norm_sub_norm_le (1 : ℂ) y
      rw [norm_one] at this; linarith
    have h1c : 0 < 1 - c := by linarith
    calc ‖y‖ / ‖1 - y‖ / 12 ≤ c / (1 - c) / 12 := by gcongr
      _ = G := rfl
  have ht3 : t ^ 3 ≤ t ^ 2 := by
    have : t ^ 3 = t ^ 2 * t := by ring
    rw [this]; nlinarith [sq_nonneg t]
  have hE' : ‖E - t * n77_b9_g1 X‖ ≤ K * t ^ 2 := by
    refine hE.trans ?_
    calc n77_b9_Kc c * (t ^ 3 / 100) = K * t ^ 3 := by ring
      _ ≤ K * t ^ 2 := by gcongr
  have hEn : ‖E‖ ≤ B * t := by
    have h1 : ‖t * n77_b9_g1 X‖ ≤ G * t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      nlinarith [norm_nonneg (n77_b9_g1 X)]
    have h2 : K * t ^ 2 ≤ K * t := by gcongr; nlinarith
    calc ‖E‖ = ‖(E - t * n77_b9_g1 X) + t * n77_b9_g1 X‖ := by ring_nf
      _ ≤ ‖E - t * n77_b9_g1 X‖ + ‖t * n77_b9_g1 X‖ := norm_add_le _ _
      _ ≤ K * t + G * t := by linarith
      _ = B * t := by ring
  have hEB : ‖E‖ ≤ B := hEn.trans (by nlinarith [show 0 ≤ B by positivity])
  have h3 := norm_exp_sub_one_sub_le E
  have h4 : ‖E‖ ^ 2 * Real.exp ‖E‖ ≤ B ^ 2 * Real.exp B * t ^ 2 := by
    have : ‖E‖ ^ 2 ≤ (B * t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hEn 2
    calc ‖E‖ ^ 2 * Real.exp ‖E‖ ≤ (B * t) ^ 2 * Real.exp B := by gcongr
      _ = _ := by ring
  calc ‖cexp E - 1 - t * n77_b9_g1 X‖ = ‖(cexp E - 1 - E) + (E - t * n77_b9_g1 X)‖ := by ring_nf
    _ ≤ ‖cexp E - 1 - E‖ + ‖E - t * n77_b9_g1 X‖ := norm_add_le _ _
    _ ≤ B ^ 2 * Real.exp B * t ^ 2 + K * t ^ 2 := add_le_add (h3.trans h4) hE'
    _ = _ := by ring

/-- `∫_{−δ}^{δ} e^{−κv²/t} dv ≤ √(π t/κ)`. -/
lemma n77_b9_gauss_le {κ t δ : ℝ} (hκ : 0 < κ) (ht : 0 < t) (hδ : 0 ≤ δ) :
    ∫ v in -δ..δ, Real.exp (-(κ / t) * v ^ 2) ≤ √(π / (κ / t)) := by
  rw [← integral_gaussian (κ / t), intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_le_integral (integrable_exp_neg_mul_sq (by positivity))
    (Eventually.of_forall fun v ↦ (Real.exp_pos _).le)

set_option maxHeartbeats 800000 in
-- the proof follows `Z10.z10_laplace` with the second-order amplitude
/-- **The Laplace window to second order** at `m = 1`. -/
theorem n77_b9_window {α : ℝ} (hα : |α| < 1 / 2) {w : ℂ}
    (hw : w ^ 2 + w = cexp (-(2 * π * I * α))) (hw1 : ‖w‖ < 1) (z : ℂ) :
    ∃ C T₁ : ℝ, 0 < T₁ ∧ ∀ t : ℝ, 0 < t → t ≤ T₁ → ∃ e : ℂ, ‖e‖ ≤ C * (t ^ 2 * √t) ∧
      ∫ x in ((z10_Xs w).re - (z10_Xs w).re / 2) / t..((z10_Xs w).re + (z10_Xs w).re / 2) / t,
        z10_F 1 1 t z α (x + (((z10_Xs w).im / t : ℝ) : ℂ) * I) =
        (t : ℂ)⁻¹ * cexp (z10_V α (z10_Xs w) / t) * n77_b9_P t *
          ((2 * π * (t : ℂ) / ((1 + 2 * w) / (1 + w))) ^ (1 / 2 : ℂ) *
            (lapCoef (z10_Ψ α (z10_Xs w)) ((1 + 2 * w) / (1 + w)) (n77_b9_am (z10_Xs w)) 0 +
              lapCoef (z10_Ψ α (z10_Xs w)) ((1 + 2 * w) / (1 + w)) (n77_b9_am (z10_Xs w)) 1 *
                t) + e) := by
  obtain ⟨hs0, -, hy3, hcos, -, -⟩ := z10_Xs_facts hα hw hw1
  set Xs := z10_Xs w with hXsd
  set s₀ := Xs.re with hs₀
  set y₀ := Xs.im with hy₀
  set δ := s₀ / 2 with hδ
  set β := (1 + 2 * w) / (1 + w) with hβd
  have hδ0 : 0 < δ := by positivity
  have hXs : Xs = (s₀ : ℂ) + (y₀ : ℂ) * I := (Complex.re_add_im Xs).symm
  have hy₀π : |y₀| < π := by linarith [Real.pi_pos]
  set 𝒯 : Set ℂ := {τ | τ.im = 0 ∧ 0 < τ.re ∧ τ.re ≤ 1} with h𝒯
  have hτeq : ∀ τ ∈ 𝒯, τ = ((τ.re : ℝ) : ℂ) := fun τ hτ ↦ Complex.ext (by simp) (by simp [hτ.1])
  -- the open sets
  set S : Set ℂ := {v | Xs + v ∈ z10_St} with hS
  have hSo : IsOpen S := z10_isOpen_St.preimage (continuous_const.add continuous_id)
  have hSv : ∀ v : ℝ, ((v : ℂ)) ∈ S := fun v ↦ by
    change |(Xs + v).im| < π; simpa using hy₀π
  have hS0 : (0 : ℂ) ∈ S := by simpa using hSv 0
  set S' : Set ℂ := {v | 0 < (Xs + v).re} with hS'
  have hS'o : IsOpen S' := isOpen_lt continuous_const (continuous_re.comp
    (continuous_const.add continuous_id))
  have hS'0 : (0 : ℂ) ∈ S' := by change 0 < (Xs + 0).re; simpa using hs0
  have hΨd : ∀ v ∈ S, HasDerivAt (z10_Ψ α Xs) (2 * π * I * α + z8_U1 (Xs + v)) v :=
    fun v hv ↦ (HasDerivAt.comp_const_add Xs v (z10_hasDerivAt_V α hv)).sub_const _
  have hVc : ∀ v : ℝ, ContinuousAt (fun v : ℝ ↦ z10_V α (Xs + v)) v := fun v ↦
    ContinuousAt.comp (g := z10_V α) (f := fun v : ℝ ↦ Xs + v)
      (z10_hasDerivAt_V α (hSv v)).differentiableAt.continuousAt (by fun_prop)
  have hΨc : ContinuousOn (fun v : ℝ ↦ z10_Ψ α Xs v) (Icc (-δ) δ) := fun v _ ↦
    ((hVc v).sub continuousAt_const).continuousWithinAt
  have hmemS' : ∀ v : ℝ, v ∈ Icc (-δ) δ → (v : ℂ) ∈ S' := fun v hv ↦ by
    change 0 < (Xs + v).re; simp; linarith [hv.1]
  have hamc : ∀ k, ContinuousOn (fun v : ℝ ↦ n77_b9_am Xs k v) (Icc (-δ) δ) := fun k v hv ↦
    ((n77_b9_differentiableAt_am Xs k (hmemS' v hv)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hΨa : AnalyticAt ℂ (z10_Ψ α Xs) 0 :=
    DifferentiableOn.analyticAt (fun v hv ↦ (hΨd v hv).differentiableAt
      |>.differentiableWithinAt) (hSo.mem_nhds hS0)
  have hama : ∀ k, AnalyticAt ℂ (n77_b9_am Xs k) 0 := fun k ↦
    DifferentiableOn.analyticAt (fun v hv ↦ (n77_b9_differentiableAt_am Xs k hv)
      |>.differentiableWithinAt) (hS'o.mem_nhds hS'0)
  have hΨ0 : z10_Ψ α Xs 0 = 0 := by simp [z10_Ψ]
  have hΨ1 : deriv (z10_Ψ α Xs) 0 = 0 := by
    rw [(hΨd 0 hS0).deriv, add_zero, hXsd, z10_U1_Xs hα hw hw1]; ring
  have hΨ2 : deriv (deriv (z10_Ψ α Xs)) 0 = -β := by
    have hev : deriv (z10_Ψ α Xs) =ᶠ[𝓝 0] fun v ↦ 2 * π * I * α + z8_U1 (Xs + v) := by
      filter_upwards [hSo.mem_nhds hS0] with v hv using (hΨd v hv).deriv
    rw [hev.deriv_eq]
    have hd := (HasDerivAt.comp_const_add Xs 0
      (z10_hasDerivAt_U1 (by
        rw [add_zero]; change |Xs.im| < π; exact hy₀π))).const_add (2 * π * I * α)
    rw [hd.deriv, add_zero, hXsd, z10_U2_Xs hα hw hw1]
  have hT0 : ∀ τ ∈ 𝒯, τ ≠ 0 := fun τ hτ h ↦ by
    have := hτ.2.1; rw [h, zero_re] at this; exact lt_irrefl _ this
  have hc : (z8_U1 ((s₀ : ℂ) + y₀ * I)).re = 0 := by
    rw [← hXs, hXsd, z10_U1_Xs hα hw hw1]; simp
  have hcon : ∀ v : ℝ, |v| ≤ δ → (z10_Ψ α Xs v).re ≤ -(2 / 5) * v ^ 2 := fun v hv ↦ by
    have hv' := (abs_le.1 hv).1
    have h := z10_concave hy₀π hcos.le hs0.le hc (s := s₀ + v) (by linarith)
    have e : ((s₀ + v : ℝ) : ℂ) + y₀ * I = Xs + v := by rw [hXs]; push_cast; ring
    rw [e, ← hXs] at h
    rw [z10_Ψ, sub_re, z10_V_re, z10_V_re]
    simp only [add_im, ofReal_im, add_zero]
    nlinarith
  have hT : ∀ τ ∈ 𝒯, ∀ v : ℝ, |v| ≤ δ →
      (z10_Ψ α Xs v / τ).re ≤ -(2 / 5) * v ^ 2 / ‖τ‖ := fun τ hτ v hv ↦ by
    rw [hτeq τ hτ, div_ofReal_re, Complex.norm_real, Real.norm_of_nonneg hτ.2.1.le,
      div_le_div_iff_of_pos_right hτ.2.1]
    exact hcon v hv
  -- bounds for the amplitudes on the window
  obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hamc 0)
  obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn (hamc 1)
  have hA1c : ∀ τ ∈ 𝒯, ContinuousOn (fun v : ℝ ↦ n77_b9_A1 Xs v τ) (Icc (-δ) δ) :=
    fun τ _ ↦ (hamc 0).add (continuousOn_const.mul (hamc 1))
  have hAK : ∀ K, ∃ CK, ∀ τ ∈ 𝒯, ∀ v : ℝ, |v| ≤ δ →
      ‖n77_b9_A1 Xs v τ - ∑ k ∈ range K, n77_b9_am Xs k v * τ ^ k‖ ≤ CK * ‖τ‖ ^ K := by
    intro K
    have hvI : ∀ v : ℝ, |v| ≤ δ → v ∈ Icc (-δ) δ := fun v hv ↦ abs_le.1 hv
    have hn1 : ∀ τ ∈ 𝒯, ‖τ‖ ≤ 1 := fun τ hτ ↦ by
      rw [hτeq τ hτ, Complex.norm_real, Real.norm_of_nonneg hτ.2.1.le]; exact hτ.2.2
    match K with
    | 0 =>
      refine ⟨B0 + B1, fun τ hτ v hv ↦ ?_⟩
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one, n77_b9_A1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have h0 := hB0 v (hvI v hv)
      have h1 := hB1 v (hvI v hv)
      have := mul_le_mul (hn1 τ hτ) h1 (norm_nonneg _) zero_le_one
      linarith
    | 1 =>
      refine ⟨B1, fun τ hτ v hv ↦ ?_⟩
      simp only [Finset.sum_range_one, pow_zero, mul_one, n77_b9_A1, pow_one, add_sub_cancel_left]
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB1 v (hvI v hv)) (norm_nonneg _)
    | K + 2 =>
      refine ⟨0, fun τ _ v _ ↦ ?_⟩
      rw [n77_b9_sum_am, n77_b9_A1, sub_self, norm_zero, zero_mul]
  obtain ⟨CL, hCL⟩ := laplace_bound_J (Ψ := z10_Ψ α Xs) (𝔞 := n77_b9_am Xs)
    (A := n77_b9_A1 Xs) (β := β) (T := 𝒯) hδ0 (by norm_num : (0 : ℝ) < 2 / 5) hΨc hamc hΨa
    hama hΨ0 hΨ1 hΨ2 hT0 hT hA1c hAK 2
  -- the amplitude `e^{−V/t}F_z` and its second-order expansion
  obtain ⟨CE, hCE⟩ := n77_b9_expE_sub (s₁ := δ) hδ0
  refine ⟨|CL| + (|B0| + 1) * |CE| * √(π / (2 / 5)), 1, one_pos, fun t ht ht1 ↦ ?_⟩
  have hτ : ((t : ℝ) : ℂ) ∈ 𝒯 := ⟨by simp, by simpa using ht, by simpa using ht1⟩
  have htn : ‖((t : ℝ) : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  obtain ⟨-, hL⟩ := hCL _ hτ (by rw [htn]; exact ht1)
  rw [htn] at hL
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  -- the integrand on the window
  have hP0 : n77_b9_P t ≠ 0 := by
    unfold n77_b9_P
    refine mul_ne_zero (z8_qpi_ne one_pos ht ?_) (Complex.exp_ne_zero _)
    rw [z8_u0, norm_mul, norm_neg, one_pow, norm_one, one_mul, Complex.norm_exp]
    simp; linarith
  set A0 : ℝ → ℂ := fun v ↦ z8_a 1 1 0 (Xs + v) * cexp (n77_b9_E t (-cexp (-(Xs + v)))) with hA0d
  set g : ℝ → ℂ := fun x ↦ z10_F 1 1 t z α (x + ((y₀ / t : ℝ) : ℂ) * I) with hgd
  have hpt : ∀ v ∈ Icc (-δ) δ, g (v / t + s₀ / t) =
      cexp (z10_V α Xs / t) * n77_b9_P t * (A0 v * cexp (z10_Ψ α Xs v / t)) := by
    intro v hv
    have hx : (((v / t + s₀ / t : ℝ)) : ℂ) + ((y₀ / t : ℝ) : ℂ) * I = (Xs + v) / t := by
      rw [hXs]; push_cast; field_simp; ring
    have hX : (t : ℂ) * ((Xs + v) / t) = Xs + v := by field_simp
    have hre : 0 < ((t : ℂ) * ((Xs + v) / t)).re := by
      rw [hX]; simp only [add_re, ofReal_re]; linarith [hv.1]
    simp only [hgd, hx, z10_F, Finset.sum_range_one, pow_zero, one_mul]
    rw [n77_b9_f_eq ht hre, hX, hA0d, z10_Ψ, z10_V, z10_V]
    simp only
    have e1 : cexp (2 * π * I * α * ((Xs + v) / t)) * cexp (z8_U (Xs + v) / t) =
        cexp ((2 * π * I * α * Xs + z8_U Xs) / t) *
          cexp ((2 * π * I * α * (Xs + v) + z8_U (Xs + v) -
            (2 * π * I * α * Xs + z8_U Xs)) / t) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; field_simp; ring
    linear_combination (n77_b9_P t * (z8_a 1 1 0 (Xs + v) *
      cexp (n77_b9_E t (-cexp (-(Xs + v)))))) * e1
  have hgc : ContinuousOn (fun v : ℝ ↦ g (v / t + s₀ / t)) (Icc (-δ) δ) := fun v hv ↦ by
    have h1 : 0 ≤ ((((v / t + s₀ / t : ℝ)) : ℂ) + ((y₀ / t : ℝ) : ℂ) * I).re := by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      have : 0 ≤ (v + s₀) / t := div_nonneg (by linarith [hv.1]) ht.le
      rw [add_div] at this; linarith
    exact (ContinuousAt.comp (g := z10_F 1 1 t z α)
      (f := fun v : ℝ ↦ (((v / t + s₀ / t : ℝ)) : ℂ) + ((y₀ / t : ℝ) : ℂ) * I)
      (z10_contAt_F one_pos (by simp) ht z α h1) (by fun_prop)).continuousWithinAt
  have hK0 : cexp (z10_V α Xs / t) * n77_b9_P t ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hP0
  have hA0c : ContinuousOn (fun v : ℝ ↦ A0 v * cexp (z10_Ψ α Xs v / t)) (Icc (-δ) δ) := by
    refine ((continuousOn_const (c := (cexp (z10_V α Xs / t) * n77_b9_P t)⁻¹)).mul hgc).congr
      fun v hv ↦ ?_
    show A0 v * cexp (z10_Ψ α Xs v / t) =
      (cexp (z10_V α Xs / t) * n77_b9_P t)⁻¹ * g (v / t + s₀ / t)
    rw [hpt v hv, ← mul_assoc, inv_mul_cancel₀ hK0, one_mul]
  have hA1c' : ContinuousOn (fun v : ℝ ↦ n77_b9_A1 Xs v t * cexp (z10_Ψ α Xs v / t))
      (Icc (-δ) δ) := (hA1c _ hτ).mul (fun v _ ↦ (((hΨc v ‹_›).div_const _).cexp))
  have hδle : -δ ≤ δ := by linarith
  have hi0 : IntervalIntegrable (fun v : ℝ ↦ A0 v * cexp (z10_Ψ α Xs v / t)) volume (-δ) δ :=
    (hA0c.mono (by rw [uIcc_of_le hδle])).intervalIntegrable
  have hi1 : IntervalIntegrable (fun v : ℝ ↦ n77_b9_A1 Xs v t * cexp (z10_Ψ α Xs v / t))
      volume (-δ) δ := (hA1c'.mono (by rw [uIcc_of_le hδle])).intervalIntegrable
  -- the difference `A₀ − A₁`
  have hdiff : ‖∫ v in -δ..δ, (A0 v * cexp (z10_Ψ α Xs v / t) -
      n77_b9_A1 Xs v t * cexp (z10_Ψ α Xs v / t))‖ ≤
      (|B0| + 1) * |CE| * √(π / (2 / 5)) * (t ^ 2 * √t) := by
    have hpw : ∀ v ∈ Set.Ioc (-δ) δ, ‖A0 v * cexp (z10_Ψ α Xs v / t) -
        n77_b9_A1 Xs v t * cexp (z10_Ψ α Xs v / t)‖ ≤
        (|B0| + 1) * |CE| * t ^ 2 * Real.exp (-((2 / 5) / t) * v ^ 2) := fun v hv ↦ by
      have hvI : v ∈ Icc (-δ) δ := ⟨hv.1.le, hv.2⟩
      have hv' : |v| ≤ δ := abs_le.2 ⟨hv.1.le, hv.2⟩
      have e : A0 v * cexp (z10_Ψ α Xs v / t) - n77_b9_A1 Xs v t * cexp (z10_Ψ α Xs v / t) =
          z8_a 1 1 0 (Xs + v) * (cexp (n77_b9_E t (-cexp (-(Xs + v)))) - 1 -
            t * n77_b9_g1 (Xs + v)) * cexp (z10_Ψ α Xs v / t) := by
        simp only [hA0d, n77_b9_A1, n77_b9_am]; ring
      rw [e, norm_mul, norm_mul]
      have h1 : ‖z8_a 1 1 0 (Xs + v)‖ ≤ |B0| + 1 := by
        have := hB0 v hvI; simp only [n77_b9_am] at this; linarith [le_abs_self B0]
      have h2 : ‖cexp (n77_b9_E t (-cexp (-(Xs + v)))) - 1 - t * n77_b9_g1 (Xs + v)‖ ≤
          |CE| * t ^ 2 := by
        refine (hCE t ht ht1 (Xs + v) (by simp; linarith [hv.1])).trans ?_
        gcongr; exact le_abs_self CE
      have h3 : ‖cexp (z10_Ψ α Xs v / t)‖ ≤ Real.exp (-((2 / 5) / t) * v ^ 2) := by
        rw [Complex.norm_exp, div_ofReal_re]
        gcongr
        have := hcon v hv'
        rw [div_le_iff₀ ht]
        have e2 : -(2 / 5 / t) * v ^ 2 * t = -(2 / 5) * v ^ 2 := by field_simp
        rw [e2]; exact this
      calc ‖z8_a 1 1 0 (Xs + v)‖ * ‖cexp (n77_b9_E t (-cexp (-(Xs + v)))) - 1 -
            t * n77_b9_g1 (Xs + v)‖ * ‖cexp (z10_Ψ α Xs v / t)‖ ≤
            (|B0| + 1) * (|CE| * t ^ 2) * Real.exp (-((2 / 5) / t) * v ^ 2) := by
            gcongr
        _ = _ := by ring
    refine (intervalIntegral.norm_integral_le_of_norm_le hδle (Eventually.of_forall hpw)
      (Continuous.intervalIntegrable (u := fun v : ℝ ↦ (|B0| + 1) * |CE| * t ^ 2 *
        Real.exp (-((2 / 5) / t) * v ^ 2)) (by fun_prop) _ _)).trans ?_
    rw [intervalIntegral.integral_const_mul]
    have hg := n77_b9_gauss_le (κ := 2 / 5) (by norm_num) ht hδ0.le
    have hs : √(π / (2 / 5 / t)) = √(π / (2 / 5)) * √t := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
    rw [hs] at hg
    have h0 : 0 ≤ (|B0| + 1) * |CE| * t ^ 2 := by positivity
    calc (|B0| + 1) * |CE| * t ^ 2 * ∫ v in -δ..δ, Real.exp (-(2 / 5 / t) * v ^ 2) ≤
          (|B0| + 1) * |CE| * t ^ 2 * (√(π / (2 / 5)) * √t) := by gcongr
      _ = _ := by ring
  -- assembly
  have hW : (∫ x in (s₀ - δ) / t..(s₀ + δ) / t, g x) =
      (t : ℂ)⁻¹ * ∫ v in -δ..δ, g (v / t + s₀ / t) := by
    rw [intervalIntegral.integral_comp_div_add (f := g) ht.ne' (s₀ / t), Complex.real_smul,
      ← mul_assoc, inv_mul_cancel₀ htc, one_mul]
    congr 1 <;> ring
  have hint : (∫ v in -δ..δ, g (v / t + s₀ / t)) =
      cexp (z10_V α Xs / t) * n77_b9_P t * ∫ v in -δ..δ, A0 v * cexp (z10_Ψ α Xs v / t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le hδle] at hv
    exact hpt v hv
  have hsplit : (∫ v in -δ..δ, A0 v * cexp (z10_Ψ α Xs v / t)) =
      (∫ v in -δ..δ, n77_b9_A1 Xs v t * cexp (z10_Ψ α Xs v / t)) +
      ∫ v in -δ..δ, (A0 v * cexp (z10_Ψ α Xs v / t) -
        n77_b9_A1 Xs v t * cexp (z10_Ψ α Xs v / t)) := by
    rw [intervalIntegral.integral_sub hi0 hi1]; ring
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    mul_one, pow_one] at hL
  set M := (2 * π * (t : ℂ) / β) ^ (1 / 2 : ℂ) *
    (lapCoef (z10_Ψ α Xs) β (n77_b9_am Xs) 0 + lapCoef (z10_Ψ α Xs) β (n77_b9_am Xs) 1 * t)
  set I1 := ∫ v in -δ..δ, n77_b9_A1 Xs v t * cexp (z10_Ψ α Xs v / t)
  set I2 := ∫ v in -δ..δ, (A0 v * cexp (z10_Ψ α Xs v / t) -
        n77_b9_A1 Xs v t * cexp (z10_Ψ α Xs v / t))
  refine ⟨(I1 - M) + I2, ?_, ?_⟩
  · refine (norm_add_le _ _).trans ?_
    have h1 : ‖I1 - M‖ ≤ |CL| * (t ^ 2 * √t) := by
      refine hL.trans ?_
      gcongr; exact le_abs_self CL
    have := add_le_add h1 hdiff
    linarith
  · change (∫ x in (s₀ - δ) / t..(s₀ + δ) / t, g x) = _
    rw [hW, hint, hsplit]
    ring

end MockTheta.N77
