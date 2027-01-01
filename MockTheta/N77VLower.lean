module

public import MockTheta.N77VQuot
import Mathlib.Tactic

/-!
# Weakly holomorphic modular forms are bounded below at the cusps

`n77_vv_slash_lower`: a weakly holomorphic modular form `f` (`n77_nn_WHF`) that does not vanish
identically on the upper half-plane satisfies `|(f|ₖσ)(τ)| ≥ c·e^{−M·Im τ}` for `Im τ ≥ y₀`, at
every cusp `σ∞`: its expansion `e^{2πiκτ/h}Φ(e^{2πiτ/h})` at the cusp has `Φ = q^m·g(q)` near
`q = 0` with `g(0) ≠ 0`, unless `Φ` vanishes near `0`; then `f ∘ σ` vanishes on a half-plane
`Im τ > y₁`, hence everywhere (identity theorem), hence `f = 0`.

Consequences: `1/f` has modular growth at the cusp `½` in the local variable `x`,
`X = (x + 1)/2` (`n77_vv_inv_mg_half`) and at the cusp `0` (`n77_vv_inv_mg_zero`); a function
without modular growth there is not a finite sum `Σᵢ Hᵢ/fᵢ` with `Hᵢ` of polynomial growth in
`1/Im X` (theta series over positive cones, Appell–Lerch sums, `N77VQuot`) and `fᵢ ≢ 0` weakly
holomorphic modular forms (`n77_vv_not_quot_half`, `n77_vv_not_quot_zero`).
-/

@[expose] public section

open Complex Filter Topology Set Matrix
open scoped Real MatrixGroups

noncomputable section

namespace MockTheta.N77

open MockTheta.N67 MockTheta.N74

/-! ### The Möbius action -/

/-- `n77_nn_mob σ` is the action of `σ` on the upper half-plane. -/
lemma n77_vv_mob_coe (σ : SL(2, ℤ)) (z : UpperHalfPlane) :
    n77_nn_mob σ z = ((σ • z : UpperHalfPlane) : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [n77_nn_mob]

lemma n77_vv_j_ne (σ : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) : n77_nn_j σ τ ≠ 0 := by
  intro h
  have hdet := σ.2
  rw [Matrix.det_fin_two] at hdet
  have him := congrArg Complex.im h
  simp only [n77_nn_j, add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero,
    zero_im] at him
  have hc : (σ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
    rcases mul_eq_zero.1 him with h1 | h1
    · exact_mod_cast h1
    · linarith
  have hd : (σ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 0 := by
    simp only [n77_nn_j, hc, Int.cast_zero, zero_mul, zero_add] at h
    exact_mod_cast h
  rw [hc, hd] at hdet; simp at hdet

lemma n77_vv_mob_diff (σ : SL(2, ℤ)) : DifferentiableOn ℂ (n77_nn_mob σ) {τ | 0 < τ.im} :=
  fun τ hτ ↦ by
    have hj := n77_vv_j_ne σ hτ
    unfold n77_nn_j at hj
    have e : n77_nn_mob σ = fun τ : ℂ ↦
        (((σ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) * τ + ((σ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ)) /
        (((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * τ + ((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) :=
      rfl
    rw [e]
    apply DifferentiableAt.differentiableWithinAt
    exact DifferentiableAt.div (x := τ)
      (c := fun τ : ℂ ↦ ((σ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) * τ +
        ((σ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ))
      (d := fun τ : ℂ ↦ ((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * τ +
        ((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) (by fun_prop) (by fun_prop) hj

lemma n77_vv_mob_im (σ : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) : 0 < (n77_nn_mob σ τ).im := by
  have := n77_vv_mob_coe σ ⟨τ, hτ⟩
  rw [UpperHalfPlane.coe_mk] at this
  rw [this]; exact UpperHalfPlane.im_pos _

lemma n77_vv_mob_surj (σ : SL(2, ℤ)) {X : ℂ} (hX : 0 < X.im) :
    ∃ τ : ℂ, 0 < τ.im ∧ n77_nn_mob σ τ = X := by
  refine ⟨((σ⁻¹ • (⟨X, hX⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ),
    UpperHalfPlane.im_pos _, ?_⟩
  rw [n77_vv_mob_coe, smul_inv_smul]

/-! ### The lower bound at a cusp -/

lemma n77_vv_q_small {h r : ℝ} (hh : 0 < h) (hr : 0 < r) {τ : ℂ}
    (hy : h * (1 + |Real.log r|) / (2 * π) ≤ τ.im) : ‖cexp (2 * π * I * τ / h)‖ < r := by
  have hpi := Real.pi_pos
  have hqn : ‖cexp (2 * π * I * τ / h)‖ = Real.exp (-(2 * π * τ.im / h)) := by
    have := n77_nn_norm_cexp 1 h τ; simp only [ofReal_one, mul_one] at this; exact this
  rw [hqn]
  have h1 : -(2 * π * τ.im / h) ≤ -(1 + |Real.log r|) := by
    rw [neg_le_neg_iff, le_div_iff₀ hh]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * π)).1 hy; linarith
  calc Real.exp (-(2 * π * τ.im / h)) ≤ Real.exp (-(1 + |Real.log r|)) := Real.exp_le_exp.2 h1
    _ < Real.exp (Real.log r) := by
        apply Real.exp_lt_exp.2; linarith [neg_abs_le (Real.log r)]
    _ = r := Real.exp_log hr

/-- **Lower bound at a cusp.** A weakly holomorphic modular form `f ≢ 0` satisfies
`|(f|ₖσ)(τ)| ≥ c·e^{−M·Im τ}` for `Im τ ≥ y₀`, for every `σ ∈ SL₂(ℤ)`. -/
theorem n77_vv_slash_lower {f : ℂ → ℂ} (hf : n77_nn_WHF f) (hne : ∃ X : ℂ, 0 < X.im ∧ f X ≠ 0)
    (σ : SL(2, ℤ)) : ∃ k c M y₀ : ℝ, 0 < c ∧ 0 < y₀ ∧ ∀ τ : ℂ, 0 < τ.im → y₀ ≤ τ.im →
      c * Real.exp (-(M * τ.im)) ≤ ‖n77_nn_slash k σ f τ‖ := by
  obtain ⟨Γ, k, -, hd, -, hmer⟩ := hf
  obtain ⟨h, κ, Φ, hh, -, ⟨n, hn⟩, hfx⟩ := hmer σ
  have hpi := Real.pi_pos
  set ψ : ℂ → ℂ := fun z ↦ (z - 0) ^ n • Φ z
  have hA : ¬ ∀ᶠ z in 𝓝 0, ψ z = 0 := by
    intro hz
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hz
    set y₁ := h * (1 + |Real.log r|) / (2 * π)
    have hy₁ : 0 ≤ y₁ := by positivity
    set g : ℂ → ℂ := fun τ ↦ f (n77_nn_mob σ τ)
    have hg0 : ∀ τ : ℂ, y₁ < τ.im → g τ = 0 := by
      intro τ hτ
      have hτ0 : 0 < τ.im := lt_of_le_of_lt hy₁ hτ
      have hq0 : cexp (2 * π * I * τ / h) ≠ 0 := Complex.exp_ne_zero _
      have hqr := n77_vv_q_small hh hr hτ.le
      have hψ := hball (y := cexp (2 * π * I * τ / h)) (by simpa [dist_zero_right] using hqr)
      have hΦ : Φ (cexp (2 * π * I * τ / h)) = 0 := by
        simp only [ψ, sub_zero, smul_eq_mul] at hψ
        exact (mul_eq_zero.1 hψ).resolve_left (pow_ne_zero _ hq0)
      have hs := hfx τ hτ0
      rw [hΦ, mul_zero, n77_nn_slash] at hs
      have hj : n77_nn_j σ τ ^ (-(k : ℂ)) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h ↦ n77_vv_j_ne σ hτ0 h.1
      exact (mul_eq_zero.1 hs).resolve_left hj
    have hgd : DifferentiableOn ℂ g {τ | 0 < τ.im} :=
      hd.comp (n77_vv_mob_diff σ) fun τ hτ ↦ n77_vv_mob_im σ hτ
    have hopen : IsOpen {τ : ℂ | 0 < τ.im} := isOpen_lt continuous_const Complex.continuous_im
    have hz₀ : y₁ < ((y₁ + 1 : ℝ) * I).im := by simp
    have hev : g =ᶠ[𝓝 ((y₁ + 1 : ℝ) * I)] 0 := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz₀] with τ hτ
      exact hg0 τ hτ
    have hmem : ((y₁ + 1 : ℝ) * I) ∈ {τ : ℂ | 0 < τ.im} := by
      change 0 < _
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
      linarith
    have hEq := (hgd.analyticOnNhd hopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_im_gt 0).isPreconnected hmem hev
    obtain ⟨X, hX, hfX⟩ := hne
    obtain ⟨τ, hτ, rfl⟩ := n77_vv_mob_surj σ hX
    exact hfX (hEq hτ)
  obtain ⟨m, g, hg, hg0, hgeq⟩ := (hn.exists_eventuallyEq_pow_smul_ne_zero_iff).2 hA
  have hg0' : 0 < ‖g 0‖ := norm_pos_iff.2 hg0
  have hgc : ∀ᶠ z in 𝓝 (0 : ℂ), ‖g 0‖ / 2 < ‖g z‖ :=
    hg.continuousAt.norm.eventually (lt_mem_nhds (by linarith))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hgeq.and hgc)
  set r' := min r 1
  have hr' : 0 < r' := lt_min hr one_pos
  set y₀ := h * (1 + |Real.log r'|) / (2 * π)
  have hy₀ : 0 ≤ y₀ := by positivity
  refine ⟨k, ‖g 0‖ / 2, 2 * π * (κ + m) / h, y₀ + 1, by positivity, by positivity,
    fun τ hτ hy ↦ ?_⟩
  set q := cexp (2 * π * I * τ / h)
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hqr : ‖q‖ < r' := n77_vv_q_small hh hr' (by linarith)
  have hqn : ‖q‖ = Real.exp (-(2 * π * τ.im / h)) := by
    have := n77_nn_norm_cexp 1 h τ; simp only [ofReal_one, mul_one] at this; exact this
  obtain ⟨hψq, hgq⟩ := hball (y := q)
    (by simpa [dist_zero_right] using hqr.trans_le (min_le_left _ _))
  simp only [ψ, sub_zero, smul_eq_mul] at hψq
  have hΦ : ‖q‖ ^ n * ‖Φ q‖ = ‖q‖ ^ m * ‖g q‖ := by
    have := congrArg norm hψq; simpa [norm_mul, norm_pow] using this
  have hq1 : ‖q‖ ≤ 1 := hqr.le.trans (min_le_right _ _)
  have hqn1 : ‖q‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hq1
  have hΦlow : ‖g 0‖ / 2 * ‖q‖ ^ m ≤ ‖Φ q‖ := by
    have h1 : ‖g 0‖ / 2 * ‖q‖ ^ m ≤ ‖q‖ ^ m * ‖g q‖ := by
      rw [mul_comm]; gcongr
    have h2 : ‖q‖ ^ n * ‖Φ q‖ ≤ ‖Φ q‖ := mul_le_of_le_one_left (norm_nonneg _) hqn1
    linarith
  rw [hfx τ hτ, norm_mul, n77_nn_norm_cexp]
  have hqm : ‖q‖ ^ m = Real.exp (-(2 * π * m * τ.im / h)) := by
    rw [hqn, ← Real.exp_nat_mul]; congr 1; ring
  rw [hqm] at hΦlow
  calc ‖g 0‖ / 2 * Real.exp (-(2 * π * (κ + m) / h * τ.im))
      = Real.exp (-(2 * π * κ * τ.im / h)) *
          (‖g 0‖ / 2 * Real.exp (-(2 * π * m * τ.im / h))) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := by gcongr

/-! ### `1/f` at the cusps `½` and `0` -/

/-- `1/f((x + 1)/2)` has modular growth at `x = 0` for a weakly holomorphic modular form
`f ≢ 0`. -/
theorem n77_vv_inv_mg_half {f : ℂ → ℂ} (hf : n77_nn_WHF f)
    (hne : ∃ X : ℂ, 0 < X.im ∧ f X ≠ 0) : n74_d_modGrowth fun x ↦ (f ((x + 1) / 2))⁻¹ := by
  obtain ⟨k, c, M, y₀, hc, hy₀, hb⟩ := n77_vv_slash_lower hf hne n77_tt_sig
  refine ⟨M / 4, fun δ hδ ↦ ?_⟩
  by_cases hδ2 : δ ≤ π / 2
  swap
  · exact ⟨0, 0, 1, one_pos, fun x _ h1 h2 _ ↦ absurd (h1.trans h2) (by linarith)⟩
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  refine ⟨c⁻¹, -k, Real.sin δ / (2 * y₀), by positivity, fun x hx h1 h2 hr ↦ ?_⟩
  obtain ⟨-, hsx⟩ := n77_vv_cone hx hδ h1 h2
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  set τ := (-1 / x - 1) / 2
  have hns : Complex.normSq x = ‖x‖ ^ 2 := Complex.normSq_eq_norm_sq x
  have hτim : τ.im = x.im / (2 * ‖x‖ ^ 2) := by
    simp only [τ, div_ofNat_im, sub_im, one_im, sub_zero, neg_div, neg_im, div_im, one_re,
      one_im, zero_mul, zero_div, one_mul, sub_zero, hns]
    ring
  have him : 0 < x.im := lt_of_lt_of_le (mul_pos hs hn) hsx
  have hτ : 0 < τ.im := by rw [hτim]; positivity
  have hyτ : y₀ ≤ τ.im := by
    rw [hτim, le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hr
    nlinarith
  have h2τ : 2 * τ + 1 = -1 / x := by simp only [τ]; ring
  have hsig : τ / (2 * τ + 1) = (x + 1) / 2 := by
    rw [h2τ]; simp only [τ]; field_simp; ring
  have e := hb τ hτ hyτ
  rw [n77_tt_slash_sig, hsig, h2τ, norm_div, norm_neg, norm_one, one_div,
    Real.inv_rpow hn.le, Real.rpow_neg hn.le, inv_inv] at e
  have hxk : 0 < ‖x‖ ^ k := Real.rpow_pos_of_pos hn k
  have hE : 0 < c * Real.exp (-(M * τ.im)) := by positivity
  have hfpos : 0 < ‖f ((x + 1) / 2)‖ := by
    by_contra h0; push Not at h0
    have : ‖x‖ ^ k * ‖f ((x + 1) / 2)‖ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hxk.le h0
    linarith
  rw [norm_inv, neg_neg]
  have hexp : Real.exp (2 * (M / 4) * x.im / ‖x‖ ^ 2) = (Real.exp (-(M * τ.im)))⁻¹ := by
    rw [← Real.exp_neg, neg_neg, hτim]; congr 1; field_simp; ring
  rw [hexp, inv_le_iff_one_le_mul₀ hfpos]
  calc (1 : ℝ) = (c⁻¹ * ‖x‖ ^ k * (Real.exp (-(M * τ.im)))⁻¹) *
        (c * Real.exp (-(M * τ.im))) * (‖x‖ ^ k)⁻¹ := by field_simp
    _ ≤ (c⁻¹ * ‖x‖ ^ k * (Real.exp (-(M * τ.im)))⁻¹) *
        (‖x‖ ^ k * ‖f ((x + 1) / 2)‖) * (‖x‖ ^ k)⁻¹ := by gcongr
    _ = (c⁻¹ * ‖x‖ ^ k * (Real.exp (-(M * τ.im)))⁻¹) * ‖f ((x + 1) / 2)‖ := by
        field_simp

/-- `1/f(x)` has modular growth at `x = 0` for a weakly holomorphic modular form `f ≢ 0`. -/
theorem n77_vv_inv_mg_zero {f : ℂ → ℂ} (hf : n77_nn_WHF f)
    (hne : ∃ X : ℂ, 0 < X.im ∧ f X ≠ 0) : n74_d_modGrowth fun x ↦ (f x)⁻¹ := by
  obtain ⟨k, c, M, y₀, hc, hy₀, hb⟩ := n77_vv_slash_lower hf hne ModularGroup.S
  refine ⟨M / 2, fun δ hδ ↦ ?_⟩
  by_cases hδ2 : δ ≤ π / 2
  swap
  · exact ⟨0, 0, 1, one_pos, fun x _ h1 h2 _ ↦ absurd (h1.trans h2) (by linarith)⟩
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  refine ⟨c⁻¹, -k, Real.sin δ / y₀, by positivity, fun x hx h1 h2 hr ↦ ?_⟩
  obtain ⟨-, hsx⟩ := n77_vv_cone hx hδ h1 h2
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  set τ := -1 / x
  have hns : Complex.normSq x = ‖x‖ ^ 2 := Complex.normSq_eq_norm_sq x
  have hτim : τ.im = x.im / ‖x‖ ^ 2 := by
    simp only [τ, neg_div, neg_im, div_im, one_re, one_im, zero_mul, zero_div, one_mul, hns]
    ring
  have him : 0 < x.im := lt_of_lt_of_le (mul_pos hs hn) hsx
  have hτ : 0 < τ.im := by rw [hτim]; positivity
  have hyτ : y₀ ≤ τ.im := by
    rw [hτim, le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hr
    nlinarith
  have hinv : -1 / τ = x := by simp only [τ]; field_simp
  have e := hb τ hτ hyτ
  rw [n77_nn_slash_S, hinv, norm_div, norm_neg, norm_one, one_div,
    Real.inv_rpow hn.le, Real.rpow_neg hn.le, inv_inv] at e
  have hxk : 0 < ‖x‖ ^ k := Real.rpow_pos_of_pos hn k
  have hE : 0 < c * Real.exp (-(M * τ.im)) := by positivity
  have hfpos : 0 < ‖f x‖ := by
    by_contra h0; push Not at h0
    have : ‖x‖ ^ k * ‖f x‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxk.le h0
    linarith
  rw [norm_inv, neg_neg]
  have hexp : Real.exp (2 * (M / 2) * x.im / ‖x‖ ^ 2) = (Real.exp (-(M * τ.im)))⁻¹ := by
    rw [← Real.exp_neg, neg_neg, hτim]; congr 1; field_simp
  rw [hexp, inv_le_iff_one_le_mul₀ hfpos]
  calc (1 : ℝ) = (c⁻¹ * ‖x‖ ^ k * (Real.exp (-(M * τ.im)))⁻¹) *
        (c * Real.exp (-(M * τ.im))) * (‖x‖ ^ k)⁻¹ := by field_simp
    _ ≤ (c⁻¹ * ‖x‖ ^ k * (Real.exp (-(M * τ.im)))⁻¹) *
        (‖x‖ ^ k * ‖f x‖) * (‖x‖ ^ k)⁻¹ := by gcongr
    _ = (c⁻¹ * ‖x‖ ^ k * (Real.exp (-(M * τ.im)))⁻¹) * ‖f x‖ := by field_simp

/-! ### Quotients -/

/-- `Σᵢ Hᵢ(X)/fᵢ(X)`, `X = (x + 1)/2`, has modular growth at `x = 0` when the `Hᵢ` grow
polynomially in `1/Im X` and the `fᵢ ≢ 0` are weakly holomorphic modular forms. -/
theorem n77_vv_mg_quot_half {m : ℕ} {H f : Fin m → ℂ → ℂ} (hH : ∀ i, n77_vv_polyIm (H i))
    (hf : ∀ i, n77_nn_WHF (f i)) (hne : ∀ i, ∃ X : ℂ, 0 < X.im ∧ f i X ≠ 0) :
    n74_d_modGrowth fun x ↦ ∑ i, H i ((x + 1) / 2) / f i ((x + 1) / 2) :=
  n77_vv_mg_sum _ fun i _ ↦ by
    simpa only [div_eq_mul_inv] using
      n77_vv_mg_mul (n77_vv_poly_mg_half (hH i)) (n77_vv_inv_mg_half (hf i) (hne i))

/-- The same at the cusp `0`. -/
theorem n77_vv_mg_quot_zero {m : ℕ} {H f : Fin m → ℂ → ℂ} (hH : ∀ i, n77_vv_polyIm (H i))
    (hf : ∀ i, n77_nn_WHF (f i)) (hne : ∀ i, ∃ X : ℂ, 0 < X.im ∧ f i X ≠ 0) :
    n74_d_modGrowth fun x ↦ ∑ i, H i x / f i x :=
  n77_vv_mg_sum _ fun i _ ↦ by
    simpa only [div_eq_mul_inv] using
      n77_vv_mg_mul (n77_vv_poly_mg_zero (hH i)) (n77_vv_inv_mg_zero (hf i) (hne i))

/-- A function `G` of `p` without modular growth at `p = −1` is, as a function of `X` with
`p = e(X)`, not a finite sum `Σᵢ Hᵢ/fᵢ` with `Hᵢ` of polynomial growth in `1/Im X` and `fᵢ ≢ 0`
weakly holomorphic modular forms. -/
theorem n77_vv_not_quot_half {G : ℂ → ℂ} (hG : ¬ n74_d_modGrowth fun x ↦ G (n74_d_p x))
    {m : ℕ} {H f : Fin m → ℂ → ℂ} (hH : ∀ i, n77_vv_polyIm (H i)) (hf : ∀ i, n77_nn_WHF (f i))
    (hne : ∀ i, ∃ X : ℂ, 0 < X.im ∧ f i X ≠ 0) :
    ¬ ∀ X : ℂ, 0 < X.im → G (cexp (2 * π * I * X)) = ∑ i, H i X / f i X := fun h ↦
  hG (n77_vv_mg_congr (n77_vv_mg_quot_half hH hf hne) fun x hx ↦ by
    rw [← n77_tt_e_half, h _ (n77_tt_im_half hx)])

/-- The same at the cusp `0`: a function without modular growth at `0` is not such a sum. -/
theorem n77_vv_not_quot_zero {G : ℂ → ℂ} (hG : ¬ n74_d_modGrowth G)
    {m : ℕ} {H f : Fin m → ℂ → ℂ} (hH : ∀ i, n77_vv_polyIm (H i)) (hf : ∀ i, n77_nn_WHF (f i))
    (hne : ∀ i, ∃ X : ℂ, 0 < X.im ∧ f i X ≠ 0) :
    ¬ ∀ x : ℂ, 0 < x.im → G x = ∑ i, H i x / f i x := fun h ↦
  hG (n77_vv_mg_congr (n77_vv_mg_quot_zero hH hf hne) h)

end MockTheta.N77

end
