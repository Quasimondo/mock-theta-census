module

public import QSeries.Analytic.SegPrimitiveRay
public import QSeries.Analytic.RaySectorExp
import Mathlib.Tactic

/-!
# Moving a line integral onto a polygonal path with two horizontal end rays

Let `f` be holomorphic on the half-plane `{Im w > c}` (`c < 0`), and let `p 0, …, p n` be points
of that half-plane. The path `Γ` runs along the horizontal ray from `−∞ + i·Im p₀` to `p₀`, then
along the segments `[p_i, p_{i+1}]`, then along the horizontal ray from `p_n` to `+∞ + i·Im p_n`.
If `‖f(w)‖ ≤ Ce^{κ Re w}` on the far left part of the strip between `ℝ` and the left ray and
`‖f(w)‖ ≤ Ce^{−κ Re w}` on the far right part of the strip between `ℝ` and the right ray
(`κ > 0`), then `∫_ℝ f = ∫_Γ f` (`integral_eq_polyline`).

Proof: for large `X` the closed polygon `−X → X → X + i·Im p_n → p_n → … → p₀ → −X + i·Im p₀ → −X`
lies in a disc inside the half-plane, on which `f` has a primitive (`exists_segInt_primitive_ball`);
the two vertical sides tend to `0` and the horizontal pieces to the ray integrals.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric

noncomputable section

namespace QSeries.Analytic

/-- `segInt f (−X) X = ∫_{−X}^{X} f`. -/
lemma segInt_real (f : ℂ → ℂ) (X : ℝ) :
    segInt f ((-X : ℝ) : ℂ) (X : ℂ) = ∫ s in (-X)..X, f s := by
  have h := segInt_add_mul f ((-X : ℝ) : ℂ) 1 (2 * X)
  have e : ((-X : ℝ) : ℂ) + ((2 * X : ℝ) : ℂ) * 1 = (X : ℂ) := by push_cast; ring
  rw [e] at h
  rw [h]
  have h2 := intervalIntegral.integral_comp_add_left (fun s : ℝ ↦ f s) (-X) (a := 0) (b := 2 * X)
  simp only [mul_one]
  have e2 : ∀ σ : ℝ, ((-X : ℝ) : ℂ) + (σ : ℂ) = ((-X + σ : ℝ) : ℂ) := fun σ ↦ by push_cast; ring
  simp_rw [e2]
  rw [h2]
  congr 1 <;> ring

/-- A disc inside `{Im w > c}` containing all points with `m ≤ Im w ≤ H`, `|Re w| ≤ M`
(`c < m`). -/
lemma exists_ball_halfplane {c m H M : ℝ} (hcm : c < m) :
    ∃ z₀ : ℂ, ∃ ρ : ℝ, (∀ w ∈ ball z₀ ρ, c < w.im) ∧
      ∀ w : ℂ, m ≤ w.im → w.im ≤ H → |w.re| ≤ M → w ∈ ball z₀ ρ := by
  set c' := (c + m) / 2 with hc'
  have hc'm : 0 < m - c' := by simp only [c']; linarith
  set R : ℝ := |H| + |m| + |c'| + 1 + M ^ 2 / (m - c') with hR
  have hM2 : 0 ≤ M ^ 2 / (m - c') := by positivity
  refine ⟨(R : ℂ) * I, R - c', fun w hw ↦ ?_, fun w h1 h2 h3 ↦ ?_⟩
  · rw [mem_ball, dist_eq_norm] at hw
    have := abs_im_le_norm (w - R * I)
    simp only [sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      mul_one] at this
    have h4 := (abs_le.1 this).1
    simp only [c'] at hw h4
    linarith
  · rw [mem_ball, dist_eq_norm]
    have hpos : 0 < R - c' := by
      have := le_abs_self c'
      have := abs_nonneg H; have := abs_nonneg m
      simp only [R]; linarith
    refine lt_of_pow_lt_pow_left₀ 2 hpos.le ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      zero_add, mul_one, sub_zero]
    have hRH : H ≤ R := by
      have := le_abs_self H; have := abs_nonneg m; have := abs_nonneg c'
      simp only [R]; linarith
    have hre2 : w.re * w.re ≤ M ^ 2 := by
      have := abs_mul_abs_self w.re
      nlinarith [abs_nonneg w.re]
    have him : 0 ≤ R - w.im := by linarith
    have him2 : (w.im - R) * (w.im - R) ≤ (R - m) ^ 2 := by nlinarith
    have hkey : M ^ 2 < (m - c') * (2 * R - m - c') := by
      have e1 : (m - c') * (M ^ 2 / (m - c')) = M ^ 2 := by field_simp
      have := neg_abs_le c'; have := neg_abs_le m
      have := abs_nonneg H
      have : 2 * R - m - c' ≥ 2 * (M ^ 2 / (m - c')) + 2 := by
        simp only [R]; linarith [le_abs_self m, le_abs_self c']
      nlinarith
    nlinarith

/-- **Moving `∫_ℝ f` onto a polygonal path with horizontal end rays.** -/
theorem integral_eq_polyline {f : ℂ → ℂ} {c : ℝ} (hc : c < 0)
    (hf : ∀ w : ℂ, c < w.im → DifferentiableAt ℂ f w) (n : ℕ) (p : ℕ → ℂ)
    (hp : ∀ i ≤ n, c < (p i).im) {C κ X₀ : ℝ} (hκ : 0 < κ)
    (hL : ∀ w : ℂ, w.re ≤ -X₀ → w.im ∈ uIcc 0 (p 0).im → ‖f w‖ ≤ C * Real.exp (κ * w.re))
    (hR : ∀ w : ℂ, X₀ ≤ w.re → w.im ∈ uIcc 0 (p n).im →
      ‖f w‖ ≤ C * Real.exp (-(κ * w.re))) :
    Integrable (fun s : ℝ ↦ f s) ∧ IntegrableOn (fun r : ℝ ↦ f (p 0 - r)) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ f (p n + r)) (Ioi 0) ∧
      ∫ s : ℝ, f s = (∫ r in Ioi (0 : ℝ), f (p 0 - r)) +
        (∑ i ∈ Finset.range n, segInt f (p i) (p (i + 1))) + ∫ r in Ioi (0 : ℝ), f (p n + r) := by
  have hcont : ∀ w : ℂ, c < w.im → ContinuousAt f w := fun w hw ↦ (hf w hw).continuousAt
  have h00 : (0 : ℝ) ∈ uIcc 0 (p 0).im := left_mem_uIcc
  have h0n : (0 : ℝ) ∈ uIcc 0 (p n).im := left_mem_uIcc
  -- integrability on `ℝ`
  have hfi : Integrable (fun s : ℝ ↦ f s) := by
    refine integrable_of_bound_exp_abs (continuous_iff_continuousAt.2 fun s ↦
      (hcont _ (by simpa using hc)).comp continuous_ofReal.continuousAt) hκ
      (R₀ := X₀) (C := C) fun r hr ↦ ?_
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h] at hr ⊢
      have := hR r (by simpa using hr) (by simpa using h0n)
      simpa using this
    · rw [abs_of_nonpos h] at hr ⊢
      have := hL r (by simp; linarith) (by simpa using h00)
      simp only [ofReal_re] at this
      convert this using 3; ring
  -- the rays
  have hlefti : IntegrableOn (fun r : ℝ ↦ f (p 0 - r)) (Ioi 0) := by
    have h := integrableOn_ray_of_bound_exp (f := f) (y₀ := p 0) (v := -1)
      (fun r _ ↦ hcont _ (by
        simp only [add_im, mul_im, ofReal_re, ofReal_im, neg_re, neg_im, one_re, one_im]
        have := hp 0 (Nat.zero_le _); simp; linarith)) hκ (C := C * Real.exp (κ * (p 0).re))
      (r₀ := X₀ + |(p 0).re|) fun r hr ↦ by
        have hw : (p 0 + r * -1).re = (p 0).re - r := by simp; ring
        have hwi : (p 0 + r * -1).im = (p 0).im := by simp
        refine (hL _ (by rw [hw]; linarith [le_abs_self (p 0).re]) (by
          rw [hwi]; exact right_mem_uIcc)).trans (le_of_eq ?_)
        rw [hw, mul_assoc, ← Real.exp_add]; congr 1; ring
    have := h.neg
    refine this.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.neg_apply, mul_neg, mul_one, neg_neg]; congr 1
  have hrighti : IntegrableOn (fun r : ℝ ↦ f (p n + r)) (Ioi 0) := by
    have h := integrableOn_ray_of_bound_exp (f := f) (y₀ := p n) (v := 1)
      (fun r _ ↦ hcont _ (by
        have := hp n le_rfl; simpa using this)) hκ (C := C * Real.exp (-(κ * (p n).re)))
      (r₀ := X₀ + |(p n).re|) fun r hr ↦ by
        have hw : (p n + r * 1).re = (p n).re + r := by simp
        have hwi : (p n + r * 1).im = (p n).im := by simp
        refine (hR _ (by rw [hw]; linarith [neg_abs_le (p n).re]) (by
          rw [hwi]; exact right_mem_uIcc)).trans (le_of_eq ?_)
        rw [hw, mul_assoc, ← Real.exp_add]; congr 2; ring
    simpa using h
  refine ⟨hfi, hlefti, hrighti, ?_⟩
  -- the pieces as functions of `X`
  set ηL := (p 0).im
  set ηR := (p n).im
  set A : ℝ → ℂ := fun X ↦ ∫ s in (-X)..X, f s
  set T1 : ℝ → ℂ := fun X ↦ segInt f ((-X : ℝ) : ℂ) ((-X : ℝ) + ηL * I)
  set T2 : ℝ → ℂ := fun X ↦ segInt f ((-X : ℝ) + ηL * I) (p 0)
  set T3 : ℂ := ∑ i ∈ Finset.range n, segInt f (p i) (p (i + 1))
  set T4 : ℝ → ℂ := fun X ↦ segInt f (p n) ((X : ℂ) + ηR * I)
  set T5 : ℝ → ℂ := fun X ↦ segInt f ((X : ℂ) + ηR * I) (X : ℂ)
  -- the bound on all relevant points
  set Mre : ℝ := ∑ i ∈ Finset.range (n + 1), |(p i).re|
  set Him : ℝ := ∑ i ∈ Finset.range (n + 1), |(p i).im|
  have hre_le : ∀ i ≤ n, |(p i).re| ≤ Mre := fun i hi ↦
    Finset.single_le_sum (f := fun i ↦ |(p i).re|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  have him_le : ∀ i ≤ n, |(p i).im| ≤ Him := fun i hi ↦
    Finset.single_le_sum (f := fun i ↦ |(p i).im|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  -- the minimal height
  obtain ⟨m, hcm, hm0, hmp⟩ : ∃ m : ℝ, c < m ∧ m ≤ 0 ∧ ∀ i ≤ n, m ≤ (p i).im := by
    obtain ⟨i₀, hi₀, hmin⟩ := (Finset.range (n + 1)).exists_min_image (fun i ↦ (p i).im)
      ⟨0, by simp⟩
    refine ⟨min 0 (p i₀).im, lt_min hc (hp i₀ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi₀))),
      min_le_left _ _, fun i hi ↦ (min_le_right _ _).trans (hmin i (by simp; omega))⟩
  have hident : ∀ X : ℝ, |X₀| + Mre + 1 ≤ X →
      A X = T1 X + T2 X + T3 + T4 X + T5 X := by
    intro X hX
    have hMre : 0 ≤ Mre := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hHim : 0 ≤ Him := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    obtain ⟨z₀, ρ, hball, hmem⟩ := exists_ball_halfplane (c := c) (m := m) (H := Him)
      (M := X) hcm
    have hdiff : DifferentiableOn ℂ f (ball z₀ ρ) := fun w hw ↦
      (hf w (hball w hw)).differentiableWithinAt
    obtain ⟨Φ, hΦ⟩ := exists_segInt_primitive_ball hdiff
    have hXpos : 0 ≤ X := by
      have := abs_nonneg X₀
      linarith
    have hη0 : |ηL| ≤ Him := him_le 0 (Nat.zero_le _)
    have hηn : |ηR| ≤ Him := him_le n le_rfl
    have mp : ∀ i ≤ n, p i ∈ ball z₀ ρ := fun i hi ↦ hmem _ (hmp i hi)
      ((le_abs_self _).trans (him_le i hi)) ((hre_le i hi).trans (by linarith [abs_nonneg X₀]))
    have m1 : ((-X : ℝ) : ℂ) ∈ ball z₀ ρ := hmem _ (by simpa using hm0) (by simpa using hHim)
      (by simp [abs_of_nonneg hXpos])
    have m2 : (X : ℂ) ∈ ball z₀ ρ := hmem _ (by simpa using hm0) (by simpa using hHim)
      (by simp [abs_of_nonneg hXpos])
    have m3 : ((-X : ℝ) : ℂ) + ηL * I ∈ ball z₀ ρ := hmem _ (by simpa using hmp 0 (by omega))
      (by simpa using (le_abs_self _).trans hη0) (by simp [abs_of_nonneg hXpos])
    have m4 : (X : ℂ) + ηR * I ∈ ball z₀ ρ := hmem _ (by simpa using hmp n le_rfl)
      (by simpa using (le_abs_self _).trans hηn) (by simp [abs_of_nonneg hXpos])
    have hT3 : T3 = Φ (p n) - Φ (p 0) := by
      simp only [T3]
      rw [Finset.sum_congr rfl fun i hi ↦ hΦ _ (mp i (by simp at hi; omega)) _
        (mp (i + 1) (by simp at hi; omega))]
      exact Finset.sum_range_sub (fun i ↦ Φ (p i)) n
    have hA : A X = Φ X - Φ ((-X : ℝ) : ℂ) := by
      simp only [A]; rw [← segInt_real]; exact hΦ _ m1 _ m2
    rw [hA, hT3]
    simp only [T1, T2, T4, T5]
    rw [hΦ _ m1 _ m3, hΦ _ m3 _ (mp 0 (by omega)), hΦ _ (mp n le_rfl) _ m4, hΦ _ m4 _ m2]
    ring
  -- limits
  have hAlim : Tendsto A atTop (𝓝 (∫ s : ℝ, f s)) :=
    intervalIntegral_tendsto_integral hfi tendsto_neg_atTop_atBot tendsto_id
  have hT1 : Tendsto T1 atTop (𝓝 0) := by
    have hb : ∀ X : ℝ, X₀ ≤ X → ‖T1 X‖ ≤ C * Real.exp (-(κ * X)) * ‖ηL * I‖ := by
      intro X hX
      refine (norm_segInt_le (h := f) (a := ((-X : ℝ) : ℂ)) (c := ((-X : ℝ) : ℂ) + ηL * I)
        (B := C * Real.exp (-(κ * X))) fun t ht ↦ ?_).trans (le_of_eq (by simp))
      have hw : (((-X : ℝ) : ℂ) + t * (((-X : ℝ) : ℂ) + ηL * I - ((-X : ℝ) : ℂ))).re = -X := by
        simp
      have hwi : (((-X : ℝ) : ℂ) + t * (((-X : ℝ) : ℂ) + ηL * I - ((-X : ℝ) : ℂ))).im =
          t * ηL := by simp
      refine (hL _ (by rw [hw]; linarith) ?_).trans (le_of_eq ?_)
      · rw [hwi]
        rcases le_total 0 ηL with h | h
        · rw [uIcc_of_le h]; exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
        · rw [uIcc_of_ge h]; exact ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
      · rw [hw]; ring_nf
    have hlim : Tendsto (fun X : ℝ ↦ C * Real.exp (-(κ * X)) * ‖ηL * I‖) atTop (𝓝 0) := by
      have := Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hκ))
      have := (this.const_mul C).mul_const ‖ηL * I‖
      simpa [Function.comp_def] using this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop X₀] with X hX using hb X hX
  have hT5 : Tendsto T5 atTop (𝓝 0) := by
    have hb : ∀ X : ℝ, X₀ ≤ X → ‖T5 X‖ ≤ C * Real.exp (-(κ * X)) * ‖(X : ℂ) - (X + ηR * I)‖ := by
      intro X hX
      refine norm_segInt_le fun t ht ↦ ?_
      have hw : ((X : ℂ) + ηR * I + t * ((X : ℂ) - (X + ηR * I))).re = X := by simp
      have hwi : ((X : ℂ) + ηR * I + t * ((X : ℂ) - (X + ηR * I))).im = (1 - t) * ηR := by
        simp; ring
      refine (hR _ (by rw [hw]; exact hX) ?_).trans (le_of_eq ?_)
      · rw [hwi]
        rcases le_total 0 ηR with h | h
        · rw [uIcc_of_le h]; exact ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
        · rw [uIcc_of_ge h]; exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      · rw [hw]
    have e : ∀ X : ℝ, ‖(X : ℂ) - (X + ηR * I)‖ = ‖ηR * I‖ := fun X ↦ by
      rw [show (X : ℂ) - (X + ηR * I) = -(ηR * I) by ring, norm_neg]
    have hlim : Tendsto (fun X : ℝ ↦ C * Real.exp (-(κ * X)) * ‖ηR * I‖) atTop (𝓝 0) := by
      have := Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hκ))
      have := (this.const_mul C).mul_const ‖ηR * I‖
      simpa [Function.comp_def] using this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop X₀] with X hX using (hb X hX).trans (le_of_eq (by rw [e]))
  have hT2 : Tendsto T2 atTop (𝓝 (∫ r in Ioi (0 : ℝ), f (p 0 - r))) := by
    have e : ∀ X : ℝ, T2 X = ∫ r in (0 : ℝ)..((p 0).re + X), f (p 0 - r) := by
      intro X
      have hp0 : p 0 = ((-X : ℝ) : ℂ) + ηL * I + (((p 0).re + X : ℝ) : ℂ) * 1 := by
        apply Complex.ext <;> simp [ηL]
      simp only [T2]
      conv_lhs => rw [hp0]
      rw [segInt_add_mul]
      have h2 := intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ f (p 0 - r))
        ((p 0).re + X) (a := 0) (b := (p 0).re + X)
      simp only [sub_self, sub_zero] at h2
      rw [← h2]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      simp only [mul_one]
      congr 1
      apply Complex.ext <;> simp [ηL]; ring
    rw [show T2 = fun X ↦ ∫ r in (0 : ℝ)..((p 0).re + X), f (p 0 - r) from funext e]
    exact intervalIntegral_tendsto_integral_Ioi 0 hlefti
      (tendsto_atTop_add_const_left _ _ tendsto_id)
  have hT4 : Tendsto T4 atTop (𝓝 (∫ r in Ioi (0 : ℝ), f (p n + r))) := by
    have e : ∀ X : ℝ, T4 X = ∫ r in (0 : ℝ)..(X - (p n).re), f (p n + r) := by
      intro X
      have hpn : (X : ℂ) + ηR * I = p n + ((X - (p n).re : ℝ) : ℂ) * 1 := by
        apply Complex.ext <;> simp [ηR]
      simp only [T4]
      rw [hpn, segInt_add_mul]
      simp only [mul_one]
    rw [show T4 = fun X ↦ ∫ r in (0 : ℝ)..(X - (p n).re), f (p n + r) from funext e]
    exact intervalIntegral_tendsto_integral_Ioi 0 hrighti
      (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hsum : Tendsto (fun X ↦ T1 X + T2 X + T3 + T4 X + T5 X) atTop
      (𝓝 (0 + (∫ r in Ioi (0 : ℝ), f (p 0 - r)) + T3 + (∫ r in Ioi (0 : ℝ), f (p n + r)) + 0)) :=
    (((hT1.add hT2).add tendsto_const_nhds).add hT4).add hT5
  have hA2 : Tendsto A atTop
      (𝓝 (0 + (∫ r in Ioi (0 : ℝ), f (p 0 - r)) + T3 + (∫ r in Ioi (0 : ℝ), f (p n + r)) + 0)) :=
    hsum.congr' (by
      filter_upwards [eventually_ge_atTop (|X₀| + Mre + 1)] with X hX using (hident X hX).symm)
  have := tendsto_nhds_unique hAlim hA2
  rw [this]; ring

end QSeries.Analytic
