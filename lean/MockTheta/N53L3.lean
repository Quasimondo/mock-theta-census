module

public import MockTheta.N53L1
public import MockTheta.N51DecV
import Mathlib.Tactic

/-!
# v258 Lemma P351 (1), part 3: (L1) and the Taylor bound with uniform constants

Notation of v19 §4 and `MockTheta.N51.N51DecV`: `0 < a < 1`, `W² + W = e^{−2πia}`, `Im W < 0`,
`w₁ = Log W`, `V = N51.n51_dV a` (`= n53_Va a`). The fixed-`a` statements `N51.n51_dv_L1` and
`N51.n51_dv_taylor` have existential constants; here they are given explicitly in terms of
`Im W`, `|W|` and a bound `B` of `V` on a disc, so that they can be chosen uniformly for
`a ∈ [a₁, a₂] ⊂ (0, 1)` (v258 Lemma P351, proof of (1)):

* `n53_l_L1`: `Im V(w₁ + s) − Im V(w₁) ≥ (m/2)·min(s², |s|)` with
  `m = (−Im W)/(3(1 + 3|W|)²)` (the proof of `N51.n51_dv_L1`, constant made explicit);
* `n53_l_taylor`: if `R ≤ (π + arg W)/2` and `|V(w₁ + z)| ≤ B` for `|z| ≤ R`, then
  `|V(w₁ + s) − V(w₁) − V″(w₁)s²/2 − A₃s³| ≤ (2|B|/R⁴)·s⁴` for `|s| ≤ R/2`, with
  `|A₃| ≤ (C₄(R/2)⁴ + 2|B| + |V″(w₁)|(R/2)²/2)/(R/2)³` (the proof of `N51.n51_dv_taylor`);
* `n53_l_Bunif`: such a `B` for all `a ∈ [a₁, a₂]` at once (compactness of
  `[a₁, a₂] × {|z| ≤ R}`).
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N53

open MockTheta.V189 MockTheta.N46 MockTheta.N47 MockTheta.N49 MockTheta.N51 QSeries.Analytic

section W

variable {a : ℝ} {W : ℂ}

/-- **(L1) with an explicit constant** (the proof of `N51.n51_dv_L1`). -/
theorem n53_l_L1 (ha0 : 0 < a) (ha1 : a < 1) (hW : W ^ 2 + W = cexp (-(2 * π * I * a)))
    (hWi : W.im < 0) (s : ℝ) :
    (1 / 3 * (-W.im) / (1 + 3 * ‖W‖) ^ 2) / 2 * min (s ^ 2) |s| ≤
      (n51_dV a (Complex.log W + s)).im - (n51_dV a (Complex.log W)).im := by
  set g' : ℝ → ℝ := fun σ ↦
    (-1 - cexp (Complex.log W + σ) / (1 + cexp (Complex.log W + σ))).im
  have hg'e : ∀ σ : ℝ, g' σ = Real.exp σ * (-W.im) / normSq (1 + Real.exp σ * W) := by
    intro σ
    simp only [g', sub_im, neg_im, one_im, neg_zero, zero_sub, n51_dv_div_im, n51_dw_exp hWi]
    rw [im_ofReal_mul]; ring
  set m : ℝ := 1 / 3 * (-W.im) / (1 + 3 * ‖W‖) ^ 2
  have hm : 0 < m := by
    have : 0 < -W.im := by linarith
    positivity
  have h := n51_dv_L1_gen (φ := fun σ ↦ (n51_dV a (Complex.log W + σ)).im)
    (g := fun σ ↦ (n51_dV1 a (Complex.log W + σ)).im) (g' := g') hm
    (fun σ ↦ n51_dv_im_line (n51_dv_hasDeriv a (n51_dw_strip hWi σ)))
    (fun σ ↦ n51_dv_im_line (n51_dv1_hasDeriv a (n51_dw_strip hWi σ)))
    (by
      have hc := n51_dw_crit ha0 ha1 hW hWi
      simp only [ofReal_zero, add_zero, n51_dV1]
      rw [Complex.exp_log (n51_dw_ne hWi), show -Complex.log W - 2 * π * I * a -
        Complex.log (1 + W) = -(Complex.log W + 2 * π * I * a + Complex.log (1 + W)) by ring,
        hc]; simp)
    (fun σ ↦ by
      rw [hg'e]
      have : 0 < -W.im := by linarith
      have : 0 ≤ normSq (1 + Real.exp σ * W) := normSq_nonneg _
      positivity)
    (fun σ hσ ↦ by
      rw [hg'e]
      rw [abs_le] at hσ
      have hW0 : 0 < -W.im := by linarith
      have he1 : 1 / 3 ≤ Real.exp σ := by
        have h1 : Real.exp (-1) ≤ Real.exp σ := Real.exp_le_exp.2 hσ.1
        have h2 : 1 / 3 ≤ Real.exp (-1) := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (Real.exp_pos 1) Real.exp_one_lt_three.le
        linarith
      have he3 : Real.exp σ ≤ 3 := by
        have h1 : Real.exp σ ≤ Real.exp 1 := Real.exp_le_exp.2 hσ.2
        linarith [Real.exp_one_lt_three]
      have hN : normSq (1 + Real.exp σ * W) ≤ (1 + 3 * ‖W‖) ^ 2 := by
        rw [Complex.normSq_eq_norm_sq]
        have : ‖1 + (Real.exp σ : ℂ) * W‖ ≤ 1 + 3 * ‖W‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos σ).le]
          gcongr
        gcongr
      have hNp : 0 < normSq (1 + Real.exp σ * W) := by
        refine normSq_pos.2 fun h0 ↦ ?_
        have := congrArg Complex.im h0
        simp only [add_im, one_im, zero_add, im_ofReal_mul, zero_im] at this
        have : 0 < Real.exp σ * (-W.im) := by positivity
        linarith
      simp only [m]
      rw [div_le_div_iff₀ (by positivity) hNp]
      have : 1 / 3 * -W.im * normSq (1 + Real.exp σ * W) ≤
          1 / 3 * -W.im * (1 + 3 * ‖W‖) ^ 2 := by gcongr
      have : 1 / 3 * -W.im * (1 + 3 * ‖W‖) ^ 2 ≤ Real.exp σ * -W.im * (1 + 3 * ‖W‖) ^ 2 := by
        gcongr
      linarith) s
  simpa only [ofReal_zero, add_zero] using h

/-- **Taylor at `w₁` with explicit constants** (the proof of `N51.n51_dv_taylor`, with the
bound `B` of `V` on the disc `|z| ≤ R` around `w₁` as a hypothesis). -/
theorem n53_l_taylor (ha0 : 0 < a) (ha1 : a < 1) (hW : W ^ 2 + W = cexp (-(2 * π * I * a)))
    (hWi : W.im < 0) {R B : ℝ} (hR : 0 < R) (hRW : R ≤ (π + arg W) / 2)
    (hB : ∀ z ∈ closedBall (0 : ℂ) R, ‖n51_dV a (Complex.log W + z)‖ ≤ B) :
    ∃ A3 : ℂ, ‖A3‖ ≤ (2 * |B| / R ^ 4 * (R / 2) ^ 4 + 2 * |B| +
        ‖-(1 + 2 * W) / (1 + W)‖ / 2 * (R / 2) ^ 2) / (R / 2) ^ 3 ∧
      ∀ s : ℝ, |s| ≤ R / 2 →
      ‖n51_dV a (Complex.log W + s) - n51_dV a (Complex.log W) -
        (-(1 + 2 * W) / (1 + W)) / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ 2 * |B| / R ^ 4 * s ^ 4 := by
  have hA := n51_dw_arg hWi
  set f : ℂ → ℂ := fun z ↦ n51_dV a (Complex.log W + z) with hf
  have hstrip : ∀ z ∈ closedBall (0 : ℂ) R, |(Complex.log W + z).im| < π := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    have h1 := abs_im_le_norm z
    rw [abs_le] at h1
    rw [add_im, log_im, abs_lt]; constructor <;> linarith
  have hfd : ∀ z ∈ closedBall (0 : ℂ) R,
      HasDerivAt f (n51_dV1 a (Complex.log W + z)) z := fun z hz ↦ by
    have := (n51_dv_hasDeriv a (hstrip z hz)).comp z ((hasDerivAt_id z).const_add _)
    rw [mul_one] at this; exact this
  have hdiff : DifferentiableOn ℂ f (closedBall 0 R) := fun z hz ↦
    (hfd z hz).differentiableAt.differentiableWithinAt
  have hball : ball (0 : ℂ) R ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 hR
  have hd1 : deriv f =ᶠ[𝓝 0] fun z ↦ n51_dV1 a (Complex.log W + z) := by
    filter_upwards [hball] with z hz
    exact (hfd z (ball_subset_closedBall hz)).deriv
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) R := mem_closedBall_self hR.le
  have hD1 : iteratedDeriv 1 f 0 = 0 := by
    rw [iteratedDeriv_one, (hfd 0 h0).deriv, add_zero, n51_dV1,
      Complex.exp_log (n51_dw_ne hWi), show -Complex.log W - 2 * π * I * a -
        Complex.log (1 + W) = -(Complex.log W + 2 * π * I * a + Complex.log (1 + W)) by ring,
      n51_dw_crit ha0 ha1 hW hWi, neg_zero]
  have hD2 : iteratedDeriv 2 f 0 = -(1 + 2 * W) / (1 + W) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq]
    have := (n51_dv1_hasDeriv a (hstrip 0 h0)).comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add
      (Complex.log W))
    rw [mul_one] at this
    rw [show (fun z ↦ n51_dV1 a (Complex.log W + z)) = n51_dV1 a ∘ HAdd.hAdd (Complex.log W)
      from rfl, this.deriv]
    simp only [add_zero, Complex.exp_log (n51_dw_ne hWi)]
    have := n51_dw_one_ne hWi
    field_simp; ring
  set A3 := iteratedDeriv 3 f 0 / 6
  have hT : ∀ s : ℝ, |s| ≤ R / 2 →
      ‖n51_dV a (Complex.log W + s) - n51_dV a (Complex.log W) -
        (-(1 + 2 * W) / (1 + W)) / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ 2 * |B| / R ^ 4 * s ^ 4 := by
    intro s hs
    have hz : ‖(s : ℂ)‖ ≤ R / 2 := by rwa [Complex.norm_real, Real.norm_eq_abs]
    have hT := norm_sub_taylor_le_of_sphere hR hdiff
      (fun z hz ↦ hB z (sphere_subset_closedBall hz)) 4 hz
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero, hD1, hD2,
      zero_add, Nat.factorial, Nat.cast_one, div_one, pow_zero, mul_one, zero_mul,
      add_zero] at hT
    have e : f s - (f 0 + -(1 + 2 * W) / (1 + W) / ((Nat.succ 1 * 1 : ℕ) : ℂ) * s ^ 2 +
        iteratedDeriv 3 f 0 / ((Nat.succ 2 * (Nat.succ 1 * 1) : ℕ) : ℂ) * s ^ 3) =
        n51_dV a (Complex.log W + s) - n51_dV a (Complex.log W) -
          (-(1 + 2 * W) / (1 + W)) / 2 * s ^ 2 - A3 * s ^ 3 := by
      simp only [hf, add_zero, A3]; push_cast; ring
    rw [e] at hT
    refine hT.trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, div_pow, show |s| ^ 4 = s ^ 4 by
      rw [pow_abs]; exact abs_of_nonneg (by positivity)]
    have : 2 * B ≤ 2 * |B| := by linarith [le_abs_self B]
    have hR4 : 0 < R ^ 4 := by positivity
    rw [mul_div_assoc', div_mul_eq_mul_div]
    gcongr
  refine ⟨A3, ?_, hT⟩
  -- the bound of `A₃` from the Taylor bound at `s = R/2`
  set s₀ : ℝ := R / 2
  have hs₀ : 0 < s₀ := by positivity
  have h1 := hT s₀ (by rw [abs_of_pos hs₀])
  have hs₀m : ((s₀ : ℝ) : ℂ) ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hs₀.le]
    simp only [s₀]; linarith
  have hb1 : ‖n51_dV a (Complex.log W + s₀)‖ ≤ |B| := (hB _ hs₀m).trans (le_abs_self B)
  have hb0 : ‖n51_dV a (Complex.log W)‖ ≤ |B| := by
    have := hB 0 h0; rw [add_zero] at this; exact this.trans (le_abs_self B)
  rw [le_div_iff₀ (by positivity)]
  set A2 : ℂ := -(1 + 2 * W) / (1 + W)
  have e : A3 * (s₀ : ℂ) ^ 3 = -(n51_dV a (Complex.log W + s₀) - n51_dV a (Complex.log W) -
      A2 / 2 * (s₀ : ℂ) ^ 2 - A3 * (s₀ : ℂ) ^ 3) + n51_dV a (Complex.log W + s₀) -
      n51_dV a (Complex.log W) - A2 / 2 * (s₀ : ℂ) ^ 2 := by ring
  have hn : ‖A3 * (s₀ : ℂ) ^ 3‖ = ‖A3‖ * s₀ ^ 3 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs₀.le]
  have hA2n : ‖A2 / 2 * (s₀ : ℂ) ^ 2‖ = ‖A2‖ / 2 * s₀ ^ 2 := by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs₀.le,
      Complex.norm_ofNat]
  rw [← hn, e]
  refine (norm_sub_le _ _).trans ?_
  rw [hA2n]
  have := norm_sub_le (-(n51_dV a (Complex.log W + s₀) - n51_dV a (Complex.log W) -
      A2 / 2 * (s₀ : ℂ) ^ 2 - A3 * (s₀ : ℂ) ^ 3) + n51_dV a (Complex.log W + s₀))
    (n51_dV a (Complex.log W))
  have := norm_add_le (-(n51_dV a (Complex.log W + s₀) - n51_dV a (Complex.log W) -
      A2 / 2 * (s₀ : ℂ) ^ 2 - A3 * (s₀ : ℂ) ^ 3)) (n51_dV a (Complex.log W + s₀))
  rw [norm_neg] at this
  linarith

end W

/-- **A bound of `V` on the discs, uniform on `[a₁, a₂]`**: if `R ≤ (π + arg W₁(a))/2` on
`[a₁, a₂] ⊂ (0, 1)`, there is `B` with `|V_a(w₁(a) + z)| ≤ B` for all `a ∈ [a₁, a₂]`,
`|z| ≤ R`. -/
theorem n53_l_Bunif {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1) {R : ℝ}
    (hRK : ∀ a ∈ Icc a₁ a₂, R ≤ (π + arg (n46_W1 a)) / 2) :
    ∃ B : ℝ, ∀ a ∈ Icc a₁ a₂, ∀ z ∈ closedBall (0 : ℂ) R,
      ‖n51_dV a (Complex.log (n46_W1 a) + z)‖ ≤ B := by
  set S : Set (ℝ × ℂ) := Icc a₁ a₂ ×ˢ closedBall (0 : ℂ) R
  set F : ℝ × ℂ → ℂ := fun p ↦ n51_dV p.1 (Complex.log (n46_W1 p.1) + p.2)
  have hc : ContinuousOn F S := by
    intro p hp
    obtain ⟨ha, hz⟩ := hp
    have ha0 : 0 < p.1 := by linarith [ha.1]
    have ha1 : p.1 < 1 := by linarith [ha.2]
    have hWi := n53_l_W1_im_neg ha0 ha1
    have hA := n51_dw_arg hWi
    have hR := hRK p.1 ha
    have hstrip : |(Complex.log (n46_W1 p.1) + p.2).im| < π := by
      rw [mem_closedBall_zero_iff] at hz
      have h1 := abs_im_le_norm p.2
      rw [abs_le] at h1
      rw [add_im, log_im, abs_lt]; constructor <;> linarith
    have hW1c : ContinuousAt (fun q : ℝ × ℂ ↦ n46_W1 q.1) p := by
      have : ContinuousAt n46_W1 p.1 := by
        have := (n46_hasDerivAt_W ha0 ha1).continuousAt
        exact (continuousAt_const.sub this : ContinuousAt (fun a ↦ -1 - n46_W a) p.1)
      exact this.comp continuousAt_fst
    have hslit : n46_W1 p.1 ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr hWi.ne)
    have hw : ContinuousAt (fun q : ℝ × ℂ ↦ Complex.log (n46_W1 q.1) + q.2) p :=
      ((continuousAt_clog hslit).comp (f := fun q : ℝ × ℂ ↦ n46_W1 q.1) hW1c).add continuousAt_snd
    have hL : ContinuousAt (fun q : ℝ × ℂ ↦ Li2c (-cexp (Complex.log (n46_W1 q.1) + q.2))) p :=
      (hasDerivAt_Li2c (n47_neg_exp_mem_Ud hstrip)).continuousAt.comp
        (f := fun q : ℝ × ℂ ↦ -cexp (Complex.log (n46_W1 q.1) + q.2)) hw.cexp.neg
    have ha : ContinuousAt (fun q : ℝ × ℂ ↦ ((q.1 : ℝ) : ℂ)) p :=
      (continuous_ofReal.comp continuous_fst).continuousAt
    have : ContinuousAt F p := by
      simp only [F, n51_dV]
      exact ((hw.pow 2).div_const 2).neg.sub ((continuousAt_const.mul ha).mul hw) |>.add hL
    exact this.continuousWithinAt
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) R)).exists_bound_of_continuousOn hc
  exact ⟨B, fun a ha z hz ↦ hB (a, z) ⟨ha, hz⟩⟩

end MockTheta.N53
