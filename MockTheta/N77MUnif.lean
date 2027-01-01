module

public import MockTheta.N77MCore
public import MockTheta.N53L1
import Mathlib.Tactic

/-!
# v26 Theorem 7′ uniformly in `a` on compact subsets of `(0, 1)` (for `Im x > 0`)

Notation of `MockTheta.N77MCore`; `W₁(a) = N46.n46_W1 a = −1 − W(a)` is the root of
`W² + W = e^{−2πia}` with `Im W₁ < 0`.

* `n77_mm_dvL1`: (L1) at real `x` with the explicit constant
  `c = (1/6)·(−Im W)/(1 + 3|W|)²` (the proof of `N51.n51_dv_L1`);
* `n77_mm_taylor`: the Taylor bound at `w₁` with explicit constants from a bound `B` of `V` on a
  disc of radius `R ≤ (π + arg W)/2` (as `N56.n56_u_taylor` on the growing side);
* `n77_mm_Bunif`: such a `B` uniform for `a ∈ [a₁, a₂] ⊂ (0, 1)`, `W = W₁(a)`;
* `n77_mm_thm7_unif`: `|I(a/b) − M(x)| ≤ C·|x|·|M(x)|` with one `C`, one `x₁` for all
  `a ∈ [a₁, a₂]`, `W = W₁(a)`, `0 < arg x ≤ 60°`, `|x| ≤ x₁`.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N47 MockTheta.N49 MockTheta.N51
  MockTheta.N53 MockTheta.N54 MockTheta.V189 QSeries.Analytic

section W

variable {a : ℝ} {W : ℂ}

/-- **(L1) at real `x` with explicit constant** `c = (1/6)·(−Im W)/(1 + 3|W|)²`. -/
theorem n77_mm_dvL1 (ha0 : 0 < a) (ha1 : a < 1) (hW : W ^ 2 + W = cexp (-(2 * π * I * a)))
    (hWi : W.im < 0) (s : ℝ) :
    1 / 3 * (-W.im) / (1 + 3 * ‖W‖) ^ 2 / 2 * min (s ^ 2) |s| ≤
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

/-- **Taylor at `w₁` with explicit constants**: if `|V(w₁ + z)| ≤ B` for `|z| ≤ R`,
`0 < R ≤ (π + η₁)/2`, then with `A₂ = −(1 + 2W)/(1 + W)` there is `A₃`,
`|A₃| ≤ (2|B|/R⁴·(R/2)⁴ + 2|B| + |A₂|/2·(R/2)²)/(R/2)³`, with
`|V(w₁ + s) − V(w₁) − A₂s²/2 − A₃s³| ≤ 2|B|/R⁴·s⁴` for `|s| ≤ R/2`. -/
theorem n77_mm_taylor (ha0 : 0 < a) (ha1 : a < 1) (hW : W ^ 2 + W = cexp (-(2 * π * I * a)))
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
  set A2 : ℂ := -(1 + 2 * W) / (1 + W)
  have hT : ∀ s : ℝ, |s| ≤ R / 2 →
      ‖n51_dV a (Complex.log W + s) - n51_dV a (Complex.log W) -
        A2 / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ 2 * |B| / R ^ 4 * s ^ 4 := by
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
          A2 / 2 * s ^ 2 - A3 * s ^ 3 := by
      simp only [hf, add_zero, A2, A3]; push_cast; ring
    rw [e] at hT
    refine hT.trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, div_pow, show |s| ^ 4 = s ^ 4 by
      rw [pow_abs]; exact abs_of_nonneg (by positivity)]
    have : 2 * B ≤ 2 * |B| := by linarith [le_abs_self B]
    have hR4 : 0 < R ^ 4 := by positivity
    rw [mul_div_assoc', div_mul_eq_mul_div]
    gcongr
  refine ⟨A3, ?_, hT⟩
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

/-- `W₁(a)` solves `W² + W = e^{−2πia}`. -/
lemma n77_mm_W1_eq (a : ℝ) : n46_W1 a ^ 2 + n46_W1 a = cexp (-(2 * π * I * a)) := by
  rw [n53_l_W1_sq]; congr 1; ring

/-- `π + arg W₁(a) ≥ Im W(a)/2`. -/
lemma n77_mm_arg_W1 {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    (n46_W a).im / 2 ≤ π + arg (n46_W1 a) := by
  have := n53_l_eta_le h0 h1
  rw [abs_le] at this
  linarith [this.1]

/-- `|−(1 + 2W₁)/(1 + W₁)| ≤ 10`. -/
lemma n77_mm_A2_W1 (a : ℝ) : ‖-(1 + 2 * n46_W1 a) / (1 + n46_W1 a)‖ ≤ 10 := by
  have h1 : 1 / 2 ≤ ‖1 + n46_W1 a‖ := by
    rw [n53_l_norm_one_add_W1]; exact n53_l_norm_W_ge a
  rw [norm_div, norm_neg, div_le_iff₀ (by linarith)]
  have : ‖1 + 2 * n46_W1 a‖ ≤ 5 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_ofNat]; linarith [n53_l_norm_W1_le a]
  linarith

/-- **A bound of `V` on the discs at `w₁(a)`, uniform on `[a₁, a₂]`**: if
`R ≤ (π + arg W₁(a))/2` on `[a₁, a₂] ⊂ (0, 1)`, there is `B` with `|V_a(w₁(a) + z)| ≤ B` for all
`a ∈ [a₁, a₂]`, `|z| ≤ R`. -/
theorem n77_mm_Bunif {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1) {R : ℝ}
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
    have hWc : ContinuousAt (fun q : ℝ × ℂ ↦ n46_W1 q.1) p := by
      have : ContinuousAt (fun q : ℝ × ℂ ↦ n46_W q.1) p :=
        (n46_hasDerivAt_W ha0 ha1).continuousAt.comp continuousAt_fst
      simp only [n46_W1]
      exact continuousAt_const.sub this
    have hslit : n46_W1 p.1 ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr hWi.ne)
    have hw : ContinuousAt (fun q : ℝ × ℂ ↦ Complex.log (n46_W1 q.1) + q.2) p :=
      ((continuousAt_clog hslit).comp (f := fun q : ℝ × ℂ ↦ n46_W1 q.1) hWc).add
        continuousAt_snd
    have hL : ContinuousAt (fun q : ℝ × ℂ ↦ Li2c (-cexp (Complex.log (n46_W1 q.1) + q.2))) p :=
      (hasDerivAt_Li2c (n47_neg_exp_mem_Ud hstrip)).continuousAt.comp
        (f := fun q : ℝ × ℂ ↦ -cexp (Complex.log (n46_W1 q.1) + q.2)) hw.cexp.neg
    have ha : ContinuousAt (fun q : ℝ × ℂ ↦ ((q.1 : ℝ) : ℂ)) p :=
      (continuous_ofReal.comp continuous_fst).continuousAt
    have : ContinuousAt F p := by
      simp only [F, n51_dV]
      exact ((hw.pow 2).div_const 2).neg.sub
        ((continuousAt_const.mul ha).mul hw) |>.add hL
    exact this.continuousWithinAt
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) R)).exists_bound_of_continuousOn hc
  exact ⟨B, fun a ha z hz ↦ hB (a, z) ⟨ha, hz⟩⟩

/-- **v26 Theorem 7′ uniformly for `a ∈ [a₁, a₂] ⊂ (0, 1)`** on `0 < arg x ≤ 60°`:
`|I(a/b) − M(x)| ≤ C·|x|·|M(x)|`, `M = n54_s_M a W₁(a) x`, with one `C` and one `x₁` for all
`a ∈ [a₁, a₂]`, all `0 < δ < π/3` and all `x ≠ 0`, `|x| ≤ x₁`, `0 < arg x ≤ π/3`. -/
theorem n77_mm_thm7_unif {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc a₁ a₂, ∀ δ : ℝ, 0 < δ → δ < π / 2 - π / 6 →
      ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 < arg x → arg x ≤ π / 3 →
      ‖n29_FI δ x (a / z9_b x) - n54_s_M a (n46_W1 a) x‖ ≤
        C * ‖x‖ * ‖n54_s_M a (n46_W1 a) x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨m, hm, hmK⟩ := n53_l_unif h0 h1
  set R : ℝ := m / 4 with hRdef
  have hR : 0 < R := by positivity
  have hRK : ∀ a ∈ Icc a₁ a₂, R ≤ (π + arg (n46_W1 a)) / 2 := by
    intro a ha
    have := n77_mm_arg_W1 (a := a) (by linarith [ha.1]) (by linarith [ha.2])
    have := hmK a ha
    simp only [R]; linarith
  obtain ⟨B, hB⟩ := n77_mm_Bunif h0 h1 hRK
  set c : ℝ := m / 294 with hcdef
  have hc0 : 0 < c := by positivity
  set Φ3 : ℝ := (2 * |B| / R ^ 4 * (R / 2) ^ 4 + 2 * |B| + 10 / 2 * (R / 2) ^ 2) / (R / 2) ^ 3
  obtain ⟨K, x₁, hx₁, hcore⟩ := n77_mm_core (c := c) (r := R / 2) (C₄ := 2 * |B| / R ^ 4)
    (Φ3 := Φ3) (A := 10) (ε := m / 2) hc0 (by positivity) (by positivity) (by positivity)
    (by norm_num) (by positivity)
  refine ⟨K, x₁, hx₁, fun a ha δ hδ hδ2 x hx0 hxx harg0 harg1 ↦ ?_⟩
  have ha0 : 0 < a := by linarith [ha.1]
  have ha1 : a < 1 := by linarith [ha.2]
  set W := n46_W1 a with hWdef
  have hW : W ^ 2 + W = cexp (-(2 * π * I * a)) := n77_mm_W1_eq a
  have hWi : W.im < 0 := n53_l_W1_im_neg ha0 ha1
  have hmW := hmK a ha
  have hεW : m / 2 ≤ π + arg W := (n77_mm_arg_W1 ha0 ha1).trans' (by linarith)
  -- (L1)
  have hL1 : ∀ s : ℝ, c * min (s ^ 2) |s| ≤
      (n51_dV a (Complex.log W + s)).im - (n51_dV a (Complex.log W)).im := by
    intro s
    refine le_trans ?_ (n77_mm_dvL1 ha0 ha1 hW hWi s)
    apply mul_le_mul_of_nonneg_right _ (le_min (sq_nonneg s) (abs_nonneg s))
    have hWn := n53_l_norm_W1_le a
    have hWim : m ≤ -W.im := by rw [hWdef, n53_l_W1_im]; linarith
    have hden : (1 + 3 * ‖W‖) ^ 2 ≤ 49 := by
      have : 0 ≤ ‖W‖ := norm_nonneg _
      nlinarith
    have hpos : 0 < (1 + 3 * ‖W‖) ^ 2 := by positivity
    simp only [c]
    rw [div_div, le_div_iff₀ (by positivity)]
    nlinarith
  -- Taylor
  obtain ⟨A3, hA3, hTay⟩ := n77_mm_taylor ha0 ha1 hW hWi hR (hRK a ha) (hB a ha)
  have hA3' : ‖A3‖ ≤ Φ3 := by
    refine hA3.trans ?_
    simp only [Φ3]
    gcongr
    exact n77_mm_A2_W1 a
  -- the sector
  have hxi : 0 < x.im := by
    rcases (arg_nonneg_iff.1 harg0.le).lt_or_eq with h | h
    · exact h
    · exfalso
      have : arg x = 0 ∨ arg x = π := by
        rcases lt_trichotomy x.re 0 with hr | hr | hr
        · exact Or.inr (arg_eq_pi_iff.2 ⟨hr, h.symm⟩)
        · exact absurd (Complex.ext hr h.symm) hx0
        · exact Or.inl (arg_eq_zero_iff.2 ⟨hr.le, h.symm⟩)
      rcases this with h' | h' <;> linarith
  have hcone := n54_s_cone hx0 harg0.le harg1
  have hb : |arg (z9_b x)| = arg x / 2 := by
    rw [n54_s_arg_b hx0, abs_of_nonneg (by linarith)]
  exact hcore a W A3 ha0 ha1 hW hWi hεW (n77_mm_A2_W1 a) hA3' hL1 hTay x hxi hcone hxx δ hδ
    (by rw [hb]; linarith)

end MockTheta.N77
