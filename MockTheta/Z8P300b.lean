module

public import MockTheta.Z8P300a
public import MockTheta.Z8U
public import MockTheta.LemmaP185
import Mathlib.Tactic

/-!
# v231 Lemma P300 (b) at `z = 1`: `f_r(x) = e^{U(X)/T}(𝔞_r(X) + O(t))`

For odd `m`, `ζ` a primitive `m`-th root of unity, `T = m²t`, `X = Tx` with `Re X ≥ 0`,
`|Im X| ≤ 1`: `f_r(x) = e^{U(X)/T}·𝔞_r(X)·e^{E}` with `|E| ≤ Ct` and `|𝔞_r(X)| ≤ C`, `C`
depending on `m` only. Here `𝔞_r(X) = ζ^{r(r+1)/2}e^{B_r(X)}`,
`B_r(X) = −(r + ½)X/m + Σ_ρ (θ_ρ/m − ½)log(1 + ζ^ρY) − Σ_ρ (ρ/m − ½)log(1 + ζ^ρ)`,
`Y = e^{−X/m}`, `θ_ρ = ρ + mε_ρ` (the addendum's form of `𝔞_r` is recovered at the saddle in
`MockTheta/Z8Amp.lean`). The proof is the addendum's: Lemma P185 (b) of v189 for each
`(u; Q)_∞`; `Li₂(ve^{−θt}) − Li₂(v) = θt·log(1 − v) + O(t²)` and
`log(1 − ve^{−θt}) = log(1 − v) + O(t)` by the mean value inequality along `s ↦ ve^{−s}`;
`Σ_ρ Li₂(−ζ^ρY) = Li₂(−Y^m)/m`. The lower bound `|1 + ζ^ρe^{−W/m}| ≥ δ` (`Re W ≥ 0`,
`|Im W| ≤ 1`) is obtained by compactness in place of the explicit `sin((π − y₁)/m)`.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.Z8

open MockTheta.V231 MockTheta.V189 QSeries.Analytic

/-- `L(u) = Li₂(u)/(mt) − ½log(1 − u) + R(u, mt/2)`, so that `(u; e^{−mt})_∞ = e^{−L(u)}`. -/
def z8_L (m : ℕ) (t : ℝ) (z : ℂ) : ℂ :=
  V210.Li2 z / ((m : ℂ) * t) - Complex.log (1 - z) / 2 + Rrem z (((m : ℝ) * t / 2 : ℝ) : ℂ)

lemma z8_Sec {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    (((m : ℝ) * t / 2 : ℝ) : ℂ) ∈ Sec := by
  have : (0 : ℝ) < m * t / 2 := by have : (0 : ℝ) < m := by exact_mod_cast hm
                                   positivity
  refine ⟨by simpa using this, ?_⟩
  simp only [ofReal_im, abs_zero, ofReal_re]; positivity

/-- Lemma P185 (b) of v189 with `2τ = mt`: `(z; e^{−mt})_∞ = e^{−L(z)}` for `|z| ≤ 1`, `z ≠ 1`. -/
lemma z8_qpi_eq {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hz1 : z ≠ 1) : qPochhammerInf z (z8_Q m t) = cexp (-z8_L m t z) := by
  have h := ((lemmaP185_b (z8_Sec hm ht)).2.1 z hz hz1).2
  have e1 : cexp (-2 * (((m : ℝ) * t / 2 : ℝ) : ℂ)) = z8_Q m t := by
    rw [z8_Q]; congr 1; push_cast; ring
  have e2 : V210.Li2 z / (2 * (((m : ℝ) * t / 2 : ℝ) : ℂ)) = V210.Li2 z / ((m : ℂ) * t) := by
    congr 1; push_cast; ring
  rw [e1, e2] at h
  exact (hasProd_qPochhammerInf z (z8_norm_Q hm ht)).unique h

/-- `|1 + pe^{−W/m}| ≥ δ` for `p^m = 1`, `Re W ≥ 0`, `|Im W| ≤ 1` (`m` odd), by compactness. -/
lemma z8_delta {m : ℕ} (hodd : Odd m) : ∃ δ > 0, ∀ p : ℂ, p ^ m = 1 → ∀ W : ℂ, 0 ≤ W.re →
    |W.im| ≤ 1 → δ ≤ ‖1 + p * cexp (-W / m)‖ := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set R : Set ℂ := {p | p ^ m = 1}
  have hRc : IsCompact R := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (continuous_pow m)
      continuous_const) (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1) |>.subset ?_)
    intro p hp
    have := congrArg norm (show p ^ m = 1 from hp)
    rw [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne'] at this
    simp [this]
  set K := R ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)
  have hK : IsCompact K := hRc.prod (isCompact_Icc.prod isCompact_Icc)
  set F : ℂ × ℝ × ℝ → ℝ := fun x ↦
    ‖1 + x.1 * ((x.2.1 : ℂ) * cexp (-((x.2.2 / m : ℝ) : ℂ) * I))‖
  have hF : Continuous F := by fun_prop
  have hne : K.Nonempty := ⟨(1, 0, 0), by simp [K, R]⟩
  obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hne hF.continuousOn
  refine ⟨F x0, ?_, fun p hp W hW hWi ↦ ?_⟩
  · obtain ⟨p, l, y⟩ := x0
    obtain ⟨hp, ⟨hl0, hl1⟩, ⟨hy0, hy1⟩⟩ := hx0
    refine norm_pos_iff.2 fun h0 ↦ ?_
    have hp1 : ‖p‖ = 1 := by
      have := congrArg norm (show p ^ m = 1 from hp)
      rwa [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne'] at this
    have he : cexp (-((y / m : ℝ) : ℂ) * I) = cexp (((-(y / m) : ℝ) : ℂ) * I) := by
      push_cast; ring_nf
    have he1 : ‖cexp (-((y / m : ℝ) : ℂ) * I)‖ = 1 := by
      rw [he, Complex.norm_exp_ofReal_mul_I]
    have hpe : p * ((l : ℂ) * cexp (-((y / m : ℝ) : ℂ) * I)) = -1 := by
      linear_combination h0
    have hl : l = 1 := by
      have := congrArg norm hpe
      rw [norm_mul, norm_mul, hp1, he1, Complex.norm_real, Real.norm_of_nonneg hl0, norm_neg,
        norm_one] at this
      linarith
    rw [hl, Complex.ofReal_one, one_mul] at hpe
    have hpow := congrArg (· ^ m) hpe
    rw [mul_pow, show p ^ m = 1 from hp, one_mul, hodd.neg_one_pow, ← Complex.exp_nat_mul] at hpow
    have hre := congrArg Complex.re hpow
    rw [Complex.exp_re] at hre
    have e3 : ((m : ℂ) * (-((y / m : ℝ) : ℂ) * I)).re = 0 := by simp
    have e4 : ((m : ℂ) * (-((y / m : ℝ) : ℂ) * I)).im = -y := by
      simp; field_simp
    rw [e3, e4, Real.exp_zero, one_mul, Real.cos_neg] at hre
    have : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three],
      by linarith [Real.pi_gt_three]⟩
    simp at hre; linarith
  · have hx : (p, Real.exp (-W.re / m), W.im) ∈ K := by
      refine ⟨hp, ⟨(Real.exp_pos _).le, ?_⟩, ?_⟩
      · rw [Real.exp_le_one_iff]
        have : 0 ≤ W.re / m := by positivity
        rw [neg_div]; linarith
      · exact ⟨by linarith [(abs_le.1 hWi).1], (abs_le.1 hWi).2⟩
    have := hmin hx
    refine this.trans_eq ?_
    simp only [F]
    congr 3
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp [neg_div]

/-- Points `w` with `|w| ≤ 1` and `|1 − w| ≥ δ > 0` lie in `ℂ ∖ [1, ∞)`. -/
lemma z8_mem_Uslit_of {w : ℂ} {δ : ℝ} (hδ : 0 < δ) (hw : ‖w‖ ≤ 1) (h1 : δ ≤ ‖1 - w‖) :
    w ∈ Uslit ∧ w ≠ 1 := by
  have hw1 : w ≠ 1 := fun h ↦ by rw [h, sub_self, norm_zero] at h1; linarith
  exact ⟨mem_Ud_of_norm_le hw hw1, hw1⟩

lemma z8_fL_mul (w : ℂ) : fL w * -w = Complex.log (1 - w) := by
  rcases eq_or_ne w 0 with rfl | h
  · simp
  · rw [fL_eq h]; field_simp

/-- The step `u = ve^{−θt}` in Lemma P300 (b):
`L(ve^{−θt}) = Li₂(v)/(mt) + (θ/m)log(1 − v) − ½log(1 − v) + O(t)`. -/
theorem z8_L_approx {m : ℕ} (hm : 0 < m) {t θ δ : ℝ} (ht : 0 < t) (hθ : 0 ≤ θ) (hδ : 0 < δ)
    {v : ℂ} (hv : ∀ s : ℝ, 0 ≤ s → ‖v * cexp (-(s : ℂ))‖ ≤ 1 ∧ δ ≤ ‖1 - v * cexp (-(s : ℂ))‖) :
    ‖z8_L m t (v * cexp (-((θ : ℂ) * t))) -
        (V210.Li2 v / ((m : ℂ) * t) + θ / m * Complex.log (1 - v) - Complex.log (1 - v) / 2)‖ ≤
      θ ^ 2 * t / (m * δ) + θ * t / (2 * δ) + 8 * m * t / (3 * δ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set w : ℝ → ℂ := fun s ↦ v * cexp (-(s : ℂ)) with hwdef
  have hU : ∀ s : ℝ, 0 ≤ s → w s ∈ Uslit ∧ w s ≠ 1 := fun s hs ↦
    z8_mem_Uslit_of hδ (hv s hs).1 (hv s hs).2
  have hslit : ∀ s : ℝ, 0 ≤ s → 1 - w s ∈ slitPlane := fun s hs ↦ (hU s hs).1
  -- derivatives in the real variable `s`
  have hwd : ∀ s : ℝ, HasDerivAt (fun z : ℂ ↦ v * cexp (-z)) (-(v * cexp (-(s : ℂ)))) s :=
    fun s ↦ by
      have := ((hasDerivAt_id (s : ℂ)).fun_neg.cexp).const_mul v
      simpa [mul_comm, mul_left_comm] using this
  set H : ℝ → ℂ := fun s ↦ Complex.log (1 - w s) with hH
  have hHd : ∀ s : ℝ, 0 ≤ s → HasDerivAt H (w s / (1 - w s)) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun z : ℂ ↦ 1 - v * cexp (-z)) (v * cexp (-(s : ℂ))) s := by
      have := (hwd s).const_sub 1
      simpa using this
    have := (h1.clog (hslit s hs)).comp_ofReal
    simpa [hH, hwdef, div_eq_mul_inv, mul_comm] using this
  set Λ : ℝ → ℂ := fun s ↦ Li2c (w s) with hΛ
  have hΛd : ∀ s : ℝ, 0 ≤ s → HasDerivAt Λ (H s) s := fun s hs ↦ by
    have := ((hasDerivAt_Li2c (hU s hs).1).comp (s : ℂ) (hwd s)).comp_ofReal
    refine this.congr_deriv ?_
    rw [z8_fL_mul]
  set a := θ * t with ha
  have ha0 : 0 ≤ a := by positivity
  -- `|H(s) − H(0)| ≤ s/δ`
  have hHb : ∀ s ∈ Set.Icc (0 : ℝ) a, ‖H s - H 0‖ ≤ 1 / δ * (s - 0) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment' (f' := fun s ↦ w s / (1 - w s))
      (fun s hs ↦ (hHd s hs.1).hasDerivWithinAt) fun s hs ↦ ?_
    rw [norm_div]
    have h1 := hv s hs.1
    rw [div_le_div_iff₀ (by linarith [h1.2]) hδ, one_mul]
    nlinarith [h1.1, h1.2, norm_nonneg (w s)]
  -- `|Λ(a) − Λ(0) − a·H(0)| ≤ a²/δ`
  set G : ℝ → ℂ := fun s ↦ Λ s - s * H 0 with hG
  have hGb := norm_image_sub_le_of_norm_deriv_le_segment' (f := G) (a := 0) (b := a)
    (f' := fun s ↦ H s - H 0) (C := a / δ) (fun s hs ↦ by
      have := (hΛd s hs.1).fun_sub ((hasDerivAt_id (s : ℂ)).comp_ofReal.mul_const (H 0))
      simpa [hG] using this.hasDerivWithinAt) (fun s hs ↦ by
      have := hHb s (Set.Ico_subset_Icc_self hs)
      refine this.trans ?_
      rw [sub_zero, one_div_mul_eq_div]
      gcongr; exact hs.2.le) a (Set.right_mem_Icc.2 ha0)
  have hw0 : w 0 = v := by simp [hwdef]
  have hwa : w a = v * cexp (-((θ : ℂ) * t)) := by simp [hwdef, ha]
  have hU0 := hU 0 le_rfl
  have hUa := hU a ha0
  have hn0 : ‖w 0‖ ≤ 1 := (hv 0 le_rfl).1
  have hna : ‖w a‖ ≤ 1 := (hv a ha0).1
  have hH0 : H 0 = Complex.log (1 - v) := by simp [hH, hwdef]
  -- the three errors
  have e1 : V210.Li2 (v * cexp (-((θ : ℂ) * t))) - V210.Li2 v - a * Complex.log (1 - v) =
      G a - G 0 := by
    have hG' : G a - G 0 = Li2c (w a) - a * H 0 - Li2c (w 0) := by simp [hG, hΛ]
    rw [hG', Li2c_eq_Li2 hna hUa.2, Li2c_eq_Li2 hn0 hU0.2, hw0, hwa, hH0]
    ring
  have b1 : ‖V210.Li2 (v * cexp (-((θ : ℂ) * t))) - V210.Li2 v - a * Complex.log (1 - v)‖ ≤
      a ^ 2 / δ := by
    rw [e1]; refine hGb.trans_eq ?_; ring
  have b2 : ‖Complex.log (1 - v * cexp (-((θ : ℂ) * t))) - Complex.log (1 - v)‖ ≤ a / δ := by
    have := hHb a (Set.right_mem_Icc.2 ha0)
    simp only [hH, hwa, hw0] at this
    simpa [hw0, hwdef] using this.trans_eq (by ring)
  have b3 : ‖Rrem (v * cexp (-((θ : ℂ) * t))) (((m : ℝ) * t / 2 : ℝ) : ℂ)‖ ≤
      8 * m * t / (3 * δ) := by
    have := (lemmaP185_b (z8_Sec hm ht)).2.2.2 _ (hwa ▸ hna) (hwa ▸ hUa.2)
    refine this.trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← hwa]
    rw [div_le_div_iff₀ (by linarith [(hv a ha0).2]) (by positivity)]
    have h2 : δ ≤ ‖1 - w a‖ := (hv a ha0).2
    nlinarith [mul_pos hm' ht]
  -- assemble
  have hmt : (m : ℂ) * t ≠ 0 := by
    have : (m : ℝ) * t ≠ 0 := by positivity
    exact_mod_cast this
  have eq : z8_L m t (v * cexp (-((θ : ℂ) * t))) -
      (V210.Li2 v / ((m : ℂ) * t) + θ / m * Complex.log (1 - v) - Complex.log (1 - v) / 2) =
      (V210.Li2 (v * cexp (-((θ : ℂ) * t))) - V210.Li2 v - a * Complex.log (1 - v)) /
        ((m : ℂ) * t) -
      (Complex.log (1 - v * cexp (-((θ : ℂ) * t))) - Complex.log (1 - v)) / 2 +
      Rrem (v * cexp (-((θ : ℂ) * t))) (((m : ℝ) * t / 2 : ℝ) : ℂ) := by
    rw [z8_L, ha]
    have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    field_simp
    ring
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  rw [norm_div, norm_div, show ‖(m : ℂ) * t‖ = m * t by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg ht.le],
    show ‖(2 : ℂ)‖ = 2 by norm_num]
  have i1 : ‖V210.Li2 (v * cexp (-((θ : ℂ) * t))) - V210.Li2 v - a * Complex.log (1 - v)‖ /
      (m * t) ≤ θ ^ 2 * t / (m * δ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right b1 (show 0 ≤ m * δ by positivity)
    calc _ ≤ a ^ 2 / δ * (m * δ) := this
      _ = θ ^ 2 * t * (m * t) := by rw [ha]; field_simp
  have i2 : ‖Complex.log (1 - v * cexp (-((θ : ℂ) * t))) - Complex.log (1 - v)‖ / 2 ≤
      θ * t / (2 * δ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right b2 (show 0 ≤ 2 * δ by positivity)
    calc _ ≤ a / δ * (2 * δ) := this
      _ = θ * t * 2 := by rw [ha]; field_simp
  linarith

end MockTheta.Z8
