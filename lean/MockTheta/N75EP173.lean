module

public import MockTheta.N75ET185
public import MockTheta.Clausen
public import MockTheta.LemmaP185
import Mathlib.Tactic

/-!
# v179 Lemma P173 (the analytic part) and v180 Lemma P175 (the cases `b ≥ 0` and `α = 1`)

`R(U; Θ) = π²/6 − Re Li₂(e^{−U−iΘ})` (`n75_R`): `∂R/∂U = −log|1 − e^{−U−iΘ}|`, so `R(·; Θ)`
increases on `[0, ∞)` if `cos Θ ≥ 1/2` and decreases if `cos Θ ≤ 0`; `R(0; Θ) = πΘ/2 − Θ²/4` for
`0 ≤ Θ ≤ 2π`; `R(U; Θ) → π²/6`; hence `W(1) = −π²/4`. With these, `S_F = W(α)` for `b ≥ 0` and
`S_F ≤ −π²/4` for `α = 1`, `a_g ≥ b²` (Lemma P175 of v180).
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.N57 MockTheta.V189

/-- `w(U) = e^{−U−iΘ}`. -/
lemma n75_e_norm_w (U Θ : ℝ) : ‖cexp (-(U : ℂ) - Θ * I)‖ = Real.exp (-U) := by
  rw [Complex.norm_exp]; simp

lemma n75_R_hasDerivAt {U : ℝ} (hU : 0 < U) (Θ : ℝ) :
    HasDerivAt (fun U : ℝ ↦ n75_R U Θ) (-Real.log ‖1 - cexp (-(U : ℂ) - Θ * I)‖) U := by
  set w := cexp (-(U : ℂ) - Θ * I) with hw
  have hw1 : ‖w‖ < 1 := by rw [hw, n75_e_norm_w]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hin : HasDerivAt (fun z : ℂ ↦ cexp (-z - Θ * I)) (-cexp (-(U : ℂ) - Θ * I))
      (U : ℂ) := by
    have := ((hasDerivAt_id' (U : ℂ)).neg.sub_const ((Θ : ℂ) * I)).cexp
    simpa using this
  have hw1' : ‖cexp (-(U : ℂ) - Θ * I)‖ < 1 := hw1
  have hc0 := HasDerivAt.comp (U : ℂ) (hasDerivAt_Li2_series hw1') hin
  have hc : HasDerivAt (fun z : ℂ ↦ V210.Li2 (cexp (-z - Θ * I))) (fL w * -w) (U : ℂ) := hc0
  have he : fL w * -w = Complex.log (1 - w) := by
    rw [fL_eq hw0]; field_simp
  rw [he] at hc
  have hr := hc.real_of_complex
  have hlog : (Complex.log (1 - w)).re = Real.log ‖1 - w‖ := Complex.log_re _
  rw [hlog] at hr
  unfold n75_R
  exact hr.const_sub _ |>.congr_deriv (by ring)

lemma n75_normSq_one_sub_w (U Θ : ℝ) :
    ‖1 - cexp (-(U : ℂ) - Θ * I)‖ ^ 2 =
      1 - 2 * Real.exp (-U) * Real.cos Θ + Real.exp (-U) ^ 2 := by
  have hre : (cexp (-(U : ℂ) - Θ * I)).re = Real.exp (-U) * Real.cos Θ := by
    rw [Complex.exp_re]; simp [Real.cos_neg]
  have him : (cexp (-(U : ℂ) - Θ * I)).im = -(Real.exp (-U) * Real.sin Θ) := by
    rw [Complex.exp_im]; simp [Real.sin_neg]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im, one_re, one_im, hre,
    him]
  nlinarith [Real.sin_sq_add_cos_sq Θ]

lemma n75_R_continuousOn (Θ : ℝ) : ContinuousOn (fun U : ℝ ↦ n75_R U Θ) (Ici 0) := by
  unfold n75_R
  refine continuousOn_const.sub (Complex.continuous_re.comp_continuousOn ?_)
  refine continuousOn_Li2.comp (by fun_prop) fun U hU ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, n75_e_norm_w]
  exact Real.exp_le_one_iff.2 (by simp only [mem_Ici] at hU; linarith)

/-- `R(·; Θ)` increases on `[0, ∞)` if `cos Θ ≥ 1/2`. -/
lemma n75_R_mono {Θ : ℝ} (hΘ : 1 / 2 ≤ Real.cos Θ) :
    MonotoneOn (fun U : ℝ ↦ n75_R U Θ) (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (n75_R_continuousOn Θ)
    (f' := fun U ↦ -Real.log ‖1 - cexp (-(U : ℂ) - Θ * I)‖)
    (fun U hU ↦ ?_) fun U hU ↦ ?_
  · rw [interior_Ici] at hU
    exact (n75_R_hasDerivAt hU Θ).hasDerivWithinAt
  · rw [interior_Ici] at hU
    have hU' : (0 : ℝ) < U := hU
    have hX : Real.exp (-U) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hX0 := Real.exp_pos (-U)
    have h2 := n75_normSq_one_sub_w U Θ
    have hle : ‖1 - cexp (-(U : ℂ) - Θ * I)‖ ≤ 1 := by
      have : ‖1 - cexp (-(U : ℂ) - Θ * I)‖ ^ 2 ≤ 1 := by rw [h2]; nlinarith
      nlinarith [norm_nonneg (1 - cexp (-(U : ℂ) - Θ * I))]
    have := Real.log_nonpos (norm_nonneg _) hle
    linarith

/-- `R(·; Θ)` decreases on `[0, ∞)` if `cos Θ ≤ 0`. -/
lemma n75_R_anti {Θ : ℝ} (hΘ : Real.cos Θ ≤ 0) : AntitoneOn (fun U : ℝ ↦ n75_R U Θ) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (n75_R_continuousOn Θ)
    (f' := fun U ↦ -Real.log ‖1 - cexp (-(U : ℂ) - Θ * I)‖)
    (fun U hU ↦ ?_) fun U hU ↦ ?_
  · rw [interior_Ici] at hU
    exact (n75_R_hasDerivAt hU Θ).hasDerivWithinAt
  · have hX0 := Real.exp_pos (-U)
    have h2 := n75_normSq_one_sub_w U Θ
    have hge : 1 ≤ ‖1 - cexp (-(U : ℂ) - Θ * I)‖ := by
      have : 1 ≤ ‖1 - cexp (-(U : ℂ) - Θ * I)‖ ^ 2 := by rw [h2]; nlinarith
      nlinarith [norm_nonneg (1 - cexp (-(U : ℂ) - Θ * I))]
    have := Real.log_nonneg hge
    linarith

lemma n75_Cc2_neg (x : ℝ) : Cc2 (-x) = Cc2 x := by
  unfold Cc2
  congr 1; funext k; rw [mul_neg, Real.cos_neg]

/-- `R(0; Θ) = πΘ/2 − Θ²/4` for `0 ≤ Θ ≤ 2π`. -/
lemma n75_R_zero {Θ : ℝ} (h0 : 0 ≤ Θ) (h2 : Θ ≤ 2 * π) : n75_R 0 Θ = π * Θ / 2 - Θ ^ 2 / 4 := by
  unfold n75_R
  have e : cexp (-((0 : ℝ) : ℂ) - Θ * I) = cexp (((-Θ : ℝ) : ℂ) * I) := by push_cast; ring_nf
  rw [e, Li2_exp, n75_Cc2_neg]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
    add_zero]
  rw [Cc2_eq h0 h2]
  ring

/-- `R(U; Θ) → π²/6` as `U → ∞`. -/
lemma n75_e_R_tendsto (Θ : ℝ) : Tendsto (fun U : ℝ ↦ n75_R U Θ) atTop (𝓝 (π ^ 2 / 6)) := by
  have hw : Tendsto (fun U : ℝ ↦ cexp (-(U : ℂ) - Θ * I)) atTop
      (𝓝[Metric.closedBall 0 1] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [n75_e_norm_w]
      exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    · filter_upwards [eventually_ge_atTop 0] with U hU
      rw [Metric.mem_closedBall, dist_zero_right, n75_e_norm_w]
      exact Real.exp_le_one_iff.2 (by linarith)
  have hL : Tendsto V210.Li2 (𝓝[Metric.closedBall 0 1] 0) (𝓝 (V210.Li2 0)) :=
    continuousOn_Li2 0 (Metric.mem_closedBall_self zero_le_one)
  rw [Li2_zero'] at hL
  have := (Complex.continuous_re.tendsto 0).comp (hL.comp hw)
  simp only [Function.comp_def, zero_re] at this
  unfold n75_R
  simpa using (tendsto_const_nhds (x := π ^ 2 / 6)).sub this

/-- `W(α) = sup_{U≥0} (−αU²/2 + R(U; Θ₀)) + αΘ₀²/2 − πΘ₀` (v179). -/
def n75_Walpha (α : ℤ) : ℝ :=
  sSup ((fun U : ℝ ↦ -(α * U ^ 2 / 2) + n75_R U (n75_Θ0 α)) '' Ici 0) + n75_κ0 α

lemma n75_R_le_quarter {U : ℝ} (hU : 0 ≤ U) : n75_R U π ≤ π ^ 2 / 4 := by
  have h := n75_R_anti (Θ := π) (by rw [Real.cos_pi]; norm_num) (mem_Ici.2 le_rfl)
    (mem_Ici.2 hU) hU
  simp only at h
  rw [n75_R_zero Real.pi_pos.le (by linarith [Real.pi_pos])] at h
  nlinarith

lemma n75_Θ0_one : n75_Θ0 1 = π := by unfold n75_Θ0; norm_num

/-- **v179 Lemma P173, the analytic part**: (i) `∂R/∂U = −log|1 − e^{−U−iΘ}|` for `U > 0`;
(ii) `R(·; Θ)` increases on `[0, ∞)` if `cos Θ ≥ 1/2` (so for `|Θ| ≤ π/3`) and decreases if
`cos Θ ≤ 0`; (iii) `R(0; Θ) = πΘ/2 − Θ²/4` for `0 ≤ Θ ≤ 2π`; (iv) `R(U; Θ) → π²/6`;
(v) `W(1) = −π²/4`.

Scope: `R(U; Θ) = π²/6 − Re Li₂(e^{−U−iΘ})` (`n75_R`), `W(α)` as `n75_Walpha` (a supremum over
`U ≥ 0`). Hypotheses that differ: monotonicity under `cos Θ ≥ 1/2`, resp. `cos Θ ≤ 0` (the text:
`Θ ≤ π/3`, resp. `Θ ≥ π/2`, for `0 ≤ Θ ≤ π`). Not formalised: the bounds by the grid computation
(`W(3) ≤ −0.447`, the bounds for `S_HH` and for the `S` of v178).
[formalises: v179 Lemma P173 (the monotonicity and W(1))] -/
theorem n75_lemmaP173 :
    (∀ U Θ : ℝ, 0 < U →
      HasDerivAt (fun U : ℝ ↦ n75_R U Θ) (-Real.log ‖1 - cexp (-(U : ℂ) - Θ * I)‖) U) ∧
    (∀ Θ : ℝ, 1 / 2 ≤ Real.cos Θ → MonotoneOn (fun U : ℝ ↦ n75_R U Θ) (Ici 0)) ∧
    (∀ Θ : ℝ, Real.cos Θ ≤ 0 → AntitoneOn (fun U : ℝ ↦ n75_R U Θ) (Ici 0)) ∧
    (∀ Θ : ℝ, 0 ≤ Θ → Θ ≤ 2 * π → n75_R 0 Θ = π * Θ / 2 - Θ ^ 2 / 4) ∧
    (∀ Θ : ℝ, Tendsto (fun U : ℝ ↦ n75_R U Θ) atTop (𝓝 (π ^ 2 / 6))) ∧
    n75_Walpha 1 = -(π ^ 2 / 4) := by
  refine ⟨fun U Θ hU ↦ n75_R_hasDerivAt hU Θ, fun Θ h ↦ n75_R_mono h, fun Θ h ↦ n75_R_anti h,
    fun Θ h0 h2 ↦ n75_R_zero h0 h2, n75_e_R_tendsto, ?_⟩
  unfold n75_Walpha n75_κ0
  rw [n75_Θ0_one]
  have hG : IsGreatest ((fun U : ℝ ↦ -(((1 : ℤ) : ℝ) * U ^ 2 / 2) + n75_R U π) '' Ici 0)
      (π ^ 2 / 4) := by
    refine ⟨⟨0, mem_Ici.2 le_rfl, ?_⟩, ?_⟩
    · simp only
      rw [n75_R_zero Real.pi_pos.le (by linarith [Real.pi_pos])]; ring
    · rintro _ ⟨U, hU, rfl⟩
      have := n75_R_le_quarter (mem_Ici.1 hU)
      simp only [Int.cast_one, one_mul]
      nlinarith [sq_nonneg U]
  rw [hG.csSup_eq]
  push_cast
  ring

/-! ### Lemma P175 -/

/-- `S_F = sup_{U,V≥0} (−αU²/2 − bUV − a_gV²/2 − A(V) + R(U; Θ₀)) + αΘ₀²/2 − πΘ₀` (v180). -/
def n75_SF (ag α b : ℤ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ -(α * p.1 ^ 2 / 2) - b * p.1 * p.2 - ag * p.2 ^ 2 / 2 - n57c_A p.2 +
    n75_R p.1 (n75_Θ0 α)) '' (Ici 0 ×ˢ Ici 0)) + n75_κ0 α

lemma n75_A_zero : n57c_A 0 = 0 := by
  unfold n57c_A; rw [neg_zero, Real.exp_zero, MockTheta.V189.Li2R_one]; ring

/-- **v180 Lemma P175, the cases `b ≥ 0` and `α = 1`**: (a) if `b ≥ 0`, `a_g ≥ 0` and `α ≥ 0`:
`S_F = W(α)`; (b) if `α = 1` and `a_g ≥ b²`: `S_F ≤ −π²/4`, and the pointwise form of `S_F < 0`
used in Theorem 185 holds (`n75_SFneg a_g 1 b`).

Scope: `S_F` and `W(α)` as suprema (`n75_SF`, `n75_Walpha`). Hypotheses that differ: (a) needs
`a_g, α ≥ 0` (true in the census). Not formalised: the case `α = 3`, `b = −1` (a grid
computation).
[formalises: v180 Lemma P175 (the cases b ≥ 0 and α = 1)] -/
theorem n75_lemmaP175 :
    (∀ ag α b : ℤ, 0 ≤ b → 0 ≤ ag → 0 ≤ α → n75_SF ag α b = n75_Walpha α) ∧
    (∀ ag b : ℤ, b ^ 2 ≤ ag → n75_SF ag 1 b ≤ -(π ^ 2 / 4) ∧ n75_SFneg ag 1 b) := by
  constructor
  · intro ag α b hb hag hα
    unfold n75_SF n75_Walpha
    congr 1
    have hα' : (0 : ℝ) ≤ α := by exact_mod_cast hα
    have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
    have hag' : (0 : ℝ) ≤ ag := by exact_mod_cast hag
    set f := fun U : ℝ ↦ -(α * U ^ 2 / 2) + n75_R U (n75_Θ0 α)
    set F := fun p : ℝ × ℝ ↦ -(α * p.1 ^ 2 / 2) - b * p.1 * p.2 - ag * p.2 ^ 2 / 2 -
      n57c_A p.2 + n75_R p.1 (n75_Θ0 α)
    have hbdd : BddAbove (f '' Ici 0) := by
      refine ⟨π ^ 2 / 3, ?_⟩
      rintro _ ⟨U, hU, rfl⟩
      have := n75_R_le (mem_Ici.1 hU) (n75_Θ0 α)
      simp only [f]
      nlinarith [sq_nonneg U]
    have hFf : ∀ p ∈ Ici (0 : ℝ) ×ˢ Ici 0, F p ≤ f p.1 := by
      rintro ⟨U, V⟩ ⟨hU, hV⟩
      simp only [mem_Ici] at hU hV
      have := n75_A_nonneg hV
      simp only [F, f]
      nlinarith [mul_nonneg (mul_nonneg hb' hU) hV, mul_nonneg hag' (sq_nonneg V)]
    have hbddF : BddAbove (F '' (Ici 0 ×ˢ Ici 0)) := by
      obtain ⟨B, hB⟩ := hbdd
      refine ⟨B, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact (hFf p hp).trans (hB ⟨p.1, hp.1, rfl⟩)
    refine le_antisymm (csSup_le ⟨_, ⟨(0, 0), ⟨le_rfl, le_rfl⟩, rfl⟩⟩ ?_)
      (csSup_le ⟨_, ⟨0, le_rfl, rfl⟩⟩ ?_)
    · rintro _ ⟨p, hp, rfl⟩
      exact (hFf p hp).trans (le_csSup hbdd ⟨p.1, hp.1, rfl⟩)
    · rintro _ ⟨U, hU, rfl⟩
      have e : f U = F (U, 0) := by simp only [f, F, n75_A_zero]; ring
      rw [e]
      exact le_csSup hbddF ⟨(U, 0), ⟨hU, le_rfl⟩, rfl⟩
  · intro ag b hb
    have hb' : ((b : ℝ)) ^ 2 ≤ ag := by exact_mod_cast hb
    have hκ : n75_κ0 1 = -(π ^ 2 / 2) := by unfold n75_κ0; rw [n75_Θ0_one]; push_cast; ring
    have hpt : ∀ U V : ℝ, 0 ≤ U → 0 ≤ V →
        -(((1 : ℤ) : ℝ) * U ^ 2 / 2) - b * U * V - ag * V ^ 2 / 2 - n57c_A V +
          n75_R U (n75_Θ0 1) ≤ π ^ 2 / 4 := by
      intro U V hU hV
      rw [n75_Θ0_one]
      have h1 := n75_R_le_quarter hU
      have h2 := n75_A_nonneg hV
      have h3 : 0 ≤ ((ag : ℝ) - b ^ 2) * V ^ 2 := mul_nonneg (by linarith) (sq_nonneg V)
      push_cast
      nlinarith [sq_nonneg (U + b * V)]
    refine ⟨?_, ⟨-(π ^ 2 / 4), by nlinarith [Real.pi_pos], fun U V hU hV ↦ ?_⟩⟩
    · unfold n75_SF
      rw [hκ]
      have : sSup ((fun p : ℝ × ℝ ↦ -(((1 : ℤ) : ℝ) * p.1 ^ 2 / 2) - b * p.1 * p.2 -
          ag * p.2 ^ 2 / 2 - n57c_A p.2 + n75_R p.1 (n75_Θ0 1)) '' (Ici 0 ×ˢ Ici 0)) ≤
          π ^ 2 / 4 := by
        refine csSup_le ⟨_, ⟨(0, 0), ⟨le_rfl, le_rfl⟩, rfl⟩⟩ ?_
        rintro _ ⟨p, hp, rfl⟩
        exact hpt p.1 p.2 hp.1 hp.2
      linarith
    · have := hpt U V hU hV
      rw [hκ]
      linarith

end MockTheta.N75
