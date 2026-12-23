module

public import MockTheta.MinusP247
public import MockTheta.MinusMorseY
import Mathlib.Tactic

/-!
# v211 Lemmas P246 and P247 with the radii of v211

`Z4P246.lean` has Lemmas P246, P247 of v211 for one cut `σ₁ = r²/2` and one radius `ρ`, both
coming out of a soft Morse lemma. Here the radii are those of the statement of v211: the Morse
map `û(𝗌)` is the certified one of `MinusMorseY.lean` on the disc `|𝗌| < 𝗌₀ = 0.70`
(`fpDataY`, a contraction whose constants were checked in ball arithmetic), and the two lemmas
hold for **every** `σ₁` with `0 < σ₁ ≤ 0.158` and **every** `ρ_i` with
`σ₁ < ρ_i < min(𝗌₀²/2, 1) = 0.245`.

The path is that of `MinusLaplaceB.lean` (segments in cones about the real `𝗌`-axis in place of
the arcs of Lemma P245 (c), (d)) through the two points `û = π/3 ± 0.65`, with the central
segment `[−r, r]`, `r = (2σ₁)^{1/2}`, of any length up to `Re 𝗌^±`, in place of
`r = min Re 𝗌^±` (`z6_laplace`). Since `Re(𝗌^±)² = (3/4)·0.65²` exactly (`spX_sq_re`), the
gains are `11/32·0.65² = 0.1452` (far part), `¼` (Lemma P244 (b)), and `σ₁` (the `𝗌`-plane path
and the double integral), so the remainder is `O(t^{−1}e^{−0.8σ₁ϰ})` for `σ₁ ≤ 0.158`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.Z6

open MockTheta.V211 MockTheta.V210

open V210 (aS bB Econv)
open SaddleData (seg_re seg_im norm_le_of)

/-! ### The path with a shorter central segment -/

section Path

variable (D : SaddleData)

/-- `SaddleData.s_seg2` with any gain `m`. -/
lemma z6_s_seg2 {t σ : ℝ} (ht : 0 < t) (hσ : 0 ≤ σ) {Pm : ℂ → ℂ}
    (hPm : ∀ z ∈ ball w0 D.ρ1, HasDerivAt Pm (SaddleData.mW ((t : ℂ) * (1 + σ * I)) z) z)
    {Ma ME : ℝ}
    (hMa : ∀ s ∈ closedBall (0 : ℂ) D.Rp, ‖aS D.uh s‖ ≤ Ma) (hMa0 : 0 ≤ Ma) (hME0 : 0 ≤ 1 + ME)
    (hME : ∀ w ∈ closedBall w0 D.ρ1, ∀ x ∈ Icc (0 : ℝ) (1 / 2), ‖Econv (w, (x : ℂ))‖ ≤ ME)
    {m : ℝ} {p q : ℂ} (hseg : ∀ θ ∈ Icc (0 : ℝ) 1,
      p + θ * (q - p) ∈ closedBall (0 : ℂ) D.Rp ∧
      m ≤ (p + θ * (q - p)).re ^ 2 - (p + θ * (q - p)).im ^ 2 ∧
      0 ≤ (p + θ * (q - p)).re * (p + θ * (q - p)).im) :
    ‖Pm (D.uh q) - Pm (D.uh p)‖ ≤ Real.exp ((A1 / ((t : ℂ) * (1 + σ * I))).re) *
      (Real.exp (-(m / 2 * (1 / (t * (1 + σ ^ 2))))) * (Ma * (1 + ME))) *
        (2 * D.Rp) := by
  refine (D.s_seg ht hσ hPm hMa hME hseg).trans ?_
  have hp := (hseg 0 ⟨le_rfl, zero_le_one⟩).1
  have hq := (hseg 1 ⟨zero_le_one, le_rfl⟩).1
  simp only [ofReal_zero, zero_mul, add_zero, ofReal_one, one_mul, add_sub_cancel] at hp hq
  rw [mem_closedBall_zero_iff] at hp hq
  gcongr
  exact (norm_sub_le _ _).trans (by linarith)

/-- `SaddleData.central` for the segment `[−r, r]`, `r < R`. -/
lemma z6_central {r : ℝ} (hr : 0 < r) (hrR : r < D.R) {τ : ℂ} {Pm : ℂ → ℂ}
    (hPm : ∀ z ∈ ball w0 D.ρ1, HasDerivAt Pm (SaddleData.mW τ z) z) :
    Pm (D.uh r) - Pm (D.uh (-r : ℝ)) = cexp (A1 / τ) * ∫ s in (-r)..r, D.gS τ s := by
  have hb : ∀ x ∈ [[-r, r]], (x : ℂ) ∈ ball (0 : ℂ) D.R := fun x hx ↦ by
    rw [uIcc_of_le (by linarith)] at hx
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.2 hx).trans_lt hrR
  rw [← intervalIntegral.integral_const_mul]
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ Pm (D.uh x))
    (fun x hx ↦ (D.hasDerivAt_Q hPm (hb x hx)).comp_ofReal) (ContinuousOn.intervalIntegrable ?_)
  intro x hx
  exact (continuousAt_const.mul ((D.differentiableAt_gS τ (hb x hx)).continuousAt.comp
    (f := ((↑) : ℝ → ℂ)) continuous_ofReal.continuousAt)).continuousWithinAt

/-- `SaddleData.s_path` with the central segment `[−r, r]`, `0 < r ≤ min Re 𝗌^±`; the gain is
`min(gp, r²)/2`. -/
lemma z6_s_path {r : ℝ} (hr : 0 < r) (hrr : r ≤ D.rr) {t σ : ℝ} (ht : 0 < t) (hσ : 0 ≤ σ)
    {Pm : ℂ → ℂ}
    (hPm : ∀ z ∈ ball w0 D.ρ1, HasDerivAt Pm (SaddleData.mW ((t : ℂ) * (1 + σ * I)) z) z)
    {Ma ME : ℝ}
    (hMa : ∀ s ∈ closedBall (0 : ℂ) D.Rp, ‖aS D.uh s‖ ≤ Ma) (hMa0 : 0 ≤ Ma) (hME0 : 0 ≤ 1 + ME)
    (hME : ∀ w ∈ closedBall w0 D.ρ1, ∀ x ∈ Icc (0 : ℝ) (1 / 2), ‖Econv (w, (x : ℂ))‖ ≤ ME) :
    ‖Pm (D.uh D.sp) - Pm (D.uh D.sm) - cexp (A1 / ((t : ℂ) * (1 + σ * I))) *
        ∫ s in (-r)..r, D.gS ((t : ℂ) * (1 + σ * I)) s‖ ≤
      4 * (Real.exp ((A1 / ((t : ℂ) * (1 + σ * I))).re) *
        (Real.exp (-(min D.gp (r ^ 2) / 2 * (1 / (t * (1 + σ ^ 2))))) * (Ma * (1 + ME))) *
          (2 * D.Rp)) := by
  set m := min D.gp (r ^ 2)
  have hm1 : m ≤ D.gp := min_le_left _ _
  have hm2 : m ≤ r ^ 2 := min_le_right _ _
  have h1 : r ≤ D.sp.re := hrr.trans D.rr_le_sp
  have h2 : r ≤ -D.sm.re := hrr.trans D.rr_le_sm
  have hc1 := D.sp_cone
  have hc2 := D.sm_cone
  have hsp := D.sp_le
  have hsm := D.sm_le
  have hpi := D.sp_im
  have hmi := D.sm_im
  have hsr := re_le_norm D.sp
  have hsr' : -D.sm.re ≤ ‖D.sm‖ := by have := abs_re_le_norm D.sm; rw [abs_le] at this; linarith
  have hg1 : D.gp ≤ D.sp.re ^ 2 - D.sp.im ^ 2 := min_le_left _ _
  have hg2 : D.gp ≤ D.sm.re ^ 2 - D.sm.im ^ 2 := min_le_right _ _
  have P1 := z6_s_seg2 D ht hσ hPm hMa hMa0 hME0 hME (m := m) (p := (D.sp.re : ℂ)) (q := D.sp)
    fun θ hθ ↦ by
    rw [seg_re, seg_im]
    simp only [ofReal_re, ofReal_im, sub_self, mul_zero, add_zero, zero_add, sub_zero]
    obtain ⟨hθ0, hθ1⟩ := hθ
    have hq : (θ * D.sp.im) ^ 2 ≤ D.sp.im ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hθ0 hθ1)
    refine ⟨?_, by linarith, ?_⟩
    · rw [mem_closedBall_zero_iff]
      refine (norm_le_of (w := D.sp) ?_).trans hsp
      simp only [seg_re, seg_im, ofReal_re, ofReal_im, sub_self, mul_zero, add_zero, zero_add,
        sub_zero]
      linarith
    · have := D.sp_re; positivity
  have P2 := z6_s_seg2 D ht hσ hPm hMa hMa0 hME0 hME (m := m) (p := (r : ℂ))
    (q := (D.sp.re : ℂ)) fun θ hθ ↦ by
    rw [seg_re, seg_im]
    simp only [ofReal_re, ofReal_im, sub_self, mul_zero, add_zero]
    obtain ⟨hθ0, hθ1⟩ := hθ
    have hlo : r ≤ r + θ * (D.sp.re - r) := by
      have := mul_nonneg hθ0 (sub_nonneg.2 h1); linarith
    have hhi : r + θ * (D.sp.re - r) ≤ D.sp.re := by
      have := mul_nonneg (sub_nonneg.2 hθ1) (sub_nonneg.2 h1)
      linarith [show (1 - θ) * (D.sp.re - r) = D.sp.re - (r + θ * (D.sp.re - r)) by ring]
    refine ⟨?_, ?_, by simp⟩
    · rw [mem_closedBall_zero_iff]
      refine (norm_le_of (w := D.sp) ?_).trans hsp
      simp only [seg_re, seg_im, ofReal_re, ofReal_im, sub_self, mul_zero, add_zero]
      nlinarith [mul_le_mul hhi hhi (by linarith) (by linarith), sq_nonneg D.sp.im]
    · nlinarith [mul_le_mul hlo hlo hr.le (by linarith)]
  have P3 := z6_s_seg2 D ht hσ hPm hMa hMa0 hME0 hME (m := m) (p := (D.sm.re : ℂ))
    (q := ((-r : ℝ) : ℂ)) fun θ hθ ↦ by
    rw [seg_re, seg_im]
    simp only [ofReal_re, ofReal_im, sub_self, mul_zero, add_zero]
    obtain ⟨hθ0, hθ1⟩ := hθ
    have h2' : 0 ≤ -r - D.sm.re := by linarith
    have hlo : D.sm.re ≤ D.sm.re + θ * (-r - D.sm.re) := by
      have := mul_nonneg hθ0 h2'; linarith
    have hhi : D.sm.re + θ * (-r - D.sm.re) ≤ -r := by
      have := mul_nonneg (sub_nonneg.2 hθ1) h2'
      linarith [show (1 - θ) * (-r - D.sm.re) = -r - (D.sm.re + θ * (-r - D.sm.re)) by ring]
    refine ⟨?_, ?_, by simp⟩
    · rw [mem_closedBall_zero_iff]
      refine (norm_le_of (w := D.sm) ?_).trans hsm
      simp only [seg_re, seg_im, ofReal_re, ofReal_im, sub_self, mul_zero, add_zero]
      have hn : -(D.sm.re + θ * (-r - D.sm.re)) ≤ -D.sm.re := by linarith
      nlinarith [mul_le_mul hn hn (by linarith) (by linarith), sq_nonneg D.sm.im]
    · have hn : r ≤ -(D.sm.re + θ * (-r - D.sm.re)) := by linarith
      nlinarith [mul_le_mul hn hn hr.le (by linarith)]
  have P4 := z6_s_seg2 D ht hσ hPm hMa hMa0 hME0 hME (m := m) (p := D.sm)
    (q := (D.sm.re : ℂ)) fun θ hθ ↦ by
    rw [seg_re, seg_im]
    simp only [ofReal_re, ofReal_im, sub_self, mul_zero, add_zero, zero_sub]
    obtain ⟨hθ0, hθ1⟩ := hθ
    have hk : 0 ≤ 1 - θ := by linarith
    have e : D.sm.im + θ * -D.sm.im = (1 - θ) * D.sm.im := by ring
    rw [e]
    have hq : ((1 - θ) * D.sm.im) ^ 2 ≤ D.sm.im ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hk (by linarith))
    refine ⟨?_, by linarith, ?_⟩
    · rw [mem_closedBall_zero_iff]
      refine (norm_le_of (w := D.sm) ?_).trans hsm
      simp only [seg_re, seg_im, ofReal_re, ofReal_im, sub_self, mul_zero, add_zero, zero_sub, e]
      linarith
    · have h := mul_nonneg_of_nonpos_of_nonpos D.sm_re.le hmi.le
      have := mul_nonneg hk h
      linarith [show D.sm.re * ((1 - θ) * D.sm.im) = (1 - θ) * (D.sm.re * D.sm.im) by ring]
  have hC := z6_central D hr (hrr.trans_lt D.rr_lt_R) hPm (τ := (t : ℂ) * (1 + σ * I))
  have e : Pm (D.uh D.sp) - Pm (D.uh D.sm) - cexp (A1 / ((t : ℂ) * (1 + σ * I))) *
      ∫ s in (-r)..r, D.gS ((t : ℂ) * (1 + σ * I)) s =
      (Pm (D.uh D.sp) - Pm (D.uh (D.sp.re : ℂ))) + (Pm (D.uh (D.sp.re : ℂ)) - Pm (D.uh r)) +
      (Pm (D.uh ((-r : ℝ) : ℂ)) - Pm (D.uh (D.sm.re : ℂ))) +
      (Pm (D.uh (D.sm.re : ℂ)) - Pm (D.uh D.sm)) := by
    rw [← hC]; ring
  rw [e]
  refine (norm_add₄_le).trans ?_
  linarith

/-- The decay rate of `z6_laplace`: `min(11d²/32, ¼, min(gp, r²)/2)`. -/
def z6_κ (r : ℝ) : ℝ := min (min (11 / 32 * D.d ^ 2) (1 / 4)) (min D.gp (r ^ 2) / 2)

/-- **Lemma P246 (b)** for given `SaddleData` and any central segment `[−r, r]`,
`0 < r ≤ min Re 𝗌^±`: the cut is `σ₁ = r²/2`, the rate `z6_κ D r`. -/
theorem z6_laplace {r : ℝ} (hr : 0 < r) (hrr : r ≤ D.rr) :
    ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
    0 ≤ σ → σ ≤ √15 → ∃ ε : ℂ,
      V189.gc I ((t : ℂ) * (1 + σ * I)) = (2 * π * ((t : ℂ) * (1 + σ * I))) ^ (-(1 / 2 : ℂ)) *
        cexp ((t : ℂ) * (1 + σ * I) / 8) * cexp (A1 / ((t : ℂ) * (1 + σ * I))) *
        ((∫ x in (0 : ℝ)..(r ^ 2 / 2), cexp (-(x : ℂ) / ((t : ℂ) * (1 + σ * I))) *
          (((√x)⁻¹ : ℝ) : ℂ) * (cexp (-(π / 4 : ℂ) * I) * bB D.uh x)) + ε) ∧
      ‖ε‖ ≤ C / t * Real.exp (-(z6_κ D r * (1 / (t * (1 + σ ^ 2))))) := by
  have hrR : r < D.R := hrr.trans_lt D.rr_lt_R
  obtain ⟨MA, ME, MΦ, Ma, hMA0, hME0, hMΦ0, hMa0, hMA, hME, hMΦ, hMa⟩ := D.exists_bounds
  obtain ⟨Ce, hCe⟩ := norm_epsL_le D.hypL hr hrR
  have hd := D.hd
  set κ₀ := z6_κ D r
  have hκ1 : κ₀ ≤ 11 / 32 * D.d ^ 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hκ2 : κ₀ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hκ3 : κ₀ ≤ min D.gp (r ^ 2) / 2 := min_le_right _ _
  have hm2 : min D.gp (r ^ 2) ≤ r ^ 2 := min_le_right _ _
  set C := SaddleData.CF + 2 * D.d * MA * Real.exp (MΦ / 2) * CT +
    MA * Real.exp (MΦ / 2) * (1 + ME) + 8 * (Ma * (1 + ME)) * D.Rp + max Ce 0 +
    MA * Real.exp (MΦ / 2) * (1 + ME)
  refine ⟨D.t0, C, D.t0_pos, fun t σ ht ht0 hσ0 hσ ↦ ?_⟩
  have ht1 : t ≤ 1 / 2 := ht0.trans (min_le_left _ _)
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  have hτ : 0 < τ.re := by simpa [τ] using ht
  set κ := 1 / (t * (1 + σ ^ 2))
  have hκ : 0 ≤ κ := by positivity
  set Ek := Real.exp (-(κ₀ * κ))
  set A := cexp (A1 / τ)
  set eA := Real.exp (A1 / τ).re
  have hA : ‖A‖ = eA := Complex.norm_exp _
  have hA0 : A ≠ 0 := Complex.exp_ne_zero _
  have heA : 0 < eA := Real.exp_pos _
  have he4 : ‖cexp (-(π / 4 : ℂ) * I)‖ = 1 := by
    rw [show -(π / 4 : ℂ) * I = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  set e4 := cexp (-(π / 4 : ℂ) * I)
  obtain ⟨Pm, hPm⟩ := D.exists_Pm τ
  set Iline := ∫ v : ℝ, FI τ (v + ((t / 2 : ℝ) : ℂ) * I)
  set Nn := ∫ v in (-D.d)..D.d, FI τ (((-(π / 6) + v : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I)
  set X := Pm (w0 + D.d + ((t / 2 : ℝ) : ℂ) * I) - Pm (w0 - D.d + ((t / 2 : ℝ) : ℂ) * I)
  set Lap := ∫ x in (0 : ℝ)..(r ^ 2 / 2), cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) *
    bB D.uh x
  set Lap' := ∫ x in (0 : ℝ)..(r ^ 2 / 2), cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) *
    (e4 * bB D.uh x)
  have hLap : Lap' = e4 * Lap := by
    simp only [Lap', Lap]
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext x; ring
  have hG : ∫ s in (-r)..r, D.gS τ s = Lap + epsL D.uh τ r :=
    piece_eqL D.hypL hr hrR τ
  refine ⟨A⁻¹ * Iline - Lap', ?_, ?_⟩
  · rw [gc_eq_FI hτ (by positivity : (0 : ℝ) < t / 2)]
    change _ * Iline = _
    rw [mul_assoc _ A, add_sub_cancel, ← mul_assoc A, mul_inv_cancel₀ hA0, one_mul]
  have hF := D.line_split ht ht1 hσ0 hσ
  have hN := D.near_model ht ht0 hσ0 hσ hMA hMΦ hMΦ0 hPm
  have hU1 := D.u_vert ht ht0 hσ0 hPm hMA hME hMΦ hMΦ0 (v := D.d) (by rw [abs_of_pos hd])
  have hU2 := D.u_vert ht ht0 hσ0 hPm hMA hME hMΦ hMΦ0 (v := -D.d)
    (by rw [abs_neg, abs_of_pos hd])
  have e2 : w0 + ((-D.d : ℝ) : ℂ) = w0 - D.d := by push_cast; ring
  rw [e2, neg_sq] at hU2
  have hS := z6_s_path D hr hrr ht hσ0 hPm hMa hMa0 (by linarith) hME
  rw [D.sp_eq, D.sm_eq, hG] at hS
  have hE := hCe t σ ht
  have hdec : Iline - A * Lap' = (Iline - Nn) + (Nn - e4 * X) +
      e4 * ((Pm (w0 + D.d + ((t / 2 : ℝ) : ℂ) * I) - Pm (w0 + D.d)) -
        (Pm (w0 - D.d + ((t / 2 : ℝ) : ℂ) * I) - Pm (w0 - D.d))) +
      e4 * (Pm (w0 + D.d) - Pm (w0 - D.d) - A * (Lap + epsL D.uh τ r)) +
      e4 * A * epsL D.uh τ r := by
    rw [hLap]; ring
  have hU : ‖(Pm (w0 + D.d + ((t / 2 : ℝ) : ℂ) * I) - Pm (w0 + D.d)) -
        (Pm (w0 - D.d + ((t / 2 : ℝ) : ℂ) * I) - Pm (w0 - D.d))‖ ≤
      2 * (MA * Real.exp ((A1 / τ).re - 3 / 8 * D.d ^ 2 * κ + MΦ / 2) * (1 + ME) * (t / 2)) :=
    (norm_sub_le _ _).trans (by linarith)
  have hsum : ‖Iline - A * Lap'‖ ≤
      SaddleData.CF / t * eA * Real.exp (-(11 / 32 * D.d ^ 2 * κ)) +
      2 * D.d * (MA * Real.exp ((A1 / τ).re + MΦ / 2) * (CT * Real.exp (-κ / 4))) +
      2 * (MA * Real.exp ((A1 / τ).re - 3 / 8 * D.d ^ 2 * κ + MΦ / 2) * (1 + ME) * (t / 2)) +
      4 * (eA * (Real.exp (-(min D.gp (r ^ 2) / 2 * κ)) * (Ma * (1 + ME))) * (2 * D.Rp)) +
      eA * (Ce * Real.exp (-(r ^ 2 / 2 * κ))) := by
    rw [hdec]
    refine (norm_add_le _ _).trans (add_le_add (norm_add₄_le.trans ?_) ?_)
    · rw [norm_mul, norm_mul, he4, one_mul, one_mul]
      linarith
    · rw [norm_mul, norm_mul, he4, hA, one_mul]
      exact mul_le_mul_of_nonneg_left hE heA.le
  have hCF : 0 ≤ SaddleData.CF := by unfold SaddleData.CF; positivity
  have hCT : 0 < CT := by unfold CT; positivity
  have hKe : ∀ K : ℝ, 0 ≤ K → K ≤ K / t := fun K hK ↦ le_div_self hK ht (by linarith)
  have T1 : SaddleData.CF / t * eA * Real.exp (-(11 / 32 * D.d ^ 2 * κ)) ≤
      eA * (SaddleData.CF / t * Ek) := by
    have := SaddleData.gain hκ1 hκ (g := 11 / 32 * D.d ^ 2)
    rw [show SaddleData.CF / t * eA * Real.exp (-(11 / 32 * D.d ^ 2 * κ)) =
      eA * (SaddleData.CF / t * Real.exp (-(11 / 32 * D.d ^ 2 * κ))) by ring]
    gcongr
  have T2 : 2 * D.d * (MA * Real.exp ((A1 / τ).re + MΦ / 2) * (CT * Real.exp (-κ / 4))) ≤
      eA * (2 * D.d * MA * Real.exp (MΦ / 2) * CT / t * Ek) := by
    have h := SaddleData.gain hκ2 hκ (g := 1 / 4)
    rw [show -(1 / 4 * κ) = -κ / 4 by ring] at h
    have hK := hKe (2 * D.d * MA * Real.exp (MΦ / 2) * CT) (by positivity)
    rw [Real.exp_add]
    calc _ = eA * (2 * D.d * MA * Real.exp (MΦ / 2) * CT * Real.exp (-κ / 4)) := by ring
      _ ≤ eA * (2 * D.d * MA * Real.exp (MΦ / 2) * CT / t * Ek) := by gcongr
  have T3 : 2 * (MA * Real.exp ((A1 / τ).re - 3 / 8 * D.d ^ 2 * κ + MΦ / 2) * (1 + ME) *
      (t / 2)) ≤ eA * (MA * Real.exp (MΦ / 2) * (1 + ME) / t * Ek) := by
    have h := SaddleData.gain (show κ₀ ≤ 3 / 8 * D.d ^ 2 by linarith [sq_nonneg D.d]) hκ
    have hK0 : 0 ≤ MA * Real.exp (MΦ / 2) * (1 + ME) := by positivity
    have ht' : t ≤ 1 / t := by
      rw [le_div_iff₀ ht]; nlinarith
    rw [show (A1 / τ).re - 3 / 8 * D.d ^ 2 * κ + MΦ / 2 =
      (A1 / τ).re + (-(3 / 8 * D.d ^ 2 * κ)) + MΦ / 2 by ring, Real.exp_add, Real.exp_add]
    calc _ = eA * (MA * Real.exp (MΦ / 2) * (1 + ME) * t *
          Real.exp (-(3 / 8 * D.d ^ 2 * κ))) := by ring
      _ ≤ eA * (MA * Real.exp (MΦ / 2) * (1 + ME) * (1 / t) * Ek) := by gcongr
      _ = _ := by ring
  have T4 : 4 * (eA * (Real.exp (-(min D.gp (r ^ 2) / 2 * κ)) * (Ma * (1 + ME))) *
      (2 * D.Rp)) ≤ eA * (8 * (Ma * (1 + ME)) * D.Rp / t * Ek) := by
    have h := SaddleData.gain hκ3 hκ
    have hRp : 0 ≤ D.Rp := (norm_nonneg _).trans (le_max_left _ _)
    have hK := hKe (8 * (Ma * (1 + ME)) * D.Rp) (by positivity)
    calc _ = eA * (8 * (Ma * (1 + ME)) * D.Rp * Real.exp (-(min D.gp (r ^ 2) / 2 * κ))) := by
          ring
      _ ≤ eA * (8 * (Ma * (1 + ME)) * D.Rp / t * Ek) := by gcongr
  have T5 : eA * (Ce * Real.exp (-(r ^ 2 / 2 * κ))) ≤ eA * (max Ce 0 / t * Ek) := by
    have h := SaddleData.gain (show κ₀ ≤ r ^ 2 / 2 by linarith) hκ
    have hK := hKe (max Ce 0) (le_max_right _ _)
    refine mul_le_mul_of_nonneg_left ?_ heA.le
    calc Ce * Real.exp (-(r ^ 2 / 2 * κ)) ≤ max Ce 0 * Real.exp (-(r ^ 2 / 2 * κ)) := by
          gcongr; exact le_max_left _ _
      _ ≤ max Ce 0 / t * Ek := by gcongr
  have hEk : 0 ≤ Ek := (Real.exp_pos _).le
  have hlast : 0 ≤ MA * Real.exp (MΦ / 2) * (1 + ME) / t * Ek := by positivity
  have htot : ‖Iline - A * Lap'‖ ≤ eA * (C / t * Ek) := by
    refine hsum.trans ?_
    have : eA * (C / t * Ek) = eA * (SaddleData.CF / t * Ek) +
        eA * (2 * D.d * MA * Real.exp (MΦ / 2) * CT / t * Ek) +
        eA * (MA * Real.exp (MΦ / 2) * (1 + ME) / t * Ek) +
        eA * (8 * (Ma * (1 + ME)) * D.Rp / t * Ek) + eA * (max Ce 0 / t * Ek) +
        eA * (MA * Real.exp (MΦ / 2) * (1 + ME) / t * Ek) := by
      simp only [C]; ring
    rw [this]
    linarith [mul_nonneg heA.le hlast]
  have e : A⁻¹ * Iline - Lap' = A⁻¹ * (Iline - A * Lap') := by field_simp
  rw [e, norm_mul, norm_inv, hA]
  calc eA⁻¹ * ‖Iline - A * Lap'‖ ≤ eA⁻¹ * (eA * (C / t * Ek)) := by gcongr
    _ = C / t * Ek := by field_simp

end Path

/-! ### The saddle data with `d = 0.65` -/

lemma z6_fpL_spX {x : ℝ} (hx : |x| ≤ 0.67) : FPData.fpL phiM (spX x) = x := by
  have hx7 : |x| ≤ 0.7 := by linarith
  have hz : spX x ∈ closedBall (0 : ℂ) 0.70 := by
    rw [mem_closedBall_zero_iff]; have := norm_spX hx7; nlinarith [abs_nonneg x]
  have hm : (x : ℂ) ∈ closedBall (0 : ℂ) 0.86 := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
  exact (fpDataY.unique hz hm (spX_fixed hx7)).symm

/-- The certified Morse map of `MinusMorseY.lean` (`R = 𝗌₀ = 0.70`, `ρ₁ = 0.87`) with the two
real points `π/3 ± 0.65`. -/
def z6_saddle : SaddleData where
  uh s := w0 + FPData.fpL phiM s
  R := 0.70
  ρ1 := 0.87
  d := 0.65
  sp := spX 0.65
  sm := spX (-0.65)
  hR := by norm_num
  hR1 := by norm_num
  hρ1 := by norm_num
  hball := ball_sub_GdWY
  diff := (differentiableOn_const _).add fpDataY.differentiableOn_fpL
  maps s hs := by
    have := fpDataY.fpL_mem (ball_subset_closedBall hs)
    rw [mem_closedBall_zero_iff] at this
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
  phi s hs := phiW_fpLY (ball_subset_closedBall hs)
  hd := by norm_num
  hdρ := by norm_num
  sp_norm := (norm_spX (by norm_num [abs_of_pos])).trans_lt (by norm_num [abs_of_pos])
  sm_norm := (norm_spX (by norm_num [abs_of_neg])).trans_lt (by norm_num [abs_of_neg])
  sp_eq := by
    rw [z6_fpL_spX (by norm_num [abs_of_pos])]
  sm_eq := by
    rw [z6_fpL_spX (by norm_num [abs_of_neg])]; push_cast; ring
  sp_re := by
    obtain ⟨h1, -, -, -⟩ := spX_bounds (x := 0.65) (by norm_num [abs_of_pos])
    rw [(spX_re_im _).1]; nlinarith
  sp_im := by
    obtain ⟨-, h2, -, -⟩ := spX_bounds (x := 0.65) (by norm_num [abs_of_pos])
    rw [(spX_re_im _).2]; nlinarith
  sp_cone := by
    obtain ⟨h1, h2, h3, -⟩ := spX_bounds (x := 0.65) (by norm_num [abs_of_pos])
    rw [(spX_re_im _).1, (spX_re_im _).2]; nlinarith
  sm_re := by
    obtain ⟨h1, -, -, -⟩ := spX_bounds (x := -0.65) (by norm_num [abs_of_neg])
    rw [(spX_re_im _).1]; nlinarith
  sm_im := by
    obtain ⟨-, h2, -, -⟩ := spX_bounds (x := -0.65) (by norm_num [abs_of_neg])
    rw [(spX_re_im _).2]; nlinarith
  sm_cone := by
    obtain ⟨h1, h2, h3, -⟩ := spX_bounds (x := -0.65) (by norm_num [abs_of_neg])
    rw [(spX_re_im _).1, (spX_re_im _).2]; nlinarith

lemma z6_gp : z6_saddle.gp = 0.316875 := by
  have h1 := spX_sq_re (x := 0.65) (by norm_num [abs_of_pos])
  have h2 := spX_sq_re (x := -0.65) (by norm_num [abs_of_neg])
  rw [sq, mul_re, ← sq, ← sq] at h1 h2
  change min ((spX 0.65).re ^ 2 - (spX 0.65).im ^ 2)
    ((spX (-0.65)).re ^ 2 - (spX (-0.65)).im ^ 2) = 0.316875
  rw [h1, h2]; norm_num

/-- `û(0) = π/3`. -/
lemma z6_uh_zero : z6_saddle.uh 0 = w0 := by
  change w0 + FPData.fpL phiM 0 = w0
  have h := fpDataY.unique (z := 0) (x := 0) (by norm_num) (by norm_num) (by simp)
  rw [← h, add_zero]

lemma z6_phiM_ne {h : ℂ} (hh : ‖h‖ ≤ 0.86) : phiM h ≠ 0 := by
  have hw : wQ h ≠ 0 := slitPlane_ne_zero (wQ_slitY hh)
  rw [phiM]
  exact mul_ne_zero (inv_ne_zero cc_ne) fun h0 ↦ hw ((Complex.cpow_eq_zero_iff _ _).1 h0).1

/-- `û` is one-to-one on `|𝗌| < 0.70`. -/
lemma z6_injOn : InjOn z6_saddle.uh (ball 0 0.70) := by
  intro s hs s' hs' e
  change w0 + FPData.fpL phiM s = w0 + FPData.fpL phiM s' at e
  have e' := add_left_cancel e
  have h1 := fpDataY.fixed (ball_subset_closedBall hs)
  have h2 := fpDataY.fixed (ball_subset_closedBall hs')
  have hm := fpDataY.fpL_mem (ball_subset_closedBall hs)
  rw [mem_closedBall_zero_iff] at hm
  rw [e'] at h1 hm
  exact mul_right_cancel₀ (z6_phiM_ne hm) (h1.trans h2.symm)

/-- `𝔟_i = e^{−iπ/4}·bB û`. -/
def z6_b (σ : ℂ) : ℂ := cexp (-(π / 4 : ℂ) * I) * bB z6_saddle.uh σ

/-- The data `BD` of `𝔟_i` with `σ₁` and `ρ_i`. -/
def z6_bd (σ₁ ρ : ℝ) (h0 : 0 < σ₁) (h1 : σ₁ < ρ) (h2 : ρ < min (0.70 ^ 2 / 2) 1) : BD where
  b := z6_b
  s1 := σ₁
  ρ := ρ
  ρ' := 0.70 ^ 2 / 2
  hs1 := h0
  hs1ρ := h1
  hρ' := h2.trans_le (min_le_left _ _)
  diff := (differentiableOn_bB' z6_saddle.hypL).const_mul _

/-- Lemma P246 (b) for `z6_bd` with the rate `0.8σ₁`, as `HForm`. -/
lemma z6_hForm {σ₁ ρ : ℝ} (h0 : 0 < σ₁) (hs : σ₁ ≤ 0.158) (h1 : σ₁ < ρ)
    (h2 : ρ < min (0.70 ^ 2 / 2) 1) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 2 ∧ (z6_bd σ₁ ρ h0 h1 h2).HForm t₀ (0.8 * σ₁) := by
  set r := √(2 * σ₁)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = 2 * σ₁ := Real.sq_sqrt (by linarith)
  have hrr : r ≤ z6_saddle.rr := by
    have hg := z6_saddle.gp_le_rr
    rw [z6_gp] at hg
    have hq : r ^ 2 ≤ z6_saddle.rr ^ 2 := by rw [hr2]; linarith
    exact (pow_le_pow_iff_left₀ hr0.le z6_saddle.rr_pos.le (by norm_num)).1 hq
  have hκ : 0.8 * σ₁ ≤ z6_κ z6_saddle r := by
    have hd : z6_saddle.d = 0.65 := rfl
    rw [z6_κ, z6_gp, hd, hr2, min_eq_right (by linarith : 2 * σ₁ ≤ 0.316875)]
    refine le_min (le_min (by norm_num; linarith) (by linarith)) (by linarith)
  obtain ⟨t₀, C, ht₀, h⟩ := z6_laplace z6_saddle hr0 hrr
  refine ⟨min t₀ (1 / 2), lt_min ht₀ (by norm_num), min_le_right _ _, C,
    fun t σ ht ht0 hσ0 hσ ↦ ?_⟩
  obtain ⟨ε, e1, e2⟩ := h t σ ht (ht0.trans (min_le_left _ _)) hσ0 hσ
  refine ⟨ε, ?_, e2.trans ?_⟩
  · rw [e1, hr2, show 2 * σ₁ / 2 = σ₁ by ring]; rfl
  · have hk : 0 ≤ 1 / (t * (1 + σ ^ 2)) := by positivity
    have hC : 0 ≤ C / t := by
      have := (norm_nonneg ε).trans e2
      exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
    gcongr

/-- **Lemma P246** of v211, with the radii of v211: for the certified Morse map `û(𝗌)` on
`|𝗌| < 𝗌₀ = 0.70`, every `σ₁` with `0 < σ₁ ≤ 0.158` and every `ρ_i` with
`σ₁ < ρ_i < min(𝗌₀²/2, 1)`, and `𝔟_i = e^{−iπ/4}·bB û`:
(a) `𝔟_i` is holomorphic on `|σ| < 𝗌₀²/2` (a neighbourhood of `|σ| ≤ ρ_i`), bounded on
`|σ| ≤ ρ_i`, and `𝔟_i(0)·Γ(½)/(2π)^{1/2} = (2/√3)^{1/2}`;
(b) there are `t₀ > 0` and `C` such that for `τ = t(1 + iσ)`, `0 < t ≤ t₀`, `0 ≤ σ ≤ λ = √15`:
`g_i(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A₁/τ}[∫₀^{σ₁} e^{−σ/τ}σ^{−1/2}𝔟_i(σ) dσ + ε]`,
`|ε| ≤ C·t^{−1}·e^{−0.8σ₁ϰ}`, `ϰ = Re(1/τ) = 1/(t(1 + σ²))`.

[formalises: v211 Lemma P246]

Scope: the variable is `û = u + π/2` (saddle `û₀ = π/3` for `x₀ = −π/6`); `û` is the Morse map of
Lemma P245 (a) (one-to-one on `|𝗌| < 0.70`, `û(0) = π/3`, `Φ̂(û(𝗌)) = A₁ − 𝗌²/2`), constructed
as the limit of a contraction certified in ball arithmetic (`MinusMorseY.lean`), with values in
the disc `|û − π/3| < 0.87` (inside the domain `GdW` of `ρ̂_i`, `E_i`) in place of `U`.
"`σ₁` as in Lemma P245 (c)" (every sufficiently small `σ₁`) is here every `σ₁ ∈ (0, 0.158]`.
The rate: v211 has `κ₀ = min(0.8σ₁, (3/8)δ²) ≤ 0.8σ₁`, so the bound here is at least as strong;
`t^{−1}` in place of `t^{−C}`. `g_i = gc i`, the series of Lemma P184. The proof moves the
integral along segments in cones about the real `𝗌`-axis (through `û = π/3 ± 0.65`) in place of
the arcs of Lemma P245 (c), (d). -/
theorem lemmaP246 : ∃ uh : ℂ → ℂ, HypL uh 0.70 ∧ InjOn uh (ball 0 0.70) ∧ uh 0 = w0 ∧
    (∀ s ∈ ball (0 : ℂ) 0.70, PhiW (uh s) = A1 - s ^ 2 / 2) ∧
    ∀ σ₁ ρ : ℝ, 0 < σ₁ → σ₁ ≤ 0.158 → σ₁ < ρ → ρ < min (0.70 ^ 2 / 2) 1 →
    (DifferentiableOn ℂ (fun σ ↦ cexp (-(π / 4 : ℂ) * I) * bB uh σ) (ball 0 (0.70 ^ 2 / 2)) ∧
      (∃ M : ℝ, ∀ σ ∈ closedBall (0 : ℂ) ρ, ‖cexp (-(π / 4 : ℂ) * I) * bB uh σ‖ ≤ M) ∧
      cexp (-(π / 4 : ℂ) * I) * bB uh 0 * (Real.Gamma (1 / 2) : ℂ) *
        ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) = ((√(2 / √3) : ℝ) : ℂ)) ∧
    ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √15 → ∃ ε : ℂ,
      V189.gc I ((t : ℂ) * (1 + σ * I)) = (2 * π * ((t : ℂ) * (1 + σ * I))) ^ (-(1 / 2 : ℂ)) *
        cexp ((t : ℂ) * (1 + σ * I) / 8) * cexp (A1 / ((t : ℂ) * (1 + σ * I))) *
        ((∫ x in (0 : ℝ)..σ₁, cexp (-(x : ℂ) / ((t : ℂ) * (1 + σ * I))) *
          (((√x)⁻¹ : ℝ) : ℂ) * (cexp (-(π / 4 : ℂ) * I) * bB uh x)) + ε) ∧
      ‖ε‖ ≤ C / t * Real.exp (-(0.8 * σ₁ * (1 / (t * (1 + σ ^ 2))))) := by
  refine ⟨z6_saddle.uh, z6_saddle.hypL, z6_injOn, z6_uh_zero, z6_saddle.phi,
    fun σ₁ ρ h0 hs h1 h2 ↦ ?_⟩
  set B := z6_bd σ₁ ρ h0 h1 h2
  obtain ⟨t₀, ht₀, -, hF⟩ := z6_hForm h0 hs h1 h2
  have hd : DifferentiableOn ℂ (fun σ ↦ cexp (-(π / 4 : ℂ) * I) * bB z6_saddle.uh σ)
      (ball 0 (0.70 ^ 2 / 2)) := B.diff
  refine ⟨⟨hd, ?_, ?_⟩, ?_⟩
  · obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
      (hd.continuousOn.mono (closedBall_subset_ball (h2.trans_le (min_le_left _ _))))
    exact ⟨M, hM⟩
  · have e := B.coeff_eq ht₀ (by positivity) hF 0
    rw [V190.bP_zero, mul_one] at e
    rw [e]
    simp only [BD.dK, BD.cB, BD.bj, Finset.sum_range_one, iteratedDeriv_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_zero, Nat.sub_self, CharP.cast_eq_zero, zero_add, mul_one]
    simp only [B, z6_bd, z6_b]
    ring
  · obtain ⟨C, hC⟩ := hF
    exact ⟨t₀, C, ht₀, hC⟩

/-- **Lemma P247** of v211, with the radii of v211: for `û`, `σ₁ ∈ (0, 0.158]`,
`σ₁ < ρ_i < min(𝗌₀²/2, 1)` and `𝔟_i` as in `lemmaP246`, with `B : BD` the data `𝔟_i`, `σ₁`, `ρ_i`:
(a) `(2/√3)^{1/2}Σ_j b_jτ^j = (2π)^{−1/2}e^{τ/8}Σ_j 𝔟_{i,j}Γ(j + ½)τ^j` coefficientwise
(`B.dK j`), and `|b_j| ≤ K·j!·ρ_i^{−j}` for all `j`;
(b) there are `t₀ > 0` and `C` such that for `0 < t ≤ t₀`, `0 ≤ σ ≤ λ = √15`, `τ = t(1 + iσ)`,
`ϰ = Re(1/τ)` and every `J ≥ 1`:
`|g_i(τ) − (2/√3)^{1/2}e^{A₁/τ}Σ_{j<J} b_jτ^j| ≤ C·t^{−2}·|e^{A₁/τ}|·(e^{−0.8σ₁ϰ} + J·𝔐_J(ϰ))`.

[formalises: v211 Lemma P247]

Scope: as `lemmaP246` (the same `û`; `σ₁ ∈ (0, 0.158]` for "σ₁ as in Lemma P245 (c)"; the rate
`0.8σ₁ ≥ κ₀ = min(0.8σ₁, (3/8)δ²)` of v211); `t^{−2}` stands for `t^{−C}`;
`𝔐_J(ϰ) = B.MJ J ϰ`, the maximum of `Γ(x + ½)(ρ_iϰ)^{−x}` over real
`x ∈ [min(J, 0.9σ₁ϰ), J]`; `b_j = V190.bP j` (Lemma P192 (a) of v190). -/
theorem lemmaP247 : ∃ uh : ℂ → ℂ, HypL uh 0.70 ∧ InjOn uh (ball 0 0.70) ∧ uh 0 = w0 ∧
    (∀ s ∈ ball (0 : ℂ) 0.70, PhiW (uh s) = A1 - s ^ 2 / 2) ∧
    ∀ σ₁ ρ : ℝ, 0 < σ₁ → σ₁ ≤ 0.158 → σ₁ < ρ → ρ < min (0.70 ^ 2 / 2) 1 → ∃ B : BD,
    B.b = (fun σ ↦ cexp (-(π / 4 : ℂ) * I) * bB uh σ) ∧ B.s1 = σ₁ ∧ B.ρ = ρ ∧
    B.ρ' = 0.70 ^ 2 / 2 ∧
    ((∀ j : ℕ, ((√(2 / √3) : ℝ) : ℂ) * V190.bP j = B.dK j) ∧
      ∃ K, ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j.factorial * ρ⁻¹ ^ j) ∧
    ∃ t₀ C : ℝ, 0 < t₀ ∧
      ∀ (t σ : ℝ) (J : ℕ), 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √15 → 1 ≤ J →
        ‖V189.gc I ((t : ℂ) * (1 + σ * I)) - ((√(2 / √3) : ℝ) : ℂ) *
            cexp (A1 / ((t : ℂ) * (1 + σ * I))) *
            ∑ j ∈ Finset.range J, V190.bP j * ((t : ℂ) * (1 + σ * I)) ^ j‖ ≤
          C / t ^ 2 * ‖cexp (A1 / ((t : ℂ) * (1 + σ * I)))‖ *
            (Real.exp (-(0.8 * σ₁ * (1 / ((t : ℂ) * (1 + σ * I))).re)) +
              J * B.MJ J (1 / ((t : ℂ) * (1 + σ * I))).re) := by
  refine ⟨z6_saddle.uh, z6_saddle.hypL, z6_injOn, z6_uh_zero, z6_saddle.phi,
    fun σ₁ ρ h0 hs h1 h2 ↦ ?_⟩
  set B := z6_bd σ₁ ρ h0 h1 h2
  obtain ⟨t₀, ht₀, ht₀1, hF⟩ := z6_hForm h0 hs h1 h2
  have hκ : 0 < 0.8 * σ₁ := by positivity
  obtain ⟨C, hC⟩ := B.P247_b ht₀ ht₀1 hκ hF
  have hm : min (0.8 * σ₁) B.s1 = 0.8 * σ₁ := min_eq_left (by change _ ≤ σ₁; linarith)
  rw [hm] at hC
  exact ⟨B, rfl, rfl, rfl, rfl, ⟨B.coeff_eq ht₀ hκ hF, B.bP_bound ht₀ hκ hF⟩, t₀, C, ht₀, hC⟩

end MockTheta.Z6
