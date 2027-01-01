module

public import MockTheta.N77EP287
public import MockTheta.N77EP285e
public import MockTheta.N76KP285
public import MockTheta.N71GP270Defs
import Mathlib.Tactic

/-!
# v225 Lemma P286: notation, the split into steps 1–5 and step 6

The proof of Lemma P286 is the proof of Lemma P270 of v218 (`N71GP2*`, `N71E*`) with the
constants of v225: `0.35 ≤ σ ≤ 20`, `γ = γ(σ)` of v225 (`n76_ss_gam`), the rectangle `G″`
(`n76_kk_Gpp`), the Morse coordinate on `|𝗌|²/2 < ρ′ = 0.482` (Lemma P281 (b) of v222,
`n75_c2_U`), `x_♭ = −1.47`, `p = n76_kk_p` (Lemma P285 (b)).

* `n77_e_MorseInv ρ`: a Morse coordinate `u(𝗌)` on `|𝗌| < (2ρ)^{1/2}` with values in `G″`
  (as `N71.n71_MorseInv`, which has values in `G_i`); `n77_e_M`: the one of `n75_c2_U`, `ρ = ρ′`;
* `n77_e_liftI`, `n77_e_bM`, `n77_e_S15`, `n77_e_S6`, `n77_e_GeomLift`: as `n71_e_liftI`, … of
  `N71EP270` for the new range and `γ`; `n77_e_P286_of_steps`: Lemma P286 (`n77_e_P286`) from
  the two steps;
* the points `x_♭`, `x⁻`, `Ξ⁺`, `y⁺`, `v`, `w` and the predicate `good` of step 5.
-/

@[expose] public section

open Complex Set Metric MeasureTheory Filter Topology
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.N71 MockTheta.N75 MockTheta.N76
open V211 (A1)

/-- A Morse coordinate with values in `G″`: `f(u(𝗌)) = 𝗌²/2` on `|𝗌| < (2ρ)^{1/2}`. -/
structure n77_e_MorseInv (ρ : ℝ) where
  u : ℂ → ℂ
  diff : DifferentiableOn ℂ u (ball 0 (√(2 * ρ)))
  mapsTo : MapsTo u (ball 0 (√(2 * ρ))) n76_kk_Gpp
  eq : ∀ s ∈ ball (0 : ℂ) (√(2 * ρ)), n71_fi (u s) = s ^ 2 / 2
  zero : u 0 = ((-(Real.pi / 6) : ℝ) : ℂ)
  deriv_zero : deriv u 0 = ((√(2 / √3) : ℝ) : ℂ) * cexp (-(((Real.pi / 12 : ℝ) : ℂ) * I))
  surj : ∀ w ∈ n76_kk_Gpp, ‖n71_fi w‖ < ρ → ∃ s ∈ ball (0 : ℂ) (√(2 * ρ)), u s = w

/-- The Morse coordinate of Lemma P281 (b) of v222 on `|𝗌|²/2 < 0.482`. -/
def n77_e_M : n77_e_MorseInv 0.482 where
  u := n75_c2_U
  diff := n75_c2_U_diff
  mapsTo := fun _ hs ↦ n76_kk_U_Gpp hs
  eq := fun _ hs ↦ n75_c2_f_U hs
  zero := n75_c2_U_zero
  deriv_zero := by rw [n75_c2_U_hasDerivAt.deriv, n75_c2_cc_inv]
  surj := by
    intro w hw hf
    refine ⟨n75_c2_sg w, ?_, ?_⟩
    · have h1 := n75_c2_sg_norm w
      have h3 : ‖n75_c2_sg w‖ ^ 2 < 2 * n75_c2_rho := by
        rw [h1]; norm_num [n75_c2_rho] at hf ⊢; linarith
      rw [mem_ball_zero_iff]
      calc ‖n75_c2_sg w‖ = √(‖n75_c2_sg w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ < √(2 * n75_c2_rho) := Real.sqrt_lt_sqrt (sq_nonneg _) h3
    · have hE : w ∈ n75_c2_E := ⟨n76_kk_Gpp_G hw, show _ < n75_c2_rho from hf⟩
      exact n75_c2_U_sg hE

/-- `∫ 𝔐(u) du` over the lifts of `[0, v]`, `v = γ(σ)e^{iφ}` (`γ` of v225). -/
def n77_e_liftI {ρ : ℝ} (M : n77_e_MorseInv ρ) (t σ : ℝ) : ℂ :=
  ∫ y in (-√(2 * n76_ss_gam σ))..√(2 * n76_ss_gam σ),
    n71_e_model (n71_tau t σ) (Real.arctan σ) (M.u (y * cexp ((Real.arctan σ / 2 : ℝ) * I))) *
      deriv M.u (y * cexp ((Real.arctan σ / 2 : ℝ) * I)) * cexp ((Real.arctan σ / 2 : ℝ) * I)

/-- `𝔟_i = e^{−iπ/4}·bB û` with `û(𝗌) = u(𝗌) + π/2`. -/
def n77_e_bM {ρ : ℝ} (M : n77_e_MorseInv ρ) (ξ : ℂ) : ℂ :=
  cexp (-(π / 4 : ℂ) * I) * V210.bB (fun s ↦ M.u s + π / 2) ξ

lemma n77_e_bM_M : n77_e_bM n77_e_M = n75_c2_b := rfl

/-- Steps 1 to 5 of the proof of Lemma P286. -/
def n77_e_S15 {ρ : ℝ} (M : n77_e_MorseInv ρ) : Prop :=
  ∃ t₀ > 0, ∃ C : ℝ, ∃ k : ℕ, ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 0.35 ≤ σ → σ ≤ 20 →
    ‖(∫ v : ℝ, V211.FI (n71_tau t σ) (v + (t / 2 : ℝ) * I)) - n77_e_liftI M t σ‖ ≤
      C / t ^ k * ‖cexp (A1 / n71_tau t σ)‖ * Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖))

/-- Step 6 of the proof of Lemma P286. -/
def n77_e_S6 {ρ : ℝ} (M : n77_e_MorseInv ρ) : Prop :=
  ∃ t₀ > 0, ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 0.35 ≤ σ → σ ≤ 20 →
    ‖n77_e_liftI M t σ - cexp (A1 / n71_tau t σ) *
        n71_e_lap (n77_e_bM M) (n76_ss_gam σ) (n71_tau t σ)‖ ≤
      C * ‖cexp (A1 / n71_tau t σ)‖ * Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖))

/-- The line condition of step 5 on the lifts of `[0, v]` (used in step 6). -/
def n77_e_GeomLift {ρ : ℝ} (M : n77_e_MorseInv ρ) : Prop :=
  ∃ ℓ > 0, ∀ σ : ℝ, 0.35 ≤ σ → σ ≤ 20 → ∀ y : ℝ, |y| ≤ √(2 * n76_ss_gam σ) →
    N48.n48_fLine ℓ (Real.arctan σ) (M.u (y * cexp ((Real.arctan σ / 2 : ℝ) * I)) + π / 2)

/-- Lemma P286 from steps 1–5 and step 6, for any `b` equal to `𝔟_i` on `|ξ| ≤ 0.3975`. -/
theorem n77_e_P286_of_steps {ρ : ℝ} (M : n77_e_MorseInv ρ) (h15 : n77_e_S15 M)
    (h6 : n77_e_S6 M) {b : ℂ → ℂ} (hb : ∀ ξ ∈ closedBall (0 : ℂ) 0.3975, b ξ = n77_e_bM M ξ) :
    n77_e_P286 b := by
  obtain ⟨t₁, ht₁, C1, k, h1⟩ := h15
  obtain ⟨t₂, ht₂, C2, h2⟩ := h6
  refine ⟨min (min t₁ t₂) (1 / 2), lt_min (lt_min ht₁ ht₂) (by norm_num), |C1| + |C2|, k,
    fun t σ ht ht0 hσ0 hσ1 ↦ ?_⟩
  have htt1 : t ≤ t₁ := ht0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htt2 : t ≤ t₂ := ht0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht12 : t ≤ 1 / 2 := ht0.trans (min_le_right _ _)
  set τ := n71_tau t σ with hτdef
  set γ := n76_ss_gam σ
  have hτre : 0 < τ.re := by simp [τ, n71_tau, ht]
  set E := cexp (A1 / τ)
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hEn : 0 < ‖E‖ := norm_pos_iff.2 hE0
  set Iline := ∫ v : ℝ, V211.FI τ (v + (t / 2 : ℝ) * I)
  set L := n77_e_liftI M t σ
  set lap := n71_e_lap b γ τ
  have hγ0 : 0 ≤ γ := n76_ss_gam_nonneg σ
  have hγ1 : γ ≤ 0.3975 := (n76_ss_gam_lt hσ0 hσ1).le
  have hlap : lap = n71_e_lap (n77_e_bM M) γ τ :=
    n71_e_lap_congr hγ0 (fun ξ hξ ↦ hb ξ (closedBall_subset_closedBall hγ1 hξ)) τ
  have hgc : V189.gc I τ = (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) * Iline :=
    V211.gc_eq_FI hτre (by positivity)
  refine ⟨(Iline - E * lap) / E, ?_, ?_⟩
  · rw [hgc]; field_simp; ring
  · have hd1 := h1 t σ ht htt1 hσ0 hσ1
    have hd2 := h2 t σ ht htt2 hσ0 hσ1
    rw [← hlap] at hd2
    set X := Real.exp (-(γ / ‖τ‖))
    have hX : 0 ≤ X := (Real.exp_pos _).le
    have htk : 0 < t ^ k := by positivity
    have htk1 : 1 ≤ 1 / t ^ k := by
      rw [le_div_iff₀ htk, one_mul]; exact pow_le_one₀ ht.le (by linarith)
    rw [norm_div, div_le_iff₀ hEn]
    calc ‖Iline - E * lap‖ = ‖(Iline - L) + (L - E * lap)‖ := by ring_nf
      _ ≤ ‖Iline - L‖ + ‖L - E * lap‖ := norm_add_le _ _
      _ ≤ C1 / t ^ k * ‖E‖ * X + C2 * ‖E‖ * X := add_le_add hd1 hd2
      _ ≤ |C1| / t ^ k * ‖E‖ * X + |C2| / t ^ k * ‖E‖ * X := by
          gcongr
          · exact le_abs_self _
          · calc C2 ≤ |C2| := le_abs_self _
              _ = |C2| * 1 := (mul_one _).symm
              _ ≤ |C2| * (1 / t ^ k) := mul_le_mul_of_nonneg_left htk1 (abs_nonneg _)
              _ = |C2| / t ^ k := by ring
      _ = (|C1| + |C2|) / t ^ k * X * ‖E‖ := by ring

/-! ### Notation of the proof -/

/-- `x_♭ = −1.47`. -/
def n77_e_xb : ℝ := -1.47

/-- `Ξ* = f(p)`. -/
def n77_e_Xi : ℂ := n71_fi n76_kk_p

/-- `y* = (2|Ξ*|)^{1/2}`. -/
def n77_e_ys : ℝ := √(2 * ‖n77_e_Xi‖)

/-- `e^{iθ*/2}`. -/
def n77_e_eh : ℂ := cexp ((n76_ss_th / 2 : ℝ) * I)

open Classical in
/-- `x⁻`: a real point of `[x_♭, x₀]` with `g(x⁻) = γ` (if there is one). -/
def n77_e_xm (σ : ℝ) : ℝ :=
  if h : ∃ x ∈ Icc n77_e_xb n71_gp_x0, n71_gp_g σ x = n76_ss_gam σ then h.choose else n77_e_xb

/-- `Ξ⁺ = (γ/cos(θ* − φ))e^{iθ*}`. -/
def n77_e_Xp (σ : ℝ) : ℂ :=
  ((n76_ss_gam σ / Real.cos (n76_ss_th - Real.arctan σ) : ℝ) : ℂ) * cexp (n76_ss_th * I)

/-- `y⁺ = (2γ/cos(θ* − φ))^{1/2}`. -/
def n77_e_yp (σ : ℝ) : ℝ := √(2 * (n76_ss_gam σ / Real.cos (n76_ss_th - Real.arctan σ)))

/-- `v = γe^{iφ}`. -/
def n77_e_v (σ : ℝ) : ℂ := (n76_ss_gam σ : ℂ) * cexp ((Real.arctan σ : ℝ) * I)

/-- `w = f(x⁻)`. -/
def n77_e_w (σ : ℝ) : ℂ := n71_fi (n77_e_xm σ)

/-- The points used on the paths of steps 4 and 5: `0.03 ≤ Re û ≤ 2.33`, `−1.2 ≤ Im û ≤ 1.21` and
`ℓ(u) = −Im(ûe^{−iφ}) ≥ 0.002`. -/
def n77_e_good (σ : ℝ) (u : ℂ) : Prop :=
  0.03 ≤ (u + π / 2).re ∧ (u + π / 2).re ≤ 2.33 ∧ -1.2 ≤ (u + π / 2).im ∧
    (u + π / 2).im ≤ 1.21 ∧ 0.002 ≤ -((u + π / 2) * cexp (-((Real.arctan σ : ℝ) * I))).im

/-- A good point lies in `D_φ` and satisfies the line condition of Lemma P268 (c) with
`ℓ = 0.002`. -/
lemma n77_e_good_spec {σ : ℝ} (hσ0 : 0.35 ≤ σ) {u : ℂ} (h : n77_e_good σ u) :
    u + π / 2 ∈ N52.n52_rot_Dphi (Real.arctan σ) ∧
      N48.n48_fLine 0.002 (Real.arctan σ) (u + π / 2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  set w := u + π / 2 with hw
  set m := √(1 + σ ^ 2) with hmdef
  have hm : 0 < m := Real.sqrt_pos.2 (by positivity)
  have hm1 : m ≤ 1 + σ := by rw [hmdef, Real.sqrt_le_left (by linarith)]; nlinarith
  have hpi := Real.pi_gt_d2
  set e := cexp (-((Real.arctan σ : ℝ) * I)) with hedef
  have hr : (w * e).im = (w.im - σ * w.re) / m := by
    rw [n71_gp_im_rot, hmdef]; field_simp
  have hrot : ∀ z : ℂ, (z * e).im = (z.im - σ * z.re) / m := fun z ↦ by
    rw [n71_gp_im_rot, hmdef]; field_simp
  have hk : ∀ k : ℝ, 1 ≤ k → 0.002 * m ≤ 2 * π * k * σ - (σ * w.re - w.im) := by
    intro k hk
    have hs0 : 0 ≤ σ := by linarith
    have e1 : 0 ≤ (k - 1) * σ := mul_nonneg (by linarith) hs0
    have e2 : 0 ≤ (2.33 - w.re) * σ := mul_nonneg (by linarith) hs0
    nlinarith
  have hL : 0.002 * m ≤ σ * w.re - w.im := by
    rw [hr] at h5
    have : 0.002 ≤ (σ * w.re - w.im) / m := by
      rw [show (σ * w.re - w.im) / m = -((w.im - σ * w.re) / m) by ring]; exact h5
    rwa [le_div_iff₀ hm] at this
  refine ⟨⟨by linarith, by linarith, ?_, ?_⟩, fun x k ↦ ?_⟩
  · rw [hr, div_neg_iff]; right; exact ⟨by nlinarith, hm⟩
  · rw [hrot]
    have := hk 1 le_rfl
    apply div_pos _ hm
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im, re_ofNat, im_ofNat]
    nlinarith
  · have hz := Complex.abs_im_le_norm ((w + x * cexp (Real.arctan σ * I) - 2 * π * k) * e)
    rw [norm_mul, show ‖e‖ = 1 by
      rw [hedef, show -((Real.arctan σ : ℂ) * I) = ((-Real.arctan σ : ℝ) : ℂ) * I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I], mul_one] at hz
    refine le_trans ?_ hz
    have hxe : ((x : ℂ) * cexp (Real.arctan σ * I) * e).im = 0 := by
      rw [mul_assoc, hedef, ← Complex.exp_add]; simp
    have e2 : ((w + x * cexp (Real.arctan σ * I) - 2 * π * k) * e).im =
        (w * e).im - ((2 * π * k : ℝ) * e).im := by
      rw [sub_mul, add_mul, sub_im, add_im, hxe, add_zero]; push_cast; ring_nf
    have e3 : (((2 * π * k : ℝ) : ℂ) * e).im = -(2 * π * k * σ / m) := by
      rw [im_ofReal_mul, hedef,
        show -((Real.arctan σ : ℂ) * I) = ((-Real.arctan σ : ℝ) : ℂ) * I by push_cast; ring,
        exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_arctan]
      ring
    rw [e2, e3, hr]
    have e4 : (w.im - σ * w.re) / m - -(2 * π * k * σ / m) =
        (2 * π * k * σ - (σ * w.re - w.im)) / m := by ring
    rw [e4, abs_div, abs_of_pos hm, le_div_iff₀ hm]
    rcases le_or_gt k 0 with hk0 | hk0
    · have hk0' : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      have : 2 * π * k * σ ≤ 0 := by
        have : 0 ≤ σ := by linarith
        have := mul_nonpos_of_nonpos_of_nonneg hk0' this
        nlinarith
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      have := hk k hk1
      rw [abs_of_nonneg (by nlinarith)]; linarith

end MockTheta.N77
