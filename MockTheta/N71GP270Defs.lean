module

public import MockTheta.N71EP270
public import MockTheta.N71E2Geo
public import MockTheta.N52P268b
public import MockTheta.N71CB
public import MockTheta.N71C2Left
import Mathlib.Tactic

/-!
# v218, Lemma P270, steps 1–5: notation and the open parts of Lemma P269 as hypotheses

Notation of §2–§3 of v218 (`f = n71_fi`, `φ = arctan σ`, `γ = γ(σ)`, `û = u + π/2`):

* `n71_gp_x0 = x₀ = −π/6`, `n71_gp_xb = x_♭ = −π/2 + 0.19`;
* `n71_gp_th = θ* = arg Ξ*`, `Ξ* = f(p)` (`n71_c_Xi`, `p = n71_c_p` of Lemma P269 (b));
* `n71_gp_ys = y* = (2|Ξ*|)^{1/2}`, `n71_gp_eh = e^{iθ*/2}`: the curve `Λ_R = u_+([0, Ξ*])` is
  `y ↦ u(y·e^{iθ*/2})`, `0 ≤ y ≤ y*`;
* `n71_gp_g σ u = g(u) = Re(e^{−iφ}f(u))`, so that `|e^{Φ_i(u)/τ}| = |e^{A₁/τ}|e^{−g(u)/|τ|}`;
* `n71_gp_xm σ = x⁻`: the real point of `[x_♭, x₀]` with `g(x⁻) = γ` (chosen; it exists and is
  unique under (e1));
* `n71_gp_Xp σ = Ξ⁺ = (γ/cos(θ* − φ))e^{iθ*}`, `n71_gp_yp σ = y⁺ = (2γ/cos(θ* − φ))^{1/2}`, so
  that `P⁺ = u(y⁺e^{iθ*/2})`;
* `n71_gp_v σ = v = γe^{iφ}`, `n71_gp_w σ = w = f(x⁻)`.

Hypotheses for the parts of Lemma P269 not formalised elsewhere (to be discharged later):

* `n71_gp_HypB`: the first clause of (b), `|f(x_♭)| ≤ 0.3752`;
* `n71_gp_K`: the statement (K) of (d), with `Y⁽¹⁾_φ` (`n71_gp_Y1`), `Y⁽²⁾_φ` (`n71_gp_Y2`; the
  text defines it for `φ > θ*` only; for `φ < θ*` this set is empty and for `φ = θ*` it lies in
  `Y⁽¹⁾_φ`) and `Z` (`n71_gp_Z`).

(e1) is `n71_c2_E1` of `N71C2Left`.
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N71

/-- `x₀ = −π/6`. -/
def n71_gp_x0 : ℝ := -(π / 6)

/-- `x_♭ = −π/2 + 0.19`. -/
def n71_gp_xb : ℝ := -(π / 2) + 0.19

/-- `θ* = arg Ξ*`, `Ξ* = f(p)`. -/
def n71_gp_th : ℝ := arg n71_c_Xi

/-- `y* = (2|Ξ*|)^{1/2}`. -/
def n71_gp_ys : ℝ := √(2 * ‖n71_c_Xi‖)

/-- `e^{iθ*/2}`. -/
def n71_gp_eh : ℂ := cexp ((n71_gp_th / 2 : ℝ) * I)

/-- `g(u) = Re(e^{−iφ}f(u))`, `φ = arctan σ`. -/
def n71_gp_g (σ : ℝ) (u : ℂ) : ℝ := (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * n71_fi u).re

open Classical in
/-- `x⁻`: a real point of `[x_♭, x₀]` with `g(x⁻) = γ` (if there is one). -/
def n71_gp_xm (σ : ℝ) : ℝ :=
  if h : ∃ x ∈ Icc n71_gp_xb n71_gp_x0, n71_gp_g σ x = n71_gam σ then h.choose else n71_gp_xb

/-- `Ξ⁺ = (γ/cos(θ* − φ))e^{iθ*}`. -/
def n71_gp_Xp (σ : ℝ) : ℂ :=
  ((n71_gam σ / Real.cos (n71_gp_th - Real.arctan σ) : ℝ) : ℂ) * cexp (n71_gp_th * I)

/-- `y⁺ = (2γ/cos(θ* − φ))^{1/2}`. -/
def n71_gp_yp (σ : ℝ) : ℝ := √(2 * (n71_gam σ / Real.cos (n71_gp_th - Real.arctan σ)))

/-- `v = γe^{iφ}`. -/
def n71_gp_v (σ : ℝ) : ℂ := (n71_gam σ : ℂ) * cexp ((Real.arctan σ : ℝ) * I)

/-- `w = f(x⁻)`. -/
def n71_gp_w (σ : ℝ) : ℂ := n71_fi (n71_gp_xm σ)

/-- Lemma P269 (b), first clause: `|f(x_♭)| ≤ 0.3752`. -/
def n71_gp_HypB : Prop := ‖n71_fi n71_gp_xb‖ ≤ 0.3752

/-- `Y⁽¹⁾_φ = {Ξ ≠ 0 : φ ≤ arg Ξ ≤ 90°, Re(e^{−iφ}Ξ) ≤ γ(σ)}`. -/
def n71_gp_Y1 (σ : ℝ) : Set ℂ :=
  {Ξ | Ξ ≠ 0 ∧ Real.arctan σ ≤ arg Ξ ∧ arg Ξ ≤ π / 2 ∧
    (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * Ξ).re ≤ n71_gam σ}

/-- `Y⁽²⁾_φ = {Ξ ≠ 0 : θ* ≤ arg Ξ ≤ φ, Re(e^{−iφ}Ξ) ≤ γ(σ)}`. -/
def n71_gp_Y2 (σ : ℝ) : Set ℂ :=
  {Ξ | Ξ ≠ 0 ∧ n71_gp_th ≤ arg Ξ ∧ arg Ξ ≤ Real.arctan σ ∧
    (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * Ξ).re ≤ n71_gam σ}

/-- `Z = {u ∈ Ḡ_i : Im û ≥ tan 20°·Re û}`. -/
def n71_gp_Z : Set ℂ :=
  {u | u ∈ closure n71_Gi ∧ Real.tan (20 / 180 * π) * (u + π / 2).re ≤ (u + π / 2).im}

/-- Lemma P269 (d), the statement (K): for `u ∈ Z` and `0.4 ≤ σ ≤ 8`,
`f(u) ∉ Y⁽¹⁾_φ ∪ Y⁽²⁾_φ`. -/
def n71_gp_K : Prop :=
  ∀ σ : ℝ, 0.4 ≤ σ → σ ≤ 8 → ∀ u ∈ n71_gp_Z, n71_fi u ∉ n71_gp_Y1 σ ∪ n71_gp_Y2 σ

/-- The points used on the paths of steps 4 and 5: `û = u + π/2` has `0.15 ≤ Re û ≤ 2.2`,
`|Im û| ≤ 1.2` and `ℓ(u) = −Im(ûe^{−iφ}) ≥ 0.002`. -/
def n71_gp_good (σ : ℝ) (u : ℂ) : Prop :=
  0.15 ≤ (u + π / 2).re ∧ (u + π / 2).re ≤ 2.2 ∧ -1.2 ≤ (u + π / 2).im ∧ (u + π / 2).im ≤ 1.2 ∧
    0.002 ≤ -((u + π / 2) * cexp (-((Real.arctan σ : ℝ) * I))).im

/-- The bound (★★) of step 2 on the real part of `ℭ`: for real `x`,
`|𝔦(x + it/2)| ≤ C·t^{−2}·|e^{A₁/τ}|·e^{−g(x)/|τ|}·e^{|x|/2}` (`0 < t ≤ 1/2`, `0.4 ≤ σ ≤ 8`). -/
def n71_gp_PtR : Prop :=
  ∃ C : ℝ, ∀ t σ x : ℝ, 0 < t → t ≤ 1 / 2 → 0.4 ≤ σ → σ ≤ 8 →
    ‖V211.FI (n71_tau t σ) ((x : ℂ) + (t / 2 : ℝ) * I)‖ ≤
      C / t ^ 2 * ‖cexp (V211.A1 / n71_tau t σ)‖ *
        Real.exp (-(n71_gp_g σ x / ‖n71_tau t σ‖)) * Real.exp (|x| / 2)

/-- The bound (★★) of step 2 at points `u` with `Im u ≥ 0` where `|1 − i·e^{i(u + is)}| ≥ 1/4`
for `0 ≤ s ≤ t/2` (on `Λ_R ∪ Γ_R`):
`|𝔦(u + it/2)| ≤ C·t^{−1}·|e^{A₁/τ}|·e^{−g(u)/|τ|}·e^{|u|/2}`. -/
def n71_gp_PtU : Prop :=
  ∃ C : ℝ, ∀ t σ : ℝ, ∀ u : ℂ, 0 < t → t ≤ 1 / 2 → 0.4 ≤ σ → σ ≤ 8 → 0 ≤ u.im →
    (∀ s ∈ Icc (0 : ℝ) (t / 2), 1 / 4 ≤ ‖1 - I * cexp (I * (u + (s : ℂ) * I))‖) →
    ‖V211.FI (n71_tau t σ) (u + (t / 2 : ℝ) * I)‖ ≤
      C / t * ‖cexp (V211.A1 / n71_tau t σ)‖ *
        Real.exp (-(n71_gp_g σ u / ‖n71_tau t σ‖)) * Real.exp (‖u‖ / 2)

/-! ### Elementary lemmas on the notation -/

lemma n71_gp_g_eq (σ : ℝ) (u : ℂ) :
    n71_gp_g σ u = 1 / √(1 + σ ^ 2) * (n71_fi u).re + σ / √(1 + σ ^ 2) * (n71_fi u).im :=
  n71_c2_rot_arctan σ _

/-- `n71_tau t σ = |τ|e^{iφ}`. -/
lemma n71_gp_tau_eq {t : ℝ} (ht : 0 < t) (σ : ℝ) :
    n71_tau t σ = (‖n71_tau t σ‖ : ℂ) * cexp ((Real.arctan σ : ℝ) * I) := by
  have h := n71_e2_omega_eq ht σ
  have hn : (‖n71_tau t σ‖ : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, norm_ne_zero_iff]
    intro h0
    have : (n71_tau t σ).re = t := by simp [n71_tau]
    rw [h0, zero_re] at this; linarith
  rw [← h]; field_simp

/-- `Re(Ξ/τ) = Re(e^{−iφ}Ξ)/|τ|` for `τ = n71_tau t σ`. -/
lemma n71_gp_re_div_tau {t : ℝ} (ht : 0 < t) (σ : ℝ) (Ξ : ℂ) :
    (Ξ / n71_tau t σ).re =
      (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * Ξ).re / ‖n71_tau t σ‖ := by
  conv_lhs => rw [n71_gp_tau_eq ht σ]
  have e : Ξ / ((‖n71_tau t σ‖ : ℂ) * cexp ((Real.arctan σ : ℝ) * I)) =
      ((1 / ‖n71_tau t σ‖ : ℝ) : ℂ) * (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * Ξ) := by
    rw [neg_mul, Complex.exp_neg]
    have hn : cexp ((Real.arctan σ : ℝ) * I) ≠ 0 := Complex.exp_ne_zero _
    push_cast
    field_simp
  rw [e, re_ofReal_mul]; ring

/-- `|e^{Φ_i(u)/τ}| = |e^{A₁/τ}|·e^{−g(u)/|τ|}`. -/
lemma n71_gp_norm_exp_Phi {t : ℝ} (ht : 0 < t) (σ : ℝ) (u : ℂ) :
    ‖cexp (V189.PhiIc u / n71_tau t σ)‖ =
      ‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (-(n71_gp_g σ u / ‖n71_tau t σ‖)) := by
  have e : V189.PhiIc u = V211.A1 - n71_fi u := by rw [n71_fi]; ring
  rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_add, e, sub_div, sub_re,
    n71_gp_re_div_tau ht σ (n71_fi u), n71_gp_g]
  ring_nf

/-- `Im(we^{−iφ}) = (Im w − σ·Re w)/m`, `m = (1 + σ²)^{1/2}`, for `φ = arctan σ`. -/
lemma n71_gp_im_rot (σ : ℝ) (w : ℂ) :
    (w * cexp (-((Real.arctan σ : ℝ) * I))).im =
      1 / √(1 + σ ^ 2) * w.im - σ / √(1 + σ ^ 2) * w.re := by
  rw [show -((Real.arctan σ : ℂ) * I) = ((-Real.arctan σ : ℝ) : ℂ) * I by push_cast; ring]
  simp only [mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
    Real.cos_arctan, Real.sin_arctan]
  ring

/-- A good point lies in `D_φ` and satisfies the line condition of Lemma P268 (c) with
`ℓ = 0.002` (the distance from the lines `2πk + e^{iφ}ℝ`, `k ≥ 1`, is at least `0.05`). -/
lemma n71_gp_good_spec {σ : ℝ} (hσ0 : 0.4 ≤ σ) {u : ℂ} (h : n71_gp_good σ u) :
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
  -- the key inequality for `k ≥ 1`
  have hk : ∀ k : ℝ, 1 ≤ k → 0.002 * m ≤ 2 * π * k * σ - (σ * w.re - w.im) := by
    intro k hk
    have hs0 : 0 ≤ σ := by linarith
    have e1 : 0 ≤ (k - 1) * σ := mul_nonneg (by linarith) hs0
    have e2 : 0 ≤ (2.2 - w.re) * σ := mul_nonneg (by linarith) hs0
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

end MockTheta.N71
