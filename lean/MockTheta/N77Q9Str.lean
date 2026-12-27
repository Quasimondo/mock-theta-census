module

public import MockTheta.N77Q9Eng
public import MockTheta.N49Li2
public import MockTheta.N48EP303
public import MockTheta.N77M9Kern
import Mathlib.Tactic

/-!
# v280 Lemma P387: straight rays near `0` and near `∞`

On a straight ray `W = ρ·s·e^{−iγ}·e^{iε}` (`s = −1` left, `s = 1` right) the certified function
`f(ε, ρ) = Re(i e^{−iε} K(W)) + κρ` of `n77_q9_f` satisfies

* `n77_q9_small`: `f ≤ ρ(g₀ + ρ₀²c₃(ρ₀)/2)` for `0 ≤ ρ ≤ ρ₀ ≤ ½`, with the slope
  `g₀ = κ + s(2πa cos γ − log 2·sin γ)` at `ρ = 0` and `c₃(r) = (1 + r)/(2(2 − r − r²))`
  (from `K(0) = 0`, `K₂(0) = −3/2`, `ε − 2γ ∈ [−π, 0]` and `|K₂(W) − K₂(0)| ≤ |W|c₃(|W|)`);
* `n77_q9_tail`: `f ≤ 0` for `ρ ≥ ρ_*` if `κ + 2πas cos γ − qρ_*S₀ + π²/(4ρ_*) ≤ 0` with
  `0 ≤ S₀ ≤ sin(2γ − ε)` (from `|Li₂| ≤ π²/6` on the closed disc);
* `n77_q9_EL_eq`, `n77_q9_ER_eq`: `f` is `E_L + κρ` (`s = −1`, `(q, σ) = (½, 1)`, `a = c`) and
  `E_R + κρ` (`s = 1`, `(q, σ) = (1, −1)`, `a = −c`) of v276 (`n77_m9_EL`, `n77_m9_ER`).
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N49

/-- One-sided second-order Taylor bound: `φ(1) ≤ φ(0) + φ′(0) + M/2` if `φ″ ≤ M` on `[0, 1]`. -/
theorem n77_q9_taylor2u {φ φ1 φ2 : ℝ → ℝ} {M : ℝ}
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ1 s) s)
    (h2 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ1 (φ2 s) s)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, φ2 s ≤ M) :
    φ 1 ≤ φ 0 + φ1 0 + M / 2 := by
  have hlin : ∀ s ∈ Icc (0 : ℝ) 1, φ1 s - φ1 0 ≤ M * s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · subst h0; simp
    · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope φ1 φ2 h0
        ((fun x hx ↦ (h2 x ⟨hx.1, hx.2.trans hs.2⟩).continuousAt.continuousWithinAt))
        (fun x hx ↦ h2 x ⟨hx.1.le, hx.2.le.trans hs.2⟩)
      have hcM := hM c ⟨hc.1.le, hc.2.le.trans hs.2⟩
      rw [sub_zero] at hc'
      have : φ1 s - φ1 0 = φ2 c * s := by rw [hc']; field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right hcM h0.le
  set g : ℝ → ℝ := fun s ↦ φ s - φ 0 - s * φ1 0 - M * s ^ 2 / 2
  have hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (φ1 s - φ1 0 - M * s) s := by
    intro s hs
    have ha := ((h1 s hs).sub_const (φ 0)).sub ((hasDerivAt_id s).mul_const (φ1 0))
    have hb : HasDerivAt (fun s : ℝ ↦ M * s ^ 2 / 2) (M * s) s := by
      have := ((hasDerivAt_pow 2 s).const_mul M).div_const 2
      convert this using 1; push_cast; ring
    have := ha.sub hb
    convert this using 1
    · funext x; simp [g]
    · ring
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope g _ (zero_lt_one' ℝ)
    (fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hg x ⟨hx.1.le, hx.2.le⟩)
  have hneg : φ1 c - φ1 0 - M * c ≤ 0 := by linarith [hlin c ⟨hc.1.le, hc.2.le⟩]
  rw [hc'] at hneg
  simp only [g, sub_zero, div_one] at hneg
  nlinarith

/-- `c₃(r) = (1 + r)/(2(2 − r − r²))`. -/
def n77_q9_c3 (r : ℝ) : ℝ := (1 + r) / (2 * (2 - r - r ^ 2))

lemma n77_q9_c3_mono {r r' : ℝ} (h0 : 0 ≤ r) (h : r ≤ r') (h1 : r' ≤ 1 / 2) :
    n77_q9_c3 r ≤ n77_q9_c3 r' := by
  unfold n77_q9_c3
  have hd : 0 < 2 * (2 - r' - r' ^ 2) := by nlinarith
  apply div_le_div₀ (by linarith) (by linarith) hd
  nlinarith

/-- `|K₂(w) − K₂(0)| ≤ |w|·c₃(|w|)` for `|w| ≤ ½`. -/
lemma n77_q9_K2_near {q σ : ℝ} (hσ : σ ^ 2 = 1) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖n77_q9_K2 q σ w - n77_q9_K2 q σ 0‖ ≤ ‖w‖ * n77_q9_c3 ‖w‖ := by
  have hσn : ‖(σ : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have : |σ| ^ 2 = 1 := by rw [sq_abs]; exact hσ
    nlinarith [abs_nonneg σ]
  set r := ‖w‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hE := n77_q9_exp_near hσ (W0 := 0) (w := w) (r := r) (by simp [r]) (by linarith)
  simp only [mul_zero, Complex.exp_zero, norm_one, one_mul] at hE
  set u := cexp ((σ : ℂ) * w)
  have hu1 : ‖1 + u‖ ≥ 2 - (r + r ^ 2) := by
    have := norm_sub_norm_le (2 : ℂ) (1 - u)
    have e : (2 : ℂ) - (1 - u) = 1 + u := by ring
    rw [e] at this
    have h2 : ‖(1 : ℂ) - u‖ = ‖u - 1‖ := norm_sub_rev _ _
    have h3 : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith
  have hpos : 0 < 2 - (r + r ^ 2) := by nlinarith
  have h1u : 1 + u ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hu1; linarith
  have e : n77_q9_K2 q σ w - n77_q9_K2 q σ 0 = -((σ : ℂ) * (u - 1) / (2 * (1 + u))) := by
    unfold n77_q9_K2
    simp only [mul_zero, Complex.exp_zero]
    change -(2 * (q : ℂ)) - σ * u / (1 + u) - (-(2 * (q : ℂ)) - σ * 1 / (1 + 1)) = _
    field_simp
    ring
  rw [e, norm_neg, norm_div, norm_mul, hσn, one_mul, norm_mul]
  simp only [Complex.norm_ofNat]
  rw [div_le_iff₀ (by positivity)]
  unfold n77_q9_c3
  have : ‖u - 1‖ ≤ r * (1 + r) := by nlinarith
  have hd : (2 - r - r ^ 2) ≠ 0 := by nlinarith
  have hc : 0 ≤ r * ((1 + r) / (2 * (2 - r - r ^ 2))) := by
    have : 0 < 2 * (2 - r - r ^ 2) := by nlinarith
    positivity
  calc ‖u - 1‖ ≤ r * (1 + r) := this
    _ = r * ((1 + r) / (2 * (2 - r - r ^ 2))) * (2 * (2 - (r + r ^ 2))) := by
        field_simp; ring
    _ ≤ r * ((1 + r) / (2 * (2 - r - r ^ 2))) * (2 * ‖1 + u‖) :=
        mul_le_mul_of_nonneg_left (by linarith) hc

/-- The straight ray `W = tρ·A·e^{iε}`. -/
lemma n77_q9_Wp_ray (A : ℂ) (ε ρ t : ℝ) :
    n77_q9_Wp A 0 1 0 ε 0 0 ρ t = ((t * ρ : ℝ) : ℂ) * (A * cexp ((ε : ℂ) * I)) := by
  simp [n77_q9_Wp]; ring

lemma n77_q9_slit_small {σ : ℝ} (hσ : σ ^ 2 = 1) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    1 + cexp ((σ : ℂ) * w) ∈ slitPlane := by
  have hE := n77_q9_exp_near hσ (W0 := 0) (w := w) (r := ‖w‖) (by simp) (by linarith)
  simp only [mul_zero, Complex.exp_zero, norm_one, one_mul] at hE
  left
  have h := (Complex.abs_re_le_norm _).trans hE
  rw [sub_re, one_re, abs_le] at h
  rw [add_re, one_re]
  nlinarith [norm_nonneg w]

/-- **Near `0`**, general angle: the curvature term `(3/2)sin(ε − 2γ)` is bounded by `D ≥ 0`. -/
theorem n77_q9_smallD {q σ a κ γ ε ρ ρ0 s : ℝ} (hσ : σ ^ 2 = 1) (hq : 2 * q + σ / 2 = 3 / 2)
    (hs : s ^ 2 = 1) {D : ℝ} (hD : 3 / 2 * Real.sin (ε - 2 * γ) ≤ D) (hD0 : 0 ≤ D)
    (hρ : 0 ≤ ρ) (hρ0 : ρ ≤ ρ0) (hρ01 : ρ0 ≤ 1 / 2) :
    n77_q9_f q σ a κ 0 (s * cexp (-((γ : ℂ) * I))) 0 1 0 ε ρ ≤
      ρ * (κ + s * (2 * π * a * Real.cos γ - Real.log 2 * Real.sin γ) + ρ0 * D / 2 +
        ρ0 ^ 2 * n77_q9_c3 ρ0 / 2) := by
  set A := s * cexp (-((γ : ℂ) * I))
  set Wp := n77_q9_Wp A 0 1 0 ε 0 0 ρ
  set W1 := n77_q9_W1 A 0 1 0 ε 0 0 ρ
  set W2 := n77_q9_W2 A 0 1 0 ε 0 0 ρ
  set U : ℂ := I * cexp (-((ε : ℂ) * I))
  have hsn : ‖(s : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have : |s| ^ 2 = 1 := by rw [sq_abs]; exact hs
    nlinarith [abs_nonneg s]
  have hAn : ‖A‖ = 1 := by
    simp only [A, norm_mul, hsn, one_mul]
    rw [Complex.norm_exp]; simp
  have hWn : ∀ t ∈ Icc (0 : ℝ) 1, ‖Wp t‖ ≤ ρ := by
    intro t ht
    simp only [Wp]
    rw [n77_q9_Wp_ray, norm_mul, norm_mul, hAn, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp]
    simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      Real.exp_zero, mul_one]
    rw [abs_of_nonneg (mul_nonneg ht.1 hρ)]
    nlinarith [ht.2]
  have hWs : ∀ t ∈ Icc (0 : ℝ) 1, ‖Wp t‖ ≤ 1 / 2 := fun t ht ↦ (hWn t ht).trans (hρ0.trans hρ01)
  have hsl : ∀ t ∈ Icc (0 : ℝ) 1, 1 + cexp ((σ : ℂ) * Wp t) ∈ slitPlane :=
    fun t ht ↦ n77_q9_slit_small hσ (hWs t ht)
  set φ : ℝ → ℝ := fun t ↦ (U * n77_q9_K q σ a (Wp t)).re + κ * ((0 + t * ρ) + 0)
  set φ1 : ℝ → ℝ := fun t ↦ (U * (n77_q9_K1 q σ a (Wp t) * W1 t)).re + κ * ρ
  set φ2 : ℝ → ℝ := fun t ↦ (U * (n77_q9_K2 q σ (Wp t) * W1 t * W1 t +
    n77_q9_K1 q σ a (Wp t) * W2 t)).re
  have hd1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ1 t) t := by
    intro t ht
    have hK := (n77_q9_hasDerivAt_K (q := q) (a := a) hσ (hsl t ht)).comp t
      (n77_q9_hasDerivAt_W A 0 1 0 ε 0 0 ρ t)
    have h := n77_q9_hasDerivAt_re (hK.const_mul U)
    have hl : HasDerivAt (fun t : ℝ ↦ κ * ((0 + t * ρ) + 0)) (κ * ρ) t := by
      have := (((hasDerivAt_id t).mul_const ρ).const_add 0).add_const 0 |>.const_mul κ
      simpa using this
    exact (h.add hl)
  have hd2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ1 (φ2 t) t := by
    intro t ht
    have hK1 := (n77_q9_hasDerivAt_K1 (q := q) (a := a) (hsl t ht)).comp t
      (n77_q9_hasDerivAt_W A 0 1 0 ε 0 0 ρ t)
    have hW1d := n77_q9_hasDerivAt_W1 A 0 1 0 ε 0 0 ρ t
    have h := n77_q9_hasDerivAt_re ((hK1.mul hW1d).const_mul U)
    exact h.add_const (κ * ρ)
  have hW1e : ∀ t, W1 t = (ρ : ℂ) * (A * cexp ((ε : ℂ) * I)) := by
    intro t; simp [W1, n77_q9_W1]; ring
  have hW2e : ∀ t, W2 t = 0 := by intro t; simp [W2, n77_q9_W2]
  -- the bound of `φ″`
  have hUA : U * (A * cexp ((ε : ℂ) * I)) ^ 2 = I * cexp (((ε - 2 * γ : ℝ) : ℂ) * I) := by
    simp only [U, A]
    rw [mul_pow, mul_pow, ← Complex.ofReal_pow, hs, Complex.ofReal_one, one_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 2; push_cast; ring
  have hc3 : 0 ≤ n77_q9_c3 ρ0 := by
    unfold n77_q9_c3
    have : 0 < 2 * (2 - ρ0 - ρ0 ^ 2) := by nlinarith
    have : 0 ≤ ρ0 := hρ.trans hρ0
    positivity
  have hM : ∀ t ∈ Icc (0 : ℝ) 1, φ2 t ≤ ρ ^ 2 * (D + ρ * n77_q9_c3 ρ0) := by
    intro t ht
    simp only [φ2, hW2e, mul_zero, add_zero, hW1e]
    have e : U * (n77_q9_K2 q σ (Wp t) * ((ρ : ℂ) * (A * cexp ((ε : ℂ) * I))) *
        ((ρ : ℂ) * (A * cexp ((ε : ℂ) * I)))) = ((ρ ^ 2 : ℝ) : ℂ) *
        ((I * cexp (((ε - 2 * γ : ℝ) : ℂ) * I)) * n77_q9_K2 q σ 0 +
        (I * cexp (((ε - 2 * γ : ℝ) : ℂ) * I)) * (n77_q9_K2 q σ (Wp t) - n77_q9_K2 q σ 0)) := by
      rw [← hUA]; push_cast; ring
    rw [e, Complex.re_ofReal_mul, Complex.add_re]
    have hK20 : n77_q9_K2 q σ 0 = -(3 / 2 : ℂ) := by
      unfold n77_q9_K2
      simp only [mul_zero, Complex.exp_zero, mul_one]
      have : ((2 * q + σ / 2 : ℝ) : ℂ) = 3 / 2 := by rw [hq]; push_cast; ring
      push_cast at this
      linear_combination -this
    have h1 : ((I * cexp (((ε - 2 * γ : ℝ) : ℂ) * I)) * n77_q9_K2 q σ 0).re =
        3 / 2 * Real.sin (ε - 2 * γ) := by
      rw [hK20]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      norm_num
      ring
    have h2 : ((I * cexp (((ε - 2 * γ : ℝ) : ℂ) * I)) *
        (n77_q9_K2 q σ (Wp t) - n77_q9_K2 q σ 0)).re ≤ ρ * n77_q9_c3 ρ0 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      refine (n77_q9_K2_near hσ (hWs t ht)).trans ?_
      have hw0 := norm_nonneg (Wp t)
      have := n77_q9_c3_mono hw0 ((hWn t ht).trans hρ0) hρ01
      have hc3w : 0 ≤ n77_q9_c3 ‖Wp t‖ := by
        unfold n77_q9_c3
        have : 0 < 2 * (2 - ‖Wp t‖ - ‖Wp t‖ ^ 2) := by nlinarith [hWs t ht]
        positivity
      exact mul_le_mul (hWn t ht) this hc3w hρ
    have : 0 ≤ ρ ^ 2 := sq_nonneg _
    nlinarith
  have hT := n77_q9_taylor2u hd1 hd2 hM
  have hφ1 : φ 1 = n77_q9_f q σ a κ 0 A 0 1 0 ε ρ := by
    simp only [φ, n77_q9_f, Wp, n77_q9_Wp_ray, one_mul, zero_add, add_zero]
    congr 3
    simp [n77_q9_Wf]; ring_nf
  have hφ0 : φ 0 = 0 := by
    simp only [φ, Wp, n77_q9_Wp_ray, zero_mul, Complex.ofReal_zero, mul_zero, add_zero]
    unfold n77_q9_K
    simp [MockTheta.N49.n49_Li2c_neg_one]
  have hφ10 : φ1 0 = ρ * (κ + s * (2 * π * a * Real.cos γ - Real.log 2 * Real.sin γ)) := by
    simp only [φ1, hW1e, Wp, n77_q9_Wp_ray, zero_mul, Complex.ofReal_zero, zero_mul]
    unfold n77_q9_K1
    simp only [mul_zero, neg_zero, Complex.exp_zero, zero_sub]
    have e2 : Complex.log (1 + 1) = ((Real.log 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [e2]
    simp only [U, A]
    have e : I * cexp (-((ε : ℂ) * I)) * ((-(Real.log 2 : ℂ) - 2 * π * I * a) * ((ρ : ℂ) *
        ((s : ℂ) * cexp (-((γ : ℂ) * I)) * cexp ((ε : ℂ) * I)))) =
        ((ρ * s : ℝ) : ℂ) * ((-(Real.log 2 : ℂ) - 2 * π * I * a) * (I * cexp ((-γ : ℝ) * I))) := by
      rw [show cexp ((-γ : ℝ) * I) = cexp (-((ε : ℂ) * I)) * cexp (-((γ : ℂ) * I)) *
        cexp ((ε : ℂ) * I) by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring]
      push_cast; ring
    rw [e, Complex.re_ofReal_mul]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re,
      Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
    norm_num
    ring
  rw [← hφ1]
  refine hT.trans ?_
  rw [hφ0, hφ10]
  have h2 : ρ ^ 2 ≤ ρ0 ^ 2 := pow_le_pow_left₀ hρ hρ0 2
  have : ρ ^ 2 * (ρ * n77_q9_c3 ρ0) ≤ ρ * (ρ0 ^ 2 * n77_q9_c3 ρ0) := by
    have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hρ hc3)
    nlinarith
  have h3 : ρ ^ 2 * D ≤ ρ * (ρ0 * D) := by
    have := mul_le_mul_of_nonneg_right hρ0 (mul_nonneg hρ hD0)
    nlinarith
  nlinarith

/-- **Near `0`.** -/
theorem n77_q9_small {q σ a κ γ ε ρ ρ0 s : ℝ} (hσ : σ ^ 2 = 1) (hq : 2 * q + σ / 2 = 3 / 2)
    (hs : s ^ 2 = 1) (hε1 : -π ≤ ε - 2 * γ) (hε2 : ε - 2 * γ ≤ 0) (hρ : 0 ≤ ρ) (hρ0 : ρ ≤ ρ0)
    (hρ01 : ρ0 ≤ 1 / 2) :
    n77_q9_f q σ a κ 0 (s * cexp (-((γ : ℂ) * I))) 0 1 0 ε ρ ≤
      ρ * (κ + s * (2 * π * a * Real.cos γ - Real.log 2 * Real.sin γ) +
        ρ0 ^ 2 * n77_q9_c3 ρ0 / 2) := by
  have hsin : Real.sin (ε - 2 * γ) ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hε2 hε1
  have := n77_q9_smallD (a := a) (κ := κ) (γ := γ) (ε := ε) hσ hq hs (D := 0) (by linarith)
    le_rfl hρ hρ0 hρ01
  simpa using this

/-- `σ·W = −ρe^{i(ε−γ)}` on a straight ray with `σs = −1`. -/
lemma n77_q9_ray_sW {σ s γ ε ρ : ℝ} (hσs : σ * s = -1) :
    (σ : ℂ) * n77_q9_Wf (s * cexp (-((γ : ℂ) * I))) 0 1 0 ε ρ =
      -((ρ : ℂ) * cexp (((ε - γ : ℝ) : ℂ) * I)) := by
  have : (σ : ℂ) * s = -1 := by exact_mod_cast hσs
  unfold n77_q9_Wf
  rw [show cexp (((ε - γ : ℝ) : ℂ) * I) = cexp (-((γ : ℂ) * I)) * cexp ((1 : ℝ) * (ε : ℂ) * I) by
    rw [← Complex.exp_add]; congr 1; push_cast; ring]
  linear_combination ((ρ : ℂ) * cexp (-((γ : ℂ) * I)) * cexp ((1 : ℝ) * (ε : ℂ) * I)) * this

/-- **Near `∞`.** -/
theorem n77_q9_tail {q σ a κ γ ε ρ ρs s S0 : ℝ} (hσ : σ ^ 2 = 1) (hs : s ^ 2 = 1)
    (hσs : σ * s = -1) (hq : 0 ≤ q) (hcos : 0 < Real.cos (ε - γ)) (hS0 : 0 ≤ S0)
    (hS : S0 ≤ Real.sin (2 * γ - ε)) (hρs : 0 < ρs) (hρ : ρs ≤ ρ)
    (hT : κ + 2 * π * a * s * Real.cos γ - q * ρs * S0 + π ^ 2 / (4 * ρs) ≤ 0) :
    n77_q9_f q σ a κ 0 (s * cexp (-((γ : ℂ) * I))) 0 1 0 ε ρ ≤ 0 := by
  have hρ0 : 0 < ρ := hρs.trans_le hρ
  set W := n77_q9_Wf (s * cexp (-((γ : ℂ) * I))) 0 1 0 ε ρ
  have hsW := n77_q9_ray_sW (ρ := ρ) (ε := ε) (γ := γ) hσs
  have hnz : ‖-cexp ((σ : ℂ) * W)‖ ≤ 1 := by
    rw [norm_neg, hsW, Complex.norm_exp, Real.exp_le_one_iff]
    simp only [neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
    nlinarith
  have hn1 : -cexp ((σ : ℂ) * W) ≠ 1 := by
    intro h
    have : ‖-cexp ((σ : ℂ) * W)‖ < 1 := by
      rw [norm_neg, hsW, Complex.norm_exp, Real.exp_lt_one_iff]
      simp only [neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
      nlinarith
    rw [h, norm_one] at this; exact lt_irrefl _ this
  have hL : ‖Li2c (-cexp ((σ : ℂ) * W))‖ ≤ π ^ 2 / 6 := by
    rw [Li2c_eq_Li2 hnz hn1]; exact MockTheta.N48.n48_e_norm_Li2_le hnz
  have hσn : ‖(σ : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have : |σ| ^ 2 = 1 := by rw [sq_abs]; exact hσ
    nlinarith [abs_nonneg σ]
  set U : ℂ := I * cexp (-((ε : ℂ) * I))
  have hUn : ‖U‖ = 1 := by
    simp only [U, norm_mul, Complex.norm_I, one_mul]; rw [Complex.norm_exp]; simp
  have hWe : W = ((ρ * s : ℝ) : ℂ) * cexp (((ε - γ : ℝ) : ℂ) * I) := by
    simp only [W, n77_q9_Wf]
    rw [show cexp (((ε - γ : ℝ) : ℂ) * I) = cexp (-((γ : ℂ) * I)) * cexp ((1 : ℝ) * (ε : ℂ) * I) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
    push_cast; ring
  have hq2 : (U * (-((q : ℂ) * W ^ 2))).re = -(q * ρ ^ 2 * Real.sin (2 * γ - ε)) := by
    rw [hWe]
    have e : U * (-((q : ℂ) * (((ρ * s : ℝ) : ℂ) * cexp (((ε - γ : ℝ) : ℂ) * I)) ^ 2)) =
        ((-(q * ρ ^ 2 * s ^ 2) : ℝ) : ℂ) * (I * cexp (((ε - 2 * γ : ℝ) : ℂ) * I)) := by
      simp only [U]
      rw [mul_pow, ← Complex.exp_nat_mul, show cexp (((ε - 2 * γ : ℝ) : ℂ) * I) =
        cexp (-((ε : ℂ) * I)) * cexp (((2 : ℕ) : ℂ) * (((ε - γ : ℝ) : ℂ) * I)) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]
      push_cast; ring
    rw [e, Complex.re_ofReal_mul, hs]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, one_mul, zero_sub]
    rw [show 2 * γ - ε = -(ε - 2 * γ) by ring, Real.sin_neg]
    ring
  have hlin : (U * (-(2 * π * I * a * W))).re = 2 * π * a * s * ρ * Real.cos γ := by
    rw [hWe]
    have e : U * (-(2 * π * I * a * (((ρ * s : ℝ) : ℂ) * cexp (((ε - γ : ℝ) : ℂ) * I)))) =
        ((2 * π * a * ρ * s : ℝ) : ℂ) * cexp (((-γ : ℝ) : ℂ) * I) := by
      simp only [U]
      rw [show cexp (((-γ : ℝ) : ℂ) * I) = cexp (-((ε : ℂ) * I)) * cexp (((ε - γ : ℝ) : ℂ) * I) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]
      push_cast; ring_nf; rw [I_sq]; ring
    rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  have hli : (U * ((σ : ℂ) * (Li2c (-cexp ((σ : ℂ) * W)) + (π : ℂ) ^ 2 / 12))).re ≤ π ^ 2 / 4 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, hUn, one_mul, norm_mul, hσn, one_mul]
    refine (norm_add_le _ _).trans ?_
    have : ‖(π : ℂ) ^ 2 / 12‖ = π ^ 2 / 12 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num
    rw [this]; linarith
  have hf : n77_q9_f q σ a κ 0 (s * cexp (-((γ : ℂ) * I))) 0 1 0 ε ρ =
      (U * (-((q : ℂ) * W ^ 2))).re + (U * ((σ : ℂ) * (Li2c (-cexp ((σ : ℂ) * W)) +
        (π : ℂ) ^ 2 / 12))).re + (U * (-(2 * π * I * a * W))).re + κ * ρ := by
    simp only [n77_q9_f, n77_q9_K, U, W, add_zero]
    rw [← Complex.add_re, ← Complex.add_re]
    congr 2
    ring
  rw [hf, hq2, hlin]
  have h1 : q * ρ ^ 2 * S0 ≤ q * ρ ^ 2 * Real.sin (2 * γ - ε) :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  -- `ρ(κ + 2πas cos γ) − qρ²S₀ + π²/4 ≤ ρ·[κ + 2πas cos γ − qρ_*S₀ + π²/(4ρ_*)] ≤ 0`
  have h2 : q * ρ * S0 ≥ q * ρs * S0 := by
    have := mul_le_mul_of_nonneg_left hρ (mul_nonneg hq hS0)
    nlinarith
  have h3 : π ^ 2 / 4 ≤ ρ * (π ^ 2 / (4 * ρs)) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have := Real.pi_pos
    nlinarith [sq_nonneg π]
  have h4 : ρ * (κ + 2 * π * a * s * Real.cos γ - q * ρs * S0 + π ^ 2 / (4 * ρs)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hρ0.le hT
  nlinarith

/-- `Li2c(−e^{−ρe^{iα}}) = Li₂(−e^{−ρe^{iα}})` for `ρ ≥ 0`, `cos α > 0`. -/
lemma n77_q9_Li2c_ray {ρ α : ℝ} (hρ : 0 ≤ ρ) (hcos : 0 < Real.cos α) :
    Li2c (-cexp (-((ρ : ℂ) * cexp ((α : ℂ) * I)))) =
      V210.Li2 (-cexp (-((ρ : ℂ) * cexp ((α : ℂ) * I)))) := by
  have hre : (-((ρ : ℂ) * cexp ((α : ℂ) * I))).re = -(ρ * Real.cos α) := by
    simp only [neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have hn : ‖-cexp (-((ρ : ℂ) * cexp ((α : ℂ) * I)))‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp, hre, Real.exp_le_one_iff]; nlinarith
  refine Li2c_eq_Li2 hn ?_
  intro h
  rcases eq_or_lt_of_le hρ with h0 | h0
  · subst h0; simp at h; norm_num at h
  · have : ‖-cexp (-((ρ : ℂ) * cexp ((α : ℂ) * I)))‖ < 1 := by
      rw [norm_neg, Complex.norm_exp, hre, Real.exp_lt_one_iff]; nlinarith
    rw [h, norm_one] at this; exact lt_irrefl _ this

lemma n77_q9_U_psi (ε : ℝ) :
    cexp (-((2 * (ε / 2) - π / 2 : ℝ) : ℂ) * I) = I * cexp (-((ε : ℂ) * I)) := by
  rw [show -((2 * (ε / 2) - π / 2 : ℝ) : ℂ) * I = -((ε : ℂ) * I) + π / 2 * I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_div_two_mul_I, mul_comm]

lemma n77_q9_lin_re (c ρ γ ε : ℝ) (sg : ℝ) :
    (I * cexp (-((ε : ℂ) * I)) * (-(2 * π * I * c * ((sg * ρ : ℝ) * cexp (((ε - γ : ℝ) : ℂ) *
      I))))).re = 2 * π * c * sg * ρ * Real.cos γ := by
  have e : I * cexp (-((ε : ℂ) * I)) * (-(2 * π * I * c * ((sg * ρ : ℝ) *
      cexp (((ε - γ : ℝ) : ℂ) * I)))) =
      ((2 * π * c * sg * ρ : ℝ) : ℂ) * cexp (((-γ : ℝ) : ℂ) * I) := by
    rw [show cexp (((-γ : ℝ) : ℂ) * I) = cexp (-((ε : ℂ) * I)) * cexp (((ε - γ : ℝ) : ℂ) * I) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]
    push_cast; ring_nf; rw [I_sq]; ring
  rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- `E_L + κρ` is `f` on the straight left ray (`s = −1`, `(q, σ) = (½, 1)`, `a = c`). -/
theorem n77_q9_EL_eq {γ ε ρ c κ : ℝ} (hρ : 0 ≤ ρ) (hcos : 0 < Real.cos (ε - γ)) :
    n77_m9_EL (ε / 2) (γ - ε / 2) ρ c + κ * ρ =
      n77_q9_f (1 / 2) 1 c κ 0 ((-1 : ℝ) * cexp (-((γ : ℂ) * I))) 0 1 0 ε ρ := by
  have hW : n77_q9_Wf ((-1 : ℝ) * cexp (-((γ : ℂ) * I))) 0 1 0 ε ρ =
      ((-1 * ρ : ℝ) : ℂ) * cexp (((ε - γ : ℝ) : ℂ) * I) := by
    unfold n77_q9_Wf
    rw [show cexp (((ε - γ : ℝ) : ℂ) * I) = cexp (-((γ : ℂ) * I)) * cexp ((1 : ℝ) * (ε : ℂ) * I) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
    push_cast; ring
  have hwL : n49_wL ρ (ε / 2 - (γ - ε / 2)) =
      ((-1 * ρ : ℝ) : ℂ) * cexp (((ε - γ : ℝ) : ℂ) * I) := by
    unfold n49_wL; push_cast; ring_nf
  have hL := n77_q9_Li2c_ray hρ hcos
  have hneg : -((ρ : ℂ) * cexp (((ε - γ : ℝ) : ℂ) * I)) = ((-1 * ρ : ℝ) : ℂ) *
      cexp (((ε - γ : ℝ) : ℂ) * I) := by push_cast; ring
  rw [hneg] at hL
  unfold n77_m9_EL n49_psi n77_q9_f
  rw [hW, hwL, n77_q9_U_psi]
  unfold n49_GL n77_q9_K
  simp only [Complex.ofReal_one, one_mul, add_zero]
  rw [hL]
  have hcosγ : Real.cos (ε / 2 + (γ - ε / 2)) = Real.cos γ := by ring_nf
  rw [hcosγ]
  have := n77_q9_lin_re c ρ γ ε (-1)
  have e : I * cexp (-((ε : ℂ) * I)) * (-(((1 / 2 : ℝ) : ℂ) * (((-1 * ρ : ℝ) : ℂ) *
      cexp (((ε - γ : ℝ) : ℂ) * I)) ^ 2) + (V210.Li2 (-cexp (((-1 * ρ : ℝ) : ℂ) *
      cexp (((ε - γ : ℝ) : ℂ) * I))) + (π : ℂ) ^ 2 / 12) - 2 * π * I * c * (((-1 * ρ : ℝ) : ℂ) *
      cexp (((ε - γ : ℝ) : ℂ) * I))) = I * cexp (-((ε : ℂ) * I)) * (-(((-1 * ρ : ℝ) : ℂ) *
      cexp (((ε - γ : ℝ) : ℂ) * I)) ^ 2 / 2 + V210.Li2 (-cexp (((-1 * ρ : ℝ) : ℂ) *
      cexp (((ε - γ : ℝ) : ℂ) * I))) + (π : ℂ) ^ 2 / 12) + I * cexp (-((ε : ℂ) * I)) *
      (-(2 * π * I * c * (((-1 * ρ : ℝ) : ℂ) * cexp (((ε - γ : ℝ) : ℂ) * I)))) := by
    push_cast; ring
  rw [e, Complex.add_re, this]
  ring

/-- `E_R + κρ` is `f` on the straight right ray (`s = 1`, `(q, σ) = (1, −1)`, `a = −c`). -/
theorem n77_q9_ER_eq {γ ε ρ c κ : ℝ} (hρ : 0 ≤ ρ) (hcos : 0 < Real.cos (ε - γ)) :
    n77_m9_ER (ε / 2) (γ - ε / 2) ρ c + κ * ρ =
      n77_q9_f 1 (-1) (-c) κ 0 ((1 : ℝ) * cexp (-((γ : ℂ) * I))) 0 1 0 ε ρ := by
  have hW : n77_q9_Wf ((1 : ℝ) * cexp (-((γ : ℂ) * I))) 0 1 0 ε ρ =
      ((1 * ρ : ℝ) : ℂ) * cexp (((ε - γ : ℝ) : ℂ) * I) := by
    unfold n77_q9_Wf
    rw [show cexp (((ε - γ : ℝ) : ℂ) * I) = cexp (-((γ : ℂ) * I)) * cexp ((1 : ℝ) * (ε : ℂ) * I) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
    push_cast; ring
  have hwR : n49_wR ρ (ε / 2 - (γ - ε / 2)) = ((1 * ρ : ℝ) : ℂ) * cexp (((ε - γ : ℝ) : ℂ) * I) := by
    unfold n49_wR; push_cast; ring_nf
  have hL := n77_q9_Li2c_ray hρ hcos
  have hneg : -((ρ : ℂ) * cexp (((ε - γ : ℝ) : ℂ) * I)) = ((-1 : ℝ) : ℂ) * (((1 * ρ : ℝ) : ℂ) *
      cexp (((ε - γ : ℝ) : ℂ) * I)) := by push_cast; ring
  rw [hneg] at hL
  unfold n77_m9_ER n49_psi n77_q9_f
  rw [hW, hwR, n77_q9_U_psi]
  unfold n49_GR n77_q9_K
  simp only [add_zero]
  rw [hL]
  have hcosγ : Real.cos (ε / 2 + (γ - ε / 2)) = Real.cos γ := by ring_nf
  rw [hcosγ]
  have := n77_q9_lin_re (-c) ρ γ ε 1
  have e : I * cexp (-((ε : ℂ) * I)) * (-(((1 : ℝ) : ℂ) * (((1 * ρ : ℝ) : ℂ) *
      cexp (((ε - γ : ℝ) : ℂ) * I)) ^ 2) + ((-1 : ℝ) : ℂ) * (V210.Li2 (-cexp (((-1 : ℝ) : ℂ) *
      (((1 * ρ : ℝ) : ℂ) * cexp (((ε - γ : ℝ) : ℂ) * I)))) + (π : ℂ) ^ 2 / 12) -
      2 * π * I * ((-c : ℝ) : ℂ) * (((1 * ρ : ℝ) : ℂ) * cexp (((ε - γ : ℝ) : ℂ) * I))) =
      I * cexp (-((ε : ℂ) * I)) * (-(((1 * ρ : ℝ) : ℂ) * cexp (((ε - γ : ℝ) : ℂ) * I)) ^ 2 -
      V210.Li2 (-cexp (-(((1 * ρ : ℝ) : ℂ) * cexp (((ε - γ : ℝ) : ℂ) * I)))) -
      (π : ℂ) ^ 2 / 12) + I * cexp (-((ε : ℂ) * I)) * (-(2 * π * I * ((-c : ℝ) : ℂ) *
      (((1 * ρ : ℝ) : ℂ) * cexp (((ε - γ : ℝ) : ℂ) * I)))) := by
    push_cast; ring_nf
  rw [e, Complex.add_re, this]
  ring

end MockTheta.N77
