module

public import MockTheta.N46G0
import Mathlib.Tactic

/-!
# v263 Lemma P357, v256 Lemma P346 (1) and v265 Lemma P360

The bounds of `G₀` (`N46G0.lean`) on the lines `ℓ_θ = e^{−iθ}ℝ`:

* v263 Lemma P357 (1), (2) (`n46_lemmaP357_one`, `n46_lemmaP357_two`), and the whole lemma
  with part (3) of `N45Kernel.lean` (`n46_lemmaP357`);
* v256 Lemma P346 (1) (`n46_lemmaP346_one`: `ψ(w) ≤ −β|w|` on `ℓ = e^{−iπ/4}ℝ`), and the whole
  lemma with part (2) of `N45Kernel.lean` (`n46_lemmaP346`);
* v265 Lemma P360 (`n46_lemmaP360`), the bounds of `Φ_ε(w) = Re(i·e^{−iε}(G₀(w) − G₀(0)))`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N46

lemma n46_Phi_zero_eq (w : ℂ) : n46_Phi 0 w = -(n46_G0 w).im := by
  rw [n46_Phi, n46_G0_zero]; simp [← Complex.ofReal_pow]

lemma n46_sqrt_two_bounds : (1.4142 : ℝ) < √2 ∧ √2 < 1.4143 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma n46_cos_ge {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) : √2 / 2 ≤ Real.cos θ := by
  rw [← Real.cos_pi_div_four]
  exact Real.cos_le_cos_of_nonneg_of_le_pi hθ0.le (by linarith [Real.pi_pos]) hθ

lemma n46_sin_le {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) : Real.sin θ ≤ √2 / 2 := by
  rw [← Real.sin_pi_div_four]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [Real.pi_pos]) hθ

/-- `r_θ·cos θ ≥ π/4` for `0 < θ ≤ π/4`. -/
lemma n46_rθ_cos {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) :
    π / 4 ≤ (π / 2 - θ) / Real.sin θ * Real.cos θ := by
  have hs := n46_sin_pos hθ0 hθ
  have hsc := n46_sin_le_cos hθ0 hθ
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  nlinarith [Real.sin_le_one θ]

lemma n46_im_G0_right {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * Real.sin (2 * θ) - π ^ 2 / 6 ≤ (n46_G0 (r * cexp (-(θ * I)))).im := by
  set w : ℂ := r * cexp (-(θ * I))
  have hre : 0 < w.re := by rw [n46_ray_re]; exact mul_pos hr (n46_cos_pos hθ0 hθ)
  have hn : ‖-cexp (-w)‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp, Complex.neg_re]; exact Real.exp_le_one_iff.2 (by linarith)
  rw [n46_G0]
  simp only [not_le.2 hre, ↓reduceIte, Complex.sub_im, Complex.neg_im, Complex.ofReal_im]
  rw [n46_sq_ray_im, Real.sin_two_mul]
  have := (Complex.im_le_norm _).trans (n46_norm_Li2_le hn)
  linarith

lemma n46_im_G0_left {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ρ ^ 2 * Real.sin (2 * θ) / 2 - π ^ 2 / 6 ≤ (n46_G0 (-(ρ * cexp (-(θ * I))))).im := by
  set w : ℂ := -(ρ * cexp (-(θ * I)))
  have hre : w.re ≤ 0 := by
    simp only [w, Complex.neg_re, n46_ray_re]; have := n46_cos_pos hθ0 hθ; nlinarith
  have hn : ‖-cexp w‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hre
  rw [n46_G0]
  simp only [hre, ↓reduceIte, Complex.add_im, Complex.neg_im, Complex.div_ofNat_im]
  rw [show w ^ 2 = ((ρ : ℂ) * cexp (-(θ * I))) ^ 2 by simp only [w]; ring, n46_sq_ray_im,
    Real.sin_two_mul]
  have h2 := (Complex.abs_im_le_norm (V210.Li2 (-cexp w))).trans (n46_norm_Li2_le hn)
  have h3 := neg_abs_le (V210.Li2 (-cexp w)).im
  linarith

/-- **v263 Lemma P357 (1)**, the right half. For `0 < θ ≤ 45°`, `r ≥ 0`, `w = r·e^{−iθ}`,
`r_θ = (π/2 − θ)/sin θ`, `γ = log 2/(2π)`: `Im G₀(w) ≥ ½r²·sin 2θ + log 2·sin θ·min(r, r_θ)`
for `r ≤ π/sin θ`; `Im G₀(w) ≥ r²·sin 2θ − π²/6 ≥ 4r` for `r ≥ π/sin θ`; and
`ψ₀(w) ≤ −γ·sin θ·|w|`.

[formalises: v263 Lemma P357 (1)]

Scope: `|w| = r`; `ψ₀ = n46_psi0 = −Im G₀/(2π)`, `G₀ = n46_G0`. -/
theorem n46_lemmaP357_one {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) {r : ℝ} (hr : 0 ≤ r) :
    (r * Real.sin θ ≤ π → r ^ 2 * Real.sin (2 * θ) / 2 + Real.log 2 * Real.sin θ *
      min r ((π / 2 - θ) / Real.sin θ) ≤ (n46_G0 (r * cexp (-(θ * I)))).im) ∧
    (π ≤ r * Real.sin θ → r ^ 2 * Real.sin (2 * θ) - π ^ 2 / 6 ≤
      (n46_G0 (r * cexp (-(θ * I)))).im ∧ 4 * r ≤ r ^ 2 * Real.sin (2 * θ) - π ^ 2 / 6) ∧
    n46_psi0 (r * cexp (-(θ * I))) ≤ -(Real.log 2 / (2 * π) * Real.sin θ * r) := by
  have hb := n46_right_bound (ε := 0) hθ0 hθ (by linarith) (by linarith) hr
  rw [n46_Phi_zero_eq, add_zero, ← two_mul] at hb
  have hs := n46_sin_pos hθ0 hθ
  have hc := n46_cos_pos hθ0 hθ
  have hl2 := Real.log_two_lt_d9
  have hl0 := Real.log_pos one_lt_two
  refine ⟨fun _ ↦ by linarith, fun hπ ↦ ⟨?_, ?_⟩, ?_⟩
  · have hr0 : 0 < r := by
      by_contra h; push Not at h
      have : r = 0 := le_antisymm h hr
      rw [this, zero_mul] at hπ; linarith [Real.pi_pos]
    exact n46_im_G0_right hθ0 hθ hr0
  · -- `r ≥ π√2`, `cos θ ≥ √2/2`
    obtain ⟨h21, h22⟩ := n46_sqrt_two_bounds
    have hcge := n46_cos_ge hθ0 hθ
    have hsle := n46_sin_le hθ0 hθ
    have hrs : π ≤ r * (√2 / 2) := hπ.trans (mul_le_mul_of_nonneg_left hsle hr)
    have hrc : π ≤ r * Real.cos θ := hπ.trans (mul_le_mul_of_nonneg_left
      (n46_sin_le_cos hθ0 hθ) hr)
    rw [Real.sin_two_mul]
    have h1 : 2 * π * (r * Real.cos θ) ≤ r ^ 2 * (2 * Real.sin θ * Real.cos θ) := by
      have := mul_le_mul_of_nonneg_right hπ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
        (mul_nonneg hr hc.le))
      nlinarith
    have h2 : r * (√2 / 2) ≤ r * Real.cos θ := mul_le_mul_of_nonneg_left hcge hr
    have hp1 := Real.pi_gt_d4
    have hp2 := Real.pi_lt_d4
    nlinarith
  · rw [n46_psi0, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have hmain : Real.log 2 * Real.sin θ * r ≤ (n46_G0 (r * cexp (-(θ * I)))).im := by
      rcases le_or_gt r ((π / 2 - θ) / Real.sin θ) with h | h
      · rw [min_eq_left h] at hb
        have : 0 ≤ r ^ 2 * Real.sin (2 * θ) / 2 := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * θ) (by linarith)
            (by linarith [Real.pi_pos])
          positivity
        linarith
      · rw [min_eq_right h.le] at hb
        have hrc : π / 4 ≤ r * Real.cos θ :=
          (n46_rθ_cos hθ0 hθ).trans (mul_le_mul_of_nonneg_right h.le hc.le)
        have hp := Real.pi_gt_three
        have : Real.log 2 * Real.sin θ * r ≤ r ^ 2 * Real.sin (2 * θ) / 2 := by
          rw [Real.sin_two_mul]
          have : Real.log 2 ≤ r * Real.cos θ := by linarith
          have := mul_le_mul_of_nonneg_left this (mul_nonneg hs.le hr)
          nlinarith
        have : 0 ≤ Real.log 2 * Real.sin θ * ((π / 2 - θ) / Real.sin θ) := by
          have : 0 < (π / 2 - θ) / Real.sin θ := div_pos (by linarith) hs
          positivity
        linarith
    have : Real.log 2 / (2 * π) * Real.sin θ * r * (2 * π) = Real.log 2 * Real.sin θ * r := by
      field_simp
    linarith

/-- **v263 Lemma P357 (2)**, the left half. For `0 < θ ≤ 45°`, `ρ ≥ 0`, `w = −ρ·e^{−iθ}`:
`Im G₀(w) ≥ ½ρ²·sin 2θ − log 2·sin θ·ρ` for `ρ ≤ π/sin θ`, `Im G₀(w) ≥ ½ρ²·sin 2θ − π²/6` for
all `ρ`; and for every real `a` with `η := a·cos θ − γ·sin θ > 0`:
`a·Re w + ψ₀(w) ≤ −η·|w|`.

[formalises: v263 Lemma P357 (2)]

Scope: `|w| = ρ`; `ψ₀ = n46_psi0`, `G₀ = n46_G0`. -/
theorem n46_lemmaP357_two {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (ρ * Real.sin θ ≤ π → ρ ^ 2 * Real.sin (2 * θ) / 2 - Real.log 2 * Real.sin θ * ρ ≤
      (n46_G0 (-(ρ * cexp (-(θ * I))))).im) ∧
    ρ ^ 2 * Real.sin (2 * θ) / 2 - π ^ 2 / 6 ≤ (n46_G0 (-(ρ * cexp (-(θ * I))))).im ∧
    ∀ a : ℝ, 0 < a * Real.cos θ - Real.log 2 / (2 * π) * Real.sin θ →
      a * (-(ρ * cexp (-(θ * I)))).re + n46_psi0 (-(ρ * cexp (-(θ * I)))) ≤
        -((a * Real.cos θ - Real.log 2 / (2 * π) * Real.sin θ) * ρ) := by
  have hs := n46_sin_pos hθ0 hθ
  have hc := n46_cos_pos hθ0 hθ
  have hstrip : ρ * Real.sin θ ≤ π → ρ ^ 2 * Real.sin (2 * θ) / 2 -
      Real.log 2 * Real.sin θ * ρ ≤ (n46_G0 (-(ρ * cexp (-(θ * I))))).im := by
    intro hπ
    have hb := n46_left_bound (ε := 0) hθ0 hθ (by linarith) (by linarith) hρ hπ
    rw [n46_Phi_zero_eq, add_zero, ← two_mul] at hb
    linarith
  have hall := n46_im_G0_left hθ0 hθ hρ
  refine ⟨hstrip, hall, fun a ha ↦ ?_⟩
  rw [Complex.neg_re, n46_ray_re, n46_psi0]
  have hpi := Real.pi_pos
  have hsin2 : 0 ≤ Real.sin (2 * θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  -- `−Im G₀ ≤ 2π·γ·sin θ·ρ` in both cases
  have key : -(n46_G0 (-(ρ * cexp (-(θ * I))))).im ≤ Real.log 2 * Real.sin θ * ρ := by
    rcases le_or_gt (ρ * Real.sin θ) π with h | h
    · have := hstrip h
      have : 0 ≤ ρ ^ 2 * Real.sin (2 * θ) / 2 := by positivity
      linarith
    · have hρc : π ≤ ρ * Real.cos θ :=
        h.le.trans (mul_le_mul_of_nonneg_left (n46_sin_le_cos hθ0 hθ) hρ)
      have h1 : π ^ 2 ≤ ρ ^ 2 * Real.sin (2 * θ) / 2 := by
        rw [Real.sin_two_mul]
        have := mul_le_mul h.le hρc hpi.le (by positivity)
        nlinarith
      have : 0 ≤ Real.log 2 * Real.sin θ * ρ := by
        have := Real.log_pos one_lt_two; positivity
      nlinarith
  rw [neg_div]
  have h2 : -(n46_G0 (-(ρ * cexp (-(θ * I))))).im / (2 * π) ≤
      Real.log 2 / (2 * π) * Real.sin θ * ρ := by
    rw [div_le_iff₀ (by positivity)]
    have : Real.log 2 / (2 * π) * Real.sin θ * ρ * (2 * π) = Real.log 2 * Real.sin θ * ρ := by
      field_simp
    linarith
  rw [← neg_div]
  nlinarith

/-- **v263 Lemma P357**, all three parts: (1) and (2) as in `n46_lemmaP357_one`,
`n46_lemmaP357_two`; (3) `|1/(1 + e^s)| ≤ 1.075·e^{−max(Re s, 0)}` for `s ∈ ℓ_θ`.

[formalises: v263 Lemma P357]

Scope: as in the three parts; (3) is `N45.n45_lemmaP357_three`. -/
theorem n46_lemmaP357 {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) :
    (∀ r : ℝ, 0 ≤ r →
      (r * Real.sin θ ≤ π → r ^ 2 * Real.sin (2 * θ) / 2 + Real.log 2 * Real.sin θ *
        min r ((π / 2 - θ) / Real.sin θ) ≤ (n46_G0 (r * cexp (-(θ * I)))).im) ∧
      (π ≤ r * Real.sin θ → r ^ 2 * Real.sin (2 * θ) - π ^ 2 / 6 ≤
        (n46_G0 (r * cexp (-(θ * I)))).im ∧ 4 * r ≤ r ^ 2 * Real.sin (2 * θ) - π ^ 2 / 6) ∧
      n46_psi0 (r * cexp (-(θ * I))) ≤ -(Real.log 2 / (2 * π) * Real.sin θ * r)) ∧
    (∀ ρ : ℝ, 0 ≤ ρ →
      (ρ * Real.sin θ ≤ π → ρ ^ 2 * Real.sin (2 * θ) / 2 - Real.log 2 * Real.sin θ * ρ ≤
        (n46_G0 (-(ρ * cexp (-(θ * I))))).im) ∧
      ρ ^ 2 * Real.sin (2 * θ) / 2 - π ^ 2 / 6 ≤ (n46_G0 (-(ρ * cexp (-(θ * I))))).im ∧
      ∀ a : ℝ, 0 < a * Real.cos θ - Real.log 2 / (2 * π) * Real.sin θ →
        a * (-(ρ * cexp (-(θ * I)))).re + n46_psi0 (-(ρ * cexp (-(θ * I)))) ≤
          -((a * Real.cos θ - Real.log 2 / (2 * π) * Real.sin θ) * ρ)) ∧
    (∀ r : ℝ, ‖1 / (1 + cexp (r * cexp (-(θ * I))))‖ ≤
      1.075 * Real.exp (-max ((r : ℂ) * cexp (-(θ * I))).re 0)) :=
  ⟨fun _ hr ↦ n46_lemmaP357_one hθ0 hθ hr, fun _ hρ ↦ n46_lemmaP357_two hθ0 hθ hρ,
    N45.n45_lemmaP357_three hθ0 hθ⟩

/-! ### v256 Lemma P346 (1) -/

/-- **v256 Lemma P346 (1).** On `ℓ = e^{−iπ/4}ℝ`, with `ψ(w) = −Im G₀(w)/(2π) + min(Re w, 0)` and
`β = log 2/(2π√2)`: `ψ(w) ≤ −β·|w|`.

[formalises: v256 Lemma P346 (1)]

Scope: `w = r·e^{−iπ/4}`, `r ∈ ℝ`, `|w| = |r|`; `−Im G₀/(2π) = n46_psi0`. -/
theorem n46_lemmaP346_one (r : ℝ) :
    n46_psi0 (r * cexp (-(π / 4 * I))) + min ((r : ℂ) * cexp (-(π / 4 * I))).re 0 ≤
      -(Real.log 2 / (2 * π * √2) * |r|) := by
  have hθ0 : (0 : ℝ) < π / 4 := by positivity
  have hθ : π / 4 ≤ π / 4 := le_rfl
  have he : -((π : ℂ) / 4 * I) = -(((π / 4 : ℝ) : ℂ) * I) := by push_cast; ring
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq : 0 < √2 := by positivity
  have hpi := Real.pi_pos
  have hl0 := Real.log_pos one_lt_two
  have h12 : √2 / 2 = 1 / √2 := by
    rw [eq_div_iff hsq.ne', div_mul_eq_mul_div, hs2]; norm_num
  have hβ : Real.log 2 / (2 * π) * (√2 / 2) = Real.log 2 / (2 * π * √2) := by
    rw [h12]; field_simp
  rw [he]
  rcases le_or_gt 0 r with hr | hr
  · have h := (n46_lemmaP357_one hθ0 hθ hr).2.2
    rw [Real.sin_pi_div_four] at h
    rw [n46_ray_re, Real.cos_pi_div_four, min_eq_right (by positivity), abs_of_nonneg hr,
      ← hβ]
    linarith
  · set ρ := -r
    have hρ : 0 ≤ ρ := by simp only [ρ]; linarith
    have hrw : ((r : ℝ) : ℂ) * cexp (-(((π / 4 : ℝ) : ℂ) * I)) =
        -((ρ : ℂ) * cexp (-(((π / 4 : ℝ) : ℂ) * I))) := by simp only [ρ]; push_cast; ring
    have hγ := MockTheta.N45.n45_gamma_lt_half
    rw [MockTheta.N45.n45_gamma] at hγ
    have hη : 0 < 1 * Real.cos (π / 4) - Real.log 2 / (2 * π) * Real.sin (π / 4) := by
      rw [Real.cos_pi_div_four, Real.sin_pi_div_four]; nlinarith
    have h := (n46_lemmaP357_two hθ0 hθ hρ).2.2 1 hη
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four, one_mul] at h
    rw [hrw, abs_of_neg hr, min_eq_left (by
      rw [Complex.neg_re, n46_ray_re, Real.cos_pi_div_four]; exact neg_nonpos.2 (by positivity)),
      ← hβ]
    have : Real.log 2 / (2 * π) * (√2 / 2) * ρ ≤
        (√2 / 2 - Real.log 2 / (2 * π) * (√2 / 2)) * ρ := by
      apply mul_le_mul_of_nonneg_right _ hρ; nlinarith
    simp only [ρ] at h this ⊢
    linarith

/-- **v256 Lemma P346**, both parts: (1) `ψ(w) ≤ −β|w|` on `ℓ = e^{−iπ/4}ℝ` and (2)
`|σ(s)| ≤ 1.075·e^{min(Re s, 0)}` for `s ∈ ℓ`.

[formalises: v256 Lemma P346]

Scope: as in `n46_lemmaP346_one` and `N45.n45_lemmaP346_two` (`σ = n45_sigma`). -/
theorem n46_lemmaP346 :
    (∀ r : ℝ, n46_psi0 (r * cexp (-(π / 4 * I))) + min ((r : ℂ) * cexp (-(π / 4 * I))).re 0 ≤
      -(Real.log 2 / (2 * π * √2) * |r|)) ∧
    (∀ r : ℝ, ‖N45.n45_sigma (r * cexp (-(π / 4 * I)))‖ ≤
      1.075 * Real.exp (min ((r : ℂ) * cexp (-(π / 4 * I))).re 0)) :=
  ⟨n46_lemmaP346_one, N45.n45_lemmaP346_two⟩

/-! ### v265 Lemma P360 -/

lemma n46_sin_phi_ge {θ ε : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) (hε0 : 0 ≤ ε)
    (hs : θ + ε ≤ 17 * π / 36) : min (Real.sin (2 * θ)) (√2 / 2) ≤ Real.sin (θ + (θ + ε)) := by
  have hpi := Real.pi_pos
  rcases le_or_gt (θ + (θ + ε)) (π / 2) with h | h
  · exact (min_le_left _ _).trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h (by linarith))
  · refine (min_le_right _ _).trans ?_
    rw [← Real.sin_pi_sub, ← Real.sin_pi_div_four]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

lemma n46_re_rot (ε θ r : ℝ) :
    (cexp (-(ε * I)) * (r * cexp (-(θ * I)))).re = r * Real.cos (θ + ε) := by
  rw [show cexp (-(ε * I)) * (r * cexp (-(θ * I))) = (r : ℂ) * cexp (-(((θ + ε : ℝ) : ℂ) * I)) by
    push_cast; rw [show -((θ + ε : ℂ) * I) = -(ε * I) + -(θ * I) by ring, Complex.exp_add]; ring,
    n46_ray_re]

/-! Real arithmetic for the consequences in Lemma P360. -/

lemma n46_arith_R1 {r R sφ A B Φ : ℝ} (hr : 0 ≤ r) (hsφ : 0 ≤ sφ) (hA0 : 0 ≤ A) (hAB : A < B)
    (hRφ : B ≤ R * sφ) (h4 : r / 4 ≤ min r R) (hb : Φ ≤ -B * min r R - r ^ 2 * sφ / 2) :
    A * r + Φ ≤ -((B - A) * r / 4) := by
  rcases le_or_gt r R with h | h
  · rw [min_eq_left h] at hb
    have : 0 ≤ r ^ 2 * sφ / 2 := by positivity
    nlinarith
  · rw [min_eq_right h.le] at hb h4
    have k1 := mul_le_mul_of_nonneg_right (show A ≤ R * sφ by linarith)
      (by linarith : (0 : ℝ) ≤ r - R)
    have k2 := mul_nonneg hsφ (sq_nonneg (r - R))
    have k3 := mul_nonneg hsφ (sq_nonneg R)
    have k4 := mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ B - A)
    nlinarith

lemma n46_arith_R2 {r sφ A B Φ : ℝ} (hr : 0 ≤ r) (h1 : π ≤ r * sφ) (h2 : 4.44 ≤ r)
    (hB : B ≤ 0.6932) (hA0 : 0 ≤ A) (hAB : A < B) (hq : Φ ≤ -(r ^ 2 * sφ) + π ^ 2 / 4) :
    A * r + Φ ≤ -((B - A) * r / 4) := by
  have hp2 := Real.pi_lt_d4
  have hp1 := Real.pi_gt_d4
  have e1 : π * r ≤ r ^ 2 * sφ := by nlinarith
  have e2 : π ^ 2 / 4 ≤ 0.56 * r := by nlinarith
  have e3 : A * r ≤ 0.6932 * r := by nlinarith
  nlinarith

lemma n46_arith_R3 {r R sφ A B Φ : ℝ} (hr : 0 ≤ r) (hsφ : 0 ≤ sφ) (hB0 : 0 ≤ B)
    (hAr : A * r ≤ 0) (h4 : r / 4 ≤ min r R) (hb : Φ ≤ -B * min r R - r ^ 2 * sφ / 2) :
    A * r + Φ ≤ -(B * r / 4) := by
  have : 0 ≤ r ^ 2 * sφ / 2 := by positivity
  have := mul_le_mul_of_nonneg_left h4 hB0
  nlinarith

lemma n46_arith_R4 {r sφ A B Φ : ℝ} (hr : 0 ≤ r) (h1 : π ≤ r * sφ) (h2 : 4.44 ≤ r)
    (hB : B ≤ 0.6932) (hAr : A * r ≤ 0) (hq : Φ ≤ -(r ^ 2 * sφ) + π ^ 2 / 4) :
    A * r + Φ ≤ -(B * r / 4) := by
  have hp2 := Real.pi_lt_d4
  have hp1 := Real.pi_gt_d4
  have e1 : π * r ≤ r ^ 2 * sφ := by nlinarith
  have e2 : π ^ 2 / 4 ≤ 0.56 * r := by nlinarith
  have e3 : B * r ≤ 0.6932 * r := by nlinarith
  nlinarith

lemma n46_arith_L1 {ρ sφ A B Φ : ℝ} (hρ : 0 ≤ ρ) (hsφ : 0 ≤ sφ)
    (hb : Φ ≤ B * ρ - ρ ^ 2 * sφ / 2) : -(A * ρ) + Φ ≤ -(min (A - B) 1 * ρ) := by
  have : 0 ≤ ρ ^ 2 * sφ / 2 := by positivity
  have := mul_le_mul_of_nonneg_right (min_le_left (A - B) 1) hρ
  nlinarith

lemma n46_arith_L2 {ρ sφ A B Φ : ℝ} (hρ : 0 ≤ ρ) (h1 : π ≤ ρ * sφ) (h2 : 4.44 ≤ ρ)
    (hB0 : 0 ≤ B) (hBA : B < A) (hq : Φ ≤ -(ρ ^ 2 * sφ / 2) + π ^ 2 / 4) :
    -(A * ρ) + Φ ≤ -(min (A - B) 1 * ρ) := by
  have hp2 := Real.pi_lt_d4
  have hp1 := Real.pi_gt_d4
  have e1 : π * ρ ≤ ρ ^ 2 * sφ := by nlinarith
  have e2 : π ^ 2 / 4 ≤ (π / 2 - 1) * ρ := by nlinarith
  have e3 := mul_le_mul_of_nonneg_right (min_le_right (A - B) 1) hρ
  have e4 : 0 ≤ A * ρ := mul_nonneg (by linarith) hρ
  nlinarith

/-- **v265 Lemma P360.** Let `0 ≤ ε ≤ 60°`, `0 < θ ≤ 45°`, `θ_s = θ + ε ≤ 85°`, `φ = θ + θ_s`,
`r_θ = (π/2 − θ)/sin θ`, `B = log 2·sin θ_s`, `Φ(w) = Re(i·e^{−iε}(G₀(w) − G₀(0)))`, and for real
`c`, `A_c = 2πc·cos θ_s`. (1) For `w = r·e^{−iθ}`, `r ≥ 0`: in the strip (`r ≤ π/sin θ`)
`Φ(w) ≤ −B·min(r, r_θ) − ½r²·sin φ`; outside `Φ(w) ≤ −r²·sin φ + π²/4`; and
`2πc·Re(e^{−iε}w) + Φ(w) ≤ −(B − A_c)·r/4` if `0 ≤ A_c < B`, `≤ −B·r/4` if `c ≤ 0`.
(2) For `w = −ρ·e^{−iθ}`, `ρ ≥ 0`: in the strip `Φ(w) ≤ B·ρ − ½ρ²·sin φ`; outside
`Φ(w) ≤ −½ρ²·sin φ + π²/4`; and `2πc·Re(e^{−iε}w) + Φ(w) ≤ −min(A_c − B, 1)·ρ` if `A_c > B`.

[formalises: v265 Lemma P360]

Scope: `Φ = n46_Phi ε`, `G₀ = n46_G0`; the angles in radians (`85° = 17π/36`); the strip bounds
are proved for all `r ≥ 0` resp. `ρ·sin θ ≤ π`, the outside bounds for all `r, ρ ≥ 0`. -/
theorem n46_lemmaP360 {θ ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ π / 3) (hθ0 : 0 < θ) (hθ : θ ≤ π / 4)
    (hs : θ + ε ≤ 17 * π / 36) (c : ℝ) :
    (∀ r : ℝ, 0 ≤ r →
      (r * Real.sin θ ≤ π → n46_Phi ε (r * cexp (-(θ * I))) ≤ -(Real.log 2 * Real.sin (θ + ε)) *
        min r ((π / 2 - θ) / Real.sin θ) - r ^ 2 * Real.sin (θ + (θ + ε)) / 2) ∧
      (π ≤ r * Real.sin θ → n46_Phi ε (r * cexp (-(θ * I))) ≤
        -(r ^ 2 * Real.sin (θ + (θ + ε))) + π ^ 2 / 4) ∧
      (0 ≤ 2 * π * c * Real.cos (θ + ε) →
        2 * π * c * Real.cos (θ + ε) < Real.log 2 * Real.sin (θ + ε) →
        2 * π * c * (cexp (-(ε * I)) * (r * cexp (-(θ * I)))).re +
          n46_Phi ε (r * cexp (-(θ * I))) ≤
          -((Real.log 2 * Real.sin (θ + ε) - 2 * π * c * Real.cos (θ + ε)) * r / 4)) ∧
      (c ≤ 0 → 2 * π * c * (cexp (-(ε * I)) * (r * cexp (-(θ * I)))).re +
          n46_Phi ε (r * cexp (-(θ * I))) ≤ -(Real.log 2 * Real.sin (θ + ε) * r / 4))) ∧
    (∀ ρ : ℝ, 0 ≤ ρ →
      (ρ * Real.sin θ ≤ π → n46_Phi ε (-(ρ * cexp (-(θ * I)))) ≤
        Real.log 2 * Real.sin (θ + ε) * ρ - ρ ^ 2 * Real.sin (θ + (θ + ε)) / 2) ∧
      (π ≤ ρ * Real.sin θ → n46_Phi ε (-(ρ * cexp (-(θ * I)))) ≤
        -(ρ ^ 2 * Real.sin (θ + (θ + ε)) / 2) + π ^ 2 / 4) ∧
      (Real.log 2 * Real.sin (θ + ε) < 2 * π * c * Real.cos (θ + ε) →
        2 * π * c * (cexp (-(ε * I)) * (-(ρ * cexp (-(θ * I))))).re +
          n46_Phi ε (-(ρ * cexp (-(θ * I)))) ≤
          -(min (2 * π * c * Real.cos (θ + ε) - Real.log 2 * Real.sin (θ + ε)) 1 * ρ))) := by
  have hpi := Real.pi_pos
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have hs0 : 0 ≤ θ + ε := by linarith
  have hs1 : θ + ε ≤ π / 2 := by linarith
  have hS := Real.sin_nonneg_of_nonneg_of_le_pi hs0 (by linarith)
  have hS1 := Real.sin_le_one (θ + ε)
  have hC := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hs1⟩
  have hsn := n46_sin_pos hθ0 hθ
  have hcs := n46_cos_pos hθ0 hθ
  have hsle := n46_sin_le hθ0 hθ
  have hcge := n46_cos_ge hθ0 hθ
  obtain ⟨h21, h22⟩ := n46_sqrt_two_bounds
  have hl2 := Real.log_two_lt_d9
  have hl0 := Real.log_pos one_lt_two
  have hφ := n46_sin_phi_ge hθ0 hθ hε0 hs
  have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  set B := Real.log 2 * Real.sin (θ + ε)
  set A := 2 * π * c * Real.cos (θ + ε)
  set sφ := Real.sin (θ + (θ + ε))
  set R := (π / 2 - θ) / Real.sin θ
  have hRs : R * Real.sin θ = π / 2 - θ := by simp only [R]; field_simp
  have hR0 : 0 < R := div_pos (by linarith) hsn
  have hB0 : 0 ≤ B := by positivity
  have hBl : B ≤ Real.log 2 := by simp only [B]; nlinarith
  have hsφ0 : 0 ≤ sφ := by
    refine le_trans (le_min ?_ (by positivity)) hφ
    rw [hsin2]; positivity
  -- outside the strip: `r·sin φ ≥ π` and `r ≥ 4.44`
  have hout : ∀ r : ℝ, 0 ≤ r → π ≤ r * Real.sin θ → π ≤ r * sφ ∧ 4.44 ≤ r := by
    intro r hr hπ
    have h1 : π ≤ r * (√2 / 2) := hπ.trans (mul_le_mul_of_nonneg_left hsle hr)
    refine ⟨?_, by nlinarith⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hφ hr)
    rcases min_choice (Real.sin (2 * θ)) (√2 / 2) with h | h <;> rw [h]
    · rw [hsin2]
      have := mul_le_mul_of_nonneg_left hcge (by linarith : (0 : ℝ) ≤ 2 * π)
      nlinarith
    · exact h1
  -- `r_θ·sin φ > log 2`
  have hRφ : Real.log 2 < R * sφ := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hφ hR0.le)
    rcases min_choice (Real.sin (2 * θ)) (√2 / 2) with h | h <;> rw [h]
    · rw [hsin2, show R * (2 * Real.sin θ * Real.cos θ) = 2 * (R * Real.sin θ) * Real.cos θ by
        ring, hRs]
      have : π / 4 ≤ π / 2 - θ := by linarith
      nlinarith
    · have : R * Real.sin θ ≤ R * (√2 / 2) := mul_le_mul_of_nonneg_left hsle hR0.le
      linarith
  have hBl' : B ≤ 0.6932 := by linarith
  refine ⟨fun r hr ↦ ?_, fun ρ hρ ↦ ?_⟩
  · have hb := n46_right_bound hθ0 hθ hs0 hs1 hr
    have hq := n46_right_quad hθ0 hθ ε hr
    rw [n46_re_rot, show 2 * π * c * (r * Real.cos (θ + ε)) = A * r by simp only [A]; ring]
    have hmin : ∀ (_ : r * Real.sin θ ≤ π), r / 4 ≤ min r R := by
      intro hπ
      refine le_min (by linarith) ?_
      have : r * Real.sin θ / 4 ≤ R * Real.sin θ := by rw [hRs]; linarith
      exact le_of_mul_le_mul_right (by linarith) hsn
    refine ⟨fun _ ↦ hb, fun _ ↦ hq, fun hA0 hAB ↦ ?_, fun hc ↦ ?_⟩
    · rcases le_or_gt (r * Real.sin θ) π with hπ | hπ
      · exact n46_arith_R1 hr hsφ0 hA0 hAB (hBl.trans hRφ.le) (hmin hπ) hb
      · obtain ⟨h1, h2⟩ := hout r hr hπ.le
        exact n46_arith_R2 hr h1 h2 hBl' hA0 hAB hq
    · have hAr : A * r ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc) hC) hr
      rcases le_or_gt (r * Real.sin θ) π with hπ | hπ
      · exact n46_arith_R3 hr hsφ0 hB0 hAr (hmin hπ) hb
      · obtain ⟨h1, h2⟩ := hout r hr hπ.le
        exact n46_arith_R4 hr h1 h2 hBl' hAr hq
  · have hq := n46_left_quad hθ0 hθ ε hρ
    rw [mul_neg, Complex.neg_re, n46_re_rot,
      show 2 * π * c * (-(ρ * Real.cos (θ + ε))) = -(A * ρ) by simp only [A]; ring]
    refine ⟨fun hπ ↦ n46_left_bound hθ0 hθ hs0 hs1 hρ hπ, fun _ ↦ hq, fun hBA ↦ ?_⟩
    rcases le_or_gt (ρ * Real.sin θ) π with hπ | hπ
    · exact n46_arith_L1 hρ hsφ0 (n46_left_bound hθ0 hθ hs0 hs1 hρ hπ)
    · obtain ⟨h1, h2⟩ := hout ρ hρ hπ.le
      exact n46_arith_L2 hρ h1 h2 hB0 hBA hq

end MockTheta.N46
