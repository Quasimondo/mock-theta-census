module

public import MockTheta.N77S10T320
import Mathlib.Tactic

/-!
# Helpers for v281 Corollary 149: log-limits, the ray `x = (h/2π)e^{iε}`, conjugation

* `n77_s17_loglim`: `c·h·e^{M/h} ≤ f(h) ≤ (C/h)·e^{M/h}` near `0⁺` gives `h·log f(h) → M`;
* `n77_s17_two`: a sum of two terms of sizes `≍ e^{a/h}` and `≍ e^{b/h}` (up to `1/h`), `a ≠ b`,
  has `h·log|F| → max(a, b)`;
* the ray `n77_s17_xe ε h = (h/2π)·e^{iε}` (`|t| = h`, `t = h(sin ε − i cos ε)`);
* `G(ε)`, `G′(ε)` commute with complex conjugation of `p` for real `ε`, and
  `p(−x̄) = conj p(x)`.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic MockTheta.N74 MockTheta.V118C MockTheta.V189

/-! ### Log-limits -/

lemma n77_s17_loglim {f : ℝ → ℝ} {M c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      c * h * Real.exp (M / h) ≤ f h ∧ f h ≤ C / h * Real.exp (M / h)) :
    Tendsto (fun h ↦ h * Real.log (f h)) (𝓝[>] 0) (𝓝 M) := by
  have hpos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have hl : Tendsto (fun h : ℝ ↦ Real.log h * h) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_log_mul_rpow_nhdsGT_zero one_pos
  have h0 : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlo : Tendsto (fun h ↦ h * Real.log c + Real.log h * h + M) (𝓝[>] 0) (𝓝 M) := by
    simpa using ((h0.mul_const (Real.log c)).add hl).add_const M
  have hhi : Tendsto (fun h ↦ h * Real.log C - Real.log h * h + M) (𝓝[>] 0) (𝓝 M) := by
    simpa using ((h0.mul_const (Real.log C)).sub hl).add_const M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hev, hpos] with h hb hh
    have h1 := hb.1
    have hp : 0 < c * h * Real.exp (M / h) := by positivity
    have := Real.log_le_log hp h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_exp] at this
    have h2 := mul_le_mul_of_nonneg_left this hh.le
    have e : h * (Real.log c + Real.log h + M / h) = h * Real.log c + Real.log h * h + M := by
      field_simp
    linarith
  · filter_upwards [hev, hpos] with h hb hh
    obtain ⟨h1, h3⟩ := hb
    have hp : 0 < f h := lt_of_lt_of_le (by positivity) h1
    have := Real.log_le_log hp h3
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity)
      (by positivity), Real.log_exp] at this
    have h2 := mul_le_mul_of_nonneg_left this hh.le
    have e : h * (Real.log C - Real.log h + M / h) = h * Real.log C - Real.log h * h + M := by
      field_simp
    linarith

/-- `(K/h)·e^{(e−d)/h} ≤ (c/2)·e^{e/h}` for `0 < h ≤ c d²/(4K)`. -/
lemma n77_s17_small_exp {d K c h : ℝ} (hd : 0 < d) (hK : 0 < K) (_hc : 0 < c) (hh : 0 < h)
    (hh1 : h ≤ c * d ^ 2 / (4 * K)) (e : ℝ) :
    K / h * Real.exp ((e - d) / h) ≤ c / 2 * Real.exp (e / h) := by
  have e1 : Real.exp ((e - d) / h) = Real.exp (e / h) * (Real.exp (d / h))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have h2 := n77_s9_exp_neg_le hd hh
  rw [e1]
  have hE := Real.exp_pos (e / h)
  calc K / h * (Real.exp (e / h) * (Real.exp (d / h))⁻¹)
      ≤ K / h * (Real.exp (e / h) * (2 * h ^ 2 / d ^ 2)) := by gcongr
    _ = (2 * K * h / d ^ 2) * Real.exp (e / h) := by field_simp
    _ ≤ c / 2 * Real.exp (e / h) := by
        have hk : 2 * K * h / d ^ 2 ≤ c / 2 := by
          rw [div_le_iff₀ (by positivity)]
          rw [le_div_iff₀ (by positivity)] at hh1
          nlinarith
        exact mul_le_mul_of_nonneg_right hk hE.le

/-- Two terms of exponential sizes `a ≠ b`: `h·log|X + Y| → max(a, b)`. -/
lemma n77_s17_two {F : ℝ → ℂ} {a b cX CX cY CY : ℝ} (hab : a ≠ b) (hcX : 0 < cX)
    (hCX : 0 < CX) (hcY : 0 < cY) (hCY : 0 < CY)
    (hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ X Y : ℂ, F h = X + Y ∧
      cX * Real.exp (a / h) ≤ ‖X‖ ∧ ‖X‖ ≤ CX * Real.exp (a / h) ∧
      cY * Real.exp (b / h) ≤ ‖Y‖ ∧ ‖Y‖ ≤ CY / h * Real.exp (b / h)) :
    Tendsto (fun h ↦ h * Real.log ‖F h‖) (𝓝[>] 0) (𝓝 (max a b)) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · -- `b` dominates
    rw [max_eq_right hlt.le]
    set d := b - a
    have hd : 0 < d := by simp only [d]; linarith
    have hδ : 0 < min 1 (cY * d ^ 2 / (4 * CX)) := lt_min one_pos (by positivity)
    refine n77_s17_loglim (c := cY / 2) (C := cY / 2 + CY) (by positivity) (by positivity) ?_
    filter_upwards [hev, Ioo_mem_nhdsGT hδ] with h hb hhm
    obtain ⟨X, Y, hF, _, hX2, hY1, hY2⟩ := hb
    obtain ⟨hh0, hh⟩ := hhm
    have hh1 : h ≤ 1 := hh.le.trans (min_le_left _ _)
    have hh2 : h ≤ cY * d ^ 2 / (4 * CX) := hh.le.trans (min_le_right _ _)
    have hE := Real.exp_pos (b / h)
    have hXs : ‖X‖ ≤ cY / 2 * Real.exp (b / h) := by
      refine hX2.trans ?_
      have h1 : CX * Real.exp (a / h) ≤ CX / h * Real.exp ((b - d) / h) := by
        have : a = b - d := by simp only [d]; ring
        rw [← this]
        have : CX ≤ CX / h := by rw [le_div_iff₀ hh0]; nlinarith
        gcongr
      exact h1.trans (n77_s17_small_exp hd hCX hcY hh0 hh2 b)
    rw [hF]
    constructor
    · have := norm_sub_norm_le Y (-X)
      rw [norm_neg, sub_neg_eq_add, add_comm Y X] at this
      have : cY / 2 * h * Real.exp (b / h) ≤ cY / 2 * Real.exp (b / h) := by
        have : 0 ≤ cY / 2 * Real.exp (b / h) := by positivity
        nlinarith
      linarith
    · have := norm_add_le X Y
      have : cY / 2 * Real.exp (b / h) ≤ cY / 2 / h * Real.exp (b / h) := by
        have : cY / 2 ≤ cY / 2 / h := by rw [le_div_iff₀ hh0]; nlinarith
        gcongr
      have e : (cY / 2 + CY) / h * Real.exp (b / h) =
          cY / 2 / h * Real.exp (b / h) + CY / h * Real.exp (b / h) := by ring
      linarith
  · -- `a` dominates
    rw [max_eq_left hgt.le]
    set d := a - b
    have hd : 0 < d := by simp only [d]; linarith
    have hδ : 0 < min 1 (cX * d ^ 2 / (4 * CY)) := lt_min one_pos (by positivity)
    refine n77_s17_loglim (c := cX / 2) (C := CX + cX / 2) (by positivity) (by positivity) ?_
    filter_upwards [hev, Ioo_mem_nhdsGT hδ] with h hb hhm
    obtain ⟨X, Y, hF, hX1, hX2, _, hY2⟩ := hb
    obtain ⟨hh0, hh⟩ := hhm
    have hh1 : h ≤ 1 := hh.le.trans (min_le_left _ _)
    have hh2 : h ≤ cX * d ^ 2 / (4 * CY) := hh.le.trans (min_le_right _ _)
    have hE := Real.exp_pos (a / h)
    have hYs : ‖Y‖ ≤ cX / 2 * Real.exp (a / h) := by
      refine hY2.trans ?_
      have : b = a - d := by simp only [d]; ring
      rw [this]
      exact n77_s17_small_exp hd hCY hcX hh0 hh2 a
    rw [hF]
    constructor
    · have := norm_sub_norm_le X (-Y)
      rw [norm_neg, sub_neg_eq_add] at this
      have : cX / 2 * h * Real.exp (a / h) ≤ cX / 2 * Real.exp (a / h) := by
        have : 0 ≤ cX / 2 * Real.exp (a / h) := by positivity
        nlinarith
      linarith
    · have := norm_add_le X Y
      have : (CX + cX / 2) * Real.exp (a / h) ≤ (CX + cX / 2) / h * Real.exp (a / h) := by
        have : CX + cX / 2 ≤ (CX + cX / 2) / h := by rw [le_div_iff₀ hh0]; nlinarith
        gcongr
      nlinarith

/-! ### The ray `x = (h/2π)·e^{iε}` -/

/-- The point `x = (h/2π)·e^{iε}` (so `|t| = |−2πix| = h`, `arg x = ε`). -/
def n77_s17_xe (ε h : ℝ) : ℂ := ((h / (2 * π) : ℝ) : ℂ) * cexp (ε * I)

lemma n77_s17_xe_ne {ε h : ℝ} (hh : 0 < h) : n77_s17_xe ε h ≠ 0 := by
  have := Real.pi_pos
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  exact_mod_cast (by positivity : (0 : ℝ) < h / (2 * π)).ne'

lemma n77_s17_xe_norm {ε h : ℝ} (hh : 0 ≤ h) : ‖n77_s17_xe ε h‖ = h / (2 * π) := by
  have := Real.pi_pos
  rw [n77_s17_xe, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

lemma n77_s17_xe_arg {ε h : ℝ} (hh : 0 < h) (h1 : -π < ε) (h2 : ε ≤ π) :
    arg (n77_s17_xe ε h) = ε := by
  have := Real.pi_pos
  rw [n77_s17_xe, arg_real_mul _ (by positivity), Complex.exp_mul_I]
  exact arg_cos_add_sin_mul_I ⟨h1, h2⟩

lemma n77_s17_xe_tn {ε h : ℝ} (hh : 0 ≤ h) : ‖n74_d_t (n77_s17_xe ε h)‖ = h := by
  have := Real.pi_pos
  rw [n74_d_t_norm, n77_s17_xe_norm hh]; field_simp

lemma n77_s17_xe_t (ε h : ℝ) :
    n74_d_t (n77_s17_xe ε h) = (h : ℂ) * ((Real.sin ε : ℂ) - (Real.cos ε : ℂ) * I) := by
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [n74_d_t, n77_s17_xe, Complex.exp_mul_I, ofReal_cos, ofReal_sin]
  push_cast
  field_simp
  linear_combination (-(h : ℂ) * Complex.sin ε) * I_sq

lemma n77_s17_xe_im (ε h : ℝ) : (n77_s17_xe ε h).im = h / (2 * π) * Real.sin ε := by
  rw [n77_s17_xe, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- `|exp(c/t)| = e^{c·sin ε/h}` on the ray, `c` real. -/
lemma n77_s17_xe_cexp {ε h : ℝ} (hh : 0 < h) (c : ℝ) :
    ‖cexp ((c : ℂ) / n74_d_t (n77_s17_xe ε h))‖ = Real.exp (c * Real.sin ε / h) := by
  rw [Complex.norm_exp, n77_s17_xe_t, Complex.div_re, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  congr 1
  have hs := Real.sin_sq_add_cos_sq ε
  simp only [mul_zero, zero_mul, sub_zero, zero_sub, add_zero, mul_one, zero_div,
    neg_mul, mul_neg, neg_neg, neg_zero]
  rw [show h * Real.sin ε * (h * Real.sin ε) + h * Real.cos ε * (h * Real.cos ε) = h ^ 2 by
    linear_combination h ^ 2 * hs]
  field_simp

/-! ### Conjugation -/

lemma n77_s17_c_conj (p : ℂ) (r : ℕ) :
    n74_d_c (starRingEnd ℂ p) r = starRingEnd ℂ (n74_d_c p r) := by
  simp [n74_d_c, qPochhammer, map_prod]

lemma n77_s17_a_conj (p : ℂ) (n : ℤ) :
    n74_d_a (starRingEnd ℂ p) n = starRingEnd ℂ (n74_d_a p n) := by
  rw [n74_d_a, n74_d_a, n77_s10_conj_cω, map_zpow₀]

lemma n77_s17_G_conj {s : ℂ} (hs : starRingEnd ℂ s = s) (p : ℂ) :
    n74_d_G s (starRingEnd ℂ p) = starRingEnd ℂ (n74_d_G s p) := by
  rw [n74_d_G, n74_d_G, ← Complex.star_def, tsum_star]
  refine tsum_congr fun r ↦ ?_
  rw [Complex.star_def, n77_s17_c_conj, n77_s17_a_conj, map_mul, map_mul, map_pow, hs]

lemma n77_s17_Gp_conj {s : ℂ} (hs : starRingEnd ℂ s = s) (p : ℂ) :
    n74_d_Gp s (starRingEnd ℂ p) = starRingEnd ℂ (n74_d_Gp s p) := by
  have hT : ∑' n : ℕ, (-s * starRingEnd ℂ p) ^ n *
      qPochhammer (starRingEnd ℂ p) (starRingEnd ℂ p ^ 2) n * n74_d_a (starRingEnd ℂ p) n =
      starRingEnd ℂ (∑' n : ℕ, (-s * p) ^ n * qPochhammer p (p ^ 2) n * n74_d_a p n) := by
    rw [← Complex.star_def, tsum_star]
    refine tsum_congr fun n ↦ ?_
    rw [Complex.star_def, n77_s17_a_conj, map_mul, map_mul, map_pow, map_mul, map_neg, hs]
    simp [qPochhammer, map_prod]
  rw [n74_d_Gp, n74_d_Gp, hT, map_mul, map_mul, map_neg, hs, map_sub, map_one]

lemma n77_s17_p_conj (x : ℂ) : n74_d_p (-starRingEnd ℂ x) = starRingEnd ℂ (n74_d_p x) := by
  rw [n74_d_p, n74_d_p, map_neg, ← Complex.exp_conj]
  congr 2
  simp [Complex.conj_ofReal]

lemma n77_s17_xe_conj (ε h : ℝ) : n77_s17_xe (π - ε) h = -starRingEnd ℂ (n77_s17_xe ε h) := by
  rw [n77_s17_xe, n77_s17_xe, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  have e : ((π - ε : ℝ) : ℂ) * I = π * I + starRingEnd ℂ ((ε : ℂ) * I) := by
    simp [Complex.conj_ofReal]; ring
  rw [e, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

end MockTheta.N77
