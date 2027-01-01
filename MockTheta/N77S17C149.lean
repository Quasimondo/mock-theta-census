module

public import MockTheta.N77S17T321B
public import MockTheta.N77S17Lim
import Mathlib.Tactic

/-!
# v281 Corollary 149: the growth law of `G(±1)`, `G′(±1)` at `k = 2` for `6° ≤ ε ≤ 174°`

On the ray `x = (h/2π)e^{iε}` (`n77_s17_xe`, `h = |t| = 4|t_v115|`, `ε = 90° − α`):
`2h·log|G′(±1)| → max((π²/6)x_± sin ε, 2Cl₂|cos ε|)` (`x₋ = 1`, `x₊ = 5/7`) off the two
transition angles, `2h·log|G(±1)| → 2Cl₂|cos ε|` for `ε ≠ 90°`, and `limsup ≤ 0` at `ε = 90°`.
From Theorem 321 (`n77_s17_T321`) on `[6°, 90°)`, Theorem 320 (`n77_s10_T320`) at `90°`, and
complex conjugation `x ↦ −x̄` for `ε > 90°`.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic MockTheta.N74 MockTheta.V118C MockTheta.V189

lemma n77_s17_fC_xe {ε h : ℝ} (hh : 0 < h) (h1 : -π < ε) (h2 : ε ≤ π) :
    ‖n74_d_fC (n77_s17_xe ε h)‖ = Real.exp (Cl2 (π / 3) * Real.cos ε / h) := by
  have := Real.pi_pos
  rw [n74_d_fC_norm (n77_s17_xe_ne hh), n77_s17_xe_arg hh h1 h2, n77_s17_xe_norm hh.le]
  congr 1
  field_simp

lemma n77_s17_Y1 {ε h : ℝ} (hh : 0 < h) (w : ℂ) :
    ‖4 * cexp (π ^ 2 / (12 * n74_d_t (n77_s17_xe ε h))) * w‖ =
      4 * Real.exp (π ^ 2 / 12 * Real.sin ε / h) * ‖w‖ := by
  have e : (π : ℂ) ^ 2 / (12 * n74_d_t (n77_s17_xe ε h)) =
      ((π ^ 2 / 12 : ℝ) : ℂ) / n74_d_t (n77_s17_xe ε h) := by push_cast; ring
  rw [norm_mul, norm_mul, e, n77_s17_xe_cexp hh]
  norm_num

lemma n77_s17_Y2 {ε h : ℝ} (hh : 0 < h) (w : ℂ) :
    ‖-4 * (Real.sin (3 * π / 7) : ℂ) * (2 * π / (7 * n74_d_t (n77_s17_xe ε h))) ^ (1 / 2 : ℂ) *
        cexp (5 * π ^ 2 / (84 * n74_d_t (n77_s17_xe ε h))) * w‖ =
      4 * Real.sin (3 * π / 7) * (2 * π / (7 * h)) ^ (1 / 2 : ℝ) *
        Real.exp (5 * π ^ 2 / 84 * Real.sin ε / h) * ‖w‖ := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin (3 * π / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have e : 5 * (π : ℂ) ^ 2 / (84 * n74_d_t (n77_s17_xe ε h)) =
      ((5 * π ^ 2 / 84 : ℝ) : ℂ) / n74_d_t (n77_s17_xe ε h) := by push_cast; ring
  have e2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have hn : ‖2 * (π : ℂ) / (7 * n74_d_t (n77_s17_xe ε h))‖ = 2 * π / (7 * h) := by
    rw [norm_div, norm_mul, norm_mul, n77_s17_xe_tn hh.le, Complex.norm_real,
      Real.norm_of_nonneg hpi.le]
    norm_num
  rw [norm_mul, norm_mul, norm_mul, norm_mul, e, n77_s17_xe_cexp hh, e2,
    Complex.norm_cpow_real, hn, Complex.norm_real, Real.norm_of_nonneg hs.le]
  norm_num

/-- `1/2 ≤ |g| ≤ 3/2` from `|g − 1| ≤ C h`, `h ≤ 1/(2|C| + 1)`. -/
lemma n77_s17_gbd {w : ℂ} {C h : ℝ} (h1 : ‖w - 1‖ ≤ C * h) (hh : 0 < h)
    (h2 : h ≤ 1 / (2 * |C| + 1)) : 1 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 3 / 2 := by
  rw [le_div_iff₀ (by positivity)] at h2
  have hC : C * h ≤ |C| * h := mul_le_mul_of_nonneg_right (le_abs_self _) hh.le
  have h3 : ‖w - 1‖ ≤ 1 / 2 := by nlinarith [abs_nonneg C]
  have a1 := norm_sub_norm_le (1 : ℂ) (1 - w)
  have a2 := norm_add_le (1 : ℂ) (w - 1)
  rw [norm_sub_rev] at h3
  simp only [norm_one, sub_sub_cancel] at a1
  rw [add_sub_cancel, norm_one, norm_sub_rev] at a2
  constructor <;> linarith

lemma n77_s17_sqrt_bd {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 2) :
    (2 * π / 7) ^ (1 / 2 : ℝ) ≤ (2 * π / (7 * h)) ^ (1 / 2 : ℝ) ∧
      (2 * π / (7 * h)) ^ (1 / 2 : ℝ) ≤ 2 * π / 7 / h := by
  have hpi := Real.pi_gt_three
  have e : 2 * π / (7 * h) = 2 * π / 7 / h := by field_simp
  have hv : 2 * π / 7 ≤ 2 * π / 7 / h := by
    rw [le_div_iff₀ hh]; nlinarith
  have hv1 : 1 ≤ 2 * π / 7 / h := by
    rw [le_div_iff₀ hh]; nlinarith
  rw [e]
  refine ⟨Real.rpow_le_rpow (by positivity) hv (by norm_num), ?_⟩
  calc (2 * π / 7 / h) ^ (1 / 2 : ℝ) ≤ (2 * π / 7 / h) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
    _ = 2 * π / 7 / h := Real.rpow_one _

/-- **Theorem 321 on the ray `arg x = ε ∈ [6°, 90°)`**: the three log-limits (in `h·log`). -/
theorem n77_s17_sec {ε : ℝ} (h1 : π / 30 ≤ ε) (h2 : ε < π / 2) :
    (π ^ 2 / 12 * Real.sin ε ≠ Cl2 (π / 3) * Real.cos ε →
      Tendsto (fun h ↦ h * Real.log ‖n74_d_Gp (-1) (n74_d_p (n77_s17_xe ε h))‖) (𝓝[>] 0)
        (𝓝 (max (Cl2 (π / 3) * Real.cos ε) (π ^ 2 / 12 * Real.sin ε)))) ∧
    (5 * π ^ 2 / 84 * Real.sin ε ≠ Cl2 (π / 3) * Real.cos ε →
      Tendsto (fun h ↦ h * Real.log ‖n74_d_Gp 1 (n74_d_p (n77_s17_xe ε h))‖) (𝓝[>] 0)
        (𝓝 (max (Cl2 (π / 3) * Real.cos ε) (5 * π ^ 2 / 84 * Real.sin ε)))) ∧
    (∀ s : ℂ, s = 1 ∨ s = -1 →
      Tendsto (fun h ↦ h * Real.log ‖n74_d_G s (n74_d_p (n77_s17_xe ε h))‖) (𝓝[>] 0)
        (𝓝 (Cl2 (π / 3) * Real.cos ε))) := by
  have hpi := Real.pi_pos
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) h1
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  have hm1 : -π < ε := by linarith
  have hm2 : ε ≤ π := by linarith
  have hS : 0 < Real.sin (3 * π / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  obtain ⟨h321a, gm, gp, hgm, hgp, K, r₀, hK, hr₀, h321b⟩ := n77_s17_T321 h1 h2
  obtain ⟨Cm, δm, hδm, hgm'⟩ := hgm (Real.sin ε) hs
  obtain ⟨Cp, δp, hδp, hgp'⟩ := hgp (Real.sin ε) hs
  set δ := min (min (2 * π * r₀) (min δm δp))
    (min (1 / 2) (min (1 / (2 * K + 1)) (min (1 / (2 * |Cm| + 1)) (1 / (2 * |Cp| + 1)))))
  have hδ : 0 < δ := by positivity
  -- the facts on the ray for `0 < h < δ`
  have hray : ∀ h : ℝ, 0 < h → h < δ →
      n77_s17_xe ε h ≠ 0 ∧ arg (n77_s17_xe ε h) = ε ∧ ‖n77_s17_xe ε h‖ ≤ r₀ ∧
      ‖n74_d_t (n77_s17_xe ε h)‖ = h ∧ h ≤ 1 / 2 ∧ K * h ≤ 1 / 2 ∧
      (1 / 2 ≤ ‖gm (n74_d_t (n77_s17_xe ε h))‖ ∧ ‖gm (n74_d_t (n77_s17_xe ε h))‖ ≤ 3 / 2) ∧
      (1 / 2 ≤ ‖gp (n74_d_t (n77_s17_xe ε h))‖ ∧ ‖gp (n74_d_t (n77_s17_xe ε h))‖ ≤ 3 / 2) := by
    intro h hh0 hh
    have d1 : h < 2 * π * r₀ := hh.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have d2 : h < δm := hh.trans_le ((min_le_left _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    have d3 : h < δp := hh.trans_le ((min_le_left _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    have d4 : h ≤ 1 / 2 := hh.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have d5 : h ≤ 1 / (2 * K + 1) := hh.le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    have d6 : h ≤ 1 / (2 * |Cm| + 1) := hh.le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have d7 : h ≤ 1 / (2 * |Cp| + 1) := hh.le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have htn := n77_s17_xe_tn (ε := ε) hh0.le
    have hsec : Real.sin ε * ‖n74_d_t (n77_s17_xe ε h)‖ ≤ (n74_d_t (n77_s17_xe ε h)).re := by
      rw [htn, n77_s17_t_re, n77_s17_xe_im]
      field_simp
      exact le_refl _
    have ht0 : n74_d_t (n77_s17_xe ε h) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at htn; linarith
    have hgm1 := hgm' _ ht0 hsec (by rw [htn]; exact d2)
    have hgp1 := hgp' _ ht0 hsec (by rw [htn]; exact d3)
    rw [htn] at hgm1 hgp1
    refine ⟨n77_s17_xe_ne hh0, n77_s17_xe_arg hh0 hm1 hm2, ?_, htn, d4, ?_,
      n77_s17_gbd hgm1 hh0 d6, n77_s17_gbd hgp1 hh0 d7⟩
    · rw [n77_s17_xe_norm hh0.le, div_le_iff₀ (by positivity)]; linarith
    · rw [le_div_iff₀ (by positivity)] at d5; nlinarith
  have hu : ∀ {u : ℂ} {h : ℝ}, ‖u‖ ≤ K * ‖n74_d_t (n77_s17_xe ε h)‖ →
      ‖n74_d_t (n77_s17_xe ε h)‖ = h → K * h ≤ 1 / 2 →
      1 / 2 ≤ ‖1 + u‖ ∧ ‖1 + u‖ ≤ 3 / 2 := by
    intro u h hu htn hKh
    rw [htn] at hu
    have a1 := norm_sub_norm_le (1 : ℂ) (-u)
    have a2 := norm_add_le (1 : ℂ) u
    rw [norm_neg, sub_neg_eq_add, norm_one] at a1
    rw [norm_one] at a2
    constructor <;> linarith
  have hX : ∀ {A u : ℂ} {h : ℝ}, 0 < h → 1 / 2 ≤ ‖1 + u‖ → ‖1 + u‖ ≤ 3 / 2 →
      ‖A‖ / 2 * Real.exp (Cl2 (π / 3) * Real.cos ε / h) ≤
        ‖A * n74_d_fC (n77_s17_xe ε h) * (1 + u)‖ ∧
      ‖A * n74_d_fC (n77_s17_xe ε h) * (1 + u)‖ ≤
        3 / 2 * ‖A‖ * Real.exp (Cl2 (π / 3) * Real.cos ε / h) := by
    intro A u h hh0 a1 a2
    rw [norm_mul, norm_mul, n77_s17_fC_xe hh0 hm1 hm2]
    have hE := Real.exp_pos (Cl2 (π / 3) * Real.cos ε / h)
    have hA := norm_nonneg A
    constructor <;> nlinarith [mul_nonneg hA hE.le]
  refine ⟨fun hne ↦ ?_, fun hne ↦ ?_, fun s hs' ↦ ?_⟩
  · have hA : 0 < ‖n74_d_A (-1)‖ := norm_pos_iff.2 (n74_d_A_ne (Or.inr rfl))
    refine n77_s17_two (cX := ‖n74_d_A (-1)‖ / 2) (CX := 3 / 2 * ‖n74_d_A (-1)‖) (cY := 2)
      (CY := 6) (Ne.symm hne) (by positivity) (by positivity) (by norm_num) (by norm_num) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with h hhm
    obtain ⟨hh0, hh⟩ := hhm
    obtain ⟨hx0, harg, hxr, htn, hh1, hKh, ⟨g1, g2⟩, -⟩ := hray h hh0 hh
    obtain ⟨⟨u, hun, he⟩, -⟩ := h321b _ hx0 harg.symm.le harg.le hxr
    obtain ⟨a1, a2⟩ := hu hun htn hKh
    refine ⟨_, _, he, (hX hh0 a1 a2).1, (hX hh0 a1 a2).2, ?_, ?_⟩
    · rw [n77_s17_Y1 hh0]
      have := Real.exp_pos (π ^ 2 / 12 * Real.sin ε / h)
      nlinarith
    · rw [n77_s17_Y1 hh0]
      have hE := Real.exp_pos (π ^ 2 / 12 * Real.sin ε / h)
      have : 6 * Real.exp (π ^ 2 / 12 * Real.sin ε / h) ≤
          6 / h * Real.exp (π ^ 2 / 12 * Real.sin ε / h) := by
        have : (6 : ℝ) ≤ 6 / h := by rw [le_div_iff₀ hh0]; linarith
        gcongr
      nlinarith
  · have hA : 0 < ‖n74_d_A 1‖ := norm_pos_iff.2 (n74_d_A_ne (Or.inl rfl))
    set c0 := 4 * Real.sin (3 * π / 7)
    have hc0 : 0 < c0 := by positivity
    refine n77_s17_two (cX := ‖n74_d_A 1‖ / 2) (CX := 3 / 2 * ‖n74_d_A 1‖)
      (cY := c0 * (2 * π / 7) ^ (1 / 2 : ℝ) / 2) (CY := c0 * (2 * π / 7) * (3 / 2))
      (Ne.symm hne) (by positivity) (by positivity) (by positivity) (by positivity) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with h hhm
    obtain ⟨hh0, hh⟩ := hhm
    obtain ⟨hx0, harg, hxr, htn, hh1, hKh, -, ⟨g1, g2⟩⟩ := hray h hh0 hh
    obtain ⟨-, ⟨u, hun, he⟩⟩ := h321b _ hx0 harg.symm.le harg.le hxr
    obtain ⟨a1, a2⟩ := hu hun htn hKh
    obtain ⟨q1, q2⟩ := n77_s17_sqrt_bd hh0 hh1
    have hE := Real.exp_pos (5 * π ^ 2 / 84 * Real.sin ε / h)
    have hq0 : 0 ≤ (2 * π / 7) ^ (1 / 2 : ℝ) := by positivity
    refine ⟨_, _, he, (hX hh0 a1 a2).1, (hX hh0 a1 a2).2, ?_, ?_⟩
    · rw [n77_s17_Y2 hh0]
      have k1 : c0 * (2 * π / 7) ^ (1 / 2 : ℝ) ≤ c0 * (2 * π / (7 * h)) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left q1 hc0.le
      have k2 : 0 ≤ c0 * (2 * π / 7) ^ (1 / 2 : ℝ) := by positivity
      calc c0 * (2 * π / 7) ^ (1 / 2 : ℝ) / 2 * Real.exp (5 * π ^ 2 / 84 * Real.sin ε / h)
          = c0 * (2 * π / 7) ^ (1 / 2 : ℝ) * Real.exp (5 * π ^ 2 / 84 * Real.sin ε / h) *
              (1 / 2) := by ring
        _ ≤ c0 * (2 * π / (7 * h)) ^ (1 / 2 : ℝ) *
              Real.exp (5 * π ^ 2 / 84 * Real.sin ε / h) * ‖gp (n74_d_t (n77_s17_xe ε h))‖ := by
            gcongr
    · rw [n77_s17_Y2 hh0]
      have k1 : c0 * (2 * π / (7 * h)) ^ (1 / 2 : ℝ) ≤ c0 * (2 * π / 7 / h) :=
        mul_le_mul_of_nonneg_left q2 hc0.le
      calc c0 * (2 * π / (7 * h)) ^ (1 / 2 : ℝ) *
              Real.exp (5 * π ^ 2 / 84 * Real.sin ε / h) * ‖gp (n74_d_t (n77_s17_xe ε h))‖
          ≤ c0 * (2 * π / 7 / h) * Real.exp (5 * π ^ 2 / 84 * Real.sin ε / h) * (3 / 2) := by
            gcongr
        _ = c0 * (2 * π / 7) * (3 / 2) / h * Real.exp (5 * π ^ 2 / 84 * Real.sin ε / h) := by
            ring
  · obtain ⟨K₁, r₁, hK₁, hr₁, h1'⟩ := h321a s hs'
    have hA : 0 < ‖n74_d_A s‖ := norm_pos_iff.2 (n74_d_A_ne hs')
    have hδ₁ : 0 < min δ (min (2 * π * r₁) (1 / (2 * K₁ + 1))) := by positivity
    refine n77_s17_loglim (c := ‖n74_d_A s‖ / 2) (C := 3 / 2 * ‖n74_d_A s‖) (by positivity)
      (by positivity) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ₁] with h hhm
    obtain ⟨hh0, hh⟩ := hhm
    obtain ⟨hx0, harg, -, htn, hh1, -, -, -⟩ :=
      hray h hh0 (hh.trans_le (min_le_left _ _))
    have hxr : ‖n77_s17_xe ε h‖ ≤ r₁ := by
      have : h < 2 * π * r₁ := hh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      rw [n77_s17_xe_norm hh0.le, div_le_iff₀ (by positivity)]; linarith
    have hKh : K₁ * h ≤ 1 / 2 := by
      have d5 : h ≤ 1 / (2 * K₁ + 1) := hh.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)] at d5; nlinarith
    obtain ⟨u, hun, he⟩ := h1' _ hx0 harg.symm.le harg.le hxr
    have a : 1 / 2 ≤ ‖1 + u‖ ∧ ‖1 + u‖ ≤ 3 / 2 := by
      rw [htn] at hun
      have a1 := norm_sub_norm_le (1 : ℂ) (-u)
      have a2 := norm_add_le (1 : ℂ) u
      rw [norm_neg, sub_neg_eq_add, norm_one] at a1
      rw [norm_one] at a2
      constructor <;> linarith
    obtain ⟨b1, b2⟩ := hX (A := n74_d_A s) hh0 a.1 a.2
    rw [he]
    have hE := Real.exp_pos (Cl2 (π / 3) * Real.cos ε / h)
    have hh1' : h ≤ 1 := by linarith
    constructor
    · have : ‖n74_d_A s‖ / 2 * h * Real.exp (Cl2 (π / 3) * Real.cos ε / h) ≤
          ‖n74_d_A s‖ / 2 * Real.exp (Cl2 (π / 3) * Real.cos ε / h) := by
        have : 0 ≤ ‖n74_d_A s‖ / 2 * Real.exp (Cl2 (π / 3) * Real.cos ε / h) := by positivity
        nlinarith
      linarith
    · have : 3 / 2 * ‖n74_d_A s‖ * Real.exp (Cl2 (π / 3) * Real.cos ε / h) ≤
          3 / 2 * ‖n74_d_A s‖ / h * Real.exp (Cl2 (π / 3) * Real.cos ε / h) := by
        have : 3 / 2 * ‖n74_d_A s‖ ≤ 3 / 2 * ‖n74_d_A s‖ / h := by
          rw [le_div_iff₀ hh0]; nlinarith
        gcongr
      linarith

lemma n77_s17_t_half (h : ℝ) : n74_d_t (n77_s17_xe (π / 2) h) = (h : ℂ) := by
  rw [n77_s17_xe_t, Real.sin_pi_div_two, Real.cos_pi_div_two]; simp

lemma n77_s17_p_half (h : ℝ) : n74_d_p (n77_s17_xe (π / 2) h) = n77_r9_pk (h : ℂ) := by
  rw [n77_s17_p_pk, n77_s17_t_half]

/-- **Theorem 320 on the radius `ε = 90°`** in `h·log` form. -/
theorem n77_s17_half :
    Tendsto (fun h ↦ h * Real.log ‖n74_d_Gp (-1) (n74_d_p (n77_s17_xe (π / 2) h))‖) (𝓝[>] 0)
      (𝓝 (π ^ 2 / 12)) ∧
    Tendsto (fun h ↦ h * Real.log ‖n74_d_Gp 1 (n74_d_p (n77_s17_xe (π / 2) h))‖) (𝓝[>] 0)
      (𝓝 (5 * π ^ 2 / 84)) ∧
    ∀ s : ℂ, s = 1 ∨ s = -1 → ∀ η : ℝ, 0 < η →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), h * Real.log ‖n74_d_G s (n74_d_p (n77_s17_xe (π / 2) h))‖ ≤ η := by
  have hpi := Real.pi_pos
  have hS : 0 < Real.sin (3 * π / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  obtain ⟨⟨C, δ, hδ, hG⟩, ⟨g1, ⟨C1, δ1, hδ1, hg1⟩, he1⟩, ⟨g2, ⟨C2, δ2, hδ2, hg2⟩, he2⟩⟩ :=
    n77_s10_T320
  refine ⟨?_, ?_, fun s hs η hη ↦ ?_⟩
  · have hδ' : 0 < min (min δ1 (1 / 2)) (1 / (2 * |C1| + 1)) := by positivity
    refine n77_s17_loglim (c := 2) (C := 6) (by norm_num) (by norm_num) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ'] with h hhm
    obtain ⟨hh0, hh⟩ := hhm
    have d1 : h < δ1 := hh.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have d2 : h ≤ 1 / 2 := hh.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have d3 : h ≤ 1 / (2 * |C1| + 1) := hh.le.trans (min_le_right _ _)
    obtain ⟨w1, w2⟩ := n77_s17_gbd (hg1 h hh0 d1) hh0 d3
    rw [n77_s17_p_half, he1 h hh0, ← n77_s17_t_half h, n77_s17_Y1 hh0, Real.sin_pi_div_two,
      mul_one]
    have hE := Real.exp_pos (π ^ 2 / 12 / h)
    constructor
    · nlinarith
    · have : (6 : ℝ) ≤ 6 / h := by rw [le_div_iff₀ hh0]; linarith
      nlinarith
  · have hδ' : 0 < min (min δ2 (1 / 2)) (1 / (2 * |C2| + 1)) := by positivity
    set c0 := 4 * Real.sin (3 * π / 7)
    have hc0 : 0 < c0 := by positivity
    refine n77_s17_loglim (c := c0 * (2 * π / 7) ^ (1 / 2 : ℝ) / 2)
      (C := c0 * (2 * π / 7) * (3 / 2)) (by positivity) (by positivity) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ'] with h hhm
    obtain ⟨hh0, hh⟩ := hhm
    have d1 : h < δ2 := hh.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have d2 : h ≤ 1 / 2 := hh.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have d3 : h ≤ 1 / (2 * |C2| + 1) := hh.le.trans (min_le_right _ _)
    obtain ⟨w1, w2⟩ := n77_s17_gbd (hg2 h hh0 d1) hh0 d3
    obtain ⟨q1, q2⟩ := n77_s17_sqrt_bd hh0 d2
    rw [n77_s17_p_half, he2 h hh0, ← n77_s17_t_half h, n77_s17_Y2 hh0, Real.sin_pi_div_two,
      mul_one]
    have hE := Real.exp_pos (5 * π ^ 2 / 84 / h)
    have hq0 : 0 ≤ (2 * π / 7) ^ (1 / 2 : ℝ) := by positivity
    have hh1 : h ≤ 1 := by linarith
    constructor
    · have k1 : c0 * (2 * π / 7) ^ (1 / 2 : ℝ) ≤ c0 * (2 * π / (7 * h)) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left q1 hc0.le
      have k2 : 0 ≤ c0 * (2 * π / 7) ^ (1 / 2 : ℝ) := by positivity
      calc c0 * (2 * π / 7) ^ (1 / 2 : ℝ) / 2 * h * Real.exp (5 * π ^ 2 / 84 / h)
          ≤ c0 * (2 * π / 7) ^ (1 / 2 : ℝ) * Real.exp (5 * π ^ 2 / 84 / h) * (1 / 2) := by
            nlinarith [mul_nonneg k2 hE.le]
        _ ≤ c0 * (2 * π / (7 * h)) ^ (1 / 2 : ℝ) * Real.exp (5 * π ^ 2 / 84 / h) * ‖g2 h‖ := by
            gcongr
    · have k1 : c0 * (2 * π / (7 * h)) ^ (1 / 2 : ℝ) ≤ c0 * (2 * π / 7 / h) :=
        mul_le_mul_of_nonneg_left q2 hc0.le
      calc c0 * (2 * π / (7 * h)) ^ (1 / 2 : ℝ) * Real.exp (5 * π ^ 2 / 84 / h) * ‖g2 h‖
          ≤ c0 * (2 * π / 7 / h) * Real.exp (5 * π ^ 2 / 84 / h) * (3 / 2) := by gcongr
        _ = c0 * (2 * π / 7) * (3 / 2) / h * Real.exp (5 * π ^ 2 / 84 / h) := by ring
  · have hl : Tendsto (fun h : ℝ ↦ h * Real.log |C| - 1 / 2 * (Real.log h * h)) (𝓝[>] 0)
        (𝓝 0) := by
      have h0 : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have hl0 : Tendsto (fun h : ℝ ↦ Real.log h * h) (𝓝[>] 0) (𝓝 0) := by
        simpa using tendsto_log_mul_rpow_nhdsGT_zero one_pos
      have := (h0.mul_const (Real.log |C|)).sub (hl0.const_mul (1 / 2))
      rwa [zero_mul, mul_zero, sub_zero] at this
    have hev := (tendsto_order.1 hl).2 η hη
    filter_upwards [hev, Ioo_mem_nhdsGT hδ] with h hb hhm
    obtain ⟨hh0, hh⟩ := hhm
    rw [n77_s17_p_half]
    have hGs : ‖n74_d_G s (n77_r9_pk (h : ℂ))‖ ≤ C / √h := by
      refine le_trans ?_ (hG h hh0 hh)
      rcases hs with rfl | rfl
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _)
    rcases (norm_nonneg (n74_d_G s (n77_r9_pk (h : ℂ)))).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero, mul_zero]; exact hη.le
    · have hsq : 0 < √h := Real.sqrt_pos.2 hh0
      have hC : 0 < C := by
        have := h0.trans_le hGs
        exact (div_pos_iff_of_pos_right hsq).1 this
      have hlog := Real.log_le_log h0 hGs
      rw [Real.log_div hC.ne' hsq.ne', Real.log_sqrt hh0.le] at hlog
      rw [abs_of_pos hC] at hb
      have := mul_le_mul_of_nonneg_left hlog hh0.le
      have e : h * (Real.log C - Real.log h / 2) = h * Real.log C - 1 / 2 * (Real.log h * h) := by
        ring
      linarith

lemma n77_s17_refl {s : ℂ} (hs : s = 1 ∨ s = -1) (ε h : ℝ) :
    ‖n74_d_Gp s (n74_d_p (n77_s17_xe (π - ε) h))‖ = ‖n74_d_Gp s (n74_d_p (n77_s17_xe ε h))‖ ∧
    ‖n74_d_G s (n74_d_p (n77_s17_xe (π - ε) h))‖ = ‖n74_d_G s (n74_d_p (n77_s17_xe ε h))‖ := by
  have hc : starRingEnd ℂ s = s := by rcases hs with rfl | rfl <;> simp
  rw [n77_s17_xe_conj, n77_s17_p_conj, n77_s17_Gp_conj hc, n77_s17_G_conj hc]
  exact ⟨Complex.norm_conj _, Complex.norm_conj _⟩

/-- **v281 Corollary 149.** On the ray `x = (h/2π)e^{iε}` (`h = |t| = 4|t_v115|`,
`ε = arg x = 90° − α`, `p = −e^{πix}`), for `6° ≤ ε ≤ 174°` (`|α| ≤ 84°`):
(1) if `(π²/6)x_± sin ε ≠ 2Cl₂|cos ε|` (i.e. `|α| ≠ α_c^±`), then
`2h·log|G′(±1)| → max((π²/6)x_± sin ε, 2Cl₂|cos ε|)` as `h → 0⁺` (`x₋ = 1`, `x₊ = 5/7`);
(2) for `ε ≠ 90°`, `2h·log|G(±1)| → 2Cl₂|cos ε|`, and at `ε = 90°`,
`limsup 2h·log|G(±1)| ≤ 0`.

Scope: the limits are taken along each fixed ray, parametrised by `h = |t|`, and the
transition condition `|α| ≠ α_c^±` is stated in the equivalent form above.
[formalises: v281 Corollary 149] -/
theorem n77_s17_C149 :
    (∀ ε : ℝ, π / 30 ≤ ε → ε ≤ 29 * π / 30 →
      (π ^ 2 / 6 * Real.sin ε ≠ 2 * Cl2 (π / 3) * |Real.cos ε| →
        Tendsto (fun h ↦ 2 * h * Real.log ‖n74_d_Gp (-1) (n74_d_p (n77_s17_xe ε h))‖)
          (𝓝[>] 0) (𝓝 (max (π ^ 2 / 6 * Real.sin ε) (2 * Cl2 (π / 3) * |Real.cos ε|)))) ∧
      (5 / 7 * (π ^ 2 / 6) * Real.sin ε ≠ 2 * Cl2 (π / 3) * |Real.cos ε| →
        Tendsto (fun h ↦ 2 * h * Real.log ‖n74_d_Gp 1 (n74_d_p (n77_s17_xe ε h))‖)
          (𝓝[>] 0)
          (𝓝 (max (5 / 7 * (π ^ 2 / 6) * Real.sin ε) (2 * Cl2 (π / 3) * |Real.cos ε|))))) ∧
    (∀ ε : ℝ, π / 30 ≤ ε → ε ≤ 29 * π / 30 → ε ≠ π / 2 → ∀ s : ℂ, s = 1 ∨ s = -1 →
      Tendsto (fun h ↦ 2 * h * Real.log ‖n74_d_G s (n74_d_p (n77_s17_xe ε h))‖) (𝓝[>] 0)
        (𝓝 (2 * Cl2 (π / 3) * |Real.cos ε|))) ∧
    (∀ s : ℂ, s = 1 ∨ s = -1 → ∀ η : ℝ, 0 < η → ∀ᶠ h in 𝓝[>] (0 : ℝ),
      2 * h * Real.log ‖n74_d_G s (n74_d_p (n77_s17_xe (π / 2) h))‖ ≤ η) := by
  have hpi := Real.pi_pos
  -- reduction of `2h·log` to `h·log`
  have two : ∀ {f : ℝ → ℝ} {L M : ℝ}, Tendsto (fun h ↦ h * Real.log (f h)) (𝓝[>] 0) (𝓝 L) →
      2 * L = M → Tendsto (fun h ↦ 2 * h * Real.log (f h)) (𝓝[>] 0) (𝓝 M) := by
    intro f L M hT hLM
    rw [← hLM]
    exact (hT.const_mul 2).congr fun h ↦ by ring
  -- the reflected angle
  have refl : ∀ ε : ℝ, π / 2 < ε → ε ≤ 29 * π / 30 →
      π / 30 ≤ π - ε ∧ π - ε < π / 2 ∧ Real.sin (π - ε) = Real.sin ε ∧
        |Real.cos ε| = Real.cos (π - ε) := by
    intro ε h1 h2
    have hc : 0 < Real.cos (π - ε) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    refine ⟨by linarith, by linarith, Real.sin_pi_sub ε, ?_⟩
    rw [Real.cos_pi_sub] at hc ⊢
    exact abs_of_neg (by linarith)
  have nrefl : ∀ (ε : ℝ) (s : ℂ), (s = 1 ∨ s = -1) →
      (∀ h : ℝ, ‖n74_d_Gp s (n74_d_p (n77_s17_xe ε h))‖ =
        ‖n74_d_Gp s (n74_d_p (n77_s17_xe (π - ε) h))‖) ∧
      (∀ h : ℝ, ‖n74_d_G s (n74_d_p (n77_s17_xe ε h))‖ =
        ‖n74_d_G s (n74_d_p (n77_s17_xe (π - ε) h))‖) := by
    intro ε s hs
    have e : ε = π - (π - ε) := by ring
    constructor <;> intro h
    · conv_lhs => rw [e]
      exact (n77_s17_refl hs (π - ε) h).1
    · conv_lhs => rw [e]
      exact (n77_s17_refl hs (π - ε) h).2
  refine ⟨fun ε h1 h2 ↦ ?_, fun ε h1 h2 h90 s hs ↦ ?_, fun s hs η hη ↦ ?_⟩
  · rcases lt_trichotomy ε (π / 2) with hlt | heq | hgt
    · have hc : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
      rw [abs_of_pos hc]
      obtain ⟨hm, hp, -⟩ := n77_s17_sec h1 hlt
      refine ⟨fun hne ↦ two (hm fun he ↦ hne (by linarith)) ?_,
        fun hne ↦ two (hp fun he ↦ hne (by linarith)) ?_⟩
      · rw [mul_max_of_nonneg _ _ zero_le_two, max_comm]; congr 1 <;> ring
      · rw [mul_max_of_nonneg _ _ zero_le_two, max_comm]; congr 1 <;> ring
    · subst heq
      obtain ⟨hm, hp, -⟩ := n77_s17_half
      rw [Real.sin_pi_div_two, Real.cos_pi_div_two, abs_zero]
      refine ⟨fun _ ↦ two hm ?_, fun _ ↦ two hp ?_⟩
      · rw [mul_one, mul_zero, max_eq_left (by positivity : (0 : ℝ) ≤ π ^ 2 / 6)]; ring
      · rw [mul_one, mul_zero, max_eq_left (by positivity : (0 : ℝ) ≤ 5 / 7 * (π ^ 2 / 6))]
        ring
    · obtain ⟨r1, r2, rs, rc⟩ := refl ε hgt h2
      have hc : 0 < Real.cos (π - ε) := Real.cos_pos_of_mem_Ioo ⟨by linarith, r2⟩
      obtain ⟨hm, hp, -⟩ := n77_s17_sec r1 r2
      rw [← rs, rc]
      simp_rw [(nrefl ε (-1) (Or.inr rfl)).1, (nrefl ε 1 (Or.inl rfl)).1]
      refine ⟨fun hne ↦ two (hm fun he ↦ hne (by linarith)) ?_,
        fun hne ↦ two (hp fun he ↦ hne (by linarith)) ?_⟩
      · rw [mul_max_of_nonneg _ _ zero_le_two, max_comm]; congr 1 <;> ring
      · rw [mul_max_of_nonneg _ _ zero_le_two, max_comm]; congr 1 <;> ring
  · rcases lt_or_gt_of_ne h90 with hlt | hgt
    · have hc : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
      rw [abs_of_pos hc]
      exact two ((n77_s17_sec h1 hlt).2.2 s hs) (by ring)
    · obtain ⟨r1, r2, rs, rc⟩ := refl ε hgt h2
      rw [rc]
      simp_rw [(nrefl ε s hs).2]
      exact two ((n77_s17_sec r1 r2).2.2 s hs) (by ring)
  · filter_upwards [n77_s17_half.2.2 s hs (η / 2) (by positivity)] with h hh
    linarith

end MockTheta.N77
