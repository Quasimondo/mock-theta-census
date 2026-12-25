module

public import MockTheta.N65ATheorem55C
public import QSeries.Analytic.PolyGrowth
import Mathlib.Tactic

/-!
# v68 Theorem 55 (d): growth bounds force `E` to be a polynomial

If `y = E(Z)·y_{λ,σ}` and `|R^{−λ}y| ≤ C·e^{κ/ε}` (`ε = π·Im τ`, `|R| = e^{−ε}`), then `E` is a
polynomial of degree at most `(κ/π² − e)/2`, and `E = 0` if `κ ≤ π²e` (`n65a_theorem55_d`).
The proof covers a neighbourhood of `Z = ∞` by `τ = 1 − 1/w`, `|Re w| ≤ ½`, `Im w` large
(`n65a_cover`), and uses Theorem 55 (c) there.
-/

@[expose] public section

open Complex QSeries.Modular Set Metric Filter Topology
open scoped Real UpperHalfPlane

noncomputable section

namespace MockTheta.N65

lemma n65a_im_cusp_pos {w : ℂ} (hw : 0 < w.im) : 0 < (1 - 1 / w).im := by
  rw [show 1 - 1 / w = -1 / w + 1 by ring, Complex.add_im, Complex.one_im, add_zero]
  exact im_neg_inv_pos hw

/-- `Z(1 − 1/w) = −1/(2¹²·q(−q; q)²⁴_∞)`, `q = e^{2πiw}`. -/
lemma n65a_weberZ_cusp {w : ℂ} (hw : 0 < w.im) :
    weberZ (1 - 1 / w) = -(1 / (2 ^ 12 * (qOf w * n65a_P2 (qOf w) ^ 24))) := by
  rw [weberZ, weberF_cusp_one_pow hw, n65a_weberF2_pow, n65a_P2]
  rw [inv_neg, one_div]; ring_nf

lemma n65a_norm_weberZ_cusp {w : ℂ} (hw : 0 < w.im) :
    ‖weberZ (1 - 1 / w)‖ = Real.exp (2 * π * w.im) / (2 ^ 12 * ‖n65a_P2 (qOf w)‖ ^ 24) := by
  rw [n65a_weberZ_cusp hw, norm_neg, norm_div, norm_one, norm_mul, norm_mul, norm_pow, norm_qOf,
    norm_pow]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2, show -2 * π * w.im = -(2 * π * w.im) by ring, Real.exp_neg]
  field_simp

lemma n65a_exp_le {t Y : ℝ} (ht : 0 < t) (hY : Real.log (1 / t) / (2 * π) ≤ Y) :
    Real.exp (-2 * π * Y) ≤ t := by
  have h : Real.log (1 / t) ≤ 2 * π * Y := by
    rwa [div_le_iff₀ (by positivity), mul_comm] at hY
  rw [one_div, Real.log_inv] at h
  calc Real.exp (-2 * π * Y) ≤ Real.exp (Real.log t) := Real.exp_le_exp.2 (by linarith)
    _ = t := Real.exp_log ht

/-- `|(−q; q)_∞|²⁴ ∈ [½, 2]` near `q = 0`. -/
lemma n65a_P2_near_zero : ∃ η > 0, ∀ q : ℂ, ‖q‖ < η →
    1 / 2 ≤ ‖n65a_P2 q‖ ^ 24 ∧ ‖n65a_P2 q‖ ^ 24 ≤ 2 := by
  have hc : ContinuousAt (fun q ↦ ‖n65a_P2 q‖ ^ 24) 0 :=
    ((n65a_differentiableOn_P2.differentiableAt (ball_mem_nhds 0 one_pos)).continuousAt.norm).pow
      24
  have h1 : (fun q ↦ ‖n65a_P2 q‖ ^ 24) 0 = 1 := by simp [n65a_P2_zero]
  have hev := hc.eventually (Ioo_mem_nhds (a := 1 / 2) (b := 2) (by rw [h1]; norm_num)
    (by rw [h1]; norm_num))
  obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨η, hη, fun q hq ↦ by
    have := h (show dist q 0 < η by simpa using hq); exact ⟨this.1.le, this.2.le⟩⟩

/-- **Covering of a neighbourhood of `Z = ∞`.** Every large value of `Z` is taken at
`1 − 1/w` with `|Re w| ≤ ½` and `Im w ≥ Y₀`. -/
lemma n65a_cover (Y₀ : ℝ) : ∃ M : ℝ, 0 < M ∧ ∀ c : ℂ, M ≤ ‖c‖ →
    ∃ w : ℂ, Y₀ ≤ w.im ∧ 1 ≤ w.im ∧ |w.re| ≤ 1 / 2 ∧ weberZ (1 - 1 / w) = c := by
  set h : ℂ → ℂ := fun q ↦ q * n65a_P2 q ^ 24
  have hd : DifferentiableOn ℂ h (ball 0 1) :=
    differentiableOn_id.mul (n65a_differentiableOn_P2.pow 24)
  have ha : AnalyticAt ℂ h 0 := hd.analyticAt (ball_mem_nhds 0 one_pos)
  have h0 : h 0 = 0 := by simp [h]
  have hne : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → h q ≠ 0 := fun q hq hq0 ↦
    mul_ne_zero hq0 (pow_ne_zero _ (n65a_P2_ne_zero hq))
  have hmap : 𝓝 (h 0) ≤ map h (𝓝 0) := by
    rcases ha.eventually_constant_or_nhds_le_map_nhds with hc | hc
    · exfalso
      have hev : ∀ᶠ q in 𝓝[≠] (0 : ℂ), h q = h 0 ∧ q ∈ ball (0 : ℂ) 1 ∧ q ≠ 0 :=
        ((hc.filter_mono nhdsWithin_le_nhds).and
          ((ball_mem_nhds (0 : ℂ) one_pos) |> nhdsWithin_le_nhds)).and self_mem_nhdsWithin
          |>.mono fun q hq ↦ ⟨hq.1.1, hq.1.2, hq.2⟩
      obtain ⟨q, hq1, hq2, hq3⟩ := hev.exists
      exact hne q hq2 hq3 (hq1.trans h0)
    · exact hc
  set r₀ := Real.exp (-2 * π * max Y₀ 1)
  have hr₀ : 0 < r₀ := Real.exp_pos _
  have hr₁ : r₀ < 1 := Real.exp_lt_one_iff.2 (by
    have := le_max_right Y₀ 1; nlinarith [Real.pi_pos])
  have himg : h '' ball 0 r₀ ∈ 𝓝 (0 : ℂ) := by
    have := hmap (image_mem_map (ball_mem_nhds (0 : ℂ) hr₀)); rwa [h0] at this
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.1 himg
  refine ⟨1 / (2 ^ 12 * η) + 1, by positivity, fun c hc ↦ ?_⟩
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [norm_zero] at hc; linarith [show 0 < 1 / (2 ^ 12 * η) by positivity]
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc0
  set t : ℂ := -(1 / (2 ^ 12 * c))
  have ht : t ∈ ball (0 : ℂ) η := by
    rw [mem_ball_zero_iff, norm_neg, norm_div, norm_one, norm_mul]
    have h2 : ‖(2 : ℂ) ^ 12‖ = 2 ^ 12 := by norm_num
    rw [h2, div_lt_iff₀ (by positivity)]
    have : 1 / (2 ^ 12 * η) < ‖c‖ := by linarith
    rw [div_lt_iff₀ (by positivity)] at this
    linarith
  obtain ⟨q, hq, hqt⟩ := hηsub ht
  have hq0 : q ≠ 0 := by
    rintro rfl; rw [h0] at hqt
    exact (neg_ne_zero.2 (one_div_ne_zero (mul_ne_zero (by norm_num) hc0))) hqt.symm
  have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq0
  have hqr : ‖q‖ < r₀ := by simpa using hq
  set w : ℂ := -I * Complex.log q / (2 * π)
  have hwre : w.re = Complex.arg q / (2 * π) := by
    simp [w, Complex.log_im, Complex.div_re]; field_simp
  have hwim : w.im = -Real.log ‖q‖ / (2 * π) := by
    simp [w, Complex.log_re, Complex.div_im]; field_simp
  have hqw : qOf w = q := by
    rw [qOf, show 2 * π * I * w = Complex.log q by
      simp only [w]; field_simp; ring_nf; rw [I_sq]; ring]
    exact Complex.exp_log hq0
  have hYw : max Y₀ 1 ≤ w.im := by
    rw [hwim, le_div_iff₀ (by positivity)]
    have : Real.log ‖q‖ < Real.log r₀ := Real.log_lt_log hqn hqr
    rw [Real.log_exp] at this
    linarith
  have hw1 : 1 ≤ w.im := le_trans (le_max_right _ _) hYw
  refine ⟨w, le_trans (le_max_left _ _) hYw, hw1, ?_, ?_⟩
  · rw [hwre, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), div_le_iff₀ (by positivity)]
    have := Complex.abs_arg_le_pi q
    linarith
  · rw [n65a_weberZ_cusp (by linarith), hqw]
    have : q * n65a_P2 q ^ 24 = t := hqt
    rw [this]
    simp only [t]
    field_simp

lemma n65a_normSq_bounds {w : ℂ} (hre : |w.re| ≤ 1 / 2) :
    w.im ^ 2 ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ w.im ^ 2 + 1 / 4 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h1 : w.re * w.re ≤ 1 / 4 := by
    have := sq_abs w.re
    nlinarith [abs_nonneg w.re]
  constructor <;> nlinarith [mul_self_nonneg w.re]

lemma n65a_im_cusp (w : ℂ) : (1 - 1 / w).im = w.im / ‖w‖ ^ 2 := by
  rw [Complex.sub_im, Complex.one_im, zero_sub, one_div, Complex.inv_im,
    ← Complex.normSq_eq_norm_sq]; ring

lemma n65a_rpow_le_add {t a b β : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b) :
    t ^ β ≤ a ^ β + b ^ β := by
  have hb : 0 < b := by linarith
  rcases le_total 0 β with h | h
  · have := Real.rpow_le_rpow (by linarith) htb h
    linarith [Real.rpow_nonneg ha.le β]
  · have := Real.rpow_le_rpow_of_nonpos ha hat h
    linarith [Real.rpow_nonneg hb.le β]

set_option maxHeartbeats 400000 in
-- the proof is a long chain of real estimates with `nlinarith`, `field_simp` and `gcongr`
/-- The key estimate of (d): `|E(Z)| ≤ C₃·Y^{−1/2}·|Z|^β` at `Z = Z(1 − 1/w)`, `|Re w| ≤ ½`,
`Y = Im w` large. -/
lemma n65a_key_bound (l : ℝ) (δ : ℕ) {E : ℂ → ℂ} {C κ : ℝ}
    (hb : ∀ u : ℂ, 0 < u.im →
      Real.exp (π * l * u.im) * ‖E (weberZ u) * n65a_y l δ u‖ ≤ C * Real.exp (κ / (π * u.im))) :
    ∃ Ys C₃ : ℝ, 1 ≤ Ys ∧ 0 ≤ C₃ ∧ ∀ w : ℂ, |w.re| ≤ 1 / 2 → Ys ≤ w.im →
      ‖E (weberZ (1 - 1 / w))‖ ≤ C₃ * w.im ^ (-(1 / 2) : ℝ) *
        ‖weberZ (1 - 1 / w)‖ ^ ((κ / π ^ 2 - (δ - 1 / 4 + 2 * l)) / 2) := by
  obtain ⟨-, -, -, hnorm, CG, hCG⟩ := n65a_theorem55_c l δ
  obtain ⟨η, hη, hP⟩ := n65a_P2_near_zero
  set e : ℝ := δ - 1 / 4 + 2 * l with he
  set β : ℝ := (κ / π ^ 2 - e) / 2 with hβ
  set K : ℝ := 2 * (1 / 8 : ℝ) ^ δ * (2 : ℝ) ^ (-12 * l) with hK
  have hKpos : 0 < K := by positivity
  set Mc : ℝ := max C 0
  set Y₁ : ℝ := Real.log (1 / (1 / (2 * (|CG| + 1)))) / (2 * π)
  set Y₂ : ℝ := Real.log (1 / (η / 2)) / (2 * π)
  refine ⟨max 1 (max Y₁ Y₂), 2 * Mc * Real.exp (|κ| / (4 * π) + π * |l|) / K *
    ((2 ^ 11 : ℝ) ^ β + (2 ^ 13 : ℝ) ^ β), le_max_left _ _,
    by have : 0 ≤ Mc := le_max_right _ _; positivity, fun w hre hY ↦ ?_⟩
  have hY1 : 1 ≤ w.im := le_trans (le_max_left _ _) hY
  have hYY₁ : Y₁ ≤ w.im := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hY
  have hYY₂ : Y₂ ≤ w.im := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hY
  have hw : 0 < w.im := by linarith
  have hτ := n65a_im_cusp_pos hw
  obtain ⟨hn1, hn2⟩ := n65a_normSq_bounds hre
  have hYw : w.im ≤ ‖w‖ := by nlinarith [norm_nonneg w]
  have hwn : 0 < ‖w‖ := by linarith
  have himτ := n65a_im_cusp w
  -- `G` is close to `1`
  have hG : 1 / 2 ≤ ‖n65a_G l δ (cexp (π * I * w))‖ := by
    have h1 := hCG w hY1
    have hexp1 : Real.exp (-2 * π * w.im) ≤ 1 / (2 * (|CG| + 1)) :=
      n65a_exp_le (by positivity) hYY₁
    have h2 : CG * Real.exp (-2 * π * w.im) ≤ 1 / 2 := by
      calc CG * Real.exp (-2 * π * w.im) ≤ |CG| * Real.exp (-2 * π * w.im) := by
            gcongr; exact le_abs_self _
        _ ≤ |CG| * (1 / (2 * (|CG| + 1))) := by gcongr
        _ ≤ 1 / 2 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith [abs_nonneg CG]
    have h3 := norm_sub_norm_le (1 : ℂ) (n65a_G l δ (cexp (π * I * w)))
    rw [norm_one, norm_sub_rev] at h3
    linarith
  -- lower bound for `y`
  have hy : K / 2 * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (π * e * w.im) ≤
      ‖n65a_y l δ (1 - 1 / w)‖ := by
    rw [hnorm w hw]
    have h0 : 0 ≤ K * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (π * e * w.im) := by positivity
    calc K / 2 * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (π * e * w.im) =
        K * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (π * e * w.im) * (1 / 2) := by ring
      _ ≤ K * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (π * e * w.im) *
          ‖n65a_G l δ (cexp (π * I * w))‖ := mul_le_mul_of_nonneg_left hG h0
  -- the two exponentials of the hypothesis
  have hlam : Real.exp (-(π * |l|)) ≤ Real.exp (π * l * (1 - 1 / w).im) := by
    apply Real.exp_le_exp.2
    have h1 : (1 - 1 / w).im ≤ 1 := by
      rw [himτ, div_le_one (by positivity)]; nlinarith
    have : -|l| ≤ l * (1 - 1 / w).im := by
      rcases le_total 0 l with hl | hl
      · rw [abs_of_nonneg hl]; nlinarith
      · rw [abs_of_nonpos hl]; nlinarith
    nlinarith [Real.pi_pos]
  have hκ : κ / (π * (1 - 1 / w).im) ≤ κ * w.im / π + |κ| / (4 * π) := by
    rw [himτ]
    have h1 : κ / (π * (w.im / ‖w‖ ^ 2)) = κ * ‖w‖ ^ 2 / (π * w.im) := by
      field_simp
    rw [h1, div_le_iff₀ (by positivity)]
    have hk : κ * ‖w‖ ^ 2 ≤ κ * w.im ^ 2 + |κ| / 4 := by
      rcases le_total 0 κ with hk | hk
      · rw [abs_of_nonneg hk]; nlinarith
      · rw [abs_of_nonpos hk]; nlinarith
    have h2 : (κ * w.im / π + |κ| / (4 * π)) * (π * w.im) = κ * w.im ^ 2 + |κ| * w.im / 4 := by
      field_simp
    rw [h2]; nlinarith [abs_nonneg κ]
  have hbτ := hb (1 - 1 / w) hτ
  rw [norm_mul] at hbτ
  set A := ‖E (weberZ (1 - 1 / w))‖
  set W := ‖w‖ ^ (1 / 2 : ℝ)
  have hWpos : 0 < W := Real.rpow_pos_of_pos hwn _
  have hA0 : 0 ≤ A := norm_nonneg _
  -- combine
  have hmain : A * (Real.exp (-(π * |l|)) * (K / 2) * W * Real.exp (π * e * w.im)) ≤
      Mc * Real.exp (κ * w.im / π + |κ| / (4 * π)) := by
    calc A * (Real.exp (-(π * |l|)) * (K / 2) * W * Real.exp (π * e * w.im)) =
        Real.exp (-(π * |l|)) * (A * (K / 2 * W * Real.exp (π * e * w.im))) := by ring
      _ ≤ Real.exp (π * l * (1 - 1 / w).im) * (A * ‖n65a_y l δ (1 - 1 / w)‖) := by
          gcongr
      _ ≤ C * Real.exp (κ / (π * (1 - 1 / w).im)) := hbτ
      _ ≤ Mc * Real.exp (κ / (π * (1 - 1 / w).im)) := by gcongr; exact le_max_left _ _
      _ ≤ Mc * Real.exp (κ * w.im / π + |κ| / (4 * π)) := by
          gcongr
  have hE1 : Real.exp (κ * w.im / π + |κ| / (4 * π)) =
      Real.exp (|κ| / (4 * π) + π * |l|) * Real.exp ((κ / π - π * e) * w.im) *
        (Real.exp (-(π * |l|)) * Real.exp (π * e * w.im)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  rw [hE1] at hmain
  have hpos : 0 < Real.exp (-(π * |l|)) * Real.exp (π * e * w.im) := by positivity
  have hA : A * (K / 2 * W) ≤
      Mc * Real.exp (|κ| / (4 * π) + π * |l|) * Real.exp ((κ / π - π * e) * w.im) := by
    refine le_of_mul_le_mul_right ?_ hpos
    calc A * (K / 2 * W) * (Real.exp (-(π * |l|)) * Real.exp (π * e * w.im)) =
        A * (Real.exp (-(π * |l|)) * (K / 2) * W * Real.exp (π * e * w.im)) := by ring
      _ ≤ _ := hmain
      _ = _ := by ring
  -- `e^{(κ/π − πe)Y} = (e^{2πY})^β` and `e^{2πY} = 2¹²|(−q; q)|²⁴|Z|`
  have hq : ‖qOf w‖ < η := by
    rw [norm_qOf]
    exact lt_of_le_of_lt (n65a_exp_le (by positivity) hYY₂) (by linarith)
  obtain ⟨hP1, hP2⟩ := hP _ hq
  set Pn := ‖n65a_P2 (qOf w)‖ ^ 24
  have hZn : ‖weberZ (1 - 1 / w)‖ = Real.exp (2 * π * w.im) / (2 ^ 12 * Pn) :=
    n65a_norm_weberZ_cusp hw
  have hX : Real.exp ((κ / π - π * e) * w.im) = (2 ^ 12 * Pn) ^ β * ‖weberZ (1 - 1 / w)‖ ^ β := by
    rw [← Real.mul_rpow (by positivity) (norm_nonneg _), hZn, mul_div_cancel₀ _ (by positivity),
      ← Real.exp_mul]
    congr 1; rw [hβ]; field_simp
  have hc : (2 ^ 12 * Pn) ^ β ≤ (2 ^ 11 : ℝ) ^ β + (2 ^ 13 : ℝ) ^ β :=
    n65a_rpow_le_add (by norm_num) (by nlinarith) (by nlinarith)
  have hWY : w.im ^ (1 / 2 : ℝ) ≤ W := Real.rpow_le_rpow hw.le hYw (by norm_num)
  have hYpos : 0 < w.im ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hw _
  have hYinv : w.im ^ (-(1 / 2) : ℝ) = 1 / w.im ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_neg hw.le, one_div]; norm_num
  rw [hYinv]
  have hZb : 0 ≤ ‖weberZ (1 - 1 / w)‖ ^ β := Real.rpow_nonneg (norm_nonneg _) _
  have hMc : 0 ≤ Mc := le_max_right _ _
  rw [hX] at hA
  -- `A ≤ (2/K)·Mc·e^{…}·c·|Z|^β / W ≤ …/Y^{1/2}`
  have hA2 : A ≤ 2 * Mc * Real.exp (|κ| / (4 * π) + π * |l|) / K *
      ((2 ^ 11 : ℝ) ^ β + (2 ^ 13 : ℝ) ^ β) * ‖weberZ (1 - 1 / w)‖ ^ β / W := by
    rw [le_div_iff₀ hWpos]
    have h1 : A * W * (K / 2) ≤ Mc * Real.exp (|κ| / (4 * π) + π * |l|) *
        (((2 ^ 11 : ℝ) ^ β + (2 ^ 13 : ℝ) ^ β) * ‖weberZ (1 - 1 / w)‖ ^ β) := by
      calc A * W * (K / 2) = A * (K / 2 * W) := by ring
        _ ≤ _ := hA
        _ ≤ _ := by gcongr
    have h2 : A * W = (A * W * (K / 2)) * (2 / K) := by field_simp
    rw [h2]
    calc A * W * (K / 2) * (2 / K) ≤ Mc * Real.exp (|κ| / (4 * π) + π * |l|) *
        (((2 ^ 11 : ℝ) ^ β + (2 ^ 13 : ℝ) ^ β) * ‖weberZ (1 - 1 / w)‖ ^ β) * (2 / K) := by
          gcongr
      _ = _ := by field_simp
  refine hA2.trans ?_
  rw [div_eq_mul_one_div _ W]
  have hC3 : 0 ≤ 2 * Mc * Real.exp (|κ| / (4 * π) + π * |l|) / K *
      ((2 ^ 11 : ℝ) ^ β + (2 ^ 13 : ℝ) ^ β) := by positivity
  calc 2 * Mc * Real.exp (|κ| / (4 * π) + π * |l|) / K * ((2 ^ 11 : ℝ) ^ β + (2 ^ 13 : ℝ) ^ β) *
        ‖weberZ (1 - 1 / w)‖ ^ β * (1 / W) ≤
      2 * Mc * Real.exp (|κ| / (4 * π) + π * |l|) / K * ((2 ^ 11 : ℝ) ^ β + (2 ^ 13 : ℝ) ^ β) *
        ‖weberZ (1 - 1 / w)‖ ^ β * (1 / w.im ^ (1 / 2 : ℝ)) := by gcongr
    _ = _ := by ring

/-- **Theorem 55 (d)** of v68. Let `E` be entire, `e = δ − ¼ + 2λ`, and suppose
`|R^{−λ}·E(Z)·y_{λ,σ}| ≤ C·e^{κ/ε}` on the upper half-plane, `R = e^{πiτ}`, `ε = π·Im τ`
(so `|R| = e^{−ε}`). Then `E` is a polynomial whose coefficients of index `> (κ/π² − e)/2`
vanish, and `E = 0` if `κ ≤ π²e`.

Scope: `σ = (−1)^δ` (any `δ ∈ ℕ`); `|R^{−λ}|` is written `e^{πλ·Im τ}`; "degree at most `d`"
is stated as the vanishing of the coefficients of index `> d`.
[formalises: v68 Theorem 55 (d)] -/
theorem n65a_theorem55_d (l : ℝ) (δ : ℕ) {E : ℂ → ℂ} (hE : Differentiable ℂ E) {C κ : ℝ}
    (hb : ∀ u : ℂ, 0 < u.im →
      Real.exp (π * l * u.im) * ‖E (weberZ u) * n65a_y l δ u‖ ≤ C * Real.exp (κ / (π * u.im))) :
    (∃ p : Polynomial ℂ, (∀ n : ℕ, (κ / π ^ 2 - (δ - 1 / 4 + 2 * l)) / 2 < n → p.coeff n = 0) ∧
      ∀ z, E z = p.eval z) ∧
    (κ ≤ π ^ 2 * (δ - 1 / 4 + 2 * l) → E = 0) := by
  obtain ⟨Ys, C₃, hYs, hC₃, hkey⟩ := n65a_key_bound l δ hb
  set β := (κ / π ^ 2 - (δ - 1 / 4 + 2 * l)) / 2 with hβ
  have hgrowth : ∀ Y₀, Ys ≤ Y₀ → ∃ M, 0 < M ∧ ∀ c : ℂ, M ≤ ‖c‖ →
      ‖E c‖ ≤ C₃ * Y₀ ^ (-(1 / 2) : ℝ) * ‖c‖ ^ β := by
    intro Y₀ hY₀
    obtain ⟨M, hM, hcov⟩ := n65a_cover Y₀
    refine ⟨M, hM, fun c hc ↦ ?_⟩
    obtain ⟨w, hw0, hw1, hre, rfl⟩ := hcov c hc
    refine (hkey w hre (le_trans hY₀ hw0)).trans ?_
    have h1 : w.im ^ (-(1 / 2) : ℝ) ≤ Y₀ ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hw0 (by norm_num)
    gcongr
  have hpoly : ∃ p : Polynomial ℂ, (∀ n : ℕ, β < n → p.coeff n = 0) ∧ ∀ z, E z = p.eval z := by
    obtain ⟨M, -, hM⟩ := hgrowth Ys le_rfl
    exact QSeries.Analytic.exists_polynomial_of_growth hE hM
  refine ⟨hpoly, fun hκ ↦ ?_⟩
  have hβ0 : β ≤ 0 := by
    rw [hβ]
    have : κ / π ^ 2 ≤ δ - 1 / 4 + 2 * l := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  obtain ⟨p, hp, hEp⟩ := hpoly
  have hpC : p = Polynomial.C (p.coeff 0) := by
    ext n
    rcases n with _ | n
    · simp
    · rw [Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero n)]
      exact hp _ (lt_of_le_of_lt hβ0 (by positivity))
  have hEc : ∀ z, E z = p.coeff 0 := fun z ↦ by rw [hEp, hpC, Polynomial.eval_C]; simp
  have hle : ∀ Y₀, Ys ≤ Y₀ → ‖p.coeff 0‖ ≤ C₃ * Y₀ ^ (-(1 / 2) : ℝ) := by
    intro Y₀ hY₀
    obtain ⟨M, hM, hM'⟩ := hgrowth Y₀ hY₀
    have hc : ‖((max M 1 : ℝ) : ℂ)‖ = max M 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 := hM' _ (by rw [hc]; exact le_max_left _ _)
    rw [hEc] at h1
    refine h1.trans ?_
    have h2 : ‖((max M 1 : ℝ) : ℂ)‖ ^ β ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by rw [hc]; exact le_max_right _ _) hβ0
    have h3 : 0 ≤ C₃ * Y₀ ^ (-(1 / 2) : ℝ) :=
      mul_nonneg hC₃ (Real.rpow_nonneg (by linarith) _)
    calc C₃ * Y₀ ^ (-(1 / 2) : ℝ) * ‖((max M 1 : ℝ) : ℂ)‖ ^ β ≤
        C₃ * Y₀ ^ (-(1 / 2) : ℝ) * 1 := mul_le_mul_of_nonneg_left h2 h3
      _ = _ := mul_one _
  have ht : Tendsto (fun Y : ℝ ↦ C₃ * Y ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).const_mul C₃
  have h0 : ‖p.coeff 0‖ ≤ 0 := ge_of_tendsto ht (eventually_atTop.2 ⟨Ys, hle⟩)
  funext z
  rw [hEc, norm_le_zero_iff.1 h0]; rfl

/-- **Theorem 55** of v68 (all parts). Let `λ ∈ ℝ`, `δ ∈ {0, 1}`, `σ = (−1)^δ`,
`e = δ − ¼ + 2λ`, `y_{λ,σ} = θ₃·χ₀^δ·𝔣^{−24λ}` (`n65a_y`), `R = e^{πiτ}`, `Z = 𝔣^{−24}`.
(a) `y_{λ,σ} = R^λ·g(R)`, `g` holomorphic in the unit disc, `g(0) = 1`, and
`y_{λ,σ}(τ) = σ(−iτ)^{−1/2}y_{λ,σ}(−1/τ)`;
(b) `y = R^λ·ps(R)` satisfies this law iff `y = E(Z)·y_{λ,σ}`, `E` entire;
(c) `|y_{λ,σ}(1 − 1/w)| = 2·8^{−δ}·2^{−12λ}·|w|^{1/2}·e^{πe·Im w}·|G(e^{πiw})|`, `G` holomorphic,
`G(0) = 1`, `|G(e^{πiw}) − 1| ≤ C·e^{−2π·Im w}` for `Im w ≥ 1`;
(d) if `e^{πλ·Im τ}|E(Z)y_{λ,σ}| ≤ C·e^{κ/(π·Im τ)}`, `E` is a polynomial with vanishing
coefficients of index `> (κ/π² − e)/2`, and `E = 0` if `κ ≤ π²e`.

Scope: as in `n65a_theorem55_a`, `n65a_theorem55_b`, `n65a_theorem55_c`, `n65a_theorem55_d`
(`ps(R)` is a function holomorphic in the unit disc; `R^λ = e^{πiλτ}`, `|R^{−λ}| = e^{πλ·Im τ}`,
`ε = π·Im τ`; `1 + O(·)` is the stated bound on `|G − 1|`).
[formalises: v68 Theorem 55] -/
theorem n65a_theorem55 (l : ℝ) {δ : ℕ} (hδ : δ ≤ 1) :
    ((∀ u : ℂ, 0 < u.im → n65a_y l δ u = cexp (π * I * l * u) * n65a_gR l δ (cexp (π * I * u))) ∧
      DifferentiableOn ℂ (n65a_gR l δ) (ball 0 1) ∧ n65a_gR l δ 0 = 1 ∧
      ∀ τ : ℂ, 0 < τ.im →
        n65a_y l δ τ = (-1) ^ δ * (-I * τ) ^ (-(1 / 2) : ℂ) * n65a_y l δ (-1 / τ)) ∧
    (∀ y : ℂ → ℂ, ((∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
        ∀ τ : ℂ, 0 < τ.im → y τ = cexp (π * I * l * τ) * F (cexp (π * I * τ))) ∧
      ∀ τ : ℂ, 0 < τ.im → y τ = (-1) ^ δ * (-I * τ) ^ (-(1 / 2) : ℂ) * y (-1 / τ)) ↔
      ∃ E : ℂ → ℂ, Differentiable ℂ E ∧
        ∀ τ : ℂ, 0 < τ.im → y τ = E (weberZ τ) * n65a_y l δ τ) ∧
    (DifferentiableOn ℂ (n65a_G l δ) (ball 0 1) ∧ n65a_G l δ 0 = 1 ∧
      (∀ w : ℂ, 0 < w.im → ‖n65a_y l δ (1 - 1 / w)‖ = 2 * (1 / 8 : ℝ) ^ δ *
        (2 : ℝ) ^ (-12 * l) * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (π * (δ - 1 / 4 + 2 * l) * w.im) *
          ‖n65a_G l δ (cexp (π * I * w))‖) ∧
      ∃ C : ℝ, ∀ w : ℂ, 1 ≤ w.im →
        ‖n65a_G l δ (cexp (π * I * w)) - 1‖ ≤ C * Real.exp (-2 * π * w.im)) ∧
    (∀ E : ℂ → ℂ, Differentiable ℂ E → ∀ C κ : ℝ, (∀ u : ℂ, 0 < u.im →
      Real.exp (π * l * u.im) * ‖E (weberZ u) * n65a_y l δ u‖ ≤
        C * Real.exp (κ / (π * u.im))) →
      (∃ p : Polynomial ℂ, (∀ n : ℕ, (κ / π ^ 2 - (δ - 1 / 4 + 2 * l)) / 2 < n →
        p.coeff n = 0) ∧ ∀ z, E z = p.eval z) ∧
      (κ ≤ π ^ 2 * (δ - 1 / 4 + 2 * l) → E = 0)) := by
  obtain ⟨a1, -, a3, a4, a5⟩ := n65a_theorem55_a l δ
  obtain ⟨c1, c2, -, c4, c5⟩ := n65a_theorem55_c l δ
  exact ⟨⟨a1, a3, a4, a5⟩, fun y ↦ n65a_theorem55_b l hδ y, ⟨c1, c2, c4, c5⟩,
    fun E hE C κ hb ↦ n65a_theorem55_d l δ hE hb⟩

end MockTheta.N65
