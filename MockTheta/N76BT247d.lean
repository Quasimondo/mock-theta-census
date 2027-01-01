module

public import MockTheta.N76BT247b
public import MockTheta.N76BT247c
import Mathlib.Tactic

/-!
# v236 Theorem 247: the three vertical integrals

With `T = m²t`, `η = 1/(10T)`, `λ = log 2 + 2πiα`, `F_lin(x) = F_{[m]}(z; ζ)e^{λx}` on the line
`x = ½ + iy`:
* the block `j = 0`: `F_z(0) = F_{[m]}(z; ζ) + O(t)` (`n76_F0`);
* the differences `F_z − F_lin` on the three vertical pieces are `O(T(1 + e^{M₀/T}))`
  (`n76_vdiff`);
* the second linear model, with the kernel `K + 1` (`n76_lin2`);
* the three vertical pieces together:
  `iV − iE₄ − iE₅ = F_{[m]}(z; ζ)e^λ/(1 − e^λ) + O(T(1 + e^{M₀/T}))`, for `0 < α ≤ ½`
  (`n76_vert_pos`) and for `−½ ≤ α < 0` (`n76_vert_neg`).
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z10 QSeries.Analytic

lemma n76_line_re (y : ℝ) : (((1 / 2 : ℝ) : ℂ) + y * I).re = ((0 : ℤ) : ℝ) + 1 / 2 := by simp

lemma n76_line_im (y : ℝ) : (((1 / 2 : ℝ) : ℂ) + y * I).im = y := by simp

lemma n76_cont_ker : Continuous fun y : ℝ ↦ sumKer (((1 / 2 : ℝ) : ℂ) + y * I) := by
  rw [continuous_iff_continuousAt]
  intro y
  exact ContinuousAt.comp (g := sumKer) (continuousAt_sumKer (ne_int_of_re_half (n76_line_re y)))
    (by fun_prop)

lemma n76_cont_F {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : ζ ^ m = 1) {t : ℝ} (ht : 0 < t) (z : ℂ)
    (α : ℝ) : Continuous fun y : ℝ ↦ z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) := by
  rw [continuous_iff_continuousAt]
  intro y
  exact ContinuousAt.comp (g := z10_F m ζ t z α)
    (z10_contAt_F hm hζ ht z α (by rw [n76_line_re]; norm_num)) (by fun_prop)

/-- `|K(½ + iy)| ≤ e^{−2π|y|}` for `y ≤ 0`. -/
lemma n76_ker_neg {y : ℝ} (hy : y ≤ 0) :
    ‖sumKer (((1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ Real.exp (-(2 * π * |y|)) := by
  have h := norm_sumKer_le_of_re_half (n76_line_re y)
  rw [n76_line_im] at h
  refine h.trans_eq ?_
  rw [abs_of_nonpos hy]; ring_nf

/-- `|K(½ + iy) + 1| ≤ e^{−2π|y|}` for `y ≥ 0`. -/
lemma n76_ker1_pos {y : ℝ} (hy : 0 ≤ y) :
    ‖sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1‖ ≤ Real.exp (-(2 * π * |y|)) := by
  have h := norm_sumKer_add_one_le_of_re_half (n76_line_re y)
  rw [n76_line_im] at h
  rwa [abs_of_nonneg hy]

/-- `|F_{[m]}e^{λ(½+iy)}| ≤ 2|F_{[m]}|e^{−2παy}`. -/
lemma n76_Fl_norm (Fm : ℂ) (α y : ℝ) :
    ‖Fm * cexp ((((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α) * (((1 / 2 : ℝ) : ℂ) + y * I))‖ ≤
      2 * ‖Fm‖ * Real.exp (-(2 * π * α * y)) := by
  rw [norm_mul, Complex.norm_exp]
  have e : ((((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α) * (((1 / 2 : ℝ) : ℂ) + y * I)).re =
      Real.log 2 / 2 + -(2 * π * α * y) := by
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
      Complex.im_ofNat]
    ring
  rw [e, Real.exp_add]
  have h2 : Real.exp (Real.log 2 / 2) ≤ 2 := by
    calc Real.exp (Real.log 2 / 2) ≤ Real.exp (Real.log 2) := by
          gcongr; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      _ = 2 := Real.exp_log (by norm_num)
  have := Real.exp_pos (-(2 * π * α * y))
  calc ‖Fm‖ * (Real.exp (Real.log 2 / 2) * Real.exp (-(2 * π * α * y))) ≤
      ‖Fm‖ * (2 * Real.exp (-(2 * π * α * y))) := by gcongr
    _ = _ := by ring

/-- The integral of `F_lin` along a vertical segment where `αy ≥ L`. -/
lemma n76_Fl_int (Fm : ℂ) {α p q L : ℝ} (hp : L ≤ α * p) (hq : L ≤ α * q) :
    ‖∫ y in p..q, Fm * cexp ((((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α) *
      (((1 / 2 : ℝ) : ℂ) + y * I))‖ ≤ 2 * ‖Fm‖ * Real.exp (-(2 * π * L)) * |q - p| := by
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
  have hy' : L ≤ α * y := by
    have hmem : y ∈ uIcc p q := uIoc_subset_uIcc hy
    rw [Set.mem_uIcc] at hmem
    rcases le_total 0 α with ha | ha
    · rcases hmem with h | h
      · nlinarith [mul_le_mul_of_nonneg_left h.1 ha]
      · nlinarith [mul_le_mul_of_nonneg_left h.1 ha]
    · rcases hmem with h | h
      · nlinarith [mul_le_mul_of_nonpos_left h.2 ha]
      · nlinarith [mul_le_mul_of_nonpos_left h.2 ha]
  refine (n76_Fl_norm Fm α y).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  nlinarith [mul_le_mul_of_nonneg_left hy' (by positivity : (0 : ℝ) ≤ 2 * π)]

/-- The bound for the difference from Lemma P300 (b) and P302 (d), (e): far from `0`. -/
lemma n76_far {m : ℕ} {ζ : ℂ} {K t₁ : ℝ} (hb : z10_HB m ζ K t₁) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ t₁) (hT : 0 < (m : ℝ) ^ 2 * t) {z : ℂ} (hz : ‖z‖ = 1) (hK : 0 ≤ K) (α : ℝ)
    {y : ℝ} (hy : |(m : ℝ) ^ 2 * t * y| ≤ 3) :
    ‖z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) - n76_Fm m ζ z *
        cexp ((((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α) * (((1 / 2 : ℝ) : ℂ) + y * I))‖ ≤
      K * Real.exp (1 / 2 + (3 * ((m : ℝ) ^ 2 * t * y) ^ 2 / 4 -
        2 * π * α * ((m : ℝ) ^ 2 * t * y)) / ((m : ℝ) ^ 2 * t)) +
      2 * ‖n76_Fm m ζ z‖ * Real.exp (-(2 * π * α * y)) := by
  set T := (m : ℝ) ^ 2 * t with hTd
  refine (norm_sub_le _ _).trans (add_le_add ?_ (n76_Fl_norm _ α y))
  have h := hb t ht ht1 z hz α (((1 / 2 : ℝ) : ℂ) + y * I) (by norm_num)
    (by rw [n76_line_im]; exact hy)
  have e1 : (((1 / 2 : ℝ) : ℂ) + y * I).re = 1 / 2 := by simp
  rw [e1, n76_line_im, ← hTd] at h
  refine h.trans ?_
  gcongr
  have hU := z10_U_le_self (s := T * (1 / 2)) (by positivity)
  rw [div_le_iff₀ hT, add_mul, div_mul_cancel₀ _ hT.ne']
  linarith

/-- **The block `j = 0`**: `F_z(0) = F_{[m]}(z; ζ) + O(t)`. -/
theorem n76_F0 {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ z : ℂ, ‖z‖ = 1 → ∀ α : ℝ,
      ‖z10_F m ζ t z α ((0 : ℕ) : ℂ) - n76_Fm m ζ z‖ ≤ C * t := by
  obtain ⟨C₁, hC₁⟩ := z10_P300b hodd hζ
  obtain ⟨Ca, hCa⟩ := z10_a_bound hodd hζ
  refine ⟨m * (|Ca| * (2 * |C₁|)), 1 / (|C₁| + 1), by positivity,
    fun t ht htt z hz α ↦ ?_⟩
  have hrep : ∀ r ∈ range m, ∃ E : ℂ, ‖E‖ ≤ C₁ * t ∧
      z8_f m ζ t r 0 = z8_a m ζ r 0 * cexp E := fun r hr ↦ by
    obtain ⟨E, hE, hf⟩ := hC₁ t ht r (mem_range.1 hr) 0 (by simp) (by simp)
    refine ⟨E, hE, ?_⟩
    rw [hf]; simp [z8_U_zero]
  choose! E hE hf using hrep
  have hE1 : ∀ r ∈ range m, ‖E r‖ ≤ 1 := fun r hr ↦ by
    refine (hE r hr).trans ?_
    rw [le_div_iff₀ (by positivity)] at htt
    nlinarith [le_abs_self C₁, abs_nonneg C₁]
  have e : z10_F m ζ t z α ((0 : ℕ) : ℂ) - n76_Fm m ζ z =
      ∑ r ∈ range m, z ^ r * z8_a m ζ r 0 * (cexp (E r) - 1) := by
    rw [← n76_S_zero hodd hζ z, n76_S, z10_F]
    simp only [Nat.cast_zero, mul_zero, Complex.exp_zero, one_mul]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [hf r hr]; ring
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ r ∈ range m, ‖z ^ r * z8_a m ζ r 0 * (cexp (E r) - 1)‖ ≤
      |Ca| * (2 * (|C₁| * t)) := fun r hr ↦ by
    rw [norm_mul, norm_mul, norm_pow, hz, one_pow, one_mul]
    gcongr
    · exact (hCa r (mem_range.1 hr) 0 (by simp) (by simp)).trans (le_abs_self _)
    · refine (Complex.norm_exp_sub_one_le (hE1 r hr)).trans ?_
      gcongr
      exact (hE r hr).trans (by gcongr; exact le_abs_self _)
  refine (sum_le_sum this).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- `y ∈ Ι 0 b` gives `|y| ≤ |b|` and `by ≥ 0`. -/
lemma n76_mem_uIoc {b y : ℝ} (hy : y ∈ Ι 0 b) : |y| ≤ |b| ∧ 0 ≤ b * y := by
  rcases le_total 0 b with hb | hb
  · rw [uIoc_of_le hb] at hy
    rw [abs_of_pos hy.1, abs_of_nonneg hb]
    exact ⟨hy.2, mul_nonneg hb hy.1.le⟩
  · rw [uIoc_of_ge hb] at hy
    rw [abs_of_nonpos hy.2, abs_of_nonpos hb]
    exact ⟨by linarith [hy.1], mul_nonneg_of_nonpos_of_nonpos hb hy.2⟩

set_option maxHeartbeats 800000 in
-- one context for the three pieces
/-- **The differences on the three vertical pieces.** For `0 < |α| ≤ ½`, a height `c` with
`αc > 0`, `|c| ≤ 3` and `3c²/4 − 2παc ≤ M₀ − c₀` (`c₀ > 0`): with `T = m²t`, `η = 1/(10T)`,
`D(y) = F_z(½ + iy) − F_{[m]}(z; ζ)e^{λ(½+iy)}`:
`|∫_0^{c/T} D| ≤ CT(1 + e^{M₀/T})`, `|∫_{−η}^0 DK| ≤ CT`, `|∫_0^η D(K + 1)| ≤ CT`. -/
theorem n76_vdiff {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (z : ℂ)
    (hz : ‖z‖ = 1) {α : ℝ} (hα : |α| ≤ 1 / 2) (hα0 : α ≠ 0) {c M₀ c₀ : ℝ} (hαc : 0 < α * c)
    (hc3 : |c| ≤ 3) (hc₀ : 0 < c₀) (hμ : 3 * c ^ 2 / 4 - 2 * π * α * c ≤ M₀ - c₀) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖∫ y in (0 : ℝ)..(c / ((m : ℝ) ^ 2 * t)),
          (z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) - n76_Fm m ζ z *
            cexp ((((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α) * (((1 / 2 : ℝ) : ℂ) + y * I)))‖ ≤
        C * ((m : ℝ) ^ 2 * t) * (1 + Real.exp (M₀ / ((m : ℝ) ^ 2 * t))) ∧
      ‖∫ y in (-(1 / (10 * ((m : ℝ) ^ 2 * t))))..0,
          (z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) - n76_Fm m ζ z *
            cexp ((((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α) * (((1 / 2 : ℝ) : ℂ) + y * I))) *
          sumKer (((1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ C * ((m : ℝ) ^ 2 * t) ∧
      ‖∫ y in (0 : ℝ)..(1 / (10 * ((m : ℝ) ^ 2 * t))),
          (z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) - n76_Fm m ζ z *
            cexp ((((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α) * (((1 / 2 : ℝ) : ℂ) + y * I))) *
          (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1)‖ ≤ C * ((m : ℝ) ^ 2 * t) := by
  have hm := hodd.pos
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hπ := Real.pi_gt_three
  obtain ⟨δ, Cp, t₀p, hδ, ht₀p, hpt⟩ := n76_pt hodd hζ z hz
  obtain ⟨K, t₁, hK, ht₁, hb⟩ := z10_bound_F hodd hζ
  set Fm := n76_Fm m ζ z with hFmd
  set F0 := ‖Fm‖ with hF0d
  have hF0 : 0 ≤ F0 := norm_nonneg _
  set a := |α| with had
  have ha : 0 < a := abs_pos.2 hα0
  have hc0 : c ≠ 0 := by rintro rfl; simp at hαc
  set yc := min (min δ (π * a)) |c| with hycd
  have hyc : 0 < yc := lt_min (lt_min hδ (by positivity)) (abs_pos.2 hc0)
  have hycδ : yc ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hycα : yc ≤ π * a := (min_le_left _ _).trans (min_le_right _ _)
  have hyc₀ : yc ≤ |c| := min_le_right _ _
  set D1 := 5 / 4 * π * a * yc with hD1d
  set D2 := 2 * π * a * yc with hD2d
  have hD1 : 0 < D1 := by positivity
  have hD2 : 0 < D2 := by positivity
  set A1 := |Cp| * Real.exp (1 / 2) * (1 + 4 / (π * a)) ^ 2 with hA1d
  set P := 4 * K * Real.exp (1 / 2) / D1 ^ 2 + 8 * F0 / D2 ^ 2 with hPd
  set Q := 4 * K * Real.exp (1 / 2) / c₀ ^ 2 with hQd
  set A2 := |Cp| * Real.exp (1 / 2) + (K + 2 * F0) * Real.exp (1 / 2) / δ ^ 2 with hA2d
  have hA1 : 0 ≤ A1 := by positivity
  have hP : 0 ≤ P := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  refine ⟨2 * A1 / (π * a) + 3 * P + 3 * Q + 50 * A2, min (min t₀p t₁) (1 / (m : ℝ) ^ 2),
    lt_min (lt_min ht₀p ht₁) (by positivity), fun t ht htt ↦ ?_⟩
  have htp : t ≤ t₀p := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht1 : t ≤ t₁ := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htm : t ≤ 1 / (m : ℝ) ^ 2 := htt.trans (min_le_right _ _)
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT : 0 < T := by positivity
  have hT1 : T ≤ 1 := by rw [le_div_iff₀ hm2] at htm; rw [hTd]; linarith
  set E := Real.exp (M₀ / T) with hEd
  have hE : 0 < E := Real.exp_pos _
  have hC0 : 0 ≤ 2 * A1 / (π * a) + 3 * P + 3 * Q := by positivity
  -- the two pointwise inputs
  have hnear : ∀ y : ℝ, |T * y| ≤ δ →
      ‖z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) - Fm *
        cexp ((((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α) * (((1 / 2 : ℝ) : ℂ) + y * I))‖ ≤
      Cp * T * (1 + |y|) ^ 2 * Real.exp (1 / 2 + 3 * T * y ^ 2 / 4 - 2 * π * α * y) :=
    fun y hy ↦ hpt t ht htp α hα y hy
  have hfar : ∀ y : ℝ, |T * y| ≤ 3 →
      ‖z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) - Fm *
        cexp ((((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α) * (((1 / 2 : ℝ) : ℂ) + y * I))‖ ≤
      K * Real.exp (1 / 2 + (3 * (T * y) ^ 2 / 4 - 2 * π * α * (T * y)) / T) +
        2 * F0 * Real.exp (-(2 * π * α * y)) :=
    fun y hy ↦ n76_far hb ht ht1 hT hz hK.le α hy
  -- the kernel pieces
  have hker : ∀ y : ℝ, |y| ≤ 1 / (10 * T) → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-(2 * π * |y|)) →
      ‖(z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) - Fm *
        cexp ((((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α) * (((1 / 2 : ℝ) : ℂ) + y * I))) * k‖ ≤
      25 * A2 * T * Real.exp (-(1 / 2 * |y|)) + 0 := fun y hy k hk ↦ by
    have hTy : |T * y| ≤ 1 / 10 := by
      rw [abs_mul, abs_of_pos hT]
      rw [le_div_iff₀ (by positivity)] at hy; linarith
    have hW := n76_W34_pt hT hT1 hδ hK.le hF0 hα hTy (hnear y) (hfar y (by linarith))
    have hpe := n76_poly_exp (a := 1) one_pos (abs_nonneg y)
    rw [norm_mul, add_zero]
    calc _ ≤ ‖z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) - Fm *
          cexp ((((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α) * (((1 / 2 : ℝ) : ℂ) + y * I))‖ *
            Real.exp (-(2 * π * |y|)) := by gcongr
      _ ≤ A2 * T * (1 + |y|) ^ 2 * Real.exp (-|y|) := hW
      _ = A2 * T * ((1 + |y|) ^ 2 * Real.exp (-(1 * |y|))) := by rw [one_mul]; ring
      _ ≤ A2 * T * ((1 + 4 / 1) ^ 2 * Real.exp (-(1 / 2 * |y|))) := by gcongr
      _ = _ := by ring
  have hη0 : 0 < 1 / (10 * T) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · -- the segment from `½` to `½ + ic/T`
    have hg : ∀ y ∈ Ι 0 (c / T), ‖z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) - Fm *
        cexp ((((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α) * (((1 / 2 : ℝ) : ℂ) + y * I))‖ ≤
        A1 * T * Real.exp (-(π * a / 2 * |y|)) +
          (K * Real.exp (1 / 2) * (4 * T ^ 2 / D1 ^ 2 + E * (4 * T ^ 2 / c₀ ^ 2)) +
            2 * F0 * (4 * T ^ 2 / D2 ^ 2)) := fun y hy ↦ by
      obtain ⟨hy1, hy2⟩ := n76_mem_uIoc hy
      have hTy : |T * y| ≤ |c| := by
        rw [abs_mul, abs_of_pos hT]
        rw [abs_div, abs_of_pos hT, le_div_iff₀ hT] at hy1; linarith
      have hcy : 0 ≤ c * y := by
        have : c / T * y = (c * y) / T := by ring
        rw [this] at hy2
        exact (div_nonneg_iff.1 hy2).elim (fun h ↦ h.1) (fun h ↦ by linarith [h.2])
      have hαy : 0 ≤ α * y := by nlinarith [mul_nonneg (sq_nonneg α) hcy]
      have hW := n76_W1_pt (y₀ := c) (yc := yc) hT hK.le hF0 hα0 hc₀ hyc hycδ hycα hyc₀ hαy
        hαc hTy hμ (hnear y) (hfar y (hTy.trans hc3))
      refine hW.trans_eq ?_
      simp only [A1, D1, D2, E, a]
    have h1 := n76_int_bound (a := π * a / 2) (b := c / T) (by positivity)
      (by positivity : 0 ≤ A1 * T) hg
    refine h1.trans ?_
    have e1 : A1 * T / (π * a / 2) = 2 * A1 / (π * a) * T := by field_simp
    have e2 : (K * Real.exp (1 / 2) * (4 * T ^ 2 / D1 ^ 2 + E * (4 * T ^ 2 / c₀ ^ 2)) +
        2 * F0 * (4 * T ^ 2 / D2 ^ 2)) * |c / T| = |c| * T * (P + Q * E) := by
      rw [abs_div, abs_of_pos hT]; simp only [P, Q]; field_simp; ring
    rw [e1, e2]
    have h3 : |c| * T * (P + Q * E) ≤ 3 * T * (P + Q * E) := by gcongr
    have h4 : 0 ≤ (2 * A1 / (π * a) + 3 * P) * T * E := by positivity
    have h5 : 0 ≤ 50 * A2 * T * (1 + E) := by positivity
    have h6 : 0 ≤ 3 * Q * T := by positivity
    nlinarith
  · -- the kernel piece below
    rw [intervalIntegral.integral_symm, norm_neg]
    have h1 := n76_int_bound (a := 1 / 2) (b := -(1 / (10 * T))) (A := 25 * A2 * T) (R := 0)
      (by norm_num) (by positivity) fun y hy ↦ by
        obtain ⟨hy1, hy2⟩ := n76_mem_uIoc hy
        have hy0 : y ≤ 0 := by nlinarith
        rw [abs_neg, abs_of_pos hη0] at hy1
        exact hker y hy1 _ (n76_ker_neg hy0)
    refine h1.trans ?_
    have h5 : 0 ≤ (2 * A1 / (π * a) + 3 * P + 3 * Q) * T := by positivity
    rw [zero_mul, add_zero]
    linarith
  · -- the kernel piece above
    have h1 := n76_int_bound (a := 1 / 2) (b := 1 / (10 * T)) (A := 25 * A2 * T) (R := 0)
      (by norm_num) (by positivity) fun y hy ↦ by
        obtain ⟨hy1, hy2⟩ := n76_mem_uIoc hy
        have hy0 : 0 ≤ y := by nlinarith
        rw [abs_of_pos hη0] at hy1
        exact hker y hy1 _ (n76_ker1_pos hy0)
    refine h1.trans ?_
    have h5 : 0 ≤ (2 * A1 / (π * a) + 3 * P + 3 * Q) * T := by positivity
    rw [zero_mul, add_zero]
    linarith

/-- `K(½ + iy) + 1 = −K(½ − iy)`. -/
lemma n76_ker_reflect (y : ℝ) :
    sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1 = -sumKer (((1 / 2 : ℝ) : ℂ) + (-y : ℝ) * I) := by
  rw [sumKer, sumKer, exp_two_pi_I_of_re_half (n76_line_re y),
    exp_two_pi_I_of_re_half (n76_line_re (-y)), n76_line_im, n76_line_im]
  set e := Real.exp (-(2 * π * y)) with he
  have hp : 0 < e := Real.exp_pos _
  have e2 : Real.exp (-(2 * π * -y)) = e⁻¹ := by rw [he, ← Real.exp_neg]; ring_nf
  rw [e2]
  have h1 : (1 : ℂ) + e ≠ 0 := by exact_mod_cast (show (1 : ℝ) + e ≠ 0 by positivity)
  have h3 : (e : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  rw [show -(e : ℂ) - 1 = -(1 + e) by ring,
    show -(e : ℂ)⁻¹ - 1 = -((1 + e) / e) by rw [add_div, div_self h3, one_div]; ring,
    inv_neg, inv_neg, inv_div]
  field_simp
  ring

/-- **The second linear model**, with the kernel `K + 1`: for `e^λ ≠ 1`, `η > 0`,
`−i∫_{−η}^{η} e^{λ(½+iy)}(K(½ + iy) + 1) dy = e^λ/(1 − e^λ) − e^λ(B′ − T′)/(e^{−λ} − 1)`, with
`B′`, `T′` the horizontal sides of `n76_lin` for `−λ`. -/
theorem n76_lin2 {lam : ℂ} (hl : cexp lam ≠ 1) {η : ℝ} (hη : 0 < η) :
    -I * ∫ y : ℝ in (-η)..η, cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) *
        (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1) =
      cexp lam / (1 - cexp lam) - cexp lam *
        (((∫ x : ℝ in (1 / 2 : ℝ)..(3 / 2), cexp (-lam * (x + (-η : ℝ) * I)) *
            sumKer (x + (-η : ℝ) * I)) -
          ∫ x : ℝ in (1 / 2 : ℝ)..(3 / 2), cexp (-lam * (x + η * I)) * sumKer (x + η * I)) /
          (cexp (-lam) - 1)) := by
  have hl' : cexp (-lam) ≠ 1 := by
    rw [Complex.exp_neg]; intro h
    exact hl (by rw [← inv_inv (cexp lam), h, inv_one])
  have h := n76_lin hl' hη
  set S := (∫ x : ℝ in (1 / 2 : ℝ)..(3 / 2), cexp (-lam * (x + (-η : ℝ) * I)) *
      sumKer (x + (-η : ℝ) * I)) -
    ∫ x : ℝ in (1 / 2 : ℝ)..(3 / 2), cexp (-lam * (x + η * I)) * sumKer (x + η * I)
  have e1 : (∫ y : ℝ in (-η)..η, cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) *
      (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1)) = -(cexp lam * ∫ y : ℝ in (-η)..η,
        cexp (-lam * (((1 / 2 : ℝ) : ℂ) + y * I)) * sumKer (((1 / 2 : ℝ) : ℂ) + y * I)) := by
    set f : ℝ → ℂ := fun u ↦ -(cexp (lam * (((1 / 2 : ℝ) : ℂ) + (-u : ℝ) * I)) *
      sumKer (((1 / 2 : ℝ) : ℂ) + u * I)) with hfd
    have e2 : (∫ y : ℝ in (-η)..η, cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) *
        (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1)) = ∫ y : ℝ in (-η)..η, f (-y) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp only [hfd, neg_neg]
      rw [n76_ker_reflect]; ring
    have hc := intervalIntegral.integral_comp_neg (a := -η) (b := η) f
    rw [neg_neg] at hc
    rw [e2, hc, hfd, intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [e1]
  have hne : cexp lam ≠ 0 := Complex.exp_ne_zero _
  have hd1 : 1 - cexp lam ≠ 0 := fun h' ↦ hl (by linear_combination -h')
  have hd2 : 1 - cexp (-lam) ≠ 0 := fun h' ↦ hl' (by linear_combination -h')
  have hd3 : cexp (-lam) - 1 ≠ 0 := sub_ne_zero.2 hl'
  have hinv : cexp (-lam) = (cexp lam)⁻¹ := Complex.exp_neg lam
  have key : -I * -(cexp lam * ∫ y : ℝ in (-η)..η,
      cexp (-lam * (((1 / 2 : ℝ) : ℂ) + y * I)) * sumKer (((1 / 2 : ℝ) : ℂ) + y * I)) =
      -(cexp lam * (cexp (-lam) / (1 - cexp (-lam)) + S / (cexp (-lam) - 1))) := by
    rw [← h]; ring
  rw [key]
  have e3 : cexp lam * (cexp (-lam) / (1 - cexp (-lam))) = -(cexp lam / (1 - cexp lam)) := by
    have hd4 : cexp lam - 1 ≠ 0 := sub_ne_zero.2 hl
    rw [hinv]
    have : (1 : ℂ) - (cexp lam)⁻¹ = (cexp lam - 1) / cexp lam := by field_simp
    rw [this]
    field_simp
    ring
  linear_combination (-1 : ℂ) * e3

/-- `λ = log 2 + 2πiα`: `|e^λ| = 2`, `|e^λ − 1| ≥ 1`. -/
lemma n76_lam_facts (α : ℝ) :
    ‖cexp (((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α)‖ = 2 ∧
      1 ≤ ‖cexp (((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α) - 1‖ := by
  have h : ‖cexp (((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α)‖ = 2 := by
    rw [Complex.norm_exp, Complex.add_re, Complex.ofReal_re,
      show (2 * π * I * (α : ℂ)).re = 0 by simp, add_zero, Real.exp_log (by norm_num)]
  refine ⟨h, ?_⟩
  have := norm_sub_norm_le (cexp (((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α)) 1
  rw [h, norm_one] at this
  linarith

/-- `μ = −λ`: `|e^{−λ}| = ½`, `|e^{−λ} − 1| ≥ ½`. -/
lemma n76_lam_facts_neg (α : ℝ) :
    ‖cexp (-(((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α))‖ = 1 / 2 ∧
      1 / 2 ≤ ‖cexp (-(((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α)) - 1‖ := by
  have h : ‖cexp (-(((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α))‖ = 1 / 2 := by
    rw [Complex.exp_neg, norm_inv, (n76_lam_facts α).1]; norm_num
  refine ⟨h, ?_⟩
  have := norm_sub_norm_le 1 (cexp (-(((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α)))
  rw [h, norm_one, norm_sub_rev] at this
  linarith

end MockTheta.N76
