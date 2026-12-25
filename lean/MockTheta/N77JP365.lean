module

public import MockTheta.N76RP365
import Mathlib.Tactic

/-!
# v270 Lemma P365 with `|s| ≥ 2.2` on both sides of `w₀`

The certificate `n76_r_good_all` of `MockTheta.N76RCert` (direction `d = (−589 + 300i)/661`,
the line `w₀ + sd` checked for `1 ≤ s ≤ 2.65` and `w₀ − sd` for `1 ≤ s ≤ 2.9`) with a contour
that differs from that of `MockTheta.N76RP365` only above `w₀`: the line goes up to `s = 2.2`
(the height `Im w₀ + 2.2·300/661 ∈ [0.998, 1.30]`), and the left ray starts there. On that ray
(`Re w ≤ −2`, `Im w ≥ 0.998`) going left, `Im(−V′) = Im w − 2π(1 − a) + arg(1 + e^w) ≥ 0.43` and
`Re(−V′) = Re w + log|1 + e^w| < 0`, so `Im D` grows at least at the rate `1/20` from its value
`≥ 2.2/20` at the corner, and `Re D` does not grow. Below `w₀` the line reaches `s = −sR` with
`sR = (Im w₀ + 1)·661/300 ≥ 2.203`. No new kernel certificate is needed.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N76 MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N49
  MockTheta.N51 MockTheta.N53 MockTheta.N54 MockTheta.N62 MockTheta.N67 QSeries.Analytic

/-- The parameters of the four vertices: `2.2`, `1/50`, `−1/50`, `−sR`. -/
def n77_jj_sv (a : ℝ) : ℕ → ℝ
  | 0 => 11 / 5
  | 1 => 1 / 50
  | 2 => -(1 / 50)
  | _ => -n76_r_sR a

/-- The four vertices `w₀ + s_i d`. -/
def n77_jj_p (a : ℝ) (i : ℕ) : ℂ := n76_r_w0 a + (n77_jj_sv a i : ℂ) * n76_r_d

lemma n77_jj_p_seg (a : ℝ) (i : ℕ) (τ : ℝ) :
    n77_jj_p a i + τ * (n77_jj_p a (i + 1) - n77_jj_p a i) =
      n76_r_w0 a + ((n77_jj_sv a i + τ * (n77_jj_sv a (i + 1) - n77_jj_sv a i) : ℝ) : ℂ) *
        n76_r_d := by
  simp only [n77_jj_p]; push_cast; ring

lemma n77_jj_im_lt : (0.3 : ℝ) + 11 / 5 * (300 / 661) < π - 1.8 := by
  have := Real.pi_gt_d2; norm_num at this ⊢; linarith

/-- The points of the line through `w₀` for `−sR ≤ s ≤ 2.2`. -/
lemma n77_jj_line {a : ℝ} (h0 : 0.95 ≤ a) (h1 : a ≤ 1) {s : ℝ}
    (hs0 : -n76_r_sR a ≤ s) (hs1 : s ≤ 11 / 5) :
    n76_h_geo (π / 3) (n76_r_w0 a + s * n76_r_d) ∧
      1 / 20 * min (‖n76_r_w0 a + s * n76_r_d - n76_r_w0 a‖ ^ 2)
        ‖n76_r_w0 a + s * n76_r_d - n76_r_w0 a‖ ≤ (n76_r_D a (n76_r_w0 a + s * n76_r_d)).im ∧
      (n76_r_D a (n76_r_w0 a + s * n76_r_d)).re ≤ 0 ∧
      -1 ≤ (n76_r_w0 a + s * n76_r_d).im ∧ (n76_r_w0 a + s * n76_r_d).im < π - 1.8 := by
  have hg := n76_r_good_all h0 h1
  have hpi := Real.pi_gt_three
  have hw0 := n76_r_w0_im_nonneg h0 h1
  have hlt := n77_jj_im_lt
  have hg' := hg
  obtain ⟨⟨r1, r2, i1, i2⟩, -, hL, hR, -⟩ := hg'
  unfold n76_r_sR at hs0
  have him : (n76_r_w0 a + s * n76_r_d).im = (n76_r_w0 a).im + s * (300 / 661) := by
    simp [n76_r_d_im]
  have hnorm : ‖n76_r_w0 a + s * n76_r_d - n76_r_w0 a‖ = |s| := by
    rw [add_sub_cancel_left, n76_r_norm_smul_d]
  have hup : (n76_r_w0 a + s * n76_r_d).im < π - 1.8 := by rw [him]; nlinarith
  have hdn : -1 ≤ (n76_r_w0 a + s * n76_r_d).im := by rw [him]; nlinarith
  refine ⟨⟨by linarith, by linarith, fun h ↦ by exfalso; linarith⟩, ?_⟩
  rw [hnorm]
  rcases le_total 1 s with h | h
  · obtain ⟨k1, k2⟩ := hL s h (by linarith)
    refine ⟨le_trans ?_ k1, k2, hdn, hup⟩
    rw [abs_of_nonneg (by linarith)]
    have := min_le_right (s ^ 2) s
    linarith
  rcases le_total s (-1) with h' | h'
  · obtain ⟨k1, k2⟩ := hR (-s) (by linarith) (by nlinarith)
    have e : n76_r_w0 a + ((-s : ℝ) : ℂ) * -n76_r_d = n76_r_w0 a + s * n76_r_d := by
      push_cast; ring
    rw [e] at k1 k2
    refine ⟨le_trans ?_ k1, k2, hdn, hup⟩
    rw [sq_abs, abs_of_nonpos (by linarith)]
    have := min_le_right (s ^ 2) (-s)
    linarith
  · obtain ⟨k1, k2⟩ := n76_r_core h0 h1 hg ⟨h', h⟩
    refine ⟨le_trans ?_ k1, k2, hdn, hup⟩
    rw [sq_abs]
    have := min_le_left (s ^ 2) |s|
    linarith

lemma n77_jj_p0_re {a : ℝ} (h0 : 0.95 ≤ a) (h1 : a ≤ 1) : (n77_jj_p a 0).re ≤ -2 := by
  obtain ⟨⟨r1, r2, i1, i2⟩, -⟩ := n76_r_good_all h0 h1
  simp [n77_jj_p, n77_jj_sv, n76_r_d_re]; linarith

lemma n77_jj_p0_im (a : ℝ) :
    (n77_jj_p a 0).im = (n76_r_w0 a).im + 11 / 5 * (300 / 661) := by
  simp [n77_jj_p, n77_jj_sv, n76_r_d_im]

/-- The left ray `p₀ − t`, `t ≥ 0`, from the upper end `p₀ = w₀ + 2.2d` of the line. -/
lemma n77_jj_left {a : ℝ} (h0 : 0.95 ≤ a) (h1 : a ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖n77_jj_p a 0 - t - n76_r_w0 a‖ / 20 ≤ (n76_r_D a (n77_jj_p a 0 - t)).im ∧
      (n76_r_D a (n77_jj_p a 0 - t)).re ≤ 0 := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have hw0 := n76_r_w0_im_nonneg h0 h1
  have hlt := n77_jj_im_lt
  obtain ⟨⟨r1, r2, i1, i2⟩, -⟩ := n76_r_good_all h0 h1
  set P := n77_jj_p a 0 with hPdef
  have hPre := n77_jj_p0_re h0 h1
  have hPim := n77_jj_p0_im a
  rw [← hPdef] at hPre hPim
  have hP : ∀ t : ℝ, (P - t).re = P.re - t ∧ (P - t).im = P.im := by
    intro t; constructor <;> simp
  -- the corner, from the line at `s = 2.2`
  obtain ⟨-, c1, c2, -, -⟩ := n77_jj_line h0 h1 (s := 11 / 5)
    (by unfold n76_r_sR; nlinarith) le_rfl
  have hPe : n76_r_w0 a + ((11 / 5 : ℝ) : ℂ) * n76_r_d = P := by
    simp only [hPdef, n77_jj_p, n77_jj_sv]
  rw [hPe] at c1 c2
  have hPn : ‖P - n76_r_w0 a‖ = 11 / 5 := by
    rw [← hPe, add_sub_cancel_left, n76_r_norm_smul_d]; norm_num
  rw [hPn] at c1
  have hmin : min ((11 / 5 : ℝ) ^ 2) (11 / 5) = 11 / 5 := min_eq_right (by norm_num)
  rw [hmin] at c1
  have hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t : ℝ ↦ n51_gV a (P - t))
      (-n51_gV1 a (P - t)) t := by
    intro t _
    have hs : |(P - t).im| < π := by
      rw [(hP t).2, abs_lt]; constructor <;> linarith
    have hc : HasDerivAt (fun z : ℂ ↦ P - z) (-1) (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).const_sub P
    have := ((n51_gV_hasDeriv a hs).comp (t : ℂ) hc).comp_ofReal
    simpa using this
  have hlog : ∀ t : ℝ, 0 ≤ t → ‖Complex.log (1 + cexp (P - t))‖ ≤ 1 / 4 := by
    intro t ht
    have he : ‖cexp (P - t)‖ ≤ 1 / 7 := by
      rw [Complex.norm_exp, (hP t).1]
      have : Real.exp (P.re - t) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
      refine this.trans ?_
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have h2 : (2 : ℝ) = 1 + 1 := by norm_num
      rw [h2, Real.exp_add]
      have := Real.exp_one_gt_d9
      nlinarith
    have := Complex.norm_log_one_add_half_le_self (z := cexp (P - t)) (by linarith)
    linarith
  have hpa : π * (1 - a) ≤ 3.15 * 0.05 := by nlinarith
  have hray := n76_r_ray hderiv
    (fun t ht ↦ by
      have hl := (Complex.abs_im_le_norm _).trans (hlog t ht)
      rw [abs_le] at hl
      rw [neg_im, n76_r_V1_im, (hP t).2]
      nlinarith [hl.1])
    (fun t ht ↦ by
      have hl := (Complex.abs_re_le_norm _).trans (hlog t ht)
      rw [abs_le] at hl
      rw [neg_re, n76_r_V1_re, (hP t).1]
      nlinarith [hl.2])
    t ht
  simp only [ofReal_zero, sub_zero] at hray
  obtain ⟨k1, k2⟩ := hray
  have hd : n76_r_D a (P - t) = n76_r_D a P + (n51_gV a (P - t) - n51_gV a P) := by
    unfold n76_r_D; ring
  rw [hd, add_im, add_re]
  have htri : ‖P - t - n76_r_w0 a‖ ≤ ‖P - n76_r_w0 a‖ + t := by
    have := norm_sub_le (P - n76_r_w0 a) (t : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] at this
    convert this using 2; ring
  rw [hPn] at htri
  constructor <;> linarith

lemma n77_jj_right {a : ℝ} (h0 : 0.95 ≤ a) (h1 : a ≤ 1) {t : ℝ} (ht : 0 ≤ t)
    (hp3 : (n77_jj_p a 3).im = -1) (hp3re : 7 / 5 ≤ (n77_jj_p a 3).re) :
    1 / 20 * min (‖n77_jj_p a 3 + t - n76_r_w0 a‖ ^ 2) ‖n77_jj_p a 3 + t - n76_r_w0 a‖ ≤
      (n76_r_D a (n77_jj_p a 3 + t)).im ∧ (n76_r_D a (n77_jj_p a 3 + t)).re ≤ 0 := by
  have hright : n77_jj_p a 3 + t = n76_r_PR + (((n77_jj_p a 3).re - 7 / 5 + t : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [n76_r_PR]; ring
    · simp [n76_r_PR, hp3]
  rw [hright]
  set u := (n77_jj_p a 3).re - 7 / 5 + t
  have hu : 0 ≤ u := by simp only [u]; linarith
  obtain ⟨k1, k2⟩ := n76_r_right h1 (n76_r_good_all h0 h1) hu
  refine ⟨le_trans ?_ k1, k2⟩
  have := min_le_right (‖n76_r_PR + u - n76_r_w0 a‖ ^ 2) ‖n76_r_PR + u - n76_r_w0 a‖
  linarith

/-- **Lemma P365** of v270 at one `a`, with parts (ii) and (iii) for the contour. -/
theorem n77_jj_P365_at {a : ℝ} (h0 : 0.95 ≤ a) (h1 : a ≤ 1) :
    |(Complex.log (n76_h_W1 a)).im| ≤ π - 2 / 25 ∧
    ∃ n j : ℕ, ∃ p : ℕ → ℂ, ∃ d : ℂ, n76_h_shape (n76_h_W1 a) d n j p ∧
      (∀ w, n76_h_onC n p w → n76_h_geo (π / 3) w ∧
        1 / 20 * min (‖w - Complex.log (n76_h_W1 a)‖ ^ 2) ‖w - Complex.log (n76_h_W1 a)‖ ≤
          (n51_gV a w - n51_gV a (Complex.log (n76_h_W1 a))).im ∧
        (n51_gV a w - n51_gV a (Complex.log (n76_h_W1 a))).re ≤ 0) ∧
      (∃ ηL : ℝ, ηL < π - 1.8 ∧ ∀ w, n76_h_onC n p w → -1 ≤ w.im ∧ w.im ≤ ηL) ∧
      ∀ s ∈ Icc (-(11 / 5) : ℝ) (11 / 5), n76_h_onC n p (Complex.log (n76_h_W1 a) + s * d) := by
  have hg := n76_r_good_all h0 h1
  obtain ⟨⟨r1, r2, i1, i2⟩, -⟩ := hg
  have hw0 := n76_r_w0_im_nonneg h0 h1
  have hpi := Real.pi_gt_three
  have hlt := n77_jj_im_lt
  have hW : Complex.log (n76_h_W1 a) = n76_r_w0 a := rfl
  have hsR1 : 11 / 5 ≤ n76_r_sR a := by unfold n76_r_sR; nlinarith
  have hsR2 : n76_r_sR a ≤ 3 := by unfold n76_r_sR; nlinarith
  have hsv : ∀ i, n77_jj_sv a i ∈ Icc (-n76_r_sR a) (11 / 5) := by
    intro i
    match i with
    | 0 => exact ⟨by simp only [n77_jj_sv]; linarith, le_rfl⟩
    | 1 => exact ⟨by simp only [n77_jj_sv]; linarith, by simp only [n77_jj_sv]; norm_num⟩
    | 2 => exact ⟨by simp only [n77_jj_sv]; linarith, by simp only [n77_jj_sv]; norm_num⟩
    | i + 3 => exact ⟨le_rfl, by simp only [n77_jj_sv]; linarith⟩
  have hp3 : (n77_jj_p a 3).im = -1 := by
    simp [n77_jj_p, n77_jj_sv, n76_r_sR, n76_r_d_im]; ring
  have hp3re : 7 / 5 ≤ (n77_jj_p a 3).re := by
    simp [n77_jj_p, n77_jj_sv, n76_r_sR, n76_r_d_re]; nlinarith
  have hp0 := n77_jj_p0_im a
  have hp0re := n77_jj_p0_re h0 h1
  -- every point: part (i), the geometry, and the heights
  have hgood : ∀ w, n76_h_onC 3 (n77_jj_p a) w → (n76_h_geo (π / 3) w ∧
      1 / 20 * min (‖w - n76_r_w0 a‖ ^ 2) ‖w - n76_r_w0 a‖ ≤ (n76_r_D a w).im ∧
      (n76_r_D a w).re ≤ 0) ∧ (-1 ≤ w.im ∧ w.im ≤ (n77_jj_p a 0).im) := by
    rintro w (⟨i, hi, τ, hτ, rfl⟩ | ⟨r, hr, rfl | rfl⟩)
    · rw [n77_jj_p_seg]
      have := n76_r_seg (hsv i) (hsv (i + 1)) hτ
      obtain ⟨k1, k2, k3, k4, -⟩ := n77_jj_line h0 h1 this.1 this.2
      refine ⟨⟨k1, k2, k3⟩, k4, ?_⟩
      rw [hp0]; simp [n76_r_d_im]; nlinarith [this.2]
    · obtain ⟨k1, k2⟩ := n77_jj_left h0 h1 hr
      have him : (n77_jj_p a 0 - r).im = (n77_jj_p a 0).im := by simp
      refine ⟨⟨⟨?_, ?_, fun h ↦ ?_⟩, ?_, k2⟩, ?_, ?_⟩
      · rw [him, hp0]; linarith
      · rw [him, hp0]; linarith
      · exfalso; rw [him, hp0] at h; linarith
      · refine le_trans ?_ k1
        have := min_le_right (‖n77_jj_p a 0 - r - n76_r_w0 a‖ ^ 2)
          ‖n77_jj_p a 0 - r - n76_r_w0 a‖
        linarith
      · rw [him, hp0]; linarith
      · rw [him]
    · obtain ⟨k1, k2⟩ := n77_jj_right h0 h1 hr hp3 hp3re
      have him : (n77_jj_p a 3 + r).im = -1 := by simp [hp3]
      refine ⟨⟨⟨?_, ?_, fun h ↦ ?_⟩, k1, k2⟩, ?_, ?_⟩
      · rw [him]; linarith
      · rw [him]; linarith
      · exfalso; rw [him] at h; linarith
      · rw [him]
      · rw [him, hp0]; linarith
  refine ⟨?_, 3, 1, n77_jj_p a, n76_r_d, ?_, fun w hw ↦ ?_, ⟨(n77_jj_p a 0).im, ?_,
    fun w hw ↦ (hgood w hw).2⟩, ?_⟩
  · rw [hW, abs_le]; constructor <;> linarith
  · refine ⟨by norm_num, by norm_num, ?_, ?_, n76_r_d_norm, by rw [n76_r_d_re]; norm_num,
      by rw [n76_r_d_im]; norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hW]; simp [n77_jj_p, n77_jj_sv]
    · rw [hW]; simp [n77_jj_p, n77_jj_sv]; ring
    · rw [hp0]; linarith
    · rw [hp3]; norm_num
    · rw [hW]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_of_neg (by linarith), abs_of_nonneg hw0]
      linarith
    · intro i hi
      rw [hW, n77_jj_p, add_sub_cancel_left, n76_r_norm_smul_d]
      have := hsv i
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    · rintro w (⟨i, hi, hij, τ, hτ, rfl⟩ | ⟨r, hr, rfl | rfl⟩)
      · rw [hW, n77_jj_p_seg, add_sub_cancel_left, n76_r_norm_smul_d]
        have e0 : n77_jj_sv a 0 = 11 / 5 := rfl
        have e1 : n77_jj_sv a 1 = 1 / 50 := rfl
        have e2 : n77_jj_sv a 2 = -(1 / 50) := rfl
        have e3 : n77_jj_sv a 3 = -n76_r_sR a := rfl
        interval_cases i
        · simp only [zero_add, e0, e1]
          have := n76_r_seg (L := 1 / 50) (U := 11 / 5) (x := 11 / 5) (y := 1 / 50)
            ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩ hτ
          rw [abs_of_nonneg (by linarith [this.1])]; exact this.1
        · exact absurd rfl hij
        · simp only [Nat.reduceAdd, e2, e3]
          have := n76_r_seg (L := -n76_r_sR a) (U := -(1 / 50)) (x := -(1 / 50))
            (y := -n76_r_sR a) ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ hτ
          rw [abs_of_nonpos (by linarith [this.2])]; linarith [this.2]
      · rw [hW]
        refine le_trans ?_ (Complex.abs_im_le_norm _)
        have : (n77_jj_p a 0 - r - n76_r_w0 a).im = 11 / 5 * (300 / 661) := by
          simp [hp0]
        rw [this, abs_of_nonneg (by norm_num)]; norm_num
      · rw [hW]
        refine le_trans ?_ (Complex.abs_im_le_norm _)
        have : (n77_jj_p a 3 + r - n76_r_w0 a).im = -1 - (n76_r_w0 a).im := by
          simp [hp3]
        rw [this, abs_of_nonpos (by linarith)]; linarith
  · rw [hW]; exact (hgood w hw).1
  · rw [hp0]; linarith
  · -- the line `w₀ + sd`, `|s| ≤ 2.2`, lies on the three segments
    intro s hs
    rw [hW]
    obtain ⟨hs0, hs1⟩ := hs
    rcases le_total (1 / 50) s with h | h
    · refine Or.inl ⟨0, by norm_num, (11 / 5 - s) / (11 / 5 - 1 / 50), ⟨?_, ?_⟩, ?_⟩
      · apply div_nonneg <;> linarith
      · rw [div_le_one (by norm_num)]; linarith
      · rw [n77_jj_p_seg]; congr 2; simp only [n77_jj_sv]; push_cast; field_simp; ring
    rcases le_total (-(1 / 50)) s with h' | h'
    · refine Or.inl ⟨1, by norm_num, (1 / 50 - s) / (1 / 25), ⟨?_, ?_⟩, ?_⟩
      · apply div_nonneg <;> linarith
      · rw [div_le_one (by norm_num)]; linarith
      · rw [n77_jj_p_seg]; congr 2; simp only [n77_jj_sv]; push_cast; field_simp; ring
    · have hd : 0 < n76_r_sR a - 1 / 50 := by linarith
      refine Or.inl ⟨2, by norm_num, (-(1 / 50) - s) / (n76_r_sR a - 1 / 50), ⟨?_, ?_⟩, ?_⟩
      · apply div_nonneg <;> linarith
      · rw [div_le_one hd]; linarith
      · have e : -(1 / 50) + (-(1 / 50) - s) / (n76_r_sR a - 1 / 50) *
            (-n76_r_sR a - -(1 / 50)) = s := by
          rw [show -n76_r_sR a - -(1 / 50) = -(n76_r_sR a - 1 / 50) by ring, mul_neg,
            div_mul_cancel₀ _ hd.ne']
          ring
        rw [n77_jj_p_seg]; congr 2; simp only [n77_jj_sv]; rw [e]

/-- **Lemma P365** of v270: for every `a ∈ [0.95, 1]` a contour `C_a` (left ray | the line
through `w₀ = log W₀(a)` in the direction `d` | the ray `r − i`) with (i) `Im D ≥
0.05·min(|w − w₀|², |w − w₀|)` and `Re D ≤ 0` on `C_a`, (ii) `−1 ≤ Im w ≤ η_L < π − 1.8` on
`C_a`, (iii) the line contains `w₀ + sd` for all `|s| ≤ 2.2`.

Scope: the analytic branch `W₀ = n76_h_W1 a`, `D(w) = V(w) − V(w₀)` with `V = n51_gV a`; the
contour is in the form of `MockTheta.N76HCert` (shape conditions `n76_h_shape`, geometry
`n76_h_geo`) and not the text's: one direction `d = (−589 + 300i)/661` (`153.0°`, the text has
`152.4°`–`153.5°` per box), the upper end of the line at `s = 2.2` (height `η_L = Im w₀ + 0.998`,
the text: `η_L = η* + 1`), the lower end at the height `−1` as in the text; the certificate is
`MockTheta.N76RCert` (kernel-checked ball arithmetic). Supersedes `n76_r_P365`.
[formalises: v270 Lemma P365 (for a contour of our own)] -/
theorem n77_jj_P365 : ∀ a ∈ Icc (0.95 : ℝ) 1,
    |(Complex.log (n76_h_W1 a)).im| ≤ π - 2 / 25 ∧
    ∃ n j : ℕ, ∃ p : ℕ → ℂ, ∃ d : ℂ, n76_h_shape (n76_h_W1 a) d n j p ∧
      (∀ w, n76_h_onC n p w → n76_h_geo (π / 3) w ∧
        1 / 20 * min (‖w - Complex.log (n76_h_W1 a)‖ ^ 2) ‖w - Complex.log (n76_h_W1 a)‖ ≤
          (n51_gV a w - n51_gV a (Complex.log (n76_h_W1 a))).im ∧
        (n51_gV a w - n51_gV a (Complex.log (n76_h_W1 a))).re ≤ 0) ∧
      (∃ ηL : ℝ, ηL < π - 1.8 ∧ ∀ w, n76_h_onC n p w → -1 ≤ w.im ∧ w.im ≤ ηL) ∧
      ∀ s ∈ Icc (-(11 / 5) : ℝ) (11 / 5), n76_h_onC n p (Complex.log (n76_h_W1 a) + s * d) :=
  fun _ ha ↦ n77_jj_P365_at ha.1 ha.2

/-- The proposition `n76_h_P365` of `MockTheta.N76HCert` from `n77_jj_P365`. -/
theorem n77_jj_P365_prop : n76_h_P365 := by
  intro a ha
  obtain ⟨h1, n, j, p, d, hs, hC, -, -⟩ := n77_jj_P365 a ha
  exact ⟨h1, n, j, p, d, hs, hC⟩

end MockTheta.N77
