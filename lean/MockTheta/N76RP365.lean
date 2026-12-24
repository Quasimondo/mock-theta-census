module

public import MockTheta.N76RCert
import Mathlib.Tactic

/-!
# v270 Lemma P365 and Theorem 302 without hypotheses

From the kernel-checked certificate (`n76_r_good_all`: at every `a ∈ [0.95, 1]` the checks of
`n76_r_good`) to the proposition `n76_h_P365` of `MockTheta.N76HCert`: the contour
`C_a` = the left ray `r + 1.2i` | the line `w₀ + sd`, `d = (−589 + 300i)/661`, from the height
`1.2` down to the height `−1` | the right ray `r − i`.

* the core `|s| ≤ 1`: `g(s) = V(w₀ + sd)` has `g′(0) = dV′(w₀) = 0` and `g″ = d²V″`, so
  `Im d²V″ ≥ 1/10`, `Re d²V″ ≤ 0` give `Im D ≥ s²/20`, `Re D ≤ 0` (`n76_r_nonneg_of_convex`);
* the line `1 ≤ |s|`: the checks of the certificate;
* the rays, from the corner points `P_L = −2.1 + 1.2i`, `P_R = 1.4 − i` (`n76_r_ray`): on
  `r + 1.2i`, `r ≤ −2.1`, going left `Im(−V′) = 1.2 − 2π(1 − a) + arg(1 + e^w) ≥ 0.68` and
  `Re(−V′) = r + log|1 + e^w| < 0`; on `r − i`, `r ≥ 1.4`, `Im V′ = 1 + 2π(1 − a) − arg(1 + e^w)
  ≥ 1` (as `Im(1 + e^w) < 0`) and `Re V′ = −r − log|1 + e^w| ≤ 0` (as `Re(1 + e^w) ≥ 1`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N49 MockTheta.N51
  MockTheta.N53 MockTheta.N54 MockTheta.N62 MockTheta.N67 QSeries.Analytic

/-! ### Real-variable lemmas -/

lemma n76_r_hasDerivAt_im {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (h : HasDerivAt g g' t) :
    HasDerivAt (fun t ↦ (g t).im) g'.im t := by
  convert (Complex.imCLM.hasFDerivAt).comp_hasDerivAt t h using 1 <;> rfl

lemma n76_r_hasDerivAt_re {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (h : HasDerivAt g g' t) :
    HasDerivAt (fun t ↦ (g t).re) g'.re t := by
  convert (Complex.reCLM.hasFDerivAt).comp_hasDerivAt t h using 1 <;> rfl

/-- `f(0) = f′(0) = 0` and `f″ ≥ 0` on `[−1, 1]` give `f ≥ 0` there. -/
lemma n76_r_nonneg_of_convex {f f1 f2 : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt f (f1 t) t)
    (hf1 : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt f1 (f2 t) t)
    (hf2 : ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ f2 t) (h0 : f 0 = 0) (h10 : f1 0 = 0) :
    ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ f t := by
  have hmono : MonotoneOn f1 (Icc (-1) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht ↦ (hf1 t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hf1 t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hf1 t (Ioo_subset_Icc_self ht)).deriv]
      exact hf2 t (Ioo_subset_Icc_self ht)
  intro t ht
  rcases le_total 0 t with h | h
  · have hm : MonotoneOn f (Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun s hs ↦ (hf s ⟨by linarith [hs.1], hs.2⟩).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact (hf s ⟨by linarith [hs.1], hs.2.le⟩).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hf s ⟨by linarith [hs.1], hs.2.le⟩).deriv, ← h10]
        exact hmono ⟨by norm_num, by norm_num⟩ ⟨by linarith [hs.1], hs.2.le⟩ hs.1.le
    have := hm ⟨le_rfl, zero_le_one⟩ ⟨h, ht.2⟩ h
    rwa [h0] at this
  · have hm : AntitoneOn f (Icc (-1) 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun s hs ↦ (hf s ⟨hs.1, by linarith [hs.2]⟩).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact (hf s ⟨hs.1.le, by linarith [hs.2]⟩).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hf s ⟨hs.1.le, by linarith [hs.2]⟩).deriv, ← h10]
        exact hmono ⟨hs.1.le, by linarith [hs.2]⟩ ⟨by norm_num, by norm_num⟩ hs.2.le
    have := hm ⟨ht.1, h⟩ ⟨by norm_num, le_rfl⟩ h
    rwa [h0] at this

/-- Along a ray: `Im h′ ≥ 1/20` and `Re h′ ≤ 0` on `t ≥ 0` give `Im(h(t) − h(0)) ≥ t/20` and
`Re(h(t) − h(0)) ≤ 0`. -/
lemma n76_r_ray {h h1 : ℝ → ℂ} (hd : ∀ t, 0 ≤ t → HasDerivAt h (h1 t) t)
    (him : ∀ t, 0 ≤ t → 1 / 20 ≤ (h1 t).im) (hre : ∀ t, 0 ≤ t → (h1 t).re ≤ 0) :
    ∀ t, 0 ≤ t → t / 20 ≤ (h t - h 0).im ∧ (h t - h 0).re ≤ 0 := by
  have hI : MonotoneOn (fun t ↦ (h t).im - t / 20) (Ici 0) := by
    have hd' : ∀ t, 0 ≤ t → HasDerivAt (fun t ↦ (h t).im - t / 20) ((h1 t).im - 1 / 20) t :=
      fun t ht ↦ (n76_r_hasDerivAt_im (hd t ht)).sub ((hasDerivAt_id t).div_const 20)
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t ht ↦ (hd' t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hd' t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hd' t (le_of_lt ht)).deriv]
      linarith [him t (le_of_lt ht)]
  have hR : AntitoneOn (fun t ↦ (h t).re) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t ht ↦ (n76_r_hasDerivAt_re (hd t ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (n76_r_hasDerivAt_re (hd t (le_of_lt ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(n76_r_hasDerivAt_re (hd t (le_of_lt ht))).deriv]
      exact hre t (le_of_lt ht)
  intro t ht
  have h1 := hI (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  have h2 := hR (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only at h1 h2
  rw [sub_im, sub_re]
  constructor <;> linarith

/-! ### The direction `d` -/

lemma n76_r_d_re : n76_r_d.re = -589 / 661 := by norm_num [n76_r_d]

lemma n76_r_d_im : n76_r_d.im = 300 / 661 := by simp [n76_r_d]

lemma n76_r_d_norm : ‖n76_r_d‖ = 1 := by
  have h : ‖n76_r_d‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, n76_r_d_re, n76_r_d_im]; norm_num
  have := norm_nonneg n76_r_d
  nlinarith [sq_nonneg (‖n76_r_d‖ - 1)]

lemma n76_r_norm_smul_d (s : ℝ) : ‖(s : ℂ) * n76_r_d‖ = |s| := by
  rw [norm_mul, n76_r_d_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma n76_r_V1_im (a : ℝ) (w : ℂ) :
    (n51_gV1 a w).im = -w.im - 2 * π * (a - 1) - (Complex.log (1 + cexp w)).im := by
  simp [n51_gV1]

lemma n76_r_V1_re (a : ℝ) (w : ℂ) :
    (n51_gV1 a w).re = -w.re - (Complex.log (1 + cexp w)).re := by
  simp [n51_gV1]

/-! ### The facts on `w₀` -/

lemma n76_r_w0_im_nonneg {a : ℝ} (h0 : 0.95 ≤ a) (h1 : a ≤ 1) : 0 ≤ (n76_r_w0 a).im := by
  obtain ⟨-, hWi, -⟩ := n76_h_W1_facts h0 h1
  rw [n76_r_w0, Complex.log_im]
  exact arg_nonneg_iff.2 hWi

lemma n76_r_V1_w0 {a : ℝ} (h0 : 0.95 ≤ a) (h1 : a ≤ 1) : n51_gV1 a (n76_r_w0 a) = 0 := by
  obtain ⟨-, -, -, -, h⟩ := n76_h_W1_facts h0 h1
  exact h

/-! ### The core -/

lemma n76_r_core {a : ℝ} (h0 : 0.95 ≤ a) (h1 : a ≤ 1) (hg : n76_r_good a) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    s ^ 2 / 20 ≤ (n76_r_D a (n76_r_w0 a + s * n76_r_d)).im ∧
      (n76_r_D a (n76_r_w0 a + s * n76_r_d)).re ≤ 0 := by
  obtain ⟨⟨r1, r2, i1, i2⟩, hcore, -⟩ := hg
  have hpi := Real.pi_gt_three
  set w0 := n76_r_w0 a
  set d := n76_r_d
  have hstrip : ∀ t ∈ Icc (-1 : ℝ) 1, |(w0 + t * d).im| < π := by
    intro t ht
    have : (w0 + t * d).im = w0.im + t * (300 / 661) := by
      simp [d, n76_r_d_im]
    rw [this, abs_lt]
    constructor <;> nlinarith [ht.1, ht.2]
  set g : ℝ → ℂ := fun t ↦ n51_gV a (w0 + t * d)
  set g1 : ℝ → ℂ := fun t ↦ n51_gV1 a (w0 + t * d) * d
  set g2 : ℝ → ℂ := fun t ↦ n76_r_V2 (w0 + t * d) * d * d
  have hg' : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt g (g1 t) t := by
    intro t ht
    have hc : HasDerivAt (fun z : ℂ ↦ w0 + z * d) d (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const d).const_add w0
    have := ((n51_gV_hasDeriv a (hstrip t ht)).comp (t : ℂ) hc).comp_ofReal
    simpa [g, g1] using this
  have hg1' : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt g1 (g2 t) t := by
    intro t ht
    have hc : HasDerivAt (fun z : ℂ ↦ w0 + z * d) d (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const d).const_add w0
    have := (((n51_gV1_hasDeriv a (hstrip t ht)).comp (t : ℂ) hc).mul_const d).comp_ofReal
    simpa [g1, g2, n76_r_V2] using this
  have hg0 : g 0 = n51_gV a w0 := by simp [g]
  have hV : n51_gV1 a w0 = 0 := n76_r_V1_w0 h0 h1
  have hg10 : g1 0 = 0 := by
    change n51_gV1 a (w0 + ((0 : ℝ) : ℂ) * d) * d = 0
    rw [ofReal_zero, zero_mul, add_zero, hV, zero_mul]
  have hD : ∀ t : ℝ, n76_r_D a (w0 + t * d) = g t - g 0 := by
    intro t; rw [hg0]; rfl
  have hq : ∀ t ∈ Icc (-1 : ℝ) 1, g2 t = d ^ 2 * n76_r_V2 (w0 + t * d) := by
    intro t _; simp only [g2]; ring
  -- the imaginary part
  have hI := n76_r_nonneg_of_convex (f := fun t ↦ (g t - g 0).im - t ^ 2 / 20)
    (f1 := fun t ↦ (g1 t).im - t / 10) (f2 := fun t ↦ (g2 t).im - 1 / 10)
    (fun t ht ↦ by
      have := (n76_r_hasDerivAt_im ((hg' t ht).sub_const (g 0))).sub
        ((hasDerivAt_pow 2 t).div_const 20)
      convert this using 1; push_cast; ring)
    (fun t ht ↦ (n76_r_hasDerivAt_im (hg1' t ht)).sub ((hasDerivAt_id t).div_const 10))
    (fun t ht ↦ by rw [hq t ht]; linarith [(hcore t ht.1 ht.2).1])
    (by simp)
    (by rw [hg10]; simp) s hs
  -- the real part
  have hR := n76_r_nonneg_of_convex (f := fun t ↦ -(g t - g 0).re) (f1 := fun t ↦ -(g1 t).re)
    (f2 := fun t ↦ -(g2 t).re)
    (fun t ht ↦ (n76_r_hasDerivAt_re ((hg' t ht).sub_const (g 0))).neg)
    (fun t ht ↦ (n76_r_hasDerivAt_re (hg1' t ht)).neg)
    (fun t ht ↦ by rw [hq t ht]; linarith [(hcore t ht.1 ht.2).2])
    (by simp)
    (by rw [hg10]; simp) s hs
  rw [hD]
  constructor <;> linarith

/-! ### The contour -/

/-- The parameter of the upper end of the line (height `6/5`). -/
def n76_r_sL (a : ℝ) : ℝ := (6 / 5 - (n76_r_w0 a).im) * 661 / 300

/-- The parameter of the lower end of the line (height `−1`), with a minus sign. -/
def n76_r_sR (a : ℝ) : ℝ := ((n76_r_w0 a).im + 1) * 661 / 300

/-- The parameters of the four vertices. -/
def n76_r_sv (a : ℝ) : ℕ → ℝ
  | 0 => n76_r_sL a
  | 1 => 1 / 50
  | 2 => -(1 / 50)
  | _ => -n76_r_sR a

/-- The four vertices `w₀ + s_i d`. -/
def n76_r_p (a : ℝ) (i : ℕ) : ℂ := n76_r_w0 a + (n76_r_sv a i : ℂ) * n76_r_d

/-- The points of the line through `w₀` between the two end heights. -/
lemma n76_r_line {a : ℝ} (h0 : 0.95 ≤ a) (h1 : a ≤ 1) (hg : n76_r_good a) {s : ℝ}
    (hs0 : -n76_r_sR a ≤ s) (hs1 : s ≤ n76_r_sL a) :
    n76_h_geo (π / 3) (n76_r_w0 a + s * n76_r_d) ∧
      1 / 20 * min (‖n76_r_w0 a + s * n76_r_d - n76_r_w0 a‖ ^ 2)
        ‖n76_r_w0 a + s * n76_r_d - n76_r_w0 a‖ ≤ (n76_r_D a (n76_r_w0 a + s * n76_r_d)).im ∧
      (n76_r_D a (n76_r_w0 a + s * n76_r_d)).re ≤ 0 := by
  have hpi := Real.pi_gt_three
  have hw0 := n76_r_w0_im_nonneg h0 h1
  have hg' := hg
  obtain ⟨⟨r1, r2, i1, i2⟩, -, hL, hR, -⟩ := hg'
  unfold n76_r_sL at hs1
  unfold n76_r_sR at hs0
  have him : (n76_r_w0 a + s * n76_r_d).im = (n76_r_w0 a).im + s * (300 / 661) := by
    simp [n76_r_d_im]
  have hnorm : ‖n76_r_w0 a + s * n76_r_d - n76_r_w0 a‖ = |s| := by
    rw [add_sub_cancel_left, n76_r_norm_smul_d]
  refine ⟨⟨?_, ?_, fun h ↦ ?_⟩, ?_⟩
  · rw [him]; nlinarith
  · rw [him]; nlinarith
  · exfalso; rw [him] at h; nlinarith
  rw [hnorm]
  rcases le_total 1 s with h | h
  · obtain ⟨k1, k2⟩ := hL s h (by nlinarith)
    refine ⟨le_trans ?_ k1, k2⟩
    rw [abs_of_nonneg (by linarith)]
    have := min_le_right (s ^ 2) s
    linarith
  rcases le_total s (-1) with h' | h'
  · obtain ⟨k1, k2⟩ := hR (-s) (by linarith) (by nlinarith)
    have e : n76_r_w0 a + ((-s : ℝ) : ℂ) * -n76_r_d = n76_r_w0 a + s * n76_r_d := by
      push_cast; ring
    rw [e] at k1 k2
    refine ⟨le_trans ?_ k1, k2⟩
    rw [sq_abs, abs_of_nonpos (by linarith)]
    have := min_le_right (s ^ 2) (-s)
    linarith
  · obtain ⟨k1, k2⟩ := n76_r_core h0 h1 hg ⟨h', h⟩
    refine ⟨le_trans ?_ k1, k2⟩
    rw [sq_abs]
    have := min_le_left (s ^ 2) |s|
    linarith

lemma n76_r_seg {L U x y τ : ℝ} (hx : x ∈ Icc L U) (hy : y ∈ Icc L U) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    x + τ * (y - x) ∈ Icc L U := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  obtain ⟨h0, h1⟩ := hτ
  constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

lemma n76_r_p_seg (a : ℝ) (i : ℕ) (τ : ℝ) :
    n76_r_p a i + τ * (n76_r_p a (i + 1) - n76_r_p a i) =
      n76_r_w0 a + ((n76_r_sv a i + τ * (n76_r_sv a (i + 1) - n76_r_sv a i) : ℝ) : ℂ) *
        n76_r_d := by
  simp only [n76_r_p]; push_cast; ring

/-- The left ray `r + 1.2i`, `r ≤ −2.1`, from the corner point `P_L`. -/
lemma n76_r_left {a : ℝ} (h0 : 0.95 ≤ a) (hg : n76_r_good a) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖n76_r_PL - t - n76_r_w0 a‖ / 20 ≤ (n76_r_D a (n76_r_PL - t)).im ∧
      (n76_r_D a (n76_r_PL - t)).re ≤ 0 := by
  obtain ⟨-, -, -, -, ⟨p1, p2⟩, -⟩ := hg
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have hPL : ∀ t : ℝ, (n76_r_PL - t).re = -21 / 10 - t ∧ (n76_r_PL - t).im = 6 / 5 := by
    intro t; constructor <;> norm_num [n76_r_PL]
  have hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t : ℝ ↦ n51_gV a (n76_r_PL - t))
      (-n51_gV1 a (n76_r_PL - t)) t := by
    intro t _
    have hs : |(n76_r_PL - t).im| < π := by rw [(hPL t).2]; rw [abs_lt]; constructor <;> linarith
    have hc : HasDerivAt (fun z : ℂ ↦ n76_r_PL - z) (-1) (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).const_sub n76_r_PL
    have := ((n51_gV_hasDeriv a hs).comp (t : ℂ) hc).comp_ofReal
    simpa using this
  -- bounds for `log(1 + e^w)` on the ray
  have hlog : ∀ t : ℝ, 0 ≤ t → ‖Complex.log (1 + cexp (n76_r_PL - t))‖ ≤ 1 / 4 := by
    intro t ht
    have he : ‖cexp (n76_r_PL - t)‖ ≤ 1 / 7 := by
      rw [Complex.norm_exp, (hPL t).1]
      have : Real.exp (-21 / 10 - t) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
      refine this.trans ?_
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have h2 : (2 : ℝ) = 1 + 1 := by norm_num
      rw [h2, Real.exp_add]
      have := Real.exp_one_gt_d9
      nlinarith
    have := Complex.norm_log_one_add_half_le_self (z := cexp (n76_r_PL - t)) (by linarith)
    linarith
  have hray := n76_r_ray hderiv
    (fun t ht ↦ by
      have hl := (Complex.abs_im_le_norm _).trans (hlog t ht)
      rw [abs_le] at hl
      rw [neg_im, n76_r_V1_im, (hPL t).2]
      nlinarith [hl.1])
    (fun t ht ↦ by
      have hl := (Complex.abs_re_le_norm _).trans (hlog t ht)
      rw [abs_le] at hl
      rw [neg_re, n76_r_V1_re, (hPL t).1]
      nlinarith [hl.2])
    t ht
  simp only [ofReal_zero, sub_zero] at hray
  obtain ⟨k1, k2⟩ := hray
  have hd : n76_r_D a (n76_r_PL - t) = n76_r_D a n76_r_PL +
      (n51_gV a (n76_r_PL - t) - n51_gV a n76_r_PL) := by
    unfold n76_r_D; ring
  rw [hd, add_im, add_re]
  have htri : ‖n76_r_PL - t - n76_r_w0 a‖ ≤ ‖n76_r_PL - n76_r_w0 a‖ + t := by
    have := norm_sub_le (n76_r_PL - n76_r_w0 a) (t : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] at this
    convert this using 2; ring
  constructor <;> linarith

/-- The right ray `r − i`, `r ≥ 1.4`, from the corner point `P_R`. -/
lemma n76_r_right {a : ℝ} (h1 : a ≤ 1) (hg : n76_r_good a) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖n76_r_PR + t - n76_r_w0 a‖ / 20 ≤ (n76_r_D a (n76_r_PR + t)).im ∧
      (n76_r_D a (n76_r_PR + t)).re ≤ 0 := by
  obtain ⟨-, -, -, -, -, ⟨p1, p2⟩⟩ := hg
  have hpi := Real.pi_gt_three
  have hPR : ∀ t : ℝ, (n76_r_PR + t).re = 7 / 5 + t ∧ (n76_r_PR + t).im = -1 := by
    intro t; simp [n76_r_PR]
  have hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t : ℝ ↦ n51_gV a (n76_r_PR + t))
      (n51_gV1 a (n76_r_PR + t)) t := by
    intro t _
    have hs : |(n76_r_PR + t).im| < π := by rw [(hPR t).2]; rw [abs_lt]; constructor <;> linarith
    have hc : HasDerivAt (fun z : ℂ ↦ n76_r_PR + z) 1 (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).const_add n76_r_PR
    have := ((n51_gV_hasDeriv a hs).comp (t : ℂ) hc).comp_ofReal
    simpa using this
  have hsin : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith)
  have hcos : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_gt_three]⟩
  have hray := n76_r_ray hderiv
    (fun t ht ↦ by
      have harg : arg (1 + cexp (n76_r_PR + t)) < 0 := by
        rw [Complex.arg_neg_iff, add_im, one_im, Complex.exp_im, (hPR t).2, Real.sin_neg]
        nlinarith [Real.exp_pos (n76_r_PR + t).re]
      rw [n76_r_V1_im, (hPR t).2, Complex.log_im]
      nlinarith)
    (fun t ht ↦ by
      have hre1 : 1 ≤ ‖1 + cexp (n76_r_PR + t)‖ := by
        refine le_trans ?_ (Complex.re_le_norm _)
        rw [add_re, one_re, Complex.exp_re, (hPR t).2, Real.cos_neg]
        nlinarith [Real.exp_pos (n76_r_PR + t).re]
      have hl : 0 ≤ Real.log ‖1 + cexp (n76_r_PR + t)‖ := Real.log_nonneg hre1
      rw [n76_r_V1_re, (hPR t).1, Complex.log_re]
      nlinarith)
    t ht
  simp only [ofReal_zero, add_zero] at hray
  obtain ⟨k1, k2⟩ := hray
  have hd : n76_r_D a (n76_r_PR + t) = n76_r_D a n76_r_PR +
      (n51_gV a (n76_r_PR + t) - n51_gV a n76_r_PR) := by
    unfold n76_r_D; ring
  rw [hd, add_im, add_re]
  have htri : ‖n76_r_PR + t - n76_r_w0 a‖ ≤ ‖n76_r_PR - n76_r_w0 a‖ + t := by
    have := norm_add_le (n76_r_PR - n76_r_w0 a) (t : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] at this
    convert this using 2; ring
  constructor <;> linarith

/-! ### Lemma P365 -/

/-- The certified contour at one `a ∈ [0.95, 1]`. -/
theorem n76_r_cert_at {a : ℝ} (h0 : 0.95 ≤ a) (h1 : a ≤ 1) :
    n76_h_cert a (1 / 20) (π / 3) (n76_h_W1 a) := by
  have hg := n76_r_good_all h0 h1
  have hg' := hg
  obtain ⟨⟨r1, r2, i1, i2⟩, -⟩ := hg'
  have hw0 := n76_r_w0_im_nonneg h0 h1
  have hpi := Real.pi_gt_three
  have hW : Complex.log (n76_h_W1 a) = n76_r_w0 a := rfl
  have hsL1 : 1 ≤ n76_r_sL a := by unfold n76_r_sL; nlinarith
  have hsR1 : 1 ≤ n76_r_sR a := by unfold n76_r_sR; nlinarith
  have hsL2 : n76_r_sL a ≤ 3 := by unfold n76_r_sL; nlinarith
  have hsR2 : n76_r_sR a ≤ 3 := by unfold n76_r_sR; nlinarith
  have hsv : ∀ i, n76_r_sv a i ∈ Icc (-n76_r_sR a) (n76_r_sL a) := by
    intro i
    match i with
    | 0 => exact ⟨by simp only [n76_r_sv]; linarith, le_rfl⟩
    | 1 => exact ⟨by simp only [n76_r_sv]; linarith, by simp only [n76_r_sv]; linarith⟩
    | 2 => exact ⟨by simp only [n76_r_sv]; linarith, by simp only [n76_r_sv]; linarith⟩
    | i + 3 => exact ⟨le_rfl, by simp only [n76_r_sv]; linarith⟩
  -- the corners
  have hp0 : (n76_r_p a 0).im = 6 / 5 := by
    simp [n76_r_p, n76_r_sv, n76_r_sL, n76_r_d_im]; ring
  have hp3 : (n76_r_p a 3).im = -1 := by
    simp [n76_r_p, n76_r_sv, n76_r_sR, n76_r_d_im]; ring
  have hp0re : (n76_r_p a 0).re ≤ -21 / 10 := by
    simp [n76_r_p, n76_r_sv, n76_r_sL, n76_r_d_re]; nlinarith
  have hp3re : 7 / 5 ≤ (n76_r_p a 3).re := by
    simp [n76_r_p, n76_r_sv, n76_r_sR, n76_r_d_re]; nlinarith
  have hleft : ∀ r : ℝ, 0 ≤ r →
      n76_r_p a 0 - r = n76_r_PL - ((-21 / 10 - (n76_r_p a 0).re + r : ℝ) : ℂ) := by
    intro r _
    apply Complex.ext
    · simp [n76_r_PL]; ring
    · simp [n76_r_PL, hp0]
  have hright : ∀ r : ℝ, 0 ≤ r →
      n76_r_p a 3 + r = n76_r_PR + (((n76_r_p a 3).re - 7 / 5 + r : ℝ) : ℂ) := by
    intro r _
    apply Complex.ext
    · simp [n76_r_PR]; ring
    · simp [n76_r_PR, hp3]
  have hgood : ∀ w, n76_h_onC 3 (n76_r_p a) w → n76_h_geo (π / 3) w ∧
      1 / 20 * min (‖w - n76_r_w0 a‖ ^ 2) ‖w - n76_r_w0 a‖ ≤ (n76_r_D a w).im ∧
      (n76_r_D a w).re ≤ 0 := by
    rintro w (⟨i, hi, τ, hτ, rfl⟩ | ⟨r, hr, rfl | rfl⟩)
    · rw [n76_r_p_seg]
      have := n76_r_seg (hsv i) (hsv (i + 1)) hτ
      exact n76_r_line h0 h1 hg this.1 this.2
    · rw [hleft r hr]
      set t := -21 / 10 - (n76_r_p a 0).re + r
      have ht : 0 ≤ t := by simp only [t]; linarith
      obtain ⟨k1, k2⟩ := n76_r_left h0 hg ht
      refine ⟨⟨?_, ?_, fun h ↦ ?_⟩, ?_, k2⟩
      · simp [n76_r_PL]; norm_num; linarith
      · simp [n76_r_PL]; norm_num; linarith
      · exfalso; simp [n76_r_PL] at h; norm_num at h; linarith
      · refine le_trans ?_ k1
        have := min_le_right (‖n76_r_PL - t - n76_r_w0 a‖ ^ 2) ‖n76_r_PL - t - n76_r_w0 a‖
        linarith
    · rw [hright r hr]
      set t := (n76_r_p a 3).re - 7 / 5 + r
      have ht : 0 ≤ t := by simp only [t]; linarith
      obtain ⟨k1, k2⟩ := n76_r_right h1 hg ht
      refine ⟨⟨?_, ?_, fun h ↦ ?_⟩, ?_, k2⟩
      · simp [n76_r_PR]; linarith
      · simp [n76_r_PR]; linarith
      · exfalso; simp [n76_r_PR] at h; linarith
      · refine le_trans ?_ k1
        have := min_le_right (‖n76_r_PR + t - n76_r_w0 a‖ ^ 2) ‖n76_r_PR + t - n76_r_w0 a‖
        linarith
  refine ⟨?_, 3, 1, n76_r_p a, n76_r_d, ?_, fun w hw ↦ ?_⟩
  · rw [hW, abs_le]; constructor <;> linarith
  · refine ⟨by norm_num, by norm_num, ?_, ?_, n76_r_d_norm, by rw [n76_r_d_re]; norm_num,
      by rw [n76_r_d_im]; norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hW]; simp [n76_r_p, n76_r_sv]
    · rw [hW]; simp [n76_r_p, n76_r_sv]; ring
    · rw [hp0]; norm_num
    · rw [hp3]; norm_num
    · rw [hW]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_of_neg (by linarith), abs_of_nonneg hw0]
      linarith
    · intro i hi
      rw [hW, n76_r_p, add_sub_cancel_left, n76_r_norm_smul_d]
      have := hsv i
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    · rintro w (⟨i, hi, hij, τ, hτ, rfl⟩ | ⟨r, hr, rfl | rfl⟩)
      · rw [hW, n76_r_p_seg, add_sub_cancel_left, n76_r_norm_smul_d]
        have e0 : n76_r_sv a 0 = n76_r_sL a := rfl
        have e1 : n76_r_sv a 1 = 1 / 50 := rfl
        have e2 : n76_r_sv a 2 = -(1 / 50) := rfl
        have e3 : n76_r_sv a 3 = -n76_r_sR a := rfl
        interval_cases i
        · simp only [zero_add, e0, e1]
          have := n76_r_seg (L := 1 / 50) (U := n76_r_sL a) (x := n76_r_sL a) (y := 1 / 50)
            ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ hτ
          rw [abs_of_nonneg (by linarith [this.1])]; exact this.1
        · exact absurd rfl hij
        · simp only [Nat.reduceAdd, e2, e3]
          have := n76_r_seg (L := -n76_r_sR a) (U := -(1 / 50)) (x := -(1 / 50))
            (y := -n76_r_sR a) ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ hτ
          rw [abs_of_nonpos (by linarith [this.2])]; linarith [this.2]
      · rw [hW]
        refine le_trans ?_ (Complex.abs_im_le_norm _)
        have : (n76_r_p a 0 - r - n76_r_w0 a).im = 6 / 5 - (n76_r_w0 a).im := by
          simp [hp0]
        rw [this, abs_of_nonneg (by linarith)]; linarith
      · rw [hW]
        refine le_trans ?_ (Complex.abs_im_le_norm _)
        have : (n76_r_p a 3 + r - n76_r_w0 a).im = -1 - (n76_r_w0 a).im := by
          simp [hp3]
        rw [this, abs_of_nonpos (by linarith)]; linarith
  · rw [hW]
    exact hgood w hw

/-- **Lemma P365** of v270: for every `a ∈ [0.95, 1]` a contour through `w₀ = log W₀(a)`
(analytic branch `W₀`) with `Im D ≥ 0.05·min(|w − w₀|², |w − w₀|)` and `Re D ≤ 0` on it.

Scope: the proposition `n76_h_P365` (form `n76_h_cert`, with the shape conditions `n76_h_shape`);
the contour is not the text's: one direction `d = (−589 + 300i)/661` (`153.0°`) for all `a`, the
left ray at the height `1.2` (text: `η* + 1`), the right ray at `−1` as in the text, so that
`−1 ≤ Im w ≤ 1.2 < π − 1.8` on it (part (ii)) but `|s| ≥ 1.98` (not `2.2`) on the upper side of the
line (part (iii)); the certificate is `MockTheta.N76RCert` (kernel-checked ball arithmetic).
[formalises: v270 Lemma P365 (for a contour of our own, with |s| ≥ 1.98)] -/
theorem n76_r_P365 : n76_h_P365 := fun _ ha ↦ n76_r_cert_at ha.1 ha.2

/-- **Theorem 302** of v270. Uniformly for `0.95 ≤ a ≤ 1` and `0 < arg x ≤ 60°`:
`I((a − 1)/b) = n67_u_M a W₀ x·(1 + O(|x|))` with the analytic branch `W₀`.

Scope: the form of `n76_h_thm302`, now with Lemma P365 proved (`n76_r_P365`). Real `x`
(`arg x = 0`, the rate `2/|t|` from the height `−1` at `a = 1`) is not covered.
[formalises: v270 Theorem 302 (second form for 0 < arg x)] -/
theorem n76_r_thm302 :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.95 : ℝ) 1, ∀ x : ℂ, 0 < x.im → arg x ≤ π / 3 →
      ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n76_h_W1 a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n76_h_W1 a) x‖ :=
  n76_h_thm302 n76_r_P365

end MockTheta.N76
