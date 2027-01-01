module

public import MockTheta.N71GP2ABranch
public import MockTheta.N71BDeriv
public import MockTheta.N69FP275A
import Mathlib.Tactic

/-!
# v212, Lemmas P249 and P250: the real points `x₀ ± 0.68` and the segments of the `𝗌`-plane

The path of the proof of Lemma P250 (b) used here (a variant of the path of v212): the real
points `x^± = x₀ ± d` with `d = 0.68` (in place of the points `|f_i(x^±)| = σ₁` of Lemma P249 (a),
`x₀ − x⁻ = 0.6472`), so that the far part (the bound (★) of v189 with the factor `11/32`) has
the gain `(11/32)d² = 0.15895 ≥ 0.158`. Numerical facts (`f = f_i = A₁ − Φ_i`):

* `n71_h_norm_xp`, `n71_h_norm_xm`: `|f(x₀ ± d)| ≤ 0.24` (from `Cl₂(y) ≥ y − y·log y`);
* `n71_h_norm_real`: `|f(x)| ≤ 0.24` on `[x₀ − d, x₀ + d]` (Lemma P245 (b) of v211);
* `n71_h_E`: `x + iy ∈ G_i` and `|f(x + iy)| ≤ 0.3 < 0.3855` for `|x − x₀| ≤ d`, `0 ≤ y ≤ 0.01`
  (`|f′| ≤ 6`);
* `n71_h_sp`, `n71_h_sm`: `𝗌^± = 𝗌(x₀ ± d)` (`𝗌 = n71_b_sg`, `𝗌² = 2f`) have
  `Re 𝗌^±² = (3/4)d²`, `|𝗌^±|² ≤ 0.48`, `Re 𝗌^±·Im 𝗌^± ≥ 0`, `±Re 𝗌^± > 0`, and
  `u(𝗌^±) = x₀ ± d`;
* `n71_h_seg`: on the segment from `𝗌₁ = 0.4^{1/2}` to `𝗌⁺` (and its reflection for `𝗌⁻`):
  `|𝗌| ≤ 0.75`, `Re 𝗌² ≥ 0.316` and `Re 𝗌·Im 𝗌 ≥ 0`, so `Re(𝗌²/(2τ)) ≥ 0.158·ϰ` for `σ ≥ 0`.
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N71

/-! ### `f_i` on the real line -/

lemma n71_h_fi_real {x : ℝ} (h1 : -(π / 2) < x) (h2 : x < 3 * π / 2) :
    (n71_fi x).re = 3 / 8 * (x + π / 6) ^ 2 ∧
      (n71_fi x).im = (V210.Vcl - V189.Cl2 (x + π / 2)) / 2 :=
  N48.n48_fre_im h1 h2

lemma n71_h_fi_im_nonneg {x : ℝ} (h1 : -(π / 2) < x) (h2 : x < 7 * π / 6) :
    0 ≤ (n71_fi x).im :=
  (N48.n48_fP245_b.2.1 x h1 h2).2

lemma n71_h_cl_left : 0.734 ≤ V189.Cl2 (π / 3 - 0.68) := by
  have hp := Real.pi_gt_d6
  have hp' := Real.pi_lt_d6
  have hl : Real.log 0.367 ≤ -1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.exp_neg_one_gt_d9; linarith
  have h1 : (0.367 : ℝ) - 0.367 * Real.log 0.367 ≤ V189.Cl2 0.367 :=
    N69.n69_f_Cl2_ge (by norm_num) (by linarith)
  have h2 : V189.Cl2 0.367 ≤ V189.Cl2 (π / 3 - 0.68) :=
    V189.Cl2_monotoneOn ⟨by norm_num, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  nlinarith

lemma n71_h_cl_right : 0.69 ≤ V189.Cl2 (π / 3 + 0.68) := by
  have hp := Real.pi_gt_d6
  have hp' := Real.pi_lt_d6
  have he : (1.7273 : ℝ) ≤ Real.exp 0.6 := by
    have h := Real.add_one_le_exp (0.1 : ℝ)
    have e : Real.exp 0.6 = Real.exp 0.1 ^ 6 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h6 := pow_le_pow_left₀ (by norm_num) h 6
    rw [e]; norm_num at h6 ⊢; linarith
  have hl : Real.log 1.7273 ≤ 0.6 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; exact he
  have h1 := N69.n69_f_Cl2_ge (x := 1.7273) (by norm_num) (by linarith)
  have h2 : V189.Cl2 1.7273 ≤ V189.Cl2 (π / 3 + 0.68) :=
    V189.Cl2_antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  nlinarith

lemma n71_h_norm_le_of {z : ℂ} {a b c : ℝ} (hre : |z.re| ≤ a) (him : |z.im| ≤ b)
    (h : a ^ 2 + b ^ 2 ≤ c ^ 2) (hc : 0 ≤ c) : ‖z‖ ≤ c := by
  have h1 : z.re ^ 2 ≤ a ^ 2 := sq_le_sq' (abs_le.1 hre).1 (abs_le.1 hre).2
  have h2 : z.im ^ 2 ≤ b ^ 2 := sq_le_sq' (abs_le.1 him).1 (abs_le.1 him).2
  have h3 : ‖z‖ ^ 2 ≤ c ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hc two_ne_zero).1 h3

/-- `x⁺ = x₀ + 0.68`. -/
def n71_h_xp : ℝ := -(π / 6) + 0.68

/-- `x⁻ = x₀ − 0.68`. -/
def n71_h_xm : ℝ := -(π / 6) - 0.68

lemma n71_h_norm_xp : ‖n71_fi n71_h_xp‖ ≤ 0.24 := by
  have hp := Real.pi_gt_d6
  have hp' := Real.pi_lt_d6
  have hV := V210.Vcl_le'
  obtain ⟨hre, him⟩ := n71_h_fi_real (x := n71_h_xp) (by unfold n71_h_xp; linarith)
    (by unfold n71_h_xp; linarith)
  have h0 := n71_h_fi_im_nonneg (x := n71_h_xp) (by unfold n71_h_xp; linarith)
    (by unfold n71_h_xp; linarith)
  have hc := n71_h_cl_right
  rw [show n71_h_xp + π / 2 = π / 3 + 0.68 by unfold n71_h_xp; ring] at him
  rw [show n71_h_xp + π / 6 = 0.68 by unfold n71_h_xp; ring] at hre
  refine n71_h_norm_le_of (a := 0.1734) (b := 0.1625) ?_ ?_ (by norm_num) (by norm_num)
  · rw [hre]; norm_num
  · rw [abs_of_nonneg h0]; linarith

lemma n71_h_norm_xm : ‖n71_fi n71_h_xm‖ ≤ 0.24 := by
  have hp := Real.pi_gt_d6
  have hp' := Real.pi_lt_d6
  have hV := V210.Vcl_le'
  obtain ⟨hre, him⟩ := n71_h_fi_real (x := n71_h_xm) (by unfold n71_h_xm; linarith)
    (by unfold n71_h_xm; linarith)
  have h0 := n71_h_fi_im_nonneg (x := n71_h_xm) (by unfold n71_h_xm; linarith)
    (by unfold n71_h_xm; linarith)
  have hc := n71_h_cl_left
  rw [show n71_h_xm + π / 2 = π / 3 - 0.68 by unfold n71_h_xm; ring] at him
  rw [show n71_h_xm + π / 6 = -0.68 by unfold n71_h_xm; ring] at hre
  refine n71_h_norm_le_of (a := 0.1734) (b := 0.1405) ?_ ?_ (by norm_num) (by norm_num)
  · rw [hre]; norm_num
  · rw [abs_of_nonneg h0]; linarith

/-- `|f(x)| ≤ 0.24` on `[x₀ − 0.68, x₀ + 0.68]`. -/
lemma n71_h_norm_real {x : ℝ} (hx : |x + π / 6| ≤ 0.68) : ‖n71_fi x‖ ≤ 0.24 := by
  have hp := Real.pi_gt_d6
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rcases le_total (-(π / 6)) x with h | h
  · have hm := N48.n48_fN_mono.monotoneOn (a := x) (b := n71_h_xp) ⟨h, by linarith⟩
      ⟨by unfold n71_h_xp; linarith, by unfold n71_h_xp; linarith⟩
      (by unfold n71_h_xp; linarith)
    exact hm.trans n71_h_norm_xp
  · have hm := N48.n48_fN_anti.antitoneOn (a := n71_h_xm) (b := x)
      ⟨by unfold n71_h_xm; linarith, by unfold n71_h_xm; linarith⟩ ⟨by linarith, h⟩
      (by unfold n71_h_xm; linarith)
    exact hm.trans n71_h_norm_xm

/-- The points `x + iy`, `|x − x₀| ≤ 0.68`, `0 ≤ y ≤ 0.01`, lie in `G_i` with `|f| ≤ 0.3`. -/
lemma n71_h_E {x y : ℝ} (hx : |x + π / 6| ≤ 0.68) (hy0 : 0 ≤ y) (hy : y ≤ 0.01) :
    (x : ℂ) + y * I ∈ n71_Gi ∧ ‖n71_fi ((x : ℂ) + y * I)‖ ≤ 0.3 := by
  have hp := Real.pi_gt_d6
  have hp' := Real.pi_lt_d6
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have hmem : ∀ z : ℝ, 0 ≤ z → z ≤ 0.01 → (x : ℂ) + z * I ∈ n71_Gi := fun z hz0 hz ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  refine ⟨hmem y hy0 hy, ?_⟩
  have hx0 : (x : ℂ) ∈ n71_Gi := by simpa using hmem 0 le_rfl (by norm_num)
  have hmv := n71_b_convex_Gi.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := n71_fi) (f' := n71_b_fD) (C := 6)
    (fun z hz ↦ (n71_b_hasDerivAt_fi (n71_b_Gbar_strip (n71_b_Gi_sub hz))).hasDerivWithinAt)
    (fun z hz ↦ n71_b_norm_fD_le (n71_b_Gi_sub hz)) hx0 (hmem y hy0 hy)
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg hy0] at hmv
  have hr := n71_h_norm_real hx
  have := norm_le_norm_add_norm_sub' (n71_fi ((x : ℂ) + y * I)) (n71_fi x)
  linarith [norm_sub_rev (n71_fi ((x : ℂ) + y * I)) (n71_fi x)]

/-! ### The points `𝗌^± = 𝗌(x₀ ± d)` -/

/-- `𝗌⁺ = 𝗌(x₀ + 0.68)`. -/
def n71_h_sp : ℂ := n71_b_sg n71_h_xp

/-- `𝗌⁻ = 𝗌(x₀ − 0.68)`. -/
def n71_h_sm : ℂ := n71_b_sg n71_h_xm

lemma n71_h_xp_mem : (n71_h_xp : ℂ) ∈ n71_Gi ∧ ‖n71_fi n71_h_xp‖ < 0.3855 := by
  have h := n71_h_E (x := n71_h_xp) (y := 0)
    (by unfold n71_h_xp; rw [show -(π / 6) + 0.68 + π / 6 = 0.68 by ring]; norm_num) le_rfl
    (by norm_num)
  simp only [ofReal_zero, zero_mul, add_zero] at h
  exact ⟨h.1, by linarith [h.2]⟩

lemma n71_h_xm_mem : (n71_h_xm : ℂ) ∈ n71_Gi ∧ ‖n71_fi n71_h_xm‖ < 0.3855 := by
  have h := n71_h_E (x := n71_h_xm) (y := 0)
    (by unfold n71_h_xm; rw [show -(π / 6) - 0.68 + π / 6 = -0.68 by ring]; norm_num) le_rfl
    (by norm_num)
  simp only [ofReal_zero, zero_mul, add_zero] at h
  exact ⟨h.1, by linarith [h.2]⟩

/-- The facts on a point `𝗌 = 𝗌(x)` used for the segments. -/
lemma n71_h_pt_facts {x : ℝ} (h1 : -(π / 2) < x) (h2 : x < 7 * π / 6)
    (hd : (x + π / 6) ^ 2 = 0.68 ^ 2) (hn : ‖n71_fi x‖ ≤ 0.24) :
    (n71_b_sg x).re ^ 2 - (n71_b_sg x).im ^ 2 = 0.3468 ∧
      (n71_b_sg x).re ^ 2 + (n71_b_sg x).im ^ 2 ≤ 0.48 ∧
      0 ≤ (n71_b_sg x).re * (n71_b_sg x).im := by
  have hsq := n71_b_sg_sq x
  have hnm := n71_b_sg_norm x
  obtain ⟨hre, -⟩ := n71_h_fi_real h1 (by linarith [Real.pi_pos])
  have him := n71_h_fi_im_nonneg h1 h2
  have e1 : (n71_b_sg x ^ 2).re = (n71_b_sg x).re ^ 2 - (n71_b_sg x).im ^ 2 := by
    rw [sq, mul_re]; ring
  have e2 : (n71_b_sg x ^ 2).im = 2 * ((n71_b_sg x).re * (n71_b_sg x).im) := by
    rw [sq, mul_im]; ring
  have e3 : ‖n71_b_sg x‖ ^ 2 = (n71_b_sg x).re ^ 2 + (n71_b_sg x).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← e1, hsq]
    simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    rw [hre, hd]; norm_num
  · rw [← e3, hnm]; linarith
  · have : 0 ≤ (n71_b_sg x ^ 2).im := by
      rw [hsq]; simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]; linarith
    linarith

lemma n71_h_sp_facts : n71_h_sp.re ^ 2 - n71_h_sp.im ^ 2 = 0.3468 ∧
    n71_h_sp.re ^ 2 + n71_h_sp.im ^ 2 ≤ 0.48 ∧ 0 ≤ n71_h_sp.re * n71_h_sp.im ∧
    0 < n71_h_sp.re := by
  have hp := Real.pi_gt_d6
  obtain ⟨a, b, c⟩ := n71_h_pt_facts (x := n71_h_xp) (by unfold n71_h_xp; linarith)
    (by unfold n71_h_xp; linarith) (by unfold n71_h_xp; ring) n71_h_norm_xp
  exact ⟨a, b, c, n71_gp2a_sg_re_right (by unfold n71_h_xp; linarith)
    (by unfold n71_h_xp; linarith)⟩

lemma n71_h_sm_facts : n71_h_sm.re ^ 2 - n71_h_sm.im ^ 2 = 0.3468 ∧
    n71_h_sm.re ^ 2 + n71_h_sm.im ^ 2 ≤ 0.48 ∧ 0 ≤ n71_h_sm.re * n71_h_sm.im ∧
    n71_h_sm.re < 0 := by
  have hp := Real.pi_gt_d6
  have hp' := Real.pi_lt_d6
  obtain ⟨a, b, c⟩ := n71_h_pt_facts (x := n71_h_xm) (by unfold n71_h_xm; linarith)
    (by unfold n71_h_xm; linarith) (by unfold n71_h_xm; ring) n71_h_norm_xm
  exact ⟨a, b, c, n71_gp2a_sg_re_left (by unfold n71_h_xm; linarith)
    (by unfold n71_h_xm; linarith)⟩

/-! ### The segments -/

/-- On the segment from `0.4^{1/2}` to a point `p` with the facts of `n71_h_pt_facts`:
`|𝗌| ≤ 0.75`, `Re 𝗌² ≥ 0.316`, `Re 𝗌·Im 𝗌 ≥ 0`. -/
lemma n71_h_seg {p : ℂ} (hre : 0 < p.re) (h1 : p.re ^ 2 - p.im ^ 2 = 0.3468)
    (h2 : p.re ^ 2 + p.im ^ 2 ≤ 0.48) (h3 : 0 ≤ p.re * p.im) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ‖((√0.4 : ℝ) : ℂ) + θ * (p - ((√0.4 : ℝ) : ℂ))‖ ≤ 0.75 ∧
      0.316 ≤ (((√0.4 : ℝ) : ℂ) + θ * (p - ((√0.4 : ℝ) : ℂ))).re ^ 2 -
        (((√0.4 : ℝ) : ℂ) + θ * (p - ((√0.4 : ℝ) : ℂ))).im ^ 2 ∧
      0 ≤ (((√0.4 : ℝ) : ℂ) + θ * (p - ((√0.4 : ℝ) : ℂ))).re *
        (((√0.4 : ℝ) : ℂ) + θ * (p - ((√0.4 : ℝ) : ℂ))).im := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  set r := √0.4 with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr2 : r ^ 2 = 0.4 := Real.sq_sqrt (by norm_num)
  have ere : (((r : ℝ) : ℂ) + θ * (p - ((r : ℝ) : ℂ))).re = r + θ * (p.re - r) := by simp
  have eim : (((r : ℝ) : ℂ) + θ * (p - ((r : ℝ) : ℂ))).im = θ * p.im := by simp
  rw [ere, eim]
  have hpi : 0 ≤ p.im := by
    by_contra h; push Not at h; nlinarith
  have hi2 : p.im ^ 2 ≤ 0.0666 := by nlinarith
  have hq : (θ * p.im) ^ 2 ≤ p.im ^ 2 := by
    rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have hX : 0 ≤ θ * p.im := by positivity
  rcases le_total r p.re with h | h
  · have hlo : r ≤ r + θ * (p.re - r) := by nlinarith
    have hhi : r + θ * (p.re - r) ≤ p.re := by nlinarith
    have hA : r ^ 2 ≤ (r + θ * (p.re - r)) ^ 2 := pow_le_pow_left₀ hr0.le hlo 2
    have hB : (r + θ * (p.re - r)) ^ 2 ≤ p.re ^ 2 := pow_le_pow_left₀ (by linarith) hhi 2
    refine ⟨?_, by nlinarith, by positivity⟩
    refine n71_h_norm_le_of (a := r + θ * (p.re - r)) (b := θ * p.im) ?_ ?_ ?_ (by norm_num)
    · rw [ere, abs_of_pos (by linarith)]
    · rw [eim, abs_of_nonneg hX]
    · nlinarith
  · have hlo : p.re ≤ r + θ * (p.re - r) := by nlinarith
    have hhi : r + θ * (p.re - r) ≤ r := by nlinarith
    have hA : p.re ^ 2 ≤ (r + θ * (p.re - r)) ^ 2 := pow_le_pow_left₀ hre.le hlo 2
    have hB : (r + θ * (p.re - r)) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by linarith) hhi 2
    have hpos : 0 < r + θ * (p.re - r) := by linarith
    refine ⟨?_, by nlinarith, by positivity⟩
    refine n71_h_norm_le_of (a := r + θ * (p.re - r)) (b := θ * p.im) ?_ ?_ ?_ (by norm_num)
    · rw [ere, abs_of_pos (by linarith)]
    · rw [eim, abs_of_nonneg hX]
    · nlinarith

end MockTheta.N71
